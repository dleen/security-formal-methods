# Finding the Confused Deputy with Formal Methods

**Alloy** (model checking) and **Lean 4** (theorem proving) are powerful tools for modeling and reasoning about security properties — but until recently, the learning curve made them impractical for most engineers. LLMs change that equation: you don't need to master Alloy or Lean to get value from them, you just need to understand enough to review what they produce. This repo uses the [confused deputy problem](https://en.wikipedia.org/wiki/Confused_deputy_problem) as a worked example.

**The story**: Alice calls PlatformSearch, which calls an API Gateway on her behalf via mTLS. Alice's identity is lost — the gateway only checks the mTLS peer. This is the confused deputy. The fix: delegation tokens (signed JWTs, like OAuth On-Behalf-Of) propagate Alice's identity through the chain. Alloy finds counterexamples for the unsafe modes; Lean proves the fix is universally correct.

## The Problem

In a service mesh with mTLS, every service has a cryptographic identity. When Service A calls Service B, B sees A's identity. But what about the *user* who triggered the chain?

```mermaid
sequenceDiagram
    participant Alice
    participant PlatformSearch
    participant API Gateway

    Alice->>PlatformSearch: Request (Alice's identity)
    PlatformSearch->>API Gateway: mTLS request
    Note over API Gateway: Who is calling me?<br/>mTLS says: PlatformSearch<br/>But the real user is Alice!
    API Gateway->>API Gateway: Check policy for PlatformSearch ✓
    Note over API Gateway: Confused deputy!<br/>Alice's identity was lost
```

With delegation tokens, the original caller's identity is preserved:

```mermaid
sequenceDiagram
    participant Alice
    participant PlatformSearch
    participant IdP
    participant API Gateway

    Alice->>PlatformSearch: Request (Alice's identity)
    PlatformSearch->>IdP: OBO token request
    IdP->>PlatformSearch: Delegation token
    PlatformSearch->>API Gateway: mTLS + delegation token
    Note right of API Gateway: mTLS peer: PlatformSearch ✓<br/>Token caller: Alice ✓<br/>Both in policy? Check!
    API Gateway->>API Gateway: Check policy for BOTH ✓
    API Gateway-->>PlatformSearch: Response
    PlatformSearch-->>Alice: Response
```

## Two Enforcement Modes

| Mode | What it checks | Safe? |
|------|---------------|-------|
| `direct_only` | mTLS peer identity only | No — confused deputy |
| `strict` | Requires delegation token + checks both mTLS peer and token caller | Yes |

## Multi-hop Chains: Why This Matters

A natural objection: "Why bother with formal methods? Obviously you should just enforce strict mode at every service. Problem solved."

In a real service mesh, requests traverse multiple services:

```mermaid
sequenceDiagram
    participant Alice
    participant PlatformSearch
    participant IdP
    participant API Gateway
    participant ResourceServer

    Alice->>PlatformSearch: Request (Alice's identity)
    PlatformSearch->>IdP: OBO token request
    IdP->>PlatformSearch: Delegation token (Alice)
    PlatformSearch->>API Gateway: mTLS + delegation token
    API Gateway->>ResourceServer: mTLS + delegation token (forwarded)
    Note over ResourceServer: mTLS peer: API Gateway ✓<br/>Token caller: Alice ✓
```

### The naive approach: strict everywhere

If every service verifies the user against its own policy, then every user must appear in every service's policy:

```mermaid
flowchart LR
    A["👤 Alice"] --> PS["PlatformSearch<br/>Policy: ..., Alice, ..."]
    PS --> GW["API Gateway<br/>Policy: ..., Alice, ..."]
    GW --> RS["ResourceServer<br/>Policy: ..., Alice, ..."]
```

The Alloy assertion `naive_requires_user_everywhere` confirms this is inescapable: under strict-everywhere, the user is *always* required in every intermediate policy. No counterexample exists. At any real organization's scale, this becomes untenable: 1,000 users and 50 services means 50 policies each listing 1,000 users.

The per-request security is identical — both approaches end up checking the user at the resource server. But the operational cost of maintaining all those intermediate policies is where things break down in practice:

1. **50 policies to keep in sync.** Onboarding, offboarding, and role changes require updating every intermediate. People miss services. A departed employee lingers in 3 of 50 gateway policies for months because nobody remembers all the places to clean up.

2. **Teams take shortcuts.** Faced with "add 1,000 users to this new gateway's policy before anyone can use it," the practical response is wildcard rules or copy-paste from another service's policy. The strict enforcement that was supposed to add security becomes a rubber stamp.

3. **You can't distinguish intent.** "Alice is in this policy because she needs this service" and "Alice is in this policy because the architecture requires it" look identical. Auditing becomes meaningless — every user is everywhere, so the policies tell you nothing about who actually needs access to what.

### Layered authorization: intermediates only check mTLS

```mermaid
flowchart LR
    A["👤 Alice"] --> PS["PlatformSearch"]
    PS -->|"mTLS peer check"| GW["API Gateway<br/>Policy: PlatformSearch ✓"]
    GW -->|"mTLS + token check"| RS["ResourceServer<br/>Policy: API Gateway ✓, Alice ✓"]
```

- **Intermediates** verify only the mTLS peer: "Is this *service* allowed to call me?"
- **The final destination** checks the delegation token: "Is this *user* authorized?"
- Alice only appears in the ResourceServer's policy — not in every intermediate

### Doesn't this reintroduce the confused deputy?

No. The intermediates aren't making authorization decisions about *users* — they're authorizing *services*. The delegation token passes through unchanged, cryptographically signed by the IdP. The final service is the only one that checks "is Alice allowed to access this resource?" via strict mode.

The formal proofs show that layered auth achieves *equivalent* per-request security with far less operational surface area:

- `layered_safe` — proof that the user is authorized at the final destination, regardless of the intermediate's mode. It's a one-line corollary of `strict_enforcement_safe` — the intermediate's authorization mode is *provably irrelevant* to user safety.
- `layered_user_not_in_intermediate` — Alloy finds (and Lean constructs) a concrete scenario where Alice is absent from the API Gateway's policy yet safely authorized at the ResourceServer.

## Alloy: Finding Counterexamples

[Alloy](https://alloytools.org/) is a lightweight model checker. You describe structures and constraints, then ask "can this property be violated?" Alloy exhaustively searches (within a bound) for counterexamples.

### What the model does

- Defines `Identity`, `User`, `Service`, `DelegationToken`, `Request`, `Policy`
- Two authorization predicates matching the modes above, plus multi-hop chain predicates
- Asserts "if authorized, then `from_user` is in the policy"
- Alloy searches for violations

### Running it

```bash
cd alloy
./check-alloy
```

The script downloads the Alloy 6 JAR (if needed) and runs all checks. Requires Java.

### Expected results

| Check | Result | Meaning |
|-------|--------|---------|
| `direct_only_safe` | **Counterexample found** | Unsafe! Alloy found a scenario where the request is authorized but the user isn't allowed |
| `strict_safe` | **No counterexample** | Safe (within bound of 3). No violation exists |
| `layered_safe` | **No counterexample** | User authorized at final destination even with direct_only intermediates |
| `naive_requires_user_everywhere` | **No counterexample** | Under strict-everywhere, the user is always forced into every policy |
| `layered_user_not_in_intermediate` | **Instance found** | Concrete scenario: user absent from intermediate policy yet safely authorized |

## Lean 4: Proving Correctness

[Lean 4](https://lean-lang.org/) is a theorem prover. Where Alloy checks "does a counterexample exist within a small scope?", Lean proves properties hold *for all possible inputs* — no bounds, no exceptions.

### What the proofs show

| Theorem | Statement |
|---------|-----------|
| `happy_path_safe` | No intermediary + direct_only → user authorized (warm-up) |
| `direct_only_unsafe` | ∃ counterexample: authorized but user not allowed |
| `strict_enforcement_safe` | ∀ policy, request: strict + token integrity → user authorized |
| `cross_tenant_blocked` | Contrapositive: unauthorized user ⇒ strict rejects |
| `layered_safe` | Multi-hop: strict at endpoint → user authorized, regardless of intermediate mode |
| `naive_requires_user_everywhere` | Strict-everywhere forces user into every intermediate policy |
| `layered_user_not_in_intermediate` | ∃ scenario: user absent from intermediate policy yet safely authorized |

### Running it

```bash
cd lean
lake build
```

If it compiles with no errors, **all proofs are verified**. Lean's type checker *is* the proof checker — a theorem that type-checks is a theorem that's proven. There is no separate "run tests" step.

### How to read the proofs

- **Existential theorems** (`direct_only_unsafe`, `layered_user_not_in_intermediate`): Construct concrete witnesses — specific users, services, policies — and show the property holds for them
- **Universal theorems** (`strict_enforcement_safe`, `layered_safe`): Take arbitrary policy and request, unpack the `authorized_strict` hypothesis to get the token, use `delegation_token_integrity` to rewrite `tok.caller` as `from_user`, and conclude
- **One-liner corollaries** (`layered_safe`, `naive_requires_user_everywhere`): Directly delegate to `strict_enforcement_safe` — the formal proof reveals these are trivial consequences

## Alloy vs Lean: Complementary Approaches

| | Alloy | Lean 4 |
|---|---|---|
| **What it does** | Finds counterexamples (bugs) | Proves properties (guarantees) |
| **Scope** | Bounded (e.g., 3 atoms per type) | Unbounded (all possible inputs) |
| **When it's useful** | Early exploration, "is this design safe?" | Once you believe it's safe, prove it |
| **Output** | Concrete counterexample you can inspect | Proof certificate (compilation succeeds) |
| **Effort** | Low — declarative model, push button | Higher — must construct proofs |
| **Confidence** | "No bug found within bound" | "No bug exists, period" |

The ideal workflow: **use Alloy to explore and find bugs, then use Lean to prove the fix is correct**.

## References

- Hardy, N. (1988). [The Confused Deputies (or why capabilities might have been invented)](https://dl.acm.org/doi/10.1145/54289.871709). ACM SIGOPS Operating Systems Review.
- [RFC 8693: OAuth 2.0 Token Exchange](https://datatracker.ietf.org/doc/html/rfc8693) — IETF standard for delegation and impersonation semantics (Section 1.1)
- [Alloy documentation](https://alloy.readthedocs.io/)
- [Lean 4 documentation](https://lean-lang.org/lean4/doc/)
- [CWE-441: Unintended Proxy or Intermediary ('Confused Deputy')](https://cwe.mitre.org/data/definitions/441.html)
