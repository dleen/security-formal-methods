/-
  Confused Deputy in Service Meshes — Lean 4 Formalization

  We model the same scenario as the Alloy model: services calling services
  via mTLS, with delegation tokens to propagate the original caller's identity.

  The key result is `strict_enforcement_safe`: if a request is authorized
  under strict mode (token required + both identities checked), then the
  original user is in the policy's allowed set.
-/

-- =============================================================================
-- Types
-- =============================================================================

/-- An identity in the system (user or service). We use `Nat` as a simple
    identifier — the specific values don't matter, only equality. -/
inductive Identity where
  | user : Nat → Identity
  | service : Nat → Identity
deriving DecidableEq, Repr

/-- Project namespace identifier. -/
structure ProjectId where
  id : Nat
deriving DecidableEq, Repr

/-- A delegation token carries the original caller's identity.
    Models an OAuth OBO-style JWT. -/
structure DelegationToken where
  caller : Identity
deriving Repr

/-- A request from one identity to a service. -/
structure Request where
  from_user : Identity         -- The actual originating user
  direct_caller : Identity     -- The mTLS peer identity
  target_project : ProjectId
  delegation_token : Option DelegationToken  -- Optional token
deriving Repr

/-- An authorization policy for a project. -/
structure Policy where
  project : ProjectId
  allowed : Identity → Prop    -- Set of allowed identities

-- =============================================================================
-- Authorization predicates
-- =============================================================================

/-- DIRECT_ONLY: Only checks the mTLS peer. Confused deputy! -/
def authorized_direct_only (p : Policy) (r : Request) : Prop :=
  r.target_project = p.project ∧
  p.allowed r.direct_caller

/-- STRICT: Requires token + checks both identities.
    This is the secure mode. -/
def authorized_strict (p : Policy) (r : Request) : Prop :=
  r.target_project = p.project ∧
  ∃ tok : DelegationToken,
    r.delegation_token = some tok ∧
    p.allowed r.direct_caller ∧
    p.allowed tok.caller

/-- Token integrity: the token's caller must match the request's from_user.
    This models the cryptographic guarantee of the JWT. -/
def delegation_token_integrity (r : Request) : Prop :=
  ∀ tok : DelegationToken, r.delegation_token = some tok → tok.caller = r.from_user

-- =============================================================================
-- Theorems
-- =============================================================================

/-- Theorem 1 (warm-up): When there's no intermediary (user calls directly),
    direct_only is safe because from_user = direct_caller. -/
theorem happy_path_safe
    (p : Policy) (r : Request)
    (h_auth : authorized_direct_only p r)
    (h_direct : r.from_user = r.direct_caller) :
    p.allowed r.from_user := by
  obtain ⟨_, h_allowed⟩ := h_auth
  rw [h_direct]
  exact h_allowed

/-- Theorem 2: direct_only is unsafe — there exists a scenario where the
    request is authorized but the original user is NOT allowed.

    Counterexample: Alice (user 0) calls PlatformSearch (service 0), which
    calls the API Gateway. Policy allows only service 0. Gateway checks
    direct_caller (service 0) — authorized! But Alice isn't allowed. -/
theorem direct_only_unsafe :
    ∃ (p : Policy) (r : Request),
      authorized_direct_only p r ∧
      delegation_token_integrity r ∧
      ¬ p.allowed r.from_user := by
  -- Counterexample: Alice (user 0) → PlatformSearch (service 0) → Gateway
  -- Policy allows only PlatformSearch. No delegation token.
  refine ⟨⟨⟨0⟩, fun id => id = Identity.service 0⟩,
          ⟨Identity.user 0, Identity.service 0, ⟨0⟩, none⟩,
          ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro _ h; contradiction
  · intro h; contradiction

/-- Theorem 3 (THE key result): Strict enforcement is safe.

    If a request is authorized under strict mode and the delegation token
    has integrity, then the original user (from_user) is in the policy.

    Proof: strict requires ∃ tok with token = some tok ∧ allowed tok.caller.
    Token integrity gives tok.caller = from_user. Rewrite. QED. -/
theorem strict_enforcement_safe
    (p : Policy) (r : Request)
    (h_auth : authorized_strict p r)
    (h_integrity : delegation_token_integrity r) :
    p.allowed r.from_user := by
  -- Unpack: strict gives us a token with both identities checked
  obtain ⟨_, tok, h_tok_eq, _, h_tok_allowed⟩ := h_auth
  -- Token integrity: tok.caller = r.from_user
  have h_caller := h_integrity tok h_tok_eq
  -- Rewrite and conclude
  rw [← h_caller]
  exact h_tok_allowed

/-- Theorem 4 (corollary): If the user is NOT authorized, strict rejects.

    Contrapositive of strict_enforcement_safe. Ensures unauthorized users
    cannot sneak through even with a valid intermediary. -/
theorem cross_tenant_blocked
    (p : Policy) (r : Request)
    (h_integrity : delegation_token_integrity r)
    (h_not_allowed : ¬ p.allowed r.from_user) :
    ¬ authorized_strict p r := by
  intro h_auth
  exact h_not_allowed (strict_enforcement_safe p r h_auth h_integrity)

-- =============================================================================
-- Multi-hop: Layered Authorization
-- =============================================================================
-- Real service meshes have multiple hops:
--   Alice → PlatformSearch → API Gateway → ResourceServer
--
-- The "obvious" objection: verify every identity at every stage.
-- Problem: every user ends up in every service's policy (1000 users × 50 services).
--
-- Layered auth: intermediates check only mTLS peer, final destination checks strict.
-- The user appears only in the final policy. We prove this is safe.

/-- A two-hop request chain modeling Alice → Intermediate → Final. -/
structure RequestChain where
  intermediate : Request
  final : Request

/-- Chain integrity: the delegation token is forwarded unchanged across hops. -/
def chain_token_forwarding (c : RequestChain) : Prop :=
  c.intermediate.delegation_token = c.final.delegation_token

/-- Chain integrity: both hops originate from the same user. -/
def chain_user_consistency (c : RequestChain) : Prop :=
  c.intermediate.from_user = c.final.from_user

/-- Layered authorization: the intermediate checks only the mTLS peer
    (direct_only), the final destination checks strict. -/
def layered_authorized (ip fp : Policy) (c : RequestChain) : Prop :=
  authorized_direct_only ip c.intermediate ∧
  authorized_strict fp c.final

/-- Theorem 5: Layered authorization is safe at the final destination.

    Even though intermediates only check the mTLS peer, the user is
    authorized at the final service. The intermediate's mode is irrelevant —
    safety depends only on strict enforcement at the endpoint. -/
theorem layered_safe
    (ip fp : Policy) (c : RequestChain)
    (h_layered : layered_authorized ip fp c)
    (h_integrity : delegation_token_integrity c.final) :
    fp.allowed c.final.from_user :=
  strict_enforcement_safe fp c.final h_layered.2 h_integrity

/-- Theorem 6: With naive strict-everywhere, the user MUST be in every
    intermediate policy. This is the scaling problem — every user ends
    up in every policy. -/
theorem naive_requires_user_everywhere
    (ip fp : Policy) (c : RequestChain)
    (h_strict_all : authorized_strict ip c.intermediate ∧ authorized_strict fp c.final)
    (h_integrity : delegation_token_integrity c.intermediate) :
    ip.allowed c.intermediate.from_user :=
  strict_enforcement_safe ip c.intermediate h_strict_all.1 h_integrity

/-- Theorem 7: With layered auth, the user does NOT need to be in the
    intermediate policy. Constructs a concrete example: Alice is absent
    from the API Gateway's policy yet safely authorized at the ResourceServer.

    This is the key practical result — policies stay minimal and manageable. -/
theorem layered_user_not_in_intermediate :
    ∃ (ip fp : Policy) (c : RequestChain),
      layered_authorized ip fp c ∧
      chain_token_forwarding c ∧
      chain_user_consistency c ∧
      delegation_token_integrity c.final ∧
      fp.allowed c.final.from_user ∧
      ¬ ip.allowed c.intermediate.from_user := by
  -- Witnesses:
  --   Alice = user 0, PlatformSearch = service 0, API Gateway = service 1
  --   ip (API Gateway policy): allows only PlatformSearch
  --   fp (ResourceServer policy): allows API Gateway + Alice
  --   Both hops carry the same delegation token asserting Alice's identity
  refine ⟨
    ⟨⟨0⟩, fun id => id = Identity.service 0⟩,
    ⟨⟨1⟩, fun id => id = Identity.service 1 ∨ id = Identity.user 0⟩,
    ⟨⟨Identity.user 0, Identity.service 0, ⟨0⟩, some ⟨Identity.user 0⟩⟩,
     ⟨Identity.user 0, Identity.service 1, ⟨1⟩, some ⟨Identity.user 0⟩⟩⟩,
    ?layered, ?forwarding, ?consistent, ?integrity, ?allowed, ?not_in⟩
  case layered =>
    constructor
    · exact ⟨rfl, rfl⟩
    · refine ⟨rfl, ⟨⟨Identity.user 0⟩, rfl, ?_, ?_⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  case forwarding => rfl
  case consistent => rfl
  case integrity =>
    intro tok h
    injection h with h'
    subst h'
    rfl
  case allowed => exact Or.inr rfl
  case not_in => intro h; contradiction
