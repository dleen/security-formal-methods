module confused_deputy_checks

-- =============================================================================
-- Confused Deputy: Assertions and Checks
-- =============================================================================
--
-- We test whether each enforcement mode guarantees that the original user
-- (from_user) is authorized. The key question: "If a request is authorized
-- under mode X, is the actual originating user always in the policy?"
--
-- Expected results:
--   direct_only_safe  → COUNTEREXAMPLE FOUND (unsafe!)
--   strict_safe       → NO COUNTEREXAMPLE (safe!)
-- =============================================================================

open confused_deputy

-- Assertion 1: direct_only — is from_user always authorized?
-- EXPECT: Counterexample found.
-- The confused deputy: PlatformSearch (direct_caller) is allowed, but
-- Alice (from_user) may not be. The gateway never checks Alice's identity.
assert direct_only_safe {
  all p: Policy, r: Request |
    authorized_direct_only[p, r] implies r.from_user in p.allowed
}

-- Assertion 2: strict — is from_user always authorized?
-- EXPECT: No counterexample found.
-- Strict mode requires a token. Token integrity guarantees token.caller = from_user.
-- The policy checks token.caller ∈ allowed, so from_user ∈ allowed. QED.
assert strict_safe {
  all p: Policy, r: Request |
    authorized_strict[p, r] implies r.from_user in p.allowed
}

-- =============================================================================
-- Multi-hop chain assertions
-- =============================================================================
-- What if someone objects: "Obviously you must verify every identity at every
-- stage — your delegation token doesn't solve any real problem"?
--
-- With strict-everywhere, the user MUST be in every intermediate policy.
-- 1000 users × 50 services = every policy lists every user. Unmanageable.
--
-- Layered auth: intermediates check only mTLS peer, final checks strict.
-- The user only appears in the final destination's policy.

-- Assertion 3: Layered authorization is safe at the final destination.
-- EXPECT: No counterexample found.
-- The intermediate's policy is irrelevant — safety comes from strict at the end.
assert layered_safe {
  all p1, p2: Policy, r1, r2: Request |
    (valid_chain[r1, r2] and
     authorized_direct_only[p1, r1] and
     authorized_strict[p2, r2])
    implies r2.from_user in p2.allowed
}

-- Assertion 4: Naive strict-everywhere forces the user into every policy.
-- EXPECT: No counterexample found — that's the problem! The user is always
-- required in the intermediate policy. This is the scaling cost of "check everything."
assert naive_requires_user_everywhere {
  all p1, p2: Policy, r1, r2: Request |
    (valid_chain[r1, r2] and
     authorized_strict[p1, r1] and
     authorized_strict[p2, r2])
    implies r1.from_user in p1.allowed
}

-- Run: With layered auth, the user does NOT need to be in the intermediate policy.
-- EXPECT: Instance found. Alloy constructs a concrete scenario where Alice is
-- absent from the API Gateway's policy yet safely authorized at the ResourceServer.
run layered_user_not_in_intermediate {
  some p1, p2: Policy, r1, r2: Request |
    valid_chain[r1, r2] and
    authorized_direct_only[p1, r1] and
    authorized_strict[p2, r2] and
    r1.from_user not in p1.allowed
} for 4

-- Run the checks
check direct_only_safe for 3
check strict_safe for 3
check layered_safe for 4
check naive_requires_user_everywhere for 4
