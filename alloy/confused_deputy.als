module confused_deputy

-- =============================================================================
-- Confused Deputy in Service Meshes: Core Model
-- =============================================================================
--
-- Models the confused deputy problem in a microservice architecture where
-- services call other services via mTLS. The core issue: when PlatformSearch
-- calls the API Gateway on behalf of Alice, the gateway only sees
-- PlatformSearch's mTLS identity — Alice's identity is lost.
--
-- Fix: delegation tokens (OAuth OBO-style JWTs) propagate the original
-- caller's identity through the chain.
-- =============================================================================

-- Identities in the system
abstract sig Identity {}
sig User extends Identity {}
sig Service extends Identity {}

-- Project namespace for authorization scoping
sig ProjectId {}

-- A delegation token carries the original user's identity through the call chain.
-- Think of it as an OAuth On-Behalf-Of (OBO) JWT: the intermediary service
-- (e.g., PlatformSearch) obtains a token asserting "I am acting on behalf of Alice."
sig DelegationToken {
  caller: one Identity   -- The original user whose identity this token carries
}

-- A request from one identity to a service, optionally carrying a delegation token.
sig Request {
  from_user: one Identity,      -- The actual human/entity who initiated the chain
  direct_caller: one Identity,  -- The mTLS peer identity (who the gateway sees)
  target_project: one ProjectId,
  delegation_token: lone DelegationToken  -- Optional: present if intermediary forwarded it
}

-- An authorization policy: which identities are allowed to access a project.
sig Policy {
  project: one ProjectId,
  allowed: set Identity
}

-- =============================================================================
-- Authorization predicates — two enforcement modes
-- =============================================================================

-- DIRECT_ONLY: Only checks the mTLS peer identity (direct_caller).
-- This is the confused deputy! If PlatformSearch calls on behalf of Alice,
-- the gateway only checks PlatformSearch's identity, not Alice's.
pred authorized_direct_only[p: Policy, r: Request] {
  r.target_project = p.project
  r.direct_caller in p.allowed
}

-- STRICT: Requires a delegation token AND checks both identities.
-- This is the secure mode. The token's integrity guarantee means the
-- original caller's identity is always verified.
pred authorized_strict[p: Policy, r: Request] {
  r.target_project = p.project
  some r.delegation_token             -- Token MUST be present
  r.direct_caller in p.allowed
  r.delegation_token.caller in p.allowed
}

-- =============================================================================
-- Multi-hop chain
-- =============================================================================
-- Two requests form a valid chain when they originate from the same user
-- and carry the same delegation token (forwarded unchanged through the chain).
pred valid_chain[r1: Request, r2: Request] {
  r1.from_user = r2.from_user
  r1.delegation_token = r2.delegation_token
}

-- =============================================================================
-- Facts (global constraints)
-- =============================================================================

-- Each project has exactly one policy (simplification for modeling)
fact one_policy_per_project {
  all pid: ProjectId | one p: Policy | p.project = pid
}

-- Delegation token integrity: the token's caller must match the request's
-- actual originating user. This models the cryptographic guarantee of the JWT —
-- an intermediary cannot forge a token claiming to be someone else.
fact delegation_token_integrity {
  all r: Request | some r.delegation_token implies
    r.delegation_token.caller = r.from_user
}
