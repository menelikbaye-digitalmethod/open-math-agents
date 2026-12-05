import Mathlib

/-!
# Public key cryptography based on non-invertible matrices?

Source: https://mathoverflow.net/questions/419082
Credit: @tempico

joro proposes a key exchange over F_p built from non-invertible matrices and
asks how easy it is to break. Alice and Bob agree on a singular n by n matrix
M0 and on integers N_A and N_B, and set M_A = M0 ^ N_A and M_B = M0 ^ N_B.
Powers of a matrix commute, so M_A and M_B commute, and both are
non-invertible. Alice publishes P_A = M_A X_A with X_A invertible, and Bob
publishes P_B = M_B X_B with X_B invertible. Bob publishes S_B = M_B P_A and
Alice publishes S_A = M_A P_B. The shared secret is M_A M_B = M_B M_A.

The question adds that a short note with experimental data shows that not all
pseudo keys are good keys. A pseudo key is a quadruple (M_A', X_A', M_B', X_B')
satisfying the four public equations of the construction, that is
P_A = M_A' X_A', P_B = M_B' X_B', S_A = M_A' P_B and S_B = M_B' P_A, with no
invertibility conditions on its components. A pseudo key is good if it
recovers the shared secret, that is M_A' M_B' = M_A M_B. In the note pseudo
keys far outnumber good keys: over F_11 with n = 2 it counts 12321 pseudo
keys and 221 good keys.

This file states that central claim: there is a valid instantiation of the
scheme together with a pseudo key which is not a good key; not all pseudo
keys are good keys. The statement is existential over the parameters, which
matches how the source asserts the phenomenon (as an experimental fact about
the scheme). A universal form, asserting that every instantiation admits a
bad pseudo key, is not claimed by the source and is false in general: for M0
a nilpotent 2 by 2 Jordan block over F_2 with N_A = N_B = 1, every pseudo key
is good.

Translation notes (ambiguities resolved toward the literal source):
- p large: primality is the only mathematical hypothesis the source puts on p;
  largeness is a security heuristic, and the experiments cited by the source
  include p = 2, so no lower bound on p is imposed here.
- N_A and N_B are natural numbers: M0 is singular, so negative powers are not
  defined; and N_A = 0 or N_B = 0 is excluded anyway, since M_A or M_B would
  then be the invertible identity matrix, contradicting non-invertibility.
- invertible means being a unit of the matrix ring (IsUnit); singular and
  non-invertible both translate to ¬IsUnit, which over the field F_p agrees
  with having zero determinant.
- F_p is ZMod p, a field since p is prime. Only the ring structure of ZMod p
  is needed below; the primality of p is carried as a hypothesis of the claim.
-/

namespace OMA.S_mo_419082

/-- An instantiation of the key exchange of mo-419082: Alice and Bob agree on
a singular matrix M0 and exponents N_A and N_B, and set M_A = M0 ^ N_A and
M_B = M0 ^ N_B; Alice holds the invertible X_A and Bob the invertible X_B.
The fields record exactly the assumptions of the source: M0 is singular,
X_A and X_B are invertible, M_A and M_B are non-invertible, and M_A and M_B
commute (the last is automatic for powers of M0 but is assumed in the
source). -/
structure KeyExchange (K : Type*) [CommRing K] (n : ℕ) where
  /-- The singular matrix agreed on by Alice and Bob. -/
  M₀ : Matrix (Fin n) (Fin n) K
  /-- Alice's exponent; M_A is defined as M0 ^ N_A. -/
  N_A : ℕ
  /-- Bob's exponent; M_B is defined as M0 ^ N_B. -/
  N_B : ℕ
  /-- Alice's invertible matrix. -/
  X_A : Matrix (Fin n) (Fin n) K
  /-- Bob's invertible matrix. -/
  X_B : Matrix (Fin n) (Fin n) K
  /-- M0 is singular, as agreed by Alice and Bob. -/
  singular_M₀ : ¬IsUnit M₀
  /-- X_A is invertible. -/
  invertible_X_A : IsUnit X_A
  /-- X_B is invertible. -/
  invertible_X_B : IsUnit X_B
  /-- M_A = M0 ^ N_A is not invertible. -/
  noninvertible_M_A : ¬IsUnit (M₀ ^ N_A)
  /-- M_B = M0 ^ N_B is not invertible. -/
  noninvertible_M_B : ¬IsUnit (M₀ ^ N_B)
  /-- M_A and M_B commute, as powers of M0 do. -/
  commutes_M_A_M_B : M₀ ^ N_A * M₀ ^ N_B = M₀ ^ N_B * M₀ ^ N_A

namespace KeyExchange

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Alice's non-invertible matrix M_A = M0 ^ N_A. -/
def MA (k : KeyExchange K n) : Matrix (Fin n) (Fin n) K := k.M₀ ^ k.N_A

/-- Bob's non-invertible matrix M_B = M0 ^ N_B. -/
def MB (k : KeyExchange K n) : Matrix (Fin n) (Fin n) K := k.M₀ ^ k.N_B

/-- Alice's public key P_A = M_A X_A. -/
def PA (k : KeyExchange K n) : Matrix (Fin n) (Fin n) K := k.MA * k.X_A

/-- Bob's public key P_B = M_B X_B. -/
def PB (k : KeyExchange K n) : Matrix (Fin n) (Fin n) K := k.MB * k.X_B

/-- Alice's public message S_A = M_A P_B = M_A M_B X_B. -/
def SA (k : KeyExchange K n) : Matrix (Fin n) (Fin n) K := k.MA * k.PB

/-- Bob's public message S_B = M_B P_A = M_B M_A X_A. -/
def SB (k : KeyExchange K n) : Matrix (Fin n) (Fin n) K := k.MB * k.PA

/-- The shared secret M_A M_B = M_B M_A. -/
def secret (k : KeyExchange K n) : Matrix (Fin n) (Fin n) K := k.MA * k.MB

/-- A pseudo key is a quadruple (M_A', X_A', M_B', X_B') satisfying the four
public equations of the construction: P_A = M_A' X_A', P_B = M_B' X_B',
S_A = M_A' P_B and S_B = M_B' P_A. No invertibility or singularity condition
is imposed on the components, matching the set of pseudo keys of the source
and the solution set of its algebraic attack. -/
def IsPseudoKey (k : KeyExchange K n)
    (MA' XA' MB' XB' : Matrix (Fin n) (Fin n) K) : Prop :=
  MA' * XA' = k.PA ∧ MB' * XB' = k.PB ∧ MA' * k.PB = k.SA ∧ MB' * k.PA = k.SB

/-- A pseudo key is good if it recovers the shared secret, that is if the
candidate secret computed from it, the product M_A' M_B', equals the true
shared secret M_A M_B. -/
def IsGoodKey (k : KeyExchange K n) (MA' MB' : Matrix (Fin n) (Fin n) K) : Prop :=
  MA' * MB' = k.secret

end KeyExchange

/-- The central claim of the source: not all pseudo keys are good keys. There
is a prime p, a size n, a valid instantiation of the key exchange over F_p =
ZMod p, and a pseudo key for its public data which does not recover the
shared secret. The existential shape matches the source, which asserts the
phenomenon experimentally; it does not claim every instantiation has a bad
pseudo key. -/
theorem main :
    ∃ (p : ℕ), p.Prime ∧ 3 ≤ p ∧
      ∃ (n : ℕ), 2 ≤ n ∧ ∃ (k : KeyExchange (ZMod p) n)
        (MA' XA' MB' XB' : Matrix (Fin n) (Fin n) (ZMod p)),
        k.IsPseudoKey MA' XA' MB' XB' ∧ ¬k.IsGoodKey MA' MB' := by
  sorry

end OMA.S_mo_419082
