import Mathlib

/-!
# On sets spanning all subspaces of a given dimension in vector spaces over finite fields

Source: https://mathoverflow.net/questions/476736
Credit: @zarnab222-dev

For V = F_p^n, a set S of vectors is k-spanning if every k-dimensional subspace W of V equals
span(v_1, ..., v_k) for some v_1, ..., v_k in S, and C_{n,p}(k) is the least size of a
k-spanning set. The source records two cases: C_{n,p}(1) is the number of 1-dimensional
subspaces, so C_{n,p}(1) = (p^n - 1)/(p - 1), and C_{n,p}(n) = n. This states those two values
(the cases k = 1 and k = n only), for every prime p and n >= 1. V is Fin n → ZMod p, S is a
Finset of vectors, the v_i form a family indexed by Fin k (repetitions allowed), the minimum is
sInf of the attained sizes, and (p^n - 1)/(p - 1) is natural-number division (exact here).
-/

namespace OMA.S_mo_476736

/-- S is k-spanning: every k-dimensional subspace is spanned by k vectors from S. -/
def KSpanning (n p k : ℕ) (S : Finset (Fin n → ZMod p)) : Prop :=
  ∀ W : Submodule (ZMod p) (Fin n → ZMod p), Module.finrank (ZMod p) W = k →
    ∃ v : Fin k → (Fin n → ZMod p), (∀ i, v i ∈ S) ∧ Submodule.span (ZMod p) (Set.range v) = W

/-- C_{n,p}(k): the least size of a k-spanning set. -/
noncomputable def C (n p k : ℕ) : ℕ := sInf {c : ℕ | ∃ S, KSpanning n p k S ∧ S.card = c}

theorem main : ∀ n p : ℕ, p.Prime → 1 ≤ n → C n p 1 = (p ^ n - 1) / (p - 1) ∧ C n p n = n := by
  sorry

end OMA.S_mo_476736
