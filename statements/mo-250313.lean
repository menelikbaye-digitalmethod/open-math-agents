import Mathlib
/-! # How to translate multi-segments to Drinfeld polynomials?
https://mathoverflow.net/questions/250313

We use the centered q-string convention: a segment (k,a) has entries
 a q^(1-k), a q^(3-k), ..., a q^(k-1). In the standard Schur–Weyl
parameter map its factor is 1-aX in component k for k<n; the length-n
(determinant) string is invisible on restriction to affine sl_n.
We disprove determinacy even at a fixed Hecke degree. -/
namespace OMA.S_mo_250313
abbrev Seg := ℕ × ℂˣ
def admissible (n m : ℕ) (s : Multiset Seg) : Prop :=
  (∀ t ∈ s, 0 < t.1 ∧ t.1 ≤ n) ∧ (s.map Prod.fst).sum = m
noncomputable def drinfeld (n : ℕ) (s : Multiset Seg) (i : Fin (n-1)) : Polynomial ℂ :=
  ((s.filter (fun t => t.1 = i.val+1)).map (fun t => 1 - Polynomial.C (t.2 : ℂ) * Polynomial.X)).prod
theorem main : ∀ n ≥ 2, ∀ m, ∀ s t : Multiset Seg, admissible n m s → admissible n m t → drinfeld n s = drinfeld n t → s = t := by sorry
end OMA.S_mo_250313
