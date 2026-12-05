import Mathlib
/-! # Cohomology of compact open subgroups of semisimple groups over local fields
https://mathoverflow.net/questions/421728

Counterexample family: SL₂ over F_p[[t]], with adjoint coefficients. We use right-translated cocycle coordinates F(g)=c(g)g. The trace condition says c(g) is traceless. Integral-valued F with continuous coefficients gives a continuous Laurent-series-valued cocycle. -/
namespace OMA.S_mo_421728
abbrev R (p : ℕ) := PowerSeries (ZMod p)
abbrev M (A : Type) := Matrix (Fin 2) (Fin 2) A
abbrev G (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (R p)
def Agree {p : ℕ} (n : ℕ) (A B : M (R p)) := ∀ i j k, k < n → PowerSeries.coeff k (A i j) = PowerSeries.coeff k (B i j)
theorem main : ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ p > max N 2 ∧ ∃ F : G p → M (R p),
 (∀ n, ∃ m, ∀ g h : G p, Agree m g.val h.val → Agree n (F g) (F h)) ∧
 (∀ g h, F (g*h) = F g * h.val + g.val * F h) ∧
 (∀ g, ((F g) * (g⁻¹).val).trace = 0) ∧
 ¬ ∃ B : M (LaurentSeries (ZMod p)), ∀ g, (F g).map (algebraMap (R p) (LaurentSeries (ZMod p))) = B * g.val.map (algebraMap (R p) (LaurentSeries (ZMod p))) - g.val.map (algebraMap (R p) (LaurentSeries (ZMod p))) * B := by sorry
end OMA.S_mo_421728
