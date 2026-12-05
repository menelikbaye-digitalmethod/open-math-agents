import Mathlib

/-! MathOverflow 209974, tst, “Finding singularities from power series” (2015),
https://mathoverflow.net/questions/209974 . Does entireness in s of the input
at given τ,t imply convergence of the transformed sum away from singularities
of Γ? No. Take τ=t=1, b identically zero, a supported on m=0 with a₀ₖ=(2/3)^k,
and Γ(z)=1/(1−z). Thus the input series is independent of s and the n-sum for
row k of A is a finite binomial polynomial: γₙ=1 and choose(m+n,n)=1.
Even at s=1/2, inside the original convergence disk of Γ, the series of rows
diverges. The finite binomial transform is standard (cf. E. W. Weisstein,
“Binomial Transform”, MathWorld); no new Hadamard multiplication theorem is
asserted. -/
namespace OMA.S_mo_209974

noncomputable def row (k : ℕ) (s : ℂ) : ℂ :=
  (2 / 3 : ℂ)^k * ∑ j ∈ Finset.range (k+1), (k.choose j : ℂ) * s^j

theorem main : (∀ s : ℂ, HasSum (fun k : ℕ => (2/3 : ℂ)^k * s^0) 3) ∧
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun j : ℕ => z^j) (1-z)⁻¹) ∧
    (∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ (fun w : ℂ => (1-w)⁻¹) z) ∧
    (¬ Summable (fun k : ℕ => row k (1/2 : ℂ))) := by sorry

end OMA.S_mo_209974
