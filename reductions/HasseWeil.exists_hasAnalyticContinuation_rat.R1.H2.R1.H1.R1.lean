import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! The completed L-function of a weight-two cusp form gives the required continuation
for a rational elliptic curve with matching Dirichlet coefficients. -/

-- Credit: @samuelkahessay

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1

open IsDedekindDomain NumberField WeierstrassCurve

/-- Semistable modularity over ℚ (Wiles and Taylor–Wiles). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∀ (p : HeightOneSpectrum (RingOfIntegers ℚ)) (W : WeierstrassCurve (p.adicCompletion ℚ)),
      (∃ C : VariableChange (p.adicCompletion ℚ), C • E.baseChange (p.adicCompletion ℚ) = W) →
      W.IsMinimal (p.adicCompletionIntegers ℚ) → ¬ W.HasAdditiveReduction (p.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity for curves with an additive prime (Breuil–Conrad–Diamond–Taylor). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ (p : HeightOneSpectrum (RingOfIntegers ℚ)) (W : WeierstrassCurve (p.adicCompletion ℚ)),
      (∃ C : VariableChange (p.adicCompletion ℚ), C • E.baseChange (p.adicCompletion ℚ) = W) ∧
      W.IsMinimal (p.adicCompletionIntegers ℚ) ∧ W.HasAdditiveReduction (p.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1.H1 := by
  intro semistable additive E hE
  obtain ⟨N, hN, f, hc⟩ : ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
    by_cases h : ∃ (p : HeightOneSpectrum (RingOfIntegers ℚ)) (W : WeierstrassCurve (p.adicCompletion ℚ)),
      (∃ C : VariableChange (p.adicCompletion ℚ), C • E.baseChange (p.adicCompletion ℚ) = W) ∧
      W.IsMinimal (p.adicCompletionIntegers ℚ) ∧ W.HasAdditiveReduction (p.adicCompletionIntegers ℚ)
    · exact additive E h
    · exact semistable E fun p W hW hm ha ↦ h ⟨p, W, hW, hm, ha⟩
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨ModularForm.Λ (two_pos : (0 : ℤ) < 2) f, CuspForm.differentiable_Λ _ f, ?_⟩
  intro x hx
  have hsum := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := (x : ℂ))
    (by simp only [Complex.ofReal_re]; push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at hsum
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hsum
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
  have hterm : LSeries.term (fun n ↦ (E.LFunction n : ℂ)) (x : ℂ) =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ (x : ℂ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hx0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  rw [← hterm] at hsum
  have hL : ModularForm.L (two_pos : (0 : ℤ) < 2) f x = E.LSeries x := hsum.tsum_eq.symm
  have hΓ : Complex.Gammaℂ (x : ℂ) ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero hπ))))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using (by linarith : 0 < x)))
  rw [ModularForm.L, ← mul_div_assoc, div_eq_iff hΓ, Complex.Gammaℂ_def] at hL
  push_cast
  linear_combination hL / 2

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1
