import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.GroupTheory.OrderOfElement

/-! Separate the choice of an auxiliary imaginary quadratic field, the Heegner-field
bound, and descent of a prime-primary exponent across a quadratic restriction map. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H3.R1
-- Credit: @theopavlove

open NumberField
open scoped MatrixGroups ModularForm

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1

/-- Nonvanishing of a suitable imaginary quadratic twist gives simple order after base change. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    ∃ (K : Type) (fieldK : Field K),
      letI : Field K := fieldK
      ∃ (nfK : NumberField K),
        letI : NumberField K := nfK
        ∃ (decK : DecidableEq K),
          letI : DecidableEq K := decK
          Module.finrank ℚ K = 2 ∧ IsTotallyComplex K ∧
          (∀ q : ℕ, q.Prime → q ∣ N →
            (Ideal.primesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) (𝓞 K)).ncard = 2) ∧
          ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) L ∧
            meromorphicOrderAt L 1 = 1

/-- The arithmetic bound over an imaginary quadratic field satisfying the Heegner splitting
condition for the modular level, in the case of a simple central zero. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → IsTotallyComplex K →
      (∀ q : ℕ, q.Prime → q ∣ N →
        (Ideal.primesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) (𝓞 K)).ncard = 2) →
      ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) L →
        meromorphicOrderAt L 1 = 1 →
        ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ x : (E.baseChange K).tateShafarevich,
          (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0

/-- Restriction across a quadratic extension has kernel killed by two. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    ∃ res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich,
      ∀ x : E.tateShafarevich, res x = 0 → (2 : ℕ) • x = 0

lemma primary_bound_pullback {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (res : A →+ B) (hker : ∀ x : A, res x = 0 → (2 : ℕ) • x = 0)
    {p k : ℕ} (hp : p.Prime) (hb : ∀ x : B, (∃ n : ℕ, p ^ n • x = 0) → p ^ k • x = 0) :
    ∀ x : A, (∃ n : ℕ, p ^ n • x = 0) → p ^ (if p = 2 then k + 1 else k) • x = 0 := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  have hy := hker (p ^ k • x) (by
    rw [map_nsmul]
    exact hb (res x) ⟨n, by rw [← map_nsmul, hn, map_zero]⟩)
  by_cases hp2 : p = 2
  · subst p
    change (2 ^ (k + 1) : ℕ) • x = 0
    simpa only [pow_succ', mul_nsmul'] using hy
  · rw [if_neg hp2]
    have hn' : p ^ n • (p ^ k • x) = 0 := by
      rw [← mul_nsmul', mul_comm, mul_nsmul', hn, nsmul_zero]
    have hc := ((Nat.coprime_primes Nat.prime_two hp).mpr fun h ↦ hp2 h.symm).pow_right n
    have ho := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn')
    rw [hc.gcd_eq_one] at ho
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro hs hK hres E _ N _ f hf hcen p hp
  obtain ⟨K, iK, iN, iD, hdeg, hc, hsplit, L, hL, h1⟩ := hs E N f hf hcen
  let _ : Field K := iK
  let _ : NumberField K := iN
  let _ : DecidableEq K := iD
  obtain ⟨k, hk⟩ := hK E N f hf K hdeg hc hsplit L hL h1 p hp
  obtain ⟨res, hr⟩ := hres E K hdeg
  exact ⟨_, primary_bound_pullback res hr hp hk⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1
