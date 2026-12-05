import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R2.H2.R1.H1`
Irreducible factorization cover of any nonzero bivariate polynomial `F ∈ ℝ[X, Y]`
of total degree `≤ d` by strong induction on `totalDegree F`.
Credit: @DPS0340
-/

namespace ScratchR1H2R2H2R1H1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

private lemma isUnit_of_totalDegree_zero {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hdeg : F.totalDegree = 0) : IsUnit F := by
  have hC : F = MvPolynomial.C (MvPolynomial.coeff 0 F) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      by_contra hne
      have hmem : m ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : m.sum (fun _ n => n) ≤ F.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) hmem
      have hsum : m.sum (fun _ n => n) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hpos : 0 < m 0 + m 1 := by
        by_contra h0
        apply hm
        ext i; fin_cases i <;> simp <;> omega
      omega
  have hc0 : MvPolynomial.coeff 0 F ≠ 0 := by
    intro h0; apply hF; rw [hC, h0, map_zero]
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

private lemma totalDegree_zero_of_isUnit {F : MvPolynomial (Fin 2) ℝ} (hu : IsUnit F) :
    F.totalDegree = 0 := by
  obtain ⟨G, hFG⟩ := hu.exists_right_inv
  have hFne : F ≠ 0 := hu.ne_zero
  have hGne : G ≠ 0 := by intro h0; rw [h0, mul_zero] at hFG; exact one_ne_zero hFG.symm
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain hFne hGne
  rw [hFG, MvPolynomial.totalDegree_one] at hmul
  omega

private lemma factor_cover :
    ∀ k : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree = k →
      ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ k ∧
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ k ∧ G ∣ F) ∧
        (∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro F hF hdeg
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨∅, by simp, by simp, ?_⟩
      intro p hp
      exfalso
      have hu : IsUnit F := isUnit_of_totalDegree_zero hF hdeg
      obtain ⟨G, hFG⟩ := hu.exists_right_inv
      have h1 := congrArg (MvPolynomial.eval (fun i => p i)) hFG
      rw [map_mul, map_one, hp, zero_mul] at h1
      exact zero_ne_one h1
    · by_cases hirr : Irreducible F
      · refine ⟨{F}, by simp; omega, ?_, ?_⟩
        · intro G hG
          rw [Finset.mem_singleton.mp hG]
          exact ⟨hirr, by omega, by omega, dvd_rfl⟩
        · intro p hp
          exact ⟨F, Finset.mem_singleton_self F, hp⟩
      · have hnu : ¬ IsUnit F := fun hu => hk0 (hdeg.symm.trans (totalDegree_zero_of_isUnit hu))
        have hex : ∃ A B : MvPolynomial (Fin 2) ℝ, F = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          by_contra h
          push Not at h
          apply hirr
          refine ⟨hnu, fun A B hAB => ?_⟩
          by_cases hA : IsUnit A
          · exact Or.inl hA
          · exact Or.inr (h A B hAB hA)
        obtain ⟨A, B, hFAB, hAnu, hBnu⟩ := hex
        have hAne : A ≠ 0 := by intro h0; apply hF; rw [hFAB, h0, zero_mul]
        have hBne : B ≠ 0 := by intro h0; apply hF; rw [hFAB, h0, mul_zero]
        have hApos : 1 ≤ A.totalDegree := by
          by_contra h0; exact hAnu (isUnit_of_totalDegree_zero hAne (by omega))
        have hBpos : 1 ≤ B.totalDegree := by
          by_contra h0; exact hBnu (isUnit_of_totalDegree_zero hBne (by omega))
        have hsum : A.totalDegree + B.totalDegree = k := by
          rw [← hdeg, hFAB]
          exact (MvPolynomial.totalDegree_mul_of_isDomain hAne hBne).symm
        obtain ⟨C₁, hC₁card, hC₁prop, hC₁cov⟩ := ih A.totalDegree (by omega) A hAne rfl
        obtain ⟨C₂, hC₂card, hC₂prop, hC₂cov⟩ := ih B.totalDegree (by omega) B hBne rfl
        refine ⟨C₁ ∪ C₂, ?_, ?_, ?_⟩
        · calc (C₁ ∪ C₂).card ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
            _ ≤ A.totalDegree + B.totalDegree := Nat.add_le_add hC₁card hC₂card
            _ = k := hsum
        · intro G hG
          rcases Finset.mem_union.mp hG with hG1 | hG2
          · obtain ⟨hi, h1, hle, hdvd⟩ := hC₁prop G hG1
            exact ⟨hi, h1, by omega, dvd_trans hdvd (hFAB ▸ dvd_mul_right A B)⟩
          · obtain ⟨hi, h1, hle, hdvd⟩ := hC₂prop G hG2
            exact ⟨hi, h1, by omega, dvd_trans hdvd (hFAB ▸ dvd_mul_left B A)⟩
        · intro p hp
          rw [hFAB, map_mul] at hp
          rcases mul_eq_zero.mp hp with hA0 | hB0
          · obtain ⟨G, hG, hG0⟩ := hC₁cov p hA0
            exact ⟨G, Finset.mem_union_left C₂ hG, hG0⟩
          · obtain ⟨G, hG, hG0⟩ := hC₂cov p hB0
            exact ⟨G, Finset.mem_union_right C₁ hG, hG0⟩

theorem h1 :
    ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d ∧ G ∣ F) ∧
        (∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0) := by
  intro d F hF _ hdegd
  obtain ⟨C, hcard, hprop, hcov⟩ := factor_cover F.totalDegree F hF rfl
  refine ⟨C, hcard.trans hdegd, fun G hG => ?_, hcov⟩
  obtain ⟨hi, h1, hle, hdvd⟩ := hprop G hG
  exact ⟨hi, h1, hle.trans hdegd, hdvd⟩

end ScratchR1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2.H1 := ScratchR1H2R2H2R1H1.h1
