import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H2.{R2, R3} H1 and H2
-/

namespace ScratchR1H1R1H2R1H2

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma totalDegree_mul_eq {A B : MvPolynomial (Fin 2) ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  classical
  let e : MvPolynomial (Fin 2) ℝ ≃+* MvPolynomial (Fin 2) ℝ := RingEquiv.refl _
  exact MvPolynomial.totalDegree_mul_of_isDomain hA hB

private lemma factor_cover_aux :
    ∀ n : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree = n →
      ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ n ∧
        (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ n ∧ g ∣ F) ∧
        ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hF hdeg
    by_cases h0 : F.totalDegree = 0
    · refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
      exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, eval_C] at hp
      rw [hC, hp, map_zero] at hF
      exact hF rfl
    · by_cases hirr : Irreducible F
      · refine ⟨{F}, by simp; omega, ?_, ?_⟩
        · intro g hg
          rw [Finset.mem_singleton.mp hg]
          exact ⟨hirr, le_of_eq hdeg, dvd_rfl⟩
        · intro p hp
          exact ⟨F, Finset.mem_singleton_self F, hp⟩
      · have hnu : ¬ IsUnit F := fun hu => by
          obtain ⟨u, hu⟩ := hu
          have : F.totalDegree = 0 := by
            have hinv : F * (u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) = 1 := by rw [← hu]; exact u.mul_inv
            have hu0 : ((u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) : MvPolynomial (Fin 2) ℝ) ≠ 0 := Units.ne_zero _
            have hsum := totalDegree_mul_eq hF hu0
            rw [hinv, MvPolynomial.totalDegree_one] at hsum
            omega
          exact h0 this
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨A, B, hFAB, hAnu, hBnu⟩ := hirr hnu
        have hA0 : A ≠ 0 := fun h => hF (by rw [hFAB, h, zero_mul])
        have hB0 : B ≠ 0 := fun h => hF (by rw [hFAB, h, mul_zero])
        have hApos : 0 < A.totalDegree := by
          by_contra hA0d
          have hAd : A.totalDegree = 0 := by omega
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hAd
          have hc0 : coeff 0 A ≠ 0 := fun h => hA0 (by rw [hAC, h, map_zero])
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)
        have hBpos : 0 < B.totalDegree := by
          by_contra hB0d
          have hBd : B.totalDegree = 0 := by omega
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hBd
          have hc0 : coeff 0 B ≠ 0 := fun h => hB0 (by rw [hBC, h, map_zero])
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)
        have hsum : A.totalDegree + B.totalDegree = n := by
          rw [← hdeg, hFAB]
          exact (totalDegree_mul_eq hA0 hB0).symm
        obtain ⟨CA, hCAcard, hCA, hCAcov⟩ := ih A.totalDegree (by omega) A hA0 rfl
        obtain ⟨CB, hCBcard, hCB, hCBcov⟩ := ih B.totalDegree (by omega) B hB0 rfl
        refine ⟨CA ∪ CB, (Finset.card_union_le CA CB).trans (by omega), ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_union.mp hg with hgA | hgB
          · obtain ⟨gi, gd, gdv⟩ := hCA g hgA
            exact ⟨gi, by omega, dvd_trans gdv ⟨B, hFAB⟩⟩
          · obtain ⟨gi, gd, gdv⟩ := hCB g hgB
            exact ⟨gi, by omega, dvd_trans gdv ⟨A, by rw [hFAB, mul_comm]⟩⟩
        · intro p hp
          rw [hFAB, map_mul, mul_eq_zero] at hp
          rcases hp with hpA | hpB
          · obtain ⟨g, hg, hgp⟩ := hCAcov p hpA
            exact ⟨g, Finset.mem_union_left CB hg, hgp⟩
          · obtain ⟨g, hg, hgp⟩ := hCBcov p hpB
            exact ⟨g, Finset.mem_union_right CA hg, hgp⟩

theorem r2_h2 :
    ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
        (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) ∧
        ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0 := by
  intro d F hF hdeg
  obtain ⟨C, hcard, hC, hcov⟩ := factor_cover_aux F.totalDegree F hF rfl
  exact ⟨C, hcard.trans hdeg, fun g hg => ⟨(hC g hg).1, (hC g hg).2.1.trans hdeg, (hC g hg).2.2⟩, hcov⟩

end ScratchR1H1R1H2R1H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := ScratchR1H1R1H2R1H2.r2_h2
