import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2

-- Problem: Erdos101.erdos_101.R1.H2.R3.H2.R2.H1
-- Credit: @mijuny

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro F hFne hFd
    by_cases hdeg0 : F.totalDegree = 0
    · have hFC : F = MvPolynomial.C (MvPolynomial.coeff 0 F) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc : MvPolynomial.coeff 0 F ≠ 0 := fun h => hFne (by rw [hFC, h, map_zero])
      refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
      rw [hFC, MvPolynomial.eval_C] at hp
      exact False.elim (hc hp)
    · have hdeg_pos : 0 < F.totalDegree := Nat.pos_of_ne_zero hdeg0
      by_cases hIrr : Irreducible F
      · refine ⟨{F}, by simp; omega, ?_, fun p hp => ⟨F, Finset.mem_singleton_self F, hp⟩⟩
        intro G hG
        rw [Finset.mem_singleton.mp hG]
        exact ⟨hIrr, dvd_rfl, hFd⟩
      · have hNotUnit : ¬ IsUnit F := by
          intro hU
          obtain ⟨Q, hFQ⟩ := hU.exists_right_inv
          have hQne : Q ≠ 0 := by
            intro hQ
            rw [hQ, mul_zero] at hFQ
            exact zero_ne_one hFQ
          have hsum := MvPolynomial.totalDegree_mul_of_isDomain hFne hQne
          rw [hFQ, MvPolynomial.totalDegree_one] at hsum
          omega
        have hfac : ∃ A B : MvPolynomial (Fin 2) ℝ, F = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hIrr
          push Not at hIrr
          exact hIrr hNotUnit
        obtain ⟨A, B, hAB, hAu, hBu⟩ := hfac
        have hAne : A ≠ 0 := by
          intro hA; rw [hA, zero_mul] at hAB; exact hFne hAB
        have hBne : B ≠ 0 := by
          intro hB; rw [hB, mul_zero] at hAB; exact hFne hAB
        have hAdeg_pos : 0 < A.totalDegree := by
          by_contra hA0
          have hA0' : A.totalDegree = 0 := by omega
          have hAC : A = MvPolynomial.C (MvPolynomial.coeff 0 A) :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA0'
          have hc : MvPolynomial.coeff 0 A ≠ 0 := fun h => hAne (by rw [hAC, h, map_zero])
          rw [hAC] at hAu
          exact hAu ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
        have hBdeg_pos : 0 < B.totalDegree := by
          by_contra hB0
          have hB0' : B.totalDegree = 0 := by omega
          have hBC : B = MvPolynomial.C (MvPolynomial.coeff 0 B) :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hB0'
          have hc : MvPolynomial.coeff 0 B ≠ 0 := fun h => hBne (by rw [hBC, h, map_zero])
          rw [hBC] at hBu
          exact hBu ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
        have hdeg_sum : F.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]
          exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        obtain ⟨CA, hCAcard, hCAprop, hCAcov⟩ :=
          ih A.totalDegree (by omega) A hAne le_rfl
        obtain ⟨CB, hCBcard, hCBprop, hCBcov⟩ :=
          ih B.totalDegree (by omega) B hBne le_rfl
        refine ⟨CA ∪ CB, ?_, ?_, ?_⟩
        · exact (Finset.card_union_le CA CB).trans (by omega)
        · intro G hG
          rcases Finset.mem_union.mp hG with hGA | hGB
          · obtain ⟨hGirr, hGdvd, hGdeg⟩ := hCAprop G hGA
            exact ⟨hGirr, hAB ▸ dvd_mul_of_dvd_left hGdvd B, by omega⟩
          · obtain ⟨hGirr, hGdvd, hGdeg⟩ := hCBprop G hGB
            exact ⟨hGirr, hAB ▸ dvd_mul_of_dvd_right hGdvd A, by omega⟩
        · intro p hp
          rw [hAB, map_mul, mul_eq_zero] at hp
          rcases hp with hA0 | hB0
          · obtain ⟨G, hG, hGp⟩ := hCAcov p hA0
            exact ⟨G, Finset.mem_union_left CB hG, hGp⟩
          · obtain ⟨G, hG, hGp⟩ := hCBcov p hB0
            exact ⟨G, Finset.mem_union_right CA hG, hGp⟩
