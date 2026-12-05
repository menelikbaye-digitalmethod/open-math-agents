import OMAStatements.S_arxiv_2206_00456
import Mathlib

-- Lemma 2.7 of arXiv:2206.00456. Let G be the product over i of (z_i - 0)(z_i - 1)...(z_i - (m_i - 1)),
-- a polynomial with leading monomial z^m. If deg P < ht(m), then Q = G(m) P - P(m) G has total degree
-- ht(m) with nonzero coefficient at z^m, yet it vanishes on the whole box, contradicting the
-- combinatorial Nullstellensatz.

open MvPolynomial Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00456.main := by
  classical
  intro l m P hm hk
  by_contra hlt
  push Not at hlt
  set G : MvPolynomial (Fin l) ℚ := ∏ i, ∏ j ∈ range (m i), (X i - C (j : ℚ)) with hG
  set t : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm m with ht
  have htdeg : t.degree = ∑ i, m i := by
    rw [Finsupp.degree_eq_sum]
    rfl
  have hinner : ∀ i, (MonomialOrder.degLex).Monic (∏ j ∈ range (m i), (X i - C (j : ℚ))) :=
    fun i => MonomialOrder.Monic.prod (fun r _ => MonomialOrder.monic_X_sub_C _ i _)
  have hGmonic : (MonomialOrder.degLex).Monic G := MonomialOrder.Monic.prod (fun i _ => hinner i)
  have hGdeg : (MonomialOrder.degLex).degree G = t := by
    rw [hG, MonomialOrder.degree_prod_of_regular]
    · have : ∀ i, (MonomialOrder.degLex).degree (∏ j ∈ range (m i), (X i - C (j : ℚ)))
          = Finsupp.single i (m i) := by
        intro i
        rw [MonomialOrder.degree_prod_of_regular]
        · rw [Finset.sum_congr rfl (fun (r : ℕ) _ => MonomialOrder.degree_X_sub_C MonomialOrder.degLex i (r : ℚ))]
          simp
        · intro r _
          rw [MonomialOrder.monic_X_sub_C]
          exact isRegular_one
      simp only [this]
      ext i
      simp [ht, Finsupp.single_apply]
    · intro i _
      rw [(hinner i).leadingCoeff_eq_one]
      exact isRegular_one
  have hGcoeff : coeff t G = 1 := by
    have := hGmonic.leadingCoeff_eq_one
    rwa [MonomialOrder.leadingCoeff, hGdeg] at this
  have hGtot : G.totalDegree ≤ ∑ i, m i := by
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j ∈ range (m i), (X i - C (j : ℚ) : MvPolynomial (Fin l) ℚ).totalDegree
        ≤ ∑ j ∈ range (m i), 1 := Finset.sum_le_sum fun j _ => by
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]
          · rw [totalDegree_C]; exact Nat.zero_le _
      _ = m i := by simp
  set a : ℚ := eval (fun i => (m i : ℚ)) G with ha
  set b : ℚ := eval (fun i => (m i : ℚ)) P with hb
  set Q : MvPolynomial (Fin l) ℚ := a • P - b • G with hQ
  have hPcoeff : coeff t P = 0 := coeff_eq_zero_of_totalDegree_lt (by
    change P.totalDegree < t.degree
    rw [htdeg]; exact hlt)
  have hQcoeff : coeff t Q ≠ 0 := by
    simp [hQ, hPcoeff, hGcoeff, hm]
  have hQtot : Q.totalDegree = t.degree := by
    apply le_antisymm
    · rw [htdeg]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_smul_le _ _).trans hlt.le
      · exact (totalDegree_smul_le _ _).trans hGtot
    · have := le_totalDegree (mem_support_iff.mpr hQcoeff)
      rw [Finsupp.degree_eq_sum]
      simpa [Finsupp.sum_fintype] using this
  obtain ⟨s, hs, hsne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero Q t hQcoeff hQtot
    (fun i => (range (m i + 1)).image (fun j : ℕ => (j : ℚ))) (fun i => by
      rw [Finset.card_image_of_injective _ Nat.cast_injective]
      simp [ht])
  have hs' : ∀ i, ∃ j : ℕ, j ≤ m i ∧ (j : ℚ) = s i := fun i => by
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp (hs i)
    exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hj'⟩
  choose k hkm hks using hs'
  have hsk : s = fun i => (k i : ℚ) := funext fun i => (hks i).symm
  apply hsne
  rw [hsk]
  by_cases hkeq : k = m
  · subst hkeq
    simp only [hQ, map_sub, smul_eval]
    rw [← ha, ← hb]
    ring
  · have hP0 := hk k hkm hkeq
    have hG0 : eval (fun i => (k i : ℚ)) G = 0 := by
      obtain ⟨i, hi⟩ : ∃ i, k i ≠ m i := by
        by_contra h
        push Not at h
        exact hkeq (funext h)
      rw [hG, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_le_of_ne (hkm i) hi)) ?_
      simp
    simp [hQ, hP0, hG0]
