import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2

namespace OMA.S101fc

theorem one_le_totalDegree_of_irreducible {q : MvPolynomial (Fin 2) ℝ} (hq : Irreducible q) :
    1 ≤ q.totalDegree := by
  by_contra h
  have h0 : q.totalDegree = 0 := by omega
  have hC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := q)).mp h0
  have hne : q.coeff 0 ≠ 0 := by
    intro hz
    apply hq.ne_zero
    rw [hC, hz, MvPolynomial.C_0]
  apply hq.not_isUnit
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C

theorem card_le_totalDegree_prod (f : Multiset (MvPolynomial (Fin 2) ℝ))
    (hf : ∀ q ∈ f, Irreducible q) : f.card ≤ f.prod.totalDegree := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Irreducible a := hf a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => hf q (Multiset.mem_cons_of_mem hq)
    have hsne : s.prod ≠ 0 := by
      rw [Ne, Multiset.prod_eq_zero_iff]
      intro hz
      exact (hs 0 hz).ne_zero rfl
    rw [Multiset.prod_cons, Multiset.card_cons,
      MvPolynomial.totalDegree_mul_of_isDomain ha.ne_zero hsne]
    have h1 := one_le_totalDegree_of_irreducible ha
    have h2 := ih hs
    omega

end OMA.S101fc

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2.H1 := by
  intro d F hF0 hFpos hFd
  obtain ⟨f, hfirr, hfassoc⟩ := WfDvdMonoid.exists_factors F hF0
  have hdvd : f.prod ∣ F := hfassoc.dvd
  have hcard : f.card ≤ d :=
    ((OMA.S101fc.card_le_totalDegree_prod f hfirr).trans
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hF0)).trans hFd
  have hne : f ≠ 0 := by
    rintro rfl
    rw [Multiset.prod_zero] at hfassoc
    have hu : IsUnit F := hfassoc.isUnit isUnit_one
    have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  obtain ⟨q0, hq0⟩ := Multiset.exists_mem_of_ne_zero hne
  have hdeg : ∀ q ∈ f, q.totalDegree ≤ d := fun q hq =>
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain
      ((Multiset.dvd_prod hq).trans hdvd) hF0).trans hFd
  have hlen : f.toList.length = f.card := Multiset.length_toList f
  refine ⟨fun i => f.toList.getD i.val q0, ?_, ?_⟩
  · intro i
    have hmem : f.toList.getD i.val q0 ∈ f := by
      by_cases hi : i.val < f.toList.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact Multiset.mem_toList.mp (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]
        exact hq0
    exact ⟨hfirr _ hmem, hdeg _ hmem⟩
  · intro p hp
    obtain ⟨u, hu⟩ := hfassoc
    rw [← hu, map_mul] at hp
    have hune : MvPolynomial.eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (fun i => p i))).ne_zero
    have hprod : MvPolynomial.eval (fun i => p i) f.prod = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact h
      · exact absurd h hune
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨q, hq, hqz⟩ := hprod
    obtain ⟨k, hk, hkq⟩ := List.mem_iff_getElem.mp (Multiset.mem_toList.mpr hq)
    refine ⟨⟨k, by omega⟩, ?_⟩
    show MvPolynomial.eval (fun i => p i) (f.toList.getD k q0) = 0
    rw [List.getD_eq_getElem _ _ hk, hkq]
    exact hqz
