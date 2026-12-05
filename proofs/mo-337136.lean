import OMAStatements.S_mo_337136

open OMA.S_mo_337136

theorem OMA.solution : type_of% @OMA.S_mo_337136.main := by
  classical
  intro R _ a
  let K := torsionIdeal a
  let q := Ideal.Quotient.mk K
  have hAnn (u z : R) : u ∈ ann z ↔ u*z = 0 := Iff.rfl
  have htop (b : R) : ann a ⊔ ann b = ⊤ ↔ b ∈ K := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, s, hs, h⟩
      refine ⟨s, ?_, (hAnn s b).mp hs⟩
      have he := congrArg (fun z : R => z * a) h
      simpa [add_mul, (hAnn u a).mp hu] using he
    · rintro ⟨s, hsa, hsb⟩
      exact ⟨1-s, (hAnn _ _).mpr (by rw [sub_mul, one_mul, hsa, sub_self]),
        s, (hAnn _ _).mpr hsb, sub_add_cancel _ _⟩
  have hzero (z : R) : q z = 0 ↔ z ∈ K := Ideal.Quotient.eq_zero_iff_mem
  have hfaith (z : R) (hz : z ∈ Ideal.span {a}) (h : q z = 0) : z = 0 := by
    obtain ⟨s, hsa, hsz⟩ := (hzero z).mp h
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rwa [← mul_assoc, hsa] at hsz
  constructor
  · intro h J hJ hd
    apply hJ
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    change q b = 0
    apply (hzero _).mpr
    apply (htop b).mp
    apply h
    rw [disjoint_iff_inf_le]
    intro z hz
    obtain ⟨ha, hb⟩ := (show z ∈ Ideal.span {a} ∧ z ∈ Ideal.span {b} from hz)
    apply hfaith z ha
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hb
    apply (disjoint_iff_inf_le.mp hd)
    constructor
    · rw [ht, map_mul]
      exact J.mul_mem_right _ hv
    · rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton (q a)))
  · intro h b hd
    apply (htop b).mpr
    apply (hzero b).mp
    by_contra hb
    let J : Ideal (R ⧸ K) := Ideal.span {q b}
    have hj : J ≠ ⊥ := by simpa [J] using hb
    apply h J hj
    rw [disjoint_iff_inf_le]
    intro v hv
    obtain ⟨hb', ha'⟩ := (show v ∈ J ∧ v ∈ Ideal.span {q a} from hv)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hb'
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hdiff : q (b*y-a*x) = 0 := by rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr (ht.symm.trans hu)
    obtain ⟨s, hsa, hsk⟩ := (hzero _).mp hdiff
    rw [mul_sub, sub_eq_zero, ← mul_assoc s a x, hsa] at hsk
    have haz : a*x = 0 := by
      apply disjoint_iff_inf_le.mp hd
      constructor
      · exact Ideal.mem_span_singleton.mpr ⟨x,rfl⟩
      · apply Ideal.mem_span_singleton.mpr
        exact ⟨s*y, by rw [← hsk]; ring⟩
    change v = 0
    calc
      v = q (a*x) := by rw [map_mul]; exact hu
      _ = 0 := by rw [haz, map_zero]
