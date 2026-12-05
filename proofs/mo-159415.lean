import OMAStatements.S_mo_159415
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159415.main) := fun h => by
  let M : Ideal (Zsqrtd (-3)) :=
    { carrier := {z | 6 ∣ z.re ∧ 12 ∣ 3 * z.im - z.re}
      add_mem' := fun {_ _} ⟨h1, h2⟩ ⟨h3, h4⟩ => by simp only [Set.mem_setOf_eq, Zsqrtd.re_add, Zsqrtd.im_add]; omega
      zero_mem' := by simp
      smul_mem' := fun c x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
        have him : x.im = 2 * a + 4 * b := by omega
        exact ⟨⟨c.re * a - c.im * a - 2 * c.im * b, by simp [Zsqrtd.re_mul, ha, him]; ring⟩,
          ⟨c.re * b + 2 * c.im * a + c.im * b, by simp [Zsqrtd.re_mul, Zsqrtd.im_mul, ha, him]; ring⟩⟩ }
  let K : Ideal (Zsqrtd (-3)) := Ideal.span {⟨2, 0⟩}
  have sub {b : ℤ} (hb : b = 3 ∨ b = 1) : Ideal.span ({⟨3, b⟩} : Set (Zsqrtd (-3))) ⊓ K ≤ M := by
    rintro z ⟨hzI, hzK⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hzI
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hzK
    have h1 := congrArg Zsqrtd.re hd; have h2 := congrArg Zsqrtd.im hd
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
    show 6 ∣ _ ∧ 12 ∣ _; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rcases hb with rfl | rfl <;> omega
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
  let ζ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hζ := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hζ
  let f : Zsqrtd (-3) →+* CyclotomicField 3 ℚ := Zsqrtd.lift ⟨2 * ζ + 1, by push_cast; linear_combination 4 * hζ⟩
  let o := Ideal.relIsoOfBijective f.rangeRestrict
    ⟨fun _ _ e => Zsqrtd.lift_injective _ (fun n _ => by nlinarith [mul_self_nonneg n]) (congrArg Subtype.val e),
      f.rangeRestrict_surjective⟩
  let I : Ideal (Zsqrtd (-3)) := Ideal.span {⟨3, 3⟩}
  let J : Ideal (Zsqrtd (-3)) := Ideal.span {⟨3, 1⟩}
  have key : (I ⊔ J) ⊓ K = I ⊓ K ⊔ J ⊓ K := by
    simpa only [OrderIso.map_sup, OrderIso.map_inf, OrderIso.apply_symm_apply] using
      congrArg o (h (CyclotomicField 3 ℚ) f.range (o.symm I) (o.symm J) (o.symm K))
  have hw : (⟨0, 2⟩ : Zsqrtd (-3)) ∈ (I ⊔ J) ⊓ K :=
    ⟨show (⟨3, 3⟩ - ⟨3, 1⟩ : Zsqrtd (-3)) ∈ I ⊔ J from
        Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl)) (Ideal.mem_sup_right (Ideal.subset_span rfl)),
      Ideal.mem_span_singleton'.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩⟩
  have hm := sup_le (sub (.inl rfl)) (sub (.inr rfl)) (key ▸ hw)
  exact absurd hm.2 (by decide)
