import OMAStatements.S_arxiv_2611_26644

open OMA.S_arxiv_2611_26644

private lemma leadingCoeff_add_of_orderTop_eq {F : Type*} [Field F]
    {x y : HahnSeries ℚ F} (hx : x ≠ 0) (hy : y ≠ 0)
    (ho : x.orderTop = y.orderTop) (hne : x.leadingCoeff + y.leadingCoeff ≠ 0) :
    (x + y).leadingCoeff = x.leadingCoeff + y.leadingCoeff := by
  have hg : x.orderTop = (x.order : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hx).symm
  have hyg : y.orderTop = (y.order : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hy).symm
  have hord : y.order = x.order := WithTop.coe_injective (hyg.symm.trans (ho.symm.trans hg))
  have hc : (x + y).coeff x.order = x.leadingCoeff + y.leadingCoeff := by
    rw [HahnSeries.coeff_add, ← HahnSeries.leadingCoeff_eq, ← hord, ← HahnSeries.leadingCoeff_eq]
  have hcne : (x + y).coeff x.order ≠ 0 := by rwa [hc]
  have hxy_ne : x + y ≠ 0 := by
    intro h
    rw [h, HahnSeries.coeff_zero] at hcne
    exact hcne rfl
  have hle1 : (x + y).orderTop ≤ (x.order : WithTop ℚ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero hcne
  have hle2 : (x.order : WithTop ℚ) ≤ (x + y).orderTop := by
    have hm : min x.orderTop y.orderTop = (x.order : WithTop ℚ) := by
      rw [← ho, min_self, hg]
    exact hm ▸ HahnSeries.min_orderTop_le_orderTop_add
  have hxyo : (x + y).orderTop = (x.order : WithTop ℚ) := le_antisymm hle1 hle2
  have hxy_ord : (x + y).order = x.order :=
    WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hxy_ne).trans hxyo)
  rw [HahnSeries.leadingCoeff_eq, hxy_ord, hc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26644.main := by
  intro F e S hS heF helow
  rcases hS with ⟨hS0, hS1, hSadd, hSmul, hSanti⟩
  have he_inj : Function.Injective e := RingHom.injective e
  have hP0 : (e 0).leadingCoeff ∈ S := by
    rw [map_zero, HahnSeries.leadingCoeff_zero]
    exact hS0
  have hP1 : (e 1).leadingCoeff ∈ S := by
    rw [map_one, HahnSeries.leadingCoeff_one]
    exact hS1
  have hPadd : ∀ ⦃a b : ℂ⦄, (e a).leadingCoeff ∈ S → (e b).leadingCoeff ∈ S →
      (e (a + b)).leadingCoeff ∈ S := by
    intro a b ha hb
    rw [map_add]
    by_cases hza : e a = 0
    · simpa [hza] using hb
    by_cases hzb : e b = 0
    · simpa [hzb] using ha
    rcases lt_trichotomy (e a).orderTop (e b).orderTop with hlt | heq | hgt
    · rw [HahnSeries.leadingCoeff_add_eq_left hlt]
      exact ha
    · have hne : (e a).leadingCoeff + (e b).leadingCoeff ≠ 0 := by
        intro hsum
        have hneg : -(e a).leadingCoeff = (e b).leadingCoeff := by
          calc -(e a).leadingCoeff = -(e a).leadingCoeff + ((e a).leadingCoeff + (e b).leadingCoeff) := by
                rw [hsum, add_zero]
            _ = (e b).leadingCoeff := by ring
        have ha0 : (e a).leadingCoeff = 0 := hSanti ha (hneg.symm ▸ hb)
        exact hza (HahnSeries.leadingCoeff_eq_zero.mp ha0)
      rw [leadingCoeff_add_of_orderTop_eq hza hzb heq hne]
      exact hSadd ha hb
    · rw [HahnSeries.leadingCoeff_add_eq_right hgt]
      exact hb
  have hPmul : ∀ ⦃a b : ℂ⦄, (e a).leadingCoeff ∈ S → (e b).leadingCoeff ∈ S →
      (e (a * b)).leadingCoeff ∈ S := by
    intro a b ha hb
    rw [map_mul, HahnSeries.leadingCoeff_mul]
    exact hSmul ha hb
  have hPanti : ∀ ⦃a : ℂ⦄, (e a).leadingCoeff ∈ S → (e (-a)).leadingCoeff ∈ S → a = 0 := by
    intro a ha hna
    rw [map_neg, HahnSeries.leadingCoeff_neg] at hna
    have h0 : (e a).leadingCoeff = 0 := hSanti ha hna
    have he0 : e a = 0 := HahnSeries.leadingCoeff_eq_zero.mp h0
    exact he_inj (he0.trans (map_zero e).symm)
  refine ⟨⟨hP0, hP1, hPadd, hPmul, hPanti⟩, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst hz
      exact ⟨0, hP0, 0, hP0, by ring⟩
    · have hez : e z ≠ 0 := by
        intro h
        exact hz (he_inj (h.trans (map_zero e).symm))
      obtain ⟨w, hwo, hwl⟩ := helow (e z).order
      have hlt : (e w).orderTop < (e z).orderTop := by
        rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hez]
      have hwP : (e w).leadingCoeff ∈ S := by
        rw [hwl]
        exact hS1
      have hzwP : (e (z + w)).leadingCoeff ∈ S := by
        rw [map_add, HahnSeries.leadingCoeff_add_eq_right hlt, hwl]
        exact hS1
      exact ⟨z + w, hzwP, w, hwP, by ring⟩
  · intro a
    change (e (a : ℂ)).leadingCoeff ∈ S ↔ a ∈ S
    rw [heF a, HahnSeries.leadingCoeff_of_single]
  · refine ⟨Complex.I, ?_, ?_⟩
    · intro hI
      have hm1 : (e (-1 : ℂ)).leadingCoeff ∈ S := by
        have h := hPmul hI hI
        rwa [Complex.I_mul_I] at h
      exact one_ne_zero (hPanti hP1 hm1)
    · intro hI
      have hm1 : (e (-1 : ℂ)).leadingCoeff ∈ S := by
        have h := hPmul hI hI
        rwa [neg_mul_neg, Complex.I_mul_I] at h
      exact one_ne_zero (hPanti hP1 hm1)
