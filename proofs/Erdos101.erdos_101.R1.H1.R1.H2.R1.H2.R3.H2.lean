import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R3
-- Credit: @Oceanswave

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3.H2 := by
  intro m W h4m hne
  let V : Finset ℝ² := W.image Prod.fst ∪ W.image Prod.snd
  have h1V : ∀ v ∈ W, v.1 ∈ V := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  have h2V : ∀ v ∈ W, v.2 ∈ V := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  let hit : (V → Bool) → ℝ² × ℝ² → Prop := fun f v =>
    ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, f ⟨v.1, h1⟩ = false ∧ f ⟨v.2, h2⟩ = true
  let good : ℝ² × ℝ² → Finset (V → Bool) := fun v =>
    Finset.univ.filter (fun f => hit f v)
  let wfib : (V → Bool) → Finset (ℝ² × ℝ²) := fun f =>
    W.filter (fun v => hit f v)
  have hgood_card : ∀ v ∈ W, 4 * (good v).card = (Finset.univ : Finset (V → Bool)).card := by
    intro v hv
    let a : V := ⟨v.1, h1V v hv⟩
    let b : V := ⟨v.2, h2V v hv⟩
    have hab : a ≠ b := fun h => hne v hv (congrArg Subtype.val h)
    let U : Finset ((Bool × Bool) × (V → Bool)) := Finset.univ ×ˢ good v
    have hUcard : U.card = 4 * (good v).card := by
      rw [Finset.card_product]
      simp [Finset.card_univ, Fintype.card_prod]
    rw [← hUcard]
    refine Finset.card_bij
      (fun x _ => Function.update (Function.update x.2 a x.1.1) b x.1.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy hxy
      obtain ⟨_, _, hxa, hxb⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      obtain ⟨_, _, hya, hyb⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).2
      have hc2 : x.1.2 = y.1.2 := by
        have := congrFun hxy b; simpa using this
      have hc1 : x.1.1 = y.1.1 := by
        have := congrFun hxy a; simpa [hab] using this
      have hf : x.2 = y.2 := by
        funext u
        by_cases hua : u = a
        · rw [hua]; exact hxa.trans hya.symm
        · by_cases hub : u = b
          · rw [hub]; exact hxb.trans hyb.symm
          · have := congrFun hxy u; simpa [hua, hub] using this
      exact Prod.ext (Prod.ext hc1 hc2) hf
    · intro g _
      let f0 : V → Bool := Function.update (Function.update g a false) b true
      have hf0 : f0 ∈ good v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, b.2, ?_, ?_⟩
        · change f0 a = false; simp [f0, hab]
        · change f0 b = true; simp [f0]
      refine ⟨((g a, g b), f0), Finset.mem_product.mpr ⟨Finset.mem_univ _, hf0⟩, ?_⟩
      funext u
      by_cases hub : u = b
      · subst hub; simp
      · by_cases hua : u = a
        · subst hua; simp [hub]
        · simp [f0, hua, hub]
  have hdouble : ∑ v ∈ W, (good v).card = ∑ f : V → Bool, (wfib f).card := by
    calc ∑ v ∈ W, (good v).card
        = ∑ v ∈ W, ∑ f : V → Bool, if hit f v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ f : V → Bool, ∑ v ∈ W, if hit f v then 1 else 0 := Finset.sum_comm
      _ = ∑ f : V → Bool, (wfib f).card := by
          refine Finset.sum_congr rfl fun f _ => by rw [Finset.card_filter]
  have hsum_eq : W.card * (Finset.univ : Finset (V → Bool)).card =
      4 * ∑ f : V → Bool, (wfib f).card := by
    rw [← hdouble, Finset.mul_sum, Finset.sum_congr rfl hgood_card, Finset.sum_const, smul_eq_mul]
  have hex : ∃ f : V → Bool, W.card ≤ 4 * (wfib f).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : V → Bool, 4 * (wfib f).card < ∑ _f : V → Bool, W.card :=
      Finset.sum_lt_sum_of_nonempty ⟨fun _ => false, Finset.mem_univ _⟩ fun f _ => h f
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
    rw [mul_comm W.card] at hsum_eq
    omega
  obtain ⟨f, hf⟩ := hex
  have hm_le : m ≤ (wfib f).card := by omega
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hm_le
  refine ⟨W', hW'sub.trans (Finset.filter_subset _ _), hW'card, ?_⟩
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp1
  obtain ⟨w, hw, hw2⟩ := Finset.mem_image.mp hp2
  obtain ⟨h1u, _, hfu, _⟩ := (Finset.mem_filter.mp (hW'sub hu)).2
  obtain ⟨_, h2w, _, hfw⟩ := (Finset.mem_filter.mp (hW'sub hw)).2
  have hsubeq : (⟨u.1, h1u⟩ : V) = ⟨w.2, h2w⟩ := Subtype.ext hw2.symm
  rw [hsubeq] at hfu
  rw [hfu] at hfw
  exact Bool.false_ne_true hfw
