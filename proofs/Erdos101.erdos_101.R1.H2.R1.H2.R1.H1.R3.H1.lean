import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3
-- Credit: @Oceanswave

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro S T hTdist
  let good : S × S × S → Finset (S → Fin 3) := fun t =>
    Finset.univ.filter (fun f : S → Fin 3 => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)
  let tfib : (S → Fin 3) → Finset (S × S × S) := fun f =>
    T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)
  have hgood_card : ∀ t ∈ T, 27 * (good t).card = (Finset.univ : Finset (S → Fin 3)).card := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := hTdist t ht
    let U : Finset ((Fin 3 × Fin 3 × Fin 3) × (S → Fin 3)) := Finset.univ ×ˢ good t
    have hUcard : U.card = 27 * (good t).card := by
      rw [Finset.card_product]
      simp [Finset.card_univ, Fintype.card_prod]
    rw [← hUcard]
    refine Finset.card_bij
      (fun x _ => Function.update (Function.update (Function.update x.2 t.1 x.1.1) t.2.1 x.1.2.1) t.2.2 x.1.2.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).2
      have hc2 : x.1.2.2 = y.1.2.2 := by
        have := congrFun hxy t.2.2
        simpa using this
      have hc1 : x.1.2.1 = y.1.2.1 := by
        have := congrFun hxy t.2.1
        simpa [h23] using this
      have hc0 : x.1.1 = y.1.1 := by
        have := congrFun hxy t.1
        simpa [h13, h12] using this
      have hf : x.2 = y.2 := by
        funext a
        by_cases ha1 : a = t.1
        · rw [ha1, hx'.1, hy'.1]
        · by_cases ha2 : a = t.2.1
          · rw [ha2, hx'.2.1, hy'.2.1]
          · by_cases ha3 : a = t.2.2
            · rw [ha3, hx'.2.2, hy'.2.2]
            · have := congrFun hxy a
              simpa [ha1, ha2, ha3] using this
      ext1
      · ext1
        · exact hc0
        · exact Prod.ext hc1 hc2
      · exact hf
    · intro g _
      let f0 : S → Fin 3 :=
        Function.update (Function.update (Function.update g t.1 0) t.2.1 1) t.2.2 2
      have hf0 : f0 ∈ good t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · simp [f0, h13, h12]
        · simp [f0, h23]
        · simp [f0]
      refine ⟨((g t.1, g t.2.1, g t.2.2), f0), Finset.mem_product.mpr ⟨Finset.mem_univ _, hf0⟩, ?_⟩
      funext a
      by_cases ha3 : a = t.2.2
      · subst ha3; simp
      · by_cases ha2 : a = t.2.1
        · subst ha2; simp [ha3]
        · by_cases ha1 : a = t.1
          · subst ha1; simp [ha3, ha2]
          · simp [f0, ha1, ha2, ha3]
  have hdouble : ∑ t ∈ T, (good t).card = ∑ f : S → Fin 3, (tfib f).card := by
    calc ∑ t ∈ T, (good t).card
        = ∑ t ∈ T, ∑ f : S → Fin 3, if f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
      _ = ∑ f : S → Fin 3, ∑ t ∈ T, if f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ f : S → Fin 3, (tfib f).card := by
          refine Finset.sum_congr rfl fun f _ => by rw [Finset.card_filter]
  have hsum_eq : T.card * (Finset.univ : Finset (S → Fin 3)).card =
      27 * ∑ f : S → Fin 3, (tfib f).card := by
    rw [← hdouble, Finset.mul_sum, Finset.sum_congr rfl hgood_card, Finset.sum_const, smul_eq_mul]
  have hex : ∃ f : S → Fin 3, T.card ≤ 27 * (tfib f).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : S → Fin 3, 27 * (tfib f).card <
        ∑ _f : S → Fin 3, T.card :=
      Finset.sum_lt_sum_of_nonempty ⟨fun _ => 0, Finset.mem_univ _⟩ fun f _ => h f
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
    rw [mul_comm T.card] at hsum_eq
    omega
  obtain ⟨f, hf⟩ := hex
  refine ⟨S.filter (fun p => ∃ hp : p ∈ S, f ⟨p, hp⟩ = 0),
    S.filter (fun p => ∃ hp : p ∈ S, f ⟨p, hp⟩ = 1),
    S.filter (fun p => ∃ hp : p ∈ S, f ⟨p, hp⟩ = 2),
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_,
    tfib f, Finset.filter_subset _ _, hf, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hp1).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hp2).2
    omega
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hp1).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hp2).2
    omega
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hp1).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hp2).2
    omega
  · intro t ht
    obtain ⟨_, h0, h1, h2⟩ := Finset.mem_filter.mp ht
    exact ⟨Finset.mem_filter.mpr ⟨t.1.2, t.1.2, h0⟩,
      Finset.mem_filter.mpr ⟨t.2.1.2, t.2.1.2, h1⟩,
      Finset.mem_filter.mpr ⟨t.2.2.2, t.2.2.2, h2⟩⟩
