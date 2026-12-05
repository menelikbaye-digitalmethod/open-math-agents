import OMAStatements.S_mo_281878

namespace OMA_mo_281878_Aux

open OMA.S_mo_281878

private lemma extreme_of_reachable (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (x : Option (Fin n) → ℝ)
    (hx : x ∈ DiffPolyhedron n E c)
    (hreach : ∀ i : Option (Fin n), Relation.ReflTransGen (TightAdj E c x) none i) :
    x ∈ (DiffPolyhedron n E c).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hdiff : ∀ u v : Option (Fin n), TightAdj E c x u v → x₁ u - x₁ v = x u - x v := by
    intro u v hadj
    have hcomb_uv : a * (x₁ u - x₁ v) + b * (x₂ u - x₂ v) = x u - x v := by
      have hu := congrFun hcomb u
      have hv := congrFun hcomb v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv
      linarith
    rcases hadj with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
    · have h1 : x₁ u - x₁ v ≤ c u v := hx₁.2 (u, v) hmem
      have h2 : x₂ u - x₂ v ≤ c u v := hx₂.2 (u, v) hmem
      have hsum : a * (c u v - (x₁ u - x₁ v)) + b * (c u v - (x₂ u - x₂ v)) = 0 := by
        calc a * (c u v - (x₁ u - x₁ v)) + b * (c u v - (x₂ u - x₂ v))
            = (a + b) * c u v - (a * (x₁ u - x₁ v) + b * (x₂ u - x₂ v)) := by ring
          _ = 1 * c u v - (x u - x v) := by rw [hab, hcomb_uv]
          _ = 0 := by rw [heq, one_mul, sub_self]
      have hnonneg1 : 0 ≤ a * (c u v - (x₁ u - x₁ v)) :=
        mul_nonneg ha.le (sub_nonneg.mpr h1)
      have hnonneg2 : 0 ≤ b * (c u v - (x₂ u - x₂ v)) :=
        mul_nonneg hb.le (sub_nonneg.mpr h2)
      have hz1 : a * (c u v - (x₁ u - x₁ v)) = 0 := by linarith
      rcases mul_eq_zero.mp hz1 with ha0 | hdiff0
      · linarith
      · linarith
    · have h1 : x₁ v - x₁ u ≤ c v u := hx₁.2 (v, u) hmem
      have h2 : x₂ v - x₂ u ≤ c v u := hx₂.2 (v, u) hmem
      have hcomb_vu : a * (x₁ v - x₁ u) + b * (x₂ v - x₂ u) = x v - x u := by linarith
      have hsum : a * (c v u - (x₁ v - x₁ u)) + b * (c v u - (x₂ v - x₂ u)) = 0 := by
        calc a * (c v u - (x₁ v - x₁ u)) + b * (c v u - (x₂ v - x₂ u))
            = (a + b) * c v u - (a * (x₁ v - x₁ u) + b * (x₂ v - x₂ u)) := by ring
          _ = 1 * c v u - (x v - x u) := by rw [hab, hcomb_vu]
          _ = 0 := by rw [heq, one_mul, sub_self]
      have hnonneg1 : 0 ≤ a * (c v u - (x₁ v - x₁ u)) :=
        mul_nonneg ha.le (sub_nonneg.mpr h1)
      have hnonneg2 : 0 ≤ b * (c v u - (x₂ v - x₂ u)) :=
        mul_nonneg hb.le (sub_nonneg.mpr h2)
      have hz1 : a * (c v u - (x₁ v - x₁ u)) = 0 := by linarith
      rcases mul_eq_zero.mp hz1 with ha0 | hdiff0
      · linarith
      · linarith
  ext i
  induction hreach i with
  | refl => rw [hx₁.1, hx.1]
  | tail _ hadj ih =>
      have hd := hdiff _ _ hadj
      linarith

private lemma reachable_of_extreme (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (x : Option (Fin n) → ℝ)
    (hx : x ∈ (DiffPolyhedron n E c).extremePoints ℝ) :
    ∀ i : Option (Fin n), Relation.ReflTransGen (TightAdj E c x) none i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  classical
  let S : Option (Fin n) → Prop := fun i => ¬ Relation.ReflTransGen (TightAdj E c x) none i
  have hS_none : ¬ S none := fun h => h Relation.ReflTransGen.refl
  let cross := E.filter (fun p => (S p.1 ∧ ¬ S p.2) ∨ (¬ S p.1 ∧ S p.2))
  have hcross_pos : ∀ p ∈ cross, 0 < c p.1 p.2 - (x p.1 - x p.2) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpE, hcross⟩
    have hle : x p.1 - x p.2 ≤ c p.1 p.2 := hx.1.2 p hpE
    have hne : x p.1 - x p.2 ≠ c p.1 p.2 := by
      intro heq
      rcases hcross with ⟨hS1, hnS2⟩ | ⟨hnS1, hS2⟩
      · have hreach2 : Relation.ReflTransGen (TightAdj E c x) none p.2 := by
          simpa [S] using hnS2
        exact hS1 (hreach2.tail (Or.inr ⟨hpE, heq⟩))
      · have hreach1 : Relation.ReflTransGen (TightAdj E c x) none p.1 := by
          simpa [S] using hnS1
        exact hS2 (hreach1.tail (Or.inl ⟨hpE, heq⟩))
    linarith [lt_of_le_of_ne hle hne]
  let ε : ℝ := if h : cross.Nonempty then
    (cross.inf' h (fun p => c p.1 p.2 - (x p.1 - x p.2))) / 2 else 1
  have hε_pos : 0 < ε := by
    by_cases h : cross.Nonempty
    · simp only [ε, dif_pos h]
      have hinf : 0 < cross.inf' h (fun p => c p.1 p.2 - (x p.1 - x p.2)) :=
        (Finset.lt_inf'_iff h).mpr hcross_pos
      linarith
    · simp [ε, h]
  have hε_le : ∀ p ∈ cross, ε ≤ c p.1 p.2 - (x p.1 - x p.2) := by
    intro p hp
    have hne : cross.Nonempty := ⟨p, hp⟩
    simp only [ε, dif_pos hne]
    have hle := Finset.inf'_le (fun q => c q.1 q.2 - (x q.1 - x q.2)) hp
    have hinf_pos : 0 < cross.inf' hne (fun q => c q.1 q.2 - (x q.1 - x q.2)) :=
      (Finset.lt_inf'_iff hne).mpr hcross_pos
    linarith
  let x₁ : Option (Fin n) → ℝ := fun i => if S i then x i + ε else x i
  let x₂ : Option (Fin n) → ℝ := fun i => if S i then x i - ε else x i
  have hx₁_mem : x₁ ∈ DiffPolyhedron n E c := by
    refine ⟨by simp [x₁, hS_none, hx.1.1], fun p hpE => ?_⟩
    by_cases h1 : S p.1 <;> by_cases h2 : S p.2
    · simp only [x₁, if_pos h1, if_pos h2]
      linarith [hx.1.2 p hpE]
    · have hp_cross : p ∈ cross := Finset.mem_filter.mpr ⟨hpE, Or.inl ⟨h1, h2⟩⟩
      simp only [x₁, if_pos h1, if_neg h2]
      linarith [hε_le p hp_cross]
    · have hp_cross : p ∈ cross := Finset.mem_filter.mpr ⟨hpE, Or.inr ⟨h1, h2⟩⟩
      simp only [x₁, if_neg h1, if_pos h2]
      linarith [hε_le p hp_cross]
    · simp only [x₁, if_neg h1, if_neg h2]
      exact hx.1.2 p hpE
  have hx₂_mem : x₂ ∈ DiffPolyhedron n E c := by
    refine ⟨by simp [x₂, hS_none, hx.1.1], fun p hpE => ?_⟩
    by_cases h1 : S p.1 <;> by_cases h2 : S p.2
    · simp only [x₂, if_pos h1, if_pos h2]
      linarith [hx.1.2 p hpE]
    · have hp_cross : p ∈ cross := Finset.mem_filter.mpr ⟨hpE, Or.inl ⟨h1, h2⟩⟩
      simp only [x₂, if_pos h1, if_neg h2]
      linarith [hε_le p hp_cross]
    · have hp_cross : p ∈ cross := Finset.mem_filter.mpr ⟨hpE, Or.inr ⟨h1, h2⟩⟩
      simp only [x₂, if_neg h1, if_pos h2]
      linarith [hε_le p hp_cross]
    · simp only [x₂, if_neg h1, if_neg h2]
      exact hx.1.2 p hpE
  have hseg : x ∈ openSegment ℝ x₁ x₂ := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₁, x₂]
    by_cases h : S i <;> simp [h] <;> ring
  have heq := (mem_extremePoints_iff_left.mp hx).2 x₁ hx₁_mem x₂ hx₂_mem hseg
  have h0 := congrFun heq i₀
  have hSi₀ : S i₀ := hi₀
  simp only [x₁, if_pos hSi₀] at h0
  linarith

private lemma extreme_int (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (hc : ∀ p ∈ E, ∃ k : ℤ, c p.1 p.2 = k)
    (x : Option (Fin n) → ℝ)
    (hx : x ∈ (DiffPolyhedron n E c).extremePoints ℝ) :
    ∀ i : Option (Fin n), ∃ k : ℤ, x i = k := by
  have hreach := reachable_of_extreme n E c x hx
  intro i
  induction hreach i with
  | refl => exact ⟨0, by simp [hx.1.1]⟩
  | tail _ hadj ih =>
      rcases ih with ⟨k₁, hk₁⟩
      rcases hadj with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
      · obtain ⟨k₂, hk₂⟩ := hc _ hmem
        exact ⟨k₁ - k₂, by push_cast; linarith⟩
      · obtain ⟨k₂, hk₂⟩ := hc _ hmem
        exact ⟨k₁ + k₂, by push_cast; linarith⟩

private lemma extreme_unique_of_tight (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (x y : Option (Fin n) → ℝ)
    (hx : x ∈ (DiffPolyhedron n E c).extremePoints ℝ)
    (hy : y ∈ (DiffPolyhedron n E c).extremePoints ℝ)
    (htight : ∀ p ∈ E, x p.1 - x p.2 = c p.1 p.2 ↔ y p.1 - y p.2 = c p.1 p.2) :
    x = y := by
  have hreach := reachable_of_extreme n E c x hx
  ext i
  induction hreach i with
  | refl => rw [hx.1.1, hy.1.1]
  | tail _ hadj ih =>
      rcases hadj with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
      · have heqy : y _ - y _ = c _ _ := (htight _ hmem).mp heq
        linarith
      · have heqy : y _ - y _ = c _ _ := (htight _ hmem).mp heq
        linarith

private lemma extreme_finite (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ) :
    ((DiffPolyhedron n E c).extremePoints ℝ).Finite := by
  classical
  let active : (Option (Fin n) → ℝ) → Finset (Option (Fin n) × Option (Fin n)) :=
    fun x => E.filter (fun p => x p.1 - x p.2 = c p.1 p.2)
  have hinj : Set.InjOn active ((DiffPolyhedron n E c).extremePoints ℝ) := by
    intro x hx y hy hxy
    refine extreme_unique_of_tight n E c x y hx hy fun p hp => ?_
    have h1 : p ∈ active x ↔ p ∈ active y := by rw [hxy]
    simpa [active, hp] using h1
  have himg : active '' ((DiffPolyhedron n E c).extremePoints ℝ) ⊆
      (E.powerset : Set (Finset (Option (Fin n) × Option (Fin n)))) := by
    rintro _ ⟨x, _, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _
  exact Set.Finite.of_finite_image (E.powerset.finite_toSet.subset himg) hinj

end OMA_mo_281878_Aux

theorem OMA.solution : type_of% @OMA.S_mo_281878.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n E c x hx
    exact ⟨OMA_mo_281878_Aux.reachable_of_extreme n E c x,
      OMA_mo_281878_Aux.extreme_of_reachable n E c x hx⟩
  · exact OMA_mo_281878_Aux.extreme_int
  · intro n E c
    exact ⟨OMA_mo_281878_Aux.extreme_unique_of_tight n E c,
      OMA_mo_281878_Aux.extreme_finite n E c⟩
