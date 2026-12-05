import OMAReductions.R_Erdos143_erdos_143_parts_ii_R1




open scoped Classical

private lemma floor_injOn_of_sep {A : Set ℝ} (hpos : ∀ x ∈ A, (0 : ℝ) ≤ x)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (1 : ℝ) ≤ |x - y|) :
    Set.InjOn (fun x : ℝ => ⌊x⌋₊) A := by
  intro x hx y hy hfl
  by_contra hne
  have h1 := hsep x hx y hy hne
  have hfx1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (hpos x hx)
  have hfx2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfy1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (hpos y hy)
  have hfy2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have heq : (⌊x⌋₊ : ℝ) = (⌊y⌋₊ : ℝ) := by exact_mod_cast hfl
  rcases le_or_gt x y with hle | hlt
  · rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [abs_of_pos (by linarith)] at h1
    linarith

theorem OMA.solution : OMA.R_Erdos143_erdos_143_parts_ii_R1.H1 := by
  intro h2 A ⟨hgt1, hinf, _, hsep⟩
  have hpos : ∀ x ∈ A, (0 : ℝ) ≤ x := fun x hx => by
    have h1 : (1 : ℝ) < x := hgt1 hx
    linarith
  have hsep1 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (1 : ℝ) ≤ |x - y| := by
    intro x hx y hy hne
    simpa using hsep x hx y hy hne 1 le_rfl
  have hinj : Set.InjOn (fun x : ℝ => ⌊x⌋₊) A := floor_injOn_of_sep hpos hsep1
  let A₁ : Set ℝ := A ∩ Set.Iic (2 : ℝ)
  let A₂ : Set ℝ := A ∩ Set.Ioi (2 : ℝ)
  have hA1_fin : A₁.Finite := by
    have hmaps : (fun x : ℝ => ⌊x⌋₊) '' A₁ ⊆ (Finset.range 3 : Set ℕ) := by
      rintro _ ⟨x, ⟨hxA, hx2⟩, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      have hx0 : 0 ≤ x := hpos x hxA
      have hxle2 : x ≤ 2 := Set.mem_Iic.mp hx2
      exact (Nat.floor_lt hx0).mpr (by push_cast; linarith)
    exact Set.Finite.of_finite_image ((Finset.range 3).finite_toSet.subset hmaps)
      (hinj.mono Set.inter_subset_left)
  have hA_union : A₁ ∪ A₂ = A := by
    ext x
    simp only [A₁, A₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_or_gt x 2 with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hgt⟩
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, h1⟩, ⟨_, h2'⟩⟩
    exact not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2')
  have hA2_inf : A₂.Infinite := by
    intro hA2_fin
    exact hinf (hA_union ▸ hA1_fin.union hA2_fin)
  let S : Set ℕ := (fun x : ℝ => ⌊x⌋₊) '' A₂
  have hS_inf : S.Infinite := hA2_inf.image (hinj.mono Set.inter_subset_left)
  have hnth_mem : ∀ i : ℕ, Nat.nth (· ∈ S) i ∈ S := Nat.nth_mem_of_infinite hS_inf
  let a : ℕ → ℝ := fun i => Classical.choose (hnth_mem i)
  have ha_mem : ∀ i : ℕ, a i ∈ A₂ := fun i => (Classical.choose_spec (hnth_mem i)).1
  have ha_floor : ∀ i : ℕ, ⌊a i⌋₊ = Nat.nth (· ∈ S) i := fun i =>
    (Classical.choose_spec (hnth_mem i)).2
  have ha_strict : StrictMono a := by
    intro i j hij
    have hfl_lt : ⌊a i⌋₊ < ⌊a j⌋₊ := by
      rw [ha_floor, ha_floor]
      exact Nat.nth_strictMono hS_inf hij
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (Nat.floor_mono hle) hfl_lt
  have ha_gt2 : ∀ i : ℕ, 2 < a i := fun i => (ha_mem i).2
  have ha_step : ∀ i : ℕ, a i + 1 ≤ a (i + 1) := by
    intro i
    have hlt : a i < a (i + 1) := ha_strict (Nat.lt_succ_self i)
    have h1 := hsep1 (a i) (ha_mem i).1 (a (i + 1)) (ha_mem (i + 1)).1 hlt.ne
    rw [abs_of_neg (by linarith)] at h1
    linarith
  have ha_sep : ∀ i j, i ≠ j → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * a i - a j| := by
    intro i j hij k hk
    exact hsep (a i) (ha_mem i).1 (a j) (ha_mem j).1 (ha_strict.injective.ne hij) k hk
  obtain ⟨C, hC⟩ := h2 a ha_gt2 ha_step ha_sep
  let g : ℝ → ℝ := fun x => 1 / (x * Real.log x)
  have hg_nonneg : ∀ i : ℕ, 0 ≤ g (a i) := by
    intro i
    have h1 : (1 : ℝ) < a i := by linarith [ha_gt2 i]
    have hlog : 0 < Real.log (a i) := Real.log_pos h1
    have hpos_i : 0 < a i := by linarith
    exact div_nonneg zero_le_one (mul_nonneg hpos_i.le hlog.le)
  have hsum_nat : Summable (fun i : ℕ => g (a i)) :=
    summable_of_sum_range_le hg_nonneg hC
  have ha_bij : Function.Bijective (fun i : ℕ => (⟨a i, ha_mem i⟩ : A₂)) := by
    constructor
    · intro i j hij
      exact ha_strict.injective (congrArg Subtype.val hij)
    · rintro ⟨x, hx⟩
      have hxS : ⌊x⌋₊ ∈ S := ⟨x, hx, rfl⟩
      have hrange : Set.range (Nat.nth (· ∈ S)) = S := Nat.range_nth_of_infinite hS_inf
      rw [← hrange] at hxS
      obtain ⟨i, hi⟩ := hxS
      refine ⟨i, Subtype.ext ?_⟩
      exact hinj (ha_mem i).1 hx.1 (by dsimp only; rw [ha_floor, hi])
  let e : ℕ ≃ A₂ := Equiv.ofBijective _ ha_bij
  have hsum_A2 : Summable (fun x : A₂ => g x) := by
    rw [← e.summable_iff]
    exact hsum_nat
  have hsum_ind1 : Summable (A₁.indicator g) :=
    summable_of_hasFiniteSupport (hA1_fin.subset fun _ hx => Set.support_indicator_subset hx)
  have hsum_ind2 : Summable (A₂.indicator g) := summable_subtype_iff_indicator.mp hsum_A2
  have hsum_ind : Summable (A.indicator g) := by
    have heq : A.indicator g = fun x => A₁.indicator g x + A₂.indicator g x := by
      ext x
      rw [← hA_union, Set.indicator_union_of_disjoint hA_disj]
    rw [heq]
    exact hsum_ind1.add hsum_ind2
  exact summable_subtype_iff_indicator.mpr hsum_ind
