import OMAStatements.S_mo_350551


open OMA.S_mo_350551

theorem OMA.solution : type_of% @OMA.S_mo_350551.main := by
  intro X _ _ a b hab u L hu
  have hconst_a : LipschitzWith 1 (fun _ : ℝ => a) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simp
  have hconst_b : LipschitzWith 1 (fun _ : ℝ => b) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simp
  have hmax : LipschitzWith 1 (fun t : ℝ => max a t) := by
    simpa [max_self] using (LipschitzWith.max hconst_a (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)))
  have hclamp_lip : LipschitzWith 1 (clamp a b) := by
    change LipschitzWith 1 (fun t : ℝ => min b (max a t))
    simpa [max_self] using (LipschitzWith.min hconst_b hmax)
  have hmem : ∀ t : ℝ, clamp a b t ∈ Set.Icc a b := by
    intro t
    constructor
    · dsimp [clamp]
      exact le_min hab (le_max_left a t)
    · dsimp [clamp]
      exact min_le_left b (max a t)
  have hfix : ∀ t ∈ Set.Icc a b, clamp a b t = t := by
    intro t ht
    rcases ht with ⟨hat, htb⟩
    dsimp [clamp]
    rw [max_eq_right hat, min_eq_right htb]
  have hext_lip : LipschitzWith L (extension a b u) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    have hx : clamp a b x ∈ Set.Icc a b := hmem x
    have hy : clamp a b y ∈ Set.Icc a b := hmem y
    have hu_dist : dist (u (clamp a b x)) (u (clamp a b y)) ≤
        (L : ℝ) * dist (clamp a b x) (clamp a b y) :=
      hu.dist_le_mul (clamp a b x) hx (clamp a b y) hy
    have hclamp_dist : dist (clamp a b x) (clamp a b y) ≤ 1 * dist x y :=
      hclamp_lip.dist_le_mul x y
    calc
      dist (extension a b u x) (extension a b u y)
          = dist (u (clamp a b x)) (u (clamp a b y)) := rfl
      _ ≤ (L : ℝ) * dist (clamp a b x) (clamp a b y) := hu_dist
      _ ≤ (L : ℝ) * (1 * dist x y) := by
        exact mul_le_mul_of_nonneg_left hclamp_dist (by positivity)
      _ = (L : ℝ) * dist x y := by ring
  have hext_eq : ∀ t ∈ Set.Icc a b, extension a b u t = u t := by
    intro t ht
    dsimp [extension]
    rw [hfix t ht]
  refine ⟨hclamp_lip, hmem, hfix, hext_lip, hext_eq, ?_, ?_⟩
  · intro v t
    simp [extension]
  · intro c t
    simp [extension]
