import OMAStatements.S_mo_501443

namespace OMA.S_mo_501443

universe u

/-- The same three-dimensional normed space, available in any universe. -/
private abbrev Space := ULift.{u} (WithLp 2 (ℝ × (ℝ × ℝ)))

private lemma norm_squared (v : Space) :
    ‖v‖ ^ 2 = v.down.fst ^ 2 + ‖v.down.snd‖ ^ 2 := by
  change ‖v.down‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

private lemma not_euclidean : ¬ InnerProductSpaceable Space.{u} := by
  intro h
  let u : Space := ⟨WithLp.toLp 2 (0, (1, 0))⟩
  let v : Space := ⟨WithLp.toLp 2 (0, (0, 1))⟩
  have law := h.parallelogram_identity u v
  simp only [← sq, norm_squared] at law
  change
    ((0 : ℝ) + 0) ^ 2 + ‖((1 : ℝ), (0 : ℝ)) + (0, 1)‖ ^ 2 +
      (((0 : ℝ) - 0) ^ 2 + ‖((1 : ℝ), (0 : ℝ)) - (0, 1)‖ ^ 2) =
      2 * (((0 : ℝ) ^ 2 + ‖((1 : ℝ), (0 : ℝ))‖ ^ 2) +
        ((0 : ℝ) ^ 2 + ‖((0 : ℝ), (1 : ℝ))‖ ^ 2)) at law
  norm_num [Prod.norm_def, Real.norm_eq_abs, max_def] at law

private abbrev Coordinates := ℝ × (ℝ × (ℝ × ℝ))

private noncomputable def boostCoords : Coordinates ≃ₗ[ℝ] Coordinates where
  toFun p :=
    ((5 * p.1 + 4 * p.2.1) / 3, (4 * p.1 + 5 * p.2.1) / 3, p.2.2)
  invFun p :=
    ((5 * p.1 - 4 * p.2.1) / 3, (-4 * p.1 + 5 * p.2.1) / 3, p.2.2)
  left_inv p := by
    apply Prod.ext
    · dsimp
      ring
    · apply Prod.ext
      · dsimp
        ring
      · rfl
  right_inv p := by
    apply Prod.ext
    · dsimp
      ring
    · apply Prod.ext
      · dsimp
        ring
      · rfl
  map_add' p q := by
    apply Prod.ext
    · dsimp
      ring
    · apply Prod.ext
      · dsimp
        ring
      · rfl
  map_smul' c p := by
    apply Prod.ext
    · change (5 * (c * p.1) + 4 * (c * p.2.1)) / 3 =
        c * ((5 * p.1 + 4 * p.2.1) / 3)
      ring
    · apply Prod.ext
      · change (4 * (c * p.1) + 5 * (c * p.2.1)) / 3 =
          c * ((4 * p.1 + 5 * p.2.1) / 3)
        ring
      · rfl

private def coordinates : (ℝ × Space) ≃ₗ[ℝ] Coordinates :=
  (LinearEquiv.refl ℝ ℝ).prodCongr
    (ULift.moduleEquiv.trans (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ × ℝ))))

private noncomputable def boost : (ℝ × Space.{u}) ≃ₗ[ℝ] (ℝ × Space.{u}) :=
  (coordinates.trans boostCoords).trans coordinates.symm

private lemma mem_cone_iff (p : ℝ × Space) :
    p ∈ cone Space ↔ ‖p.2.down.snd‖ ^ 2 ≤ p.1 ^ 2 - p.2.down.fst ^ 2 := by
  change ‖p.2‖ ≤ |p.1| ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), norm_squared, sq_abs]
  constructor <;> intro h <;> linarith

private lemma boost_mem_cone (p : ℝ × Space) : boost p ∈ cone Space ↔ p ∈ cone Space := by
  rw [mem_cone_iff, mem_cone_iff]
  change ‖p.2.down.snd‖ ^ 2 ≤ ((5 * p.1 + 4 * p.2.down.fst) / 3) ^ 2 -
    ((4 * p.1 + 5 * p.2.down.fst) / 3) ^ 2 ↔ _
  have invariant :
      ((5 * p.1 + 4 * p.2.down.fst) / 3) ^ 2 - ((4 * p.1 + 5 * p.2.down.fst) / 3) ^ 2 =
        p.1 ^ 2 - p.2.down.fst ^ 2 := by
    ring
  rw [invariant]

private lemma boost_image : boost '' (cone Space) = cone Space := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (boost_mem_cone q).2 hq
  · intro hp
    obtain ⟨q, rfl⟩ := boost.surjective p
    exact ⟨q, (boost_mem_cone q).1 hp, rfl⟩

private lemma boost_not_scalar_isometry :
    ¬ ∃ (c : ℝˣ) (U : Space ≃ₗᵢ[ℝ] Space),
      ∀ p : ℝ × Space, boost p = ((c : ℝ) * p.1, (c : ℝ) • U p.2) := by
  rintro ⟨c, U, h⟩
  have image : boost (1, 0) = ((c : ℝ) * 1, 0) := by simpa using h (1, 0)
  have spatial := congrArg (fun p : ℝ × Space => p.2.down.fst) image
  change (4 * (1 : ℝ) + 5 * 0) / 3 = 0 at spatial
  norm_num at spatial

end OMA.S_mo_501443

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501443.main) := by
  intro h
  exact OMA.S_mo_501443.boost_not_scalar_isometry
    ((h OMA.S_mo_501443.Space OMA.S_mo_501443.not_euclidean OMA.S_mo_501443.boost).1
      OMA.S_mo_501443.boost_image)
