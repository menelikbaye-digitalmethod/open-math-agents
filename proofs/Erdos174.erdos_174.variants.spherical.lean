import FormalConjectures.ErdosProblems.«174»

/-! A linear functional `f` (weights `w`) kills every function `x ↦ 2⟪x, z⟫ + c` on `A` but not `x ↦ ‖x‖ ^ 2`,
because `A` is not cospherical. In a congruent copy `p` this makes `⟪∑ wᵢ pᵢ, pⱼ⟫` independent of `j`; as
`∑ wᵢ = 0`, the vector `∑ wᵢ pᵢ` vanishes and `∑ wᵢ ‖pᵢ‖ ^ 2` is the same nonzero number as for `A`. Colour `x` by the
floors of the scaled `wᵢ ‖x‖ ^ 2` modulo `2 (|A| + 1)`; a monochromatic copy then contradicts the bound on rounding errors.

Reused from the incumbent proof: the overall strategy (the theorem is due to Erdos, Graham, Montgomery, Rothschild, Spencer, Straus),
the separating linear functional and its weights from `LinearMap.pi_apply_eq_sum_univ`, the colouring by binned
`wᵢ ‖x‖ ^ 2` encoded through `Fintype.equivFin`, comparison with one base point `o`, the vanishing of the weighted sum
by self inner product, and the triangle inequality bound against an integer. New here: affine functionals (no base
point in the linear algebra), floors modulo an integer with a divisibility contradiction, and the argument for `u = 0`. -/

open Finset

theorem OMA.solution : type_of% @Erdos174.erdos_174.variants.spherical := by
  classical
  intro n A ⟨hA, hR⟩
  have := hA.fintype
  by_contra h
  let b (i : A) := ‖i.1‖ ^ 2
  let T := LinearMap.pi fun i : A => (2 • innerₛₗ ℝ i.1).coprod .id
  obtain ⟨f, hb, hT⟩ := T.range.exists_le_ker_of_notMem (v := b) fun ⟨⟨z, c⟩, hz⟩ => h ⟨z, √(c + ‖z‖ ^ 2), fun a ha => by
    have := congrFun hz ⟨a, ha⟩
    simp [T, b] at this
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, ← this]
    ring_nf⟩
  obtain ⟨w, hw⟩ : ∃ w : A → ℝ, ∀ x, f x = ∑ i, x i * w i := ⟨_, f.pi_apply_eq_sum_univ⟩
  have W : ∑ i, w i = 0 := by simpa [T, hw] using hT ⟨(0, 1), rfl⟩
  let L := Fintype.card A + 1
  obtain ⟨d, hd⟩ := hR _ (Fintype.card_pos (α := A → ZMod (2 * L)))
  let F i (x : EuclideanSpace ℝ (Fin d)) := L / f b * (‖x‖ ^ 2 * w i)
  obtain ⟨p, hp, v, hv⟩ := hd fun x => Fintype.equivFin _ fun i => ⌊F i x⌋
  let u := ∑ i, w i • p i
  have C j : inner ℝ u (p j) = (∑ i, ‖p i‖ ^ 2 * w i - f b) / 2 := by
    have : f ((fun i => ‖p i - p j‖ ^ 2) - b) = 0 := hT ⟨(-j, ‖j.1‖ ^ 2), by
      ext i
      have := congr($(hp.dist_eq i j) ^ 2)
      simp [dist_eq_norm, norm_sub_sq_real] at this
      simp [T, b, norm_sub_sq_real]
      linarith⟩
    simp [hw, norm_sub_sq_real, add_mul, sub_mul, sum_add_distrib, ← mul_sum, W, mul_assoc] at this
    simp [hw, u, sum_inner, inner_smul_left, mul_comm (w _)]
    linarith
  have U : inner ℝ u (∑ i, w i • p i) = 0 := by simp [inner_sum, inner_smul_right, C, ← sum_mul, W]
  obtain ⟨o, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw b ▸ hb)
  have Y := C o
  rw [inner_self_eq_zero.1 U, inner_zero_left] at Y
  have X : ∑ i, F i (p i) = L := by simp [F, ← mul_sum, show ∑ i, ‖p i‖ ^ 2 * w i = f b by linarith, hb]
  have Z : ∑ i, F i (p o) = 0 := by simp [F, ← mul_sum, W]
  have G (x y : ℝ) : |⌊x⌋ - ⌊y⌋ - (x - y)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y, Int.lt_floor_add_one y]
  have B := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => G (F i (p i)) (F i (p o)))
  simp [abs_le, L, X, Z] at B
  have := Int.le_of_dvd (by simp; rify; linarith) (dvd_sum fun i _ =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ((Fintype.equivFin _).injective ((hv o).trans (hv i).symm)) i))
  rify at this
  simp [L] at this
  linarith
