import OMAStatements.S_mo_512943

namespace Proof_S_mo_512943

open OMA.S_mo_512943
open Affine EuclideanGeometry Finset
open scoped RealInnerProductSpace EuclideanGeometry

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

private def vertex (t : Tetrahedron) (i : Fin 4) : E :=
  t.points i - t.incenter

private def normal (t : Tetrahedron) (i : Fin 4) : E :=
  t.touchpoint ∅ i - t.incenter

private def weight (t : Tetrahedron) : Fin 4 → ℝ :=
  t.excenterWeights ∅

private lemma weight_pos (t : Tetrahedron) (i : Fin 4) : 0 < weight t i :=
  t.excenterWeights_empty_pos i

private lemma weight_sum (t : Tetrahedron) : ∑ i, weight t i = 1 := by
  classical
  simp [weight, t.excenterExists_empty, t.sum_excenterWeights]

private lemma vertex_sum (t : Tetrahedron) : ∑ i, weight t i • vertex t i = 0 := by
  simpa [vertex, weight, t.incenter_eq_affineCombination] using
    (Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ)
      (weight t) t.points t.incenter (weight_sum t))

private lemma normal_norm (t : Tetrahedron) (i : Fin 4) :
    ‖normal t i‖ = t.inradius := by
  exact (t.touchpoint_mem_insphere i : dist (t.touchpoint ∅ i) t.incenter = t.inradius)

private lemma vertex_ne (t : Tetrahedron) (i : Fin 4) : vertex t i ≠ 0 :=
  sub_ne_zero.mpr (t.incenter_ne_point i).symm

private lemma normal_inner_off (t : Tetrahedron) {i j : Fin 4} (h : j ≠ i) :
    ⟪normal t i, vertex t j⟫ = t.inradius ^ 2 := by
  have hor := orthogonalProjection_vsub_mem_direction_orthogonal
    (affineSpan ℝ (Set.range (t.faceOpposite i).points)) t.incenter
  have hdir := AffineSubspace.vsub_mem_direction
    ((t.points_mem_affineSpan_faceOpposite).2 h) (t.touchpoint_mem_affineSpan ∅ i)
  have hz := Submodule.inner_left_of_mem_orthogonal hdir hor
  change ⟪normal t i, t.points j - t.touchpoint ∅ i⟫ = 0 at hz
  have he : vertex t j = (t.points j - t.touchpoint ∅ i) + normal t i := by
    unfold vertex normal
    abel
  rw [he, inner_add_right, hz, zero_add, real_inner_self_eq_norm_sq, normal_norm]

private lemma sum_pairing {w : Fin 4 → ℝ} (i : Fin 4) (b d : ℝ) :
    ∑ j, w j * (b - if j = i then d else 0) = (∑ j, w j) * b - w i * d := by
  classical
  simp [mul_sub, sum_sub_distrib, ← sum_mul, mul_ite]

/-- The three off-diagonal pairings equal the squared inradius. The weighted
sum of the vertex vectors determines the diagonal pairing. -/
private lemma normal_inner (t : Tetrahedron) (i j : Fin 4) :
    ⟪normal t i, vertex t j⟫ =
      t.inradius ^ 2 - if j = i then t.inradius ^ 2 / weight t i else 0 := by
  classical
  by_cases h : j = i
  · subst j
    have hs : ∑ k, weight t k * ⟪normal t i, vertex t k⟫ = 0 := by
      simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using
        congrArg (fun x : E => ⟪normal t i, x⟫) (vertex_sum t)
    have he : ∀ k : Fin 4, ⟪normal t i, vertex t k⟫ =
        t.inradius ^ 2 - if k = i then
          t.inradius ^ 2 - ⟪normal t i, vertex t i⟫ else 0 := by
      intro k
      by_cases hk : k = i
      · subst k
        simp
      · simp [hk, normal_inner_off t hk]
    have hs' := sum_congr rfl (fun k (_ : k ∈ (univ : Finset (Fin 4))) =>
      congrArg (fun x : ℝ => weight t k * x) (he k))
    rw [hs, sum_pairing, weight_sum, one_mul] at hs'
    simp only [if_true]
    have hw := weight_pos t i
    have hdiv : (t.inradius ^ 2 - ⟪normal t i, vertex t i⟫) =
        t.inradius ^ 2 / weight t i := by
      apply (eq_div_iff hw.ne').2
      linarith only [hs']
    linarith only [hdiv]
  · simp [h, normal_inner_off t h]

private lemma contact_independent (t : Tetrahedron) :
    AffineIndependent ℝ (t.touchpoint ∅) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hz i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w _ hw
    (b := t.incenter)] at hz
  change ∑ j, w j • normal t j = 0 at hz
  have hs := congrArg (fun x : E => ⟪x, vertex t i⟫) hz
  simp only [sum_inner, real_inner_smul_left, inner_zero_left, normal_inner] at hs
  have he : ∀ j : Fin 4, w j * (t.inradius ^ 2 -
      (if i = j then t.inradius ^ 2 / weight t j else 0)) =
      w j * (t.inradius ^ 2 - if j = i then t.inradius ^ 2 / weight t i else 0) := by
    intro j
    by_cases h : j = i
    · subst j
      simp
    · simp [h, Ne.symm h]
  simp_rw [he] at hs
  rw [sum_pairing, hw, zero_mul, zero_sub, neg_eq_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_right
    (div_ne_zero (pow_ne_zero _ t.inradius_pos.ne') (weight_pos t i).ne')

private def contact (t : Tetrahedron) : Tetrahedron :=
  ⟨t.touchpoint ∅, contact_independent t⟩

private lemma inner_eq_of_vertex (t : Tetrahedron) {x y : E}
    (h : ∀ i, ⟪x, vertex t i⟫ = ⟪y, vertex t i⟫) : x = y := by
  have hspan : affineSpan ℝ (Set.range t.points) = ⊤ :=
    t.span_eq_top (by simp [finrank_euclideanSpace])
  have hmem : x - y + t.incenter ∈ affineSpan ℝ (Set.range t.points) := by
    rw [hspan]
    trivial
  obtain ⟨w, hw, he⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hmem
  have he' : ∑ i, w i • vertex t i = x - y := by
    simpa [vertex, ← he] using
      (Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ)
        w t.points t.incenter hw)
  have hz : ⟪x - y, x - y⟫ = 0 := by
    calc
      _ = ⟪x - y, ∑ i, w i • vertex t i⟫ :=
        congrArg (fun v : E => ⟪x - y, v⟫) he'.symm
      _ = 0 := by simp [inner_sum, real_inner_smul_right, inner_sub_left, h]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)


private def unitVertex (t : Tetrahedron) (i : Fin 4) : E :=
  ‖vertex t i‖⁻¹ • vertex t i

private lemma unitVertex_norm (t : Tetrahedron) (i : Fin 4) : ‖unitVertex t i‖ = 1 := by
  have hn : 0 < ‖vertex t i‖ := norm_pos_iff.mpr (vertex_ne t i)
  rw [unitVertex, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne']

private lemma norm_smul_unitVertex (t : Tetrahedron) (i : Fin 4) :
    ‖vertex t i‖ • unitVertex t i = vertex t i := by
  rw [unitVertex, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (vertex_ne t i)), one_smul]

/-- The second contact normal points along the original vertex vector from
the original incenter. -/
private lemma second_normal (t c : Tetrahedron) (hc : c.points = t.touchpoint ∅) (i : Fin 4) :
    normal c i = c.inradius • unitVertex t i := by
  classical
  let b : ℝ := t.inradius ^ 2
  let d : ℝ := b / weight t i
  let a : ℝ := weight c i * d
  let m : E := c.incenter - t.incenter
  have hvm (j : Fin 4) : vertex c j = normal t j - m := by
    unfold vertex normal m
    rw [hc]
    abel
  have hm : ∑ j, weight c j • normal t j = m := by
    have h := vertex_sum c
    simp_rw [hvm, smul_sub, sum_sub_distrib, ← sum_smul, weight_sum, one_smul] at h
    exact sub_eq_zero.mp h
  have hni (j : Fin 4) : ⟪vertex t i, normal t j⟫ =
      b - if j = i then d else 0 := by
    rw [real_inner_comm, normal_inner]
    by_cases h : j = i
    · subst j
      simp [b, d]
    · simp [h, Ne.symm h, b]
  have hmi : ⟪vertex t i, m⟫ = b - a := by
    rw [← hm]
    simp only [inner_sum, real_inner_smul_right, hni, sum_pairing, weight_sum, one_mul, a]
  have ha : 0 < a := mul_pos (weight_pos c i)
    (div_pos (pow_pos t.inradius_pos _) (weight_pos t i))
  have hcr : 0 < c.inradius := c.inradius_pos
  let k : ℝ := a / c.inradius ^ 2
  have hk : 0 < k := div_pos ha (pow_pos hcr _)
  have hv : vertex t i = k • normal c i := by
    apply inner_eq_of_vertex c
    intro j
    rw [real_inner_smul_left, normal_inner]
    rw [hvm j, inner_sub_right, hni, hmi]
    by_cases h : j = i
    · subst j
      simp only [if_true]
      dsimp [k, a]
      field_simp [hcr.ne', (weight_pos c i).ne']
      ring
    · simp only [if_neg h, sub_zero]
      dsimp [k]
      field_simp [hcr.ne']
      ring
  have hvn : ‖vertex t i‖ = k * c.inradius := by
    rw [hv, norm_smul, normal_norm, Real.norm_eq_abs, abs_of_pos hk]
  calc
    normal c i = (k⁻¹ : ℝ) • vertex t i := by
      rw [hv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    _ = c.inradius • unitVertex t i := by
      rw [unitVertex, hvn, smul_smul]
      congr 1
      field_simp [hk.ne', hcr.ne']

private lemma dist_affineCombination_eq {ι : Type*} [Fintype ι] (p q : ι → E)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) {w v : ι → ℝ}
    (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1) :
    dist (Finset.univ.affineCombination ℝ p w) (Finset.univ.affineCombination ℝ p v) =
    dist (Finset.univ.affineCombination ℝ q w) (Finset.univ.affineCombination ℝ q v) := by
  apply (mul_self_inj_of_nonneg dist_nonneg dist_nonneg).mp
  rw [EuclideanGeometry.dist_affineCombination p hw hv,
    EuclideanGeometry.dist_affineCombination q hw hv]
  simp_rw [h]

private lemma dist_vertex_sum_eq {ι : Type*} [Fintype ι] (p q : ι → E)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) {w : ι → ℝ}
    (hw : ∑ i, w i = 1) (i : ι) :
    ‖p i - ∑ j, w j • p j‖ = ‖q i - ∑ j, w j • q j‖ := by
  classical
  let v : ι → ℝ := Pi.single i 1
  have hv : ∑ j, v j = 1 := Fintype.sum_pi_single' _ _
  have hh := dist_affineCombination_eq p q h hv hw
  rw [show Finset.univ.affineCombination ℝ p v = p i by
        exact Finset.affineCombination_piSingle ℝ Finset.univ p (Finset.mem_univ i),
      show Finset.univ.affineCombination ℝ q v = q i by
        exact Finset.affineCombination_piSingle ℝ Finset.univ q (Finset.mem_univ i),
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw, dist_eq_norm, dist_eq_norm] at hh
  exact hh

/-- Radial projection cannot preserve the shape of a simplex about an interior point
unless the point is already equidistant from the vertices. -/
private lemma radial_rigidity (u : Fin 4 → E) (r w : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hw : ∀ i, 0 < w i) (hsw : ∑ i, w i = 1)
    (hz : ∑ i, (w i * r i) • u i = 0)
    (hr : ∀ i, ‖u i - ∑ j, w j • u j‖ = r i) :
    ∀ i, r i = 1 := by
  let J : E := ∑ j, w j • u j
  let D : ℝ := ‖J‖
  have hrd (i : Fin 4) : |1 - r i| ≤ D := by
    simpa [hr i, hu i, J, D] using abs_norm_sub_norm_le (u i) (u i - J)
  have hJ : J = ∑ i, (w i * (1 - r i)) • u i := by
    simp only [mul_sub, mul_one, sub_smul, sum_sub_distrib, hz, sub_zero, J]
  have hterm (i : Fin 4) :
      ‖(w i * (1 - r i)) • u i‖ = w i * |1 - r i| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hw i), hu i, mul_one]
  have hsum : D ≤ ∑ i, w i * |1 - r i| := by
    calc
      D = ‖∑ i, (w i * (1 - r i)) • u i‖ := congrArg norm hJ
      _ ≤ ∑ i, ‖(w i * (1 - r i)) • u i‖ := norm_sum_le _ _
      _ = _ := sum_congr rfl fun i _ => hterm i
  have hall (i : Fin 4) : |1 - r i| = D := by
    apply le_antisymm (hrd i)
    by_contra! h
    have hlt : ∑ j, w j * |1 - r j| < ∑ j, w j * D :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hrd j) (hw j).le)
        ⟨i, mem_univ i, mul_lt_mul_of_pos_left h (hw i)⟩
    rw [← sum_mul, hsw, one_mul] at hlt
    exact (not_lt_of_ge hsum) hlt
  have hJ0 : J = 0 := by
    by_contra hj
    have hD : 0 < D := norm_pos_iff.mpr hj
    let Y : E := D⁻¹ • J
    have hpm (i : Fin 4) : u i = Y ∨ u i = -Y := by
      have hh := hall i
      have hs : ‖u i - J‖ ^ 2 = ‖u i‖ ^ 2 - 2 * ⟪u i, J⟫ + ‖J‖ ^ 2 :=
        norm_sub_sq_real _ _
      have hd : ‖u i - J‖ = r i := hr i
      rw [hd, hu i] at hs
      rcases (abs_eq (le_of_lt hD)).mp hh with he | he
      · left
        have hi : ⟪u i, J⟫ = ‖u i‖ * ‖J‖ := by
          rw [hu i, one_mul]
          change ⟪u i, J⟫ = D
          change r i ^ 2 = 1 ^ 2 - 2 * ⟪u i, J⟫ + D ^ 2 at hs
          nlinarith [congrArg (fun x : ℝ => x ^ 2) (show r i = 1 - D by linarith)]
        have hv := inner_eq_norm_mul_iff_real.mp hi
        change D • u i = ‖u i‖ • J at hv
        rw [hu i, one_smul] at hv
        calc
          u i = D⁻¹ • (D • u i) := by rw [smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
          _ = Y := by rw [hv]
      · right
        have hi : ⟪u i, -J⟫ = ‖u i‖ * ‖-J‖ := by
          rw [hu i, one_mul, norm_neg, inner_neg_right]
          change -⟪u i, J⟫ = D
          change r i ^ 2 = 1 ^ 2 - 2 * ⟪u i, J⟫ + D ^ 2 at hs
          nlinarith [congrArg (fun x : ℝ => x ^ 2) (show r i = 1 + D by linarith)]
        have hv := inner_eq_norm_mul_iff_real.mp hi
        rw [hu i, one_smul, norm_neg] at hv
        calc
          u i = D⁻¹ • (D • u i) := by rw [smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
          _ = -Y := by rw [show D • u i = -J from hv, smul_neg]
    have h01 := hinj.ne (show (0 : Fin 4) ≠ 1 by decide)
    have h02 := hinj.ne (show (0 : Fin 4) ≠ 2 by decide)
    have h12 := hinj.ne (show (1 : Fin 4) ≠ 2 by decide)
    rcases hpm 0 with h0 | h0 <;> rcases hpm 1 with h1 | h1 <;>
      rcases hpm 2 with h2 | h2 <;> simp_all
  intro i
  have hi := hr i
  change ‖u i - J‖ = r i at hi
  simpa [hJ0, hu i] using hi.symm


private lemma sum_triangle {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  have h : ({i, j, k} : Finset (Fin 3)) = univ := by
    apply Finset.eq_univ_of_card
    simp [hij, hik, hjk]
  rw [← h]
  simp [hij, hik, hjk, add_assoc]

private lemma half_norm_sq_of_equidistant (x z : E) (h : ‖x - z‖ = ‖z‖) :
    ⟪x, z⟫ = ‖x‖ ^ 2 / 2 := by
  have hh := norm_sub_sq_real x z
  rw [h] at hh
  linarith

/-- The circumcenter of a triangle is interior only if its angles are acute. -/
private lemma triangle_acute (f : Triangle ℝ E) (h : f.circumcenter ∈ f.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∠ (f.points i) (f.points j) (f.points k) < Real.pi / 2 := by
  obtain ⟨w, hw, hc⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    (Simplex.setInterior_subset_affineSpan h)
  have hp (l : Fin 3) : 0 < w l :=
    ((Simplex.affineCombination_mem_interior_iff hw).mp (hc ▸ h) l).1
  let x : E := f.points i - f.points j
  let y : E := f.points k - f.points j
  let z : E := f.circumcenter - f.points j
  have hz : z = w i • x + w k • y := by
    have hh := Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ)
      w f.points (f.points j) hw
    change (∑ l, w l • (f.points l - f.points j)) =
      (univ.affineCombination ℝ f.points w) - f.points j at hh
    rw [← hc, sum_triangle _ hij hik hjk] at hh
    simpa [x, y, z] using hh.symm
  have eqd (l : Fin 3) : ‖(f.points l - f.points j) - z‖ = ‖z‖ := by
    have hh : (f.points l - f.points j) - z = f.points l - f.circumcenter := by
      unfold z
      abel
    rw [hh]
    dsimp only [z]
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm f.circumcenter,
      f.dist_circumcenter_eq_circumradius, f.dist_circumcenter_eq_circumradius]
  have hx := half_norm_sq_of_equidistant x z (eqd i)
  have hy := half_norm_sq_of_equidistant y z (eqd k)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (f.independent.injective.ne hij))
  have hypos : 0 < ‖y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (f.independent.injective.ne hjk.symm))
  have hxy : 0 < ⟪x, y⟫ := by
    by_contra! hn
    have h1 := congrArg (fun v : E => ⟪x, v⟫) hz
    have h2 := congrArg (fun v : E => ⟪y, v⟫) hz
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, hy] at h1 h2
    rw [real_inner_comm x y] at h2
    have hi : 1 / 2 ≤ w i := by
      apply le_of_mul_le_mul_right ?_ (pow_pos hxpos 2)
      linarith only [h1, mul_nonpos_of_nonneg_of_nonpos (hp k).le hn]
    have hk : 1 / 2 ≤ w k := by
      apply le_of_mul_le_mul_right ?_ (pow_pos hypos 2)
      linarith only [h2, mul_nonpos_of_nonneg_of_nonpos (hp i).le hn]
    rw [sum_triangle w hij hik hjk] at hw
    linarith [hp j]
  change InnerProductGeometry.angle x y < Real.pi / 2
  apply Real.arccos_lt_pi_div_two.mpr
  exact div_pos hxy (mul_pos hxpos hypos)

private lemma face_radius (t : Tetrahedron) {R : ℝ}
    (hR : ∀ i, ‖vertex t i‖ = R) (i : Fin 4) :
    (t.faceOpposite i).circumcenter ∈ (t.faceOpposite i).interior ∧
    (t.faceOpposite i).circumradius ^ 2 = R ^ 2 - t.inradius ^ 2 := by
  let f : Triangle ℝ E := t.faceOpposite i
  have hh (j : Fin 3) : dist (f.points j) t.incenter = R := by
    dsimp only [f]
    rw [Simplex.faceOpposite_point_eq_point_succAbove]
    exact hR _
  have ht : t.touchpoint ∅ i = f.circumcenter :=
    f.orthogonalProjection_eq_circumcenter_of_dist_eq hh
  refine ⟨ht ▸ t.touchpoint_empty_mem_interior_faceOpposite i, ?_⟩
  have hs := f.dist_circumcenter_sq_eq_sq_sub_circumradius hh ht
    (subset_affineSpan ℝ _ (Set.mem_range_self 0))
  rw [← ht, t.dist_incenter] at hs
  linarith only [hs]

private lemma face_angle_data (t : Tetrahedron) (i : Fin 4)
    (hi : (t.faceOpposite i).circumcenter ∈ (t.faceOpposite i).interior)
    {a b c : Fin 4} (ha : a ≠ i) (hb : b ≠ i) (hc : c ≠ i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∠ (t.points a) (t.points b) (t.points c) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
    dist (t.points a) (t.points c) =
      2 * (t.faceOpposite i).circumradius * Real.sin (∠ (t.points a) (t.points b) (t.points c)) := by
  let f : Triangle ℝ E := t.faceOpposite i
  have get (j : Fin 4) (hj : j ≠ i) : t.points j ∈ Set.range f.points := by
    dsimp only [f]
    rw [t.range_faceOpposite_points]
    exact ⟨j, by simpa using hj, rfl⟩
  obtain ⟨a', ha'⟩ := get a ha
  obtain ⟨b', hb'⟩ := get b hb
  obtain ⟨c', hc'⟩ := get c hc
  have h₁ : a' ≠ b' := fun e => t.independent.injective.ne hab (ha'.symm.trans (e ▸ hb'))
  have h₂ : a' ≠ c' := fun e => t.independent.injective.ne hac (ha'.symm.trans (e ▸ hc'))
  have h₃ : b' ≠ c' := fun e => t.independent.injective.ne hbc (hb'.symm.trans (e ▸ hc'))
  rw [← ha', ← hb', ← hc']
  change _ ∧ dist (f.points a') (f.points c') =
    2 * f.circumradius * Real.sin (∠ (f.points a') (f.points b') (f.points c'))
  refine ⟨⟨le_trans (by linarith [Real.pi_pos]) (angle_nonneg _ _ _),
    (triangle_acute f hi h₁ h₂ h₃).le⟩, ?_⟩
  have hd := f.dist_div_sin_angle_eq_two_mul_circumradius h₁ h₂ h₃
  have hn : Real.sin (∠ (f.points a') (f.points b') (f.points c')) ≠ 0 := by
    intro he
    rw [he, div_zero] at hd
    linarith [f.circumradius_pos]
  exact (div_eq_iff hn).mp hd

/-- When the two centers agree, the faces have equal circumradii and acute
angles. The sine rule equates the angles subtended by a shared edge, and the
four face angle sums then equate the angles for opposite edges. -/
private lemma disphenoid_of_equal_vertex_norms (t : Tetrahedron) {R : ℝ}
    (hR : ∀ i, ‖vertex t i‖ = R) : IsDisphenoid t := by
  let F : ℝ := (t.faceOpposite 0).circumradius
  have hF : 0 < F := (t.faceOpposite 0).circumradius_pos
  have hface (i : Fin 4) : (t.faceOpposite i).circumradius = F := by
    apply (sq_eq_sq₀ (t.faceOpposite i).circumradius_nonneg hF.le).mp
    exact (face_radius t hR i).2.trans (face_radius t hR 0).2.symm
  let A (a c b : Fin 4) : ℝ := ∠ (t.points a) (t.points b) (t.points c)
  have data (a c b d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      A a c b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        dist (t.points a) (t.points c) = 2 * F * Real.sin (A a c b) := by
    simpa only [hface d] using face_angle_data t d (face_radius t hR d).1
      had hbd hcd hab hac hbc
  have across (a c b d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : A a c b = A a c d := by
    have h1 := data a c b d hab hac had hbc hbd hcd
    have h2 := data a c d b had hac hab hcd.symm hbd.symm hbc.symm
    apply Real.strictMonoOn_sin.injOn h1.1 h2.1
    exact mul_left_cancel₀ (by positivity : (2 : ℝ) * F ≠ 0) (h1.2.symm.trans h2.2)
  have angle_sum (a b c : Fin 4) (hab : b ≠ a) :
      A a b c + A a c b + A b c a = Real.pi := by
    have h := angle_add_angle_add_angle_eq_pi (t.points c) (t.independent.injective.ne hab)
    rw [angle_comm (t.points b) (t.points c) (t.points a),
        angle_comm (t.points c) (t.points a) (t.points b)] at h
    change A a c b + A a b c + A b c a = Real.pi at h
    linarith only [h]
  have s012 := angle_sum 0 1 2 (by decide)
  have s013 := angle_sum 0 1 3 (by decide)
  have s023 := angle_sum 0 2 3 (by decide)
  have s123 := angle_sum 1 2 3 (by decide)
  have e01 := across 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e02 := across 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e03 := across 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e12 := across 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e13 := across 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e23 := across 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOpp : A 0 1 2 = A 2 3 0 ∧ A 0 2 1 = A 1 3 0 ∧ A 0 3 1 = A 1 2 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith only [s012, s013, s023, s123, e01, e02, e03, e12, e13, e23]
  have edge_eq (a c b d a' c' b' d' : Fin 4)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d')
      (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d')
      (he : A a c b = A a' c' b') : dist (t.points a) (t.points c) = dist (t.points a') (t.points c') := by
    rw [(data a c b d hab hac had hbc hbd hcd).2,
      (data a' c' b' d' hab' hac' had' hbc' hbd' hcd').2, he]
  refine ⟨?_, ?_, ?_⟩
  · apply edge_eq 0 1 2 3 2 3 0 1 <;> first | exact hOpp.1 | decide
  · apply edge_eq 0 2 1 3 1 3 0 2 <;> first | exact hOpp.2.1 | decide
  · apply edge_eq 0 3 1 2 1 2 0 3 <;> first | exact hOpp.2.2 | decide


private lemma exists_vertex_isometry (t : Tetrahedron) (p : Fin 4 → E)
    (h : ∀ i j, dist (p i) (p j) = dist (t.points i) (t.points j)) :
    ∃ f : E →ᵃⁱ[ℝ] E, ∀ i, f (t.points i) = p i := by
  classical
  let b : AffineBasis (Fin 4) ℝ E :=
    ⟨t.points, t.independent, t.span_eq_top (by simp [finrank_euclideanSpace])⟩
  let g : E →ᵃ[ℝ] E := (univ.affineCombination ℝ p).comp b.coords
  have hg (x y : E) : dist (g x) (g y) = dist x y := by
    let wx : Fin 4 → ℝ := fun i => b.coord i x
    let wy : Fin 4 → ℝ := fun i => b.coord i y
    calc
      _ = dist (univ.affineCombination ℝ t.points wx) (univ.affineCombination ℝ t.points wy) :=
        dist_affineCombination_eq p t.points h (b.sum_coord_apply_eq_one x)
          (b.sum_coord_apply_eq_one y)
      _ = _ := congrArg₂ dist (b.affineCombination_coord_eq_self x)
        (b.affineCombination_coord_eq_self y)
  have hgn (x : E) : ‖g.linear x‖ = ‖x‖ := by
    have hx : g.linear x = g x - g 0 := by
      simpa [vsub_eq_sub] using g.linearMap_vsub x 0
    rw [hx, ← dist_eq_norm, hg, dist_zero_right]
  let f : E →ᵃⁱ[ℝ] E := ⟨g, hgn⟩
  refine ⟨f, fun i => ?_⟩
  change univ.affineCombination ℝ p (fun j => b.coord j (b i)) = p i
  have he : (fun j => b.coord j (b i)) = Pi.single i 1 := by
    funext j
    rw [b.coord_apply]
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  rw [he, Finset.affineCombination_piSingle ℝ univ p (mem_univ i)]

private def flipVertices (k : Fin 3) : Fin 4 → Fin 4 :=
  (![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 3 → Fin 4 → Fin 4) k

private def vertexPerm (k : Fin 3) : Fin 4 ≃ Fin 4 where
  toFun := flipVertices k
  invFun := flipVertices k
  left_inv := by intro i; fin_cases k <;> fin_cases i <;> decide
  right_inv := by intro i; fin_cases k <;> fin_cases i <;> decide

private lemma disphenoid_dist_perm (t : Tetrahedron) (h : IsDisphenoid t)
    (k : Fin 3) (i j : Fin 4) :
    dist (t.points (vertexPerm k i)) (t.points (vertexPerm k j)) = dist (t.points i) (t.points j) := by
  obtain ⟨h01, h02, h03⟩ := h
  have h10 : dist (t.points 1) (t.points 0) = dist (t.points 2) (t.points 3) :=
    (dist_comm _ _).trans h01
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [vertexPerm, flipVertices, dist_comm, h01, h10, h02, h03]

private lemma equal_vertex_norms_of_disphenoid (t : Tetrahedron) (h : IsDisphenoid t) :
    ∀ i, ‖vertex t i‖ = ‖vertex t 0‖ := by
  have hn (k : Fin 3) : ‖vertex t (vertexPerm k 0)‖ = ‖vertex t 0‖ := by
    let p : Fin 4 → E := fun i => t.points (vertexPerm k i)
    obtain ⟨f, hf⟩ := exists_vertex_isometry t p (disphenoid_dist_perm t h k)
    have he : t.map f.toAffineMap f.injective = t.reindex (vertexPerm k).symm := by
      apply Simplex.ext
      intro i
      exact hf i
    have hI : f t.incenter = t.incenter := by
      rw [← t.incenter_map f, he, t.incenter_reindex]
    have h0 : f (t.points 0) = t.points (vertexPerm k 0) := hf 0
    have hdist := f.dist_map (t.points 0) t.incenter
    rw [h0, hI] at hdist
    exact hdist
  intro i
  fin_cases i
  · rfl
  · exact hn 0
  · exact hn 1
  · exact hn 2

private lemma second_contact_dist (t c u : Tetrahedron)
    (hc : IsContactTetrahedron t c) (hu : IsContactTetrahedron c u) (i j : Fin 4) :
    dist (u.points i) (u.points j) = c.inradius * dist (unitVertex t i) (unitVertex t j) := by
  have hp (l : Fin 4) : u.points l - c.incenter = c.inradius • unitVertex t l := by
    change u.points = c.touchpoint ∅ at hu
    rw [hu]
    exact second_normal t c hc l
  rw [dist_eq_norm, show u.points i - u.points j =
    (u.points i - c.incenter) - (u.points j - c.incenter) by abel, hp i, hp j,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos c.inradius_pos, ← dist_eq_norm]

private lemma equal_vertex_norms_of_similar (t c u : Tetrahedron)
    (hc : IsContactTetrahedron t c) (hu : IsContactTetrahedron c u)
    (hs : SimilarByLabels t u) : ∃ R : ℝ, ∀ i, ‖vertex t i‖ = R := by
  obtain ⟨k, hk, he⟩ := hs
  let d : ℝ := k / c.inradius
  have hd : 0 < d := div_pos hk c.inradius_pos
  let v (i : Fin 4) : E := d • vertex t i
  have hdist (i j : Fin 4) : dist (unitVertex t i) (unitVertex t j) = dist (v i) (v j) := by
    have hh := he i j
    rw [second_contact_dist t c u hc hu] at hh
    have hscale : c.inradius * d = k := by
      dsimp [d]
      field_simp [c.inradius_pos.ne']
    have hvd : dist (v i) (v j) = d * dist (t.points i) (t.points j) := by
      have hsub : v i - v j = d • (t.points i - t.points j) := by
        change d • vertex t i - d • vertex t j = _
        rw [← smul_sub]
        congr 1
        unfold vertex
        abel
      rw [dist_eq_norm (v i) (v j), hsub, norm_smul_of_nonneg hd.le, dist_eq_norm]
    apply mul_left_cancel₀ c.inradius_pos.ne'
    rw [hh, hvd, ← mul_assoc, hscale]
  have hvs : ∑ i, weight t i • v i = 0 := by
    simp only [v, smul_comm (weight t _) d, ← smul_sum, vertex_sum, smul_zero]
  have hscaled (i : Fin 4) : ‖unitVertex t i - ∑ j, weight t j • unitVertex t j‖ =
      d * ‖vertex t i‖ := by
    rw [dist_vertex_sum_eq (unitVertex t) v hdist (weight_sum t) i, hvs, sub_zero]
    exact norm_smul_of_nonneg hd.le _
  have hzero : ∑ i, (weight t i * (d * ‖vertex t i‖)) • unitVertex t i = 0 := by
    rw [← hvs]
    simp only [v, ← smul_smul, norm_smul_unitVertex]
  have hinj : Function.Injective (unitVertex t) := by
    intro i j hij
    apply u.independent.injective
    apply dist_eq_zero.mp
    rw [second_contact_dist t c u hc hu, hij, dist_self, mul_zero]
  have hr := radial_rigidity (unitVertex t) (fun i => d * ‖vertex t i‖) (weight t)
    (unitVertex_norm t) hinj (weight_pos t) (weight_sum t) hzero hscaled
  refine ⟨d⁻¹, fun i => ?_⟩
  calc
    ‖vertex t i‖ = d⁻¹ * (d * ‖vertex t i‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    _ = d⁻¹ := by rw [hr i, mul_one]

private lemma similar_of_equal_vertex_norms (t : Tetrahedron) {R : ℝ}
    (hr : ∀ i, ‖vertex t i‖ = R) :
    ∃ c u : Tetrahedron,
      IsContactTetrahedron t c ∧ IsContactTetrahedron c u ∧ SimilarByLabels t u := by
  let c := contact t
  let u := contact c
  have hc : IsContactTetrahedron t c := rfl
  have hu : IsContactTetrahedron c u := rfl
  have hR : 0 < R := hr 0 ▸ norm_pos_iff.mpr (vertex_ne t 0)
  refine ⟨c, u, hc, hu, c.inradius * R⁻¹, mul_pos c.inradius_pos (inv_pos.mpr hR), ?_⟩
  intro i j
  rw [second_contact_dist t c u hc hu, dist_eq_norm, unitVertex, unitVertex, hr i, hr j,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← mul_assoc,
    show vertex t i - vertex t j = t.points i - t.points j by unfold vertex; abel,
    ← dist_eq_norm]

lemma classification (t : Tetrahedron) :
    (∃ c u : Tetrahedron,
      IsContactTetrahedron t c ∧ IsContactTetrahedron c u ∧ SimilarByLabels t u) ↔
    IsDisphenoid t := by
  constructor
  · rintro ⟨c, u, hc, hu, hs⟩
    obtain ⟨R, hR⟩ := equal_vertex_norms_of_similar t c u hc hu hs
    exact disphenoid_of_equal_vertex_norms t hR
  · intro h
    exact similar_of_equal_vertex_norms t (equal_vertex_norms_of_disphenoid t h)

end

end Proof_S_mo_512943

theorem OMA.solution : type_of% @OMA.S_mo_512943.main := by
  exact Proof_S_mo_512943.classification
