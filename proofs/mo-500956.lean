import OMAStatements.S_mo_500956

/-!
# Normal incidence on dyadic cubes

For the smooth index `3 + tanh x + tanh y / 4`, sample each dyadic cube at its
lower corner. Lines through row centers encounter every index interface at
normal incidence. Choosing the nearest row centers at each scale realizes
every parallel line as a uniform limit, even when its offset is dyadic.
The limiting ray family has invertible derivative. On the central line
the transverse optical momentum stays zero, whereas the transverse index
derivative is one quarter.
-/

open Set Filter Topology Metric OMA.S_mo_500956
open scoped RealInnerProductSpace ContDiff

namespace SnellGrid


/-! ## Coordinates, the sampled index, and straight lines -/

noncomputable def scale (k : ℕ) : ℝ := (2 : ℝ) ^ k
noncomputable def idx (k : ℕ) (x : E3) (i : Fin 3) : ℤ := ⌊scale k * x i⌋
def cell (k : ℕ) (j : Fin 3 → ℤ) : Set E3 := {x | idx k x = j}
def cells (k : ℕ) : Set (Set E3) := Set.range (cell k)
noncomputable def sample (k : ℕ) (x : E3) (i : Fin 3) : ℝ := (idx k x i : ℝ) / scale k
noncomputable def index (x : E3) : ℝ := 3 + Real.tanh (x 0) + (1/4 : ℝ) * Real.tanh (x 1)
noncomputable def medium (k : ℕ) (x : E3) : ℝ :=
  3 + Real.tanh (sample k x 0) + (1/4 : ℝ) * Real.tanh (sample k x 1)
noncomputable def h (k : ℕ) : ℝ := 3 / scale k
noncomputable def vec (x y z : ℝ) : E3 := WithLp.toLp 2 ![x,y,z]
noncomputable def center (k : ℕ) (y : ℝ) : ℝ := ((⌊scale k * y⌋ : ℤ) + (1/2 : ℝ)) / scale k
noncomputable def line (y z s : ℝ) : E3 := vec s y z

lemma scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity
lemma width_zero : Tendsto (fun k => 1 / scale k) atTop (𝓝 0) := by
  simpa [scale, one_div, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num))

lemma line_affine (y z s : ℝ) : line y z s = line y z 0 + s • vec 1 0 0 := by
  ext i
  fin_cases i <;> simp [line, vec, PiLp.add_apply, PiLp.smul_apply]

lemma line_hasDerivAt (y z s : ℝ) : HasDerivAt (line y z) (vec 1 0 0) s := by
  have he : line y z = fun t : ℝ => line y z 0 + t • vec 1 0 0 := funext (line_affine y z)
  rw [he]
  simpa using (((hasDerivAt_id s).smul_const (vec 1 0 0)).const_add (line y z 0))

lemma line_deriv (y z s : ℝ) : deriv (line y z) s = vec 1 0 0 := (line_hasDerivAt y z s).deriv

/-! ## Geometry and refinement of the half-open dyadic cubes -/

noncomputable def cubeLo (k : ℕ) (a : ℤ) : ℝ := a / scale k

noncomputable def cubeHi (k : ℕ) (a : ℤ) : ℝ := (a + 1) / scale k

lemma cubeLo_lt_hi (k : ℕ) (a : ℤ) : cubeLo k a < cubeHi k a := by
  exact (div_lt_div_iff_of_pos_right (scale_pos k)).2 (by linarith)

lemma cube_mem (k : ℕ) (j : Fin 3 → ℤ) (x : E3) :
    x ∈ cell k j ↔ ∀ i, cubeLo k (j i) ≤ x i ∧ x i < cubeHi k (j i) := by
  change (idx k x = j) ↔ _
  rw [funext_iff]
  simp only [idx, Int.floor_eq_iff, cubeLo, cubeHi, div_le_iff₀ (scale_pos k),
    lt_div_iff₀ (scale_pos k), mul_comm (scale k)]

noncomputable def cubeCoords := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)

lemma cube_as_box (k : ℕ) (j : Fin 3 → ℤ) :
    cell k j = cubeCoords ⁻¹' (univ.pi fun i => Ico (cubeLo k (j i)) (cubeHi k (j i))) := by
  ext x
  change (x ∈ cell k j) ↔ (∀ i ∈ (univ : Set (Fin 3)), x i ∈ Ico _ _)
  simpa using cube_mem k j x

lemma cube_closure (k : ℕ) (j : Fin 3 → ℤ) :
    closure (cell k j) =
      cubeCoords ⁻¹' (univ.pi fun i => Icc (cubeLo k (j i)) (cubeHi k (j i))) := by
  rw [cube_as_box, ← Homeomorph.preimage_closure, closure_pi_set]
  simp_rw [closure_Ico (cubeLo_lt_hi _ _).ne]

lemma cube_interior (k : ℕ) (j : Fin 3 → ℤ) : (interior (cell k j)).Nonempty := by
  rw [cube_as_box, ← Homeomorph.preimage_interior, interior_pi_set finite_univ]
  simp_rw [interior_Ico]
  refine ⟨cubeCoords.symm (fun i => (cubeLo k (j i) + cubeHi k (j i)) / 2), ?_⟩
  simp only [mem_preimage, Homeomorph.apply_symm_apply, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
  intro i
  constructor <;> linarith [cubeLo_lt_hi k (j i)]

lemma cube_contains_interior (k : ℕ) (j : Fin 3 → ℤ) : interior (closure (cell k j)) ⊆ cell k j := by
  rw [cube_closure, ← Homeomorph.preimage_interior, interior_pi_set finite_univ]
  simp_rw [interior_Icc]
  intro x hx
  apply (cube_mem k j x).2
  exact fun i => ⟨(hx i trivial).1.le, (hx i trivial).2⟩

lemma cube_polyhedron (k : ℕ) (j : Fin 3 → ℤ) :
    ∃ (m : ℕ) (a : Fin m → E3) (b : Fin m → ℝ),
      closure (cell k j) = {x | ∀ t, ⟪a t, x⟫ ≤ b t} := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let normals : Fin 3 ⊕ Fin 3 → E3 :=
    Sum.elim (fun i => EuclideanSpace.single i (-1)) (fun i => EuclideanSpace.single i 1)
  let offsets : Fin 3 ⊕ Fin 3 → ℝ :=
    Sum.elim (fun i => -cubeLo k (j i)) (fun i => cubeHi k (j i))
  refine ⟨6, normals ∘ e.symm, offsets ∘ e.symm, ?_⟩
  rw [cube_closure]
  ext x
  change (∀ i ∈ (univ : Set (Fin 3)), x i ∈ Icc _ _) ↔ ∀ t, ⟪normals (e.symm t), x⟫ ≤ offsets (e.symm t)
  rw [← e.symm.surjective.forall (p := fun t => ⟪normals t, x⟫ ≤ offsets t)]
  simp [Sum.forall, normals, offsets, EuclideanSpace.inner_single_left, mem_Icc, forall_and]

lemma cube_distance (k : ℕ) (j : Fin 3 → ℤ) (x y : E3)
    (hx : x ∈ cell k j) (hy : y ∈ cell k j) : dist x y ≤ h k := by
  have hw : 0 < 1 / scale k := one_div_pos.mpr (scale_pos k)
  have hd (i : Fin 3) : dist (x i) (y i) ≤ 1 / scale k := by
    obtain ⟨xl, xu⟩ := (cube_mem k j x).1 hx i
    obtain ⟨yl, yu⟩ := (cube_mem k j y).1 hy i
    have hlen : cubeHi k (j i) - cubeLo k (j i) = 1 / scale k := by
      unfold cubeHi cubeLo
      ring
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨div_nonneg (by norm_num) (scale_pos k).le, ?_⟩
  calc
    ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _ : Fin 3, (1 / scale k) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hd i) _
    _ ≤ (h k) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, h, div_eq_mul_inv, one_mul]
      nlinarith [sq_nonneg (scale k)⁻¹]

lemma cube_locally_finite (k : ℕ) (x : E3) :
    ∃ r > 0, {C ∈ cells k | (C ∩ ball x r).Nonempty}.Finite := by
  refine ⟨1, zero_lt_one, ?_⟩
  let low (i : Fin 3) := ⌊scale k * (x i - 1)⌋
  let high (i : Fin 3) := ⌊scale k * (x i + 1)⌋
  have hf := Set.Finite.pi (fun i : Fin 3 => Set.finite_Icc (low i) (high i))
  apply (hf.image (cell k)).subset
  rintro C ⟨⟨j, rfl⟩, y, hy, hxy⟩
  refine ⟨j, ?_, rfl⟩
  change idx k y = j at hy
  subst j
  intro i _
  have hd := (PiLp.dist_apply_le y x i).trans_lt (mem_ball.mp hxy)
  rw [Real.dist_eq, abs_lt] at hd
  exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith : x i - 1 ≤ y i) (scale_pos k).le),
    Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith : y i ≤ x i + 1) (scale_pos k).le)⟩

lemma step (k : ℕ) : IsStepMedium (cells k) (medium k) (h k) := by
  refine ⟨?_, ?_, cube_locally_finite k, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hab (congrArg (cell k) ((show idx k x = a from hx).symm.trans hy))
  · apply eq_univ_of_forall
    intro x
    exact ⟨cell k (idx k x), ⟨idx k x, rfl⟩, rfl⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨cube_interior k j, fun x hx y hy => cube_distance k j x y hx hy,
      cube_polyhedron k j, cube_contains_interior k j, ?_⟩
    refine ⟨3 + Real.tanh ((j 0 : ℝ) / scale k) + (1/4:ℝ) * Real.tanh ((j 1 : ℝ) / scale k), ?_⟩
    intro x hx
    change idx k x = j at hx
    simp [medium, sample, hx]

lemma refines (k : ℕ) : ∀ C ∈ cells (k + 1), ∃ D ∈ cells k, C ⊆ D := by
  rintro _ ⟨j, rfl⟩
  let parent : Fin 3 → ℤ := fun i => j i / 2
  refine ⟨cell k parent, ⟨parent, rfl⟩, ?_⟩
  intro x hx
  change idx (k + 1) x = j at hx
  change idx k x = parent
  funext i
  change ⌊scale k * x i⌋ = j i / 2
  rw [← congrFun hx i]
  change ⌊scale k * x i⌋ = ⌊scale (k+1) * x i⌋ / 2
  have hs : scale k * x i = scale (k+1) * x i / 2 := by
    simp [scale, pow_succ]
    ring
  rw [hs]
  exact Int.floor_div_natCast _ 2

/-! ## Local refraction and non-grazing crossings -/

private lemma line_increment (y z s t : ℝ) :
    line y z t = line y z s + (t - s) • vec 1 0 0 := by
  ext i
  fin_cases i <;> simp [line, vec, PiLp.add_apply, PiLp.smul_apply]

private lemma axis_single : vec 1 0 0 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [vec]

private lemma centered_in_row (k : ℕ) (y : ℝ) :
    scale k * center k y ∈ Ioo (⌊scale k * y⌋ : ℝ) ((⌊scale k * y⌋ : ℝ) + 1) := by
  have hs := (scale_pos k).ne'
  have he : scale k * center k y = (⌊scale k * y⌋ : ℝ) + 1/2 := by
    unfold center
    field_simp
  rw [he]
  constructor <;> linarith

/-- One ball around a point on a row stays between prescribed transverse and axial planes. -/
private lemma ray_ball (k : ℕ) (y z s a b : ℝ) (hs : scale k * s ∈ Ioo a b) :
    ∃ r > 0, ∀ x ∈ ball (line (center k y) z s) r,
      scale k * x 0 ∈ Ioo a b ∧ ⌊scale k * x 1⌋ = ⌊scale k * y⌋ := by
  let V := (fun x : E3 => scale k * x 0) ⁻¹' Ioo a b ∩
    (fun x : E3 => scale k * x 1) ⁻¹' Ioo (⌊scale k * y⌋ : ℝ) ((⌊scale k * y⌋ : ℝ) + 1)
  have hc (i : Fin 3) : Continuous (fun x : E3 => scale k * x i) :=
    continuous_const.mul (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  have hv : IsOpen V := (isOpen_Ioo.preimage (hc 0)).inter (isOpen_Ioo.preimage (hc 1))
  obtain ⟨r, hr, hV⟩ := Metric.isOpen_iff.mp hv _ (show line (center k y) z s ∈ V from
    ⟨hs, centered_in_row k y⟩)
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨h0, h1⟩ := hV hx
  exact ⟨h0, Int.floor_eq_iff.mpr ⟨h1.1.le, h1.2⟩⟩

private noncomputable def rowIndexValue (k : ℕ) (i j : ℤ) : ℝ :=
  3 + Real.tanh ((i : ℝ) / scale k) + (1/4 : ℝ) * Real.tanh ((j : ℝ) / scale k)

private lemma medium_on_row (k : ℕ) (x : E3) (i j : ℤ)
    (hx : ⌊scale k * x 0⌋ = i) (hy : ⌊scale k * x 1⌋ = j) :
    medium k x = rowIndexValue k i j := by
  simp only [medium, rowIndexValue, sample, idx, hx, hy]

lemma snell (k : ℕ) (y z : ℝ) :
    IsSnellRay (medium k) 1 1 (line (center k y) (center k z)) := by
  classical
  let Y := center k y
  let Z := center k z
  let e := vec 1 0 0
  have he : ‖e‖ = 1 := by simp [e, axis_single]
  have hi (x : E3) : ⟪x, e⟫ = x 0 := by
    rw [real_inner_comm]
    simp [e, axis_single, EuclideanSpace.inner_single_left]
  have hee : (1 : ℝ) ≤ ⟪e, e⟫ := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  let J := Finset.Ioo (0 : ℤ) (2^k)
  let S := J.image (fun j : ℤ => (j : ℝ) / scale k)
  have hscale : ((2 ^ k : ℤ) : ℝ) = scale k := by simp [scale]
  have hp := scale_pos k
  refine ⟨(continuous_iff_continuousAt.mpr (fun s => (line_hasDerivAt Y Z s).continuousAt)).continuousOn,
    S, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hj0, hj1⟩ := Finset.mem_Ioo.mp hj
    exact ⟨div_pos (by exact_mod_cast hj0) hp, (div_lt_one hp).mpr (hscale ▸ (by exact_mod_cast hj1))⟩
  · intro s hs hsS
    let j := ⌊scale k * s⌋
    have hfloor := Int.floor_le (scale k * s)
    have hstrict : (j : ℝ) < scale k * s := by
      apply lt_of_le_of_ne hfloor
      intro heq
      apply hsS
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩
      · exact_mod_cast (heq ▸ mul_pos hp hs.1 : (0 : ℝ) < j)
      · have hlt : (j : ℝ) < ((2 ^ k : ℤ) : ℝ) := by
          rw [heq, hscale]
          simpa using mul_lt_mul_of_pos_left hs.2 hp
        exact_mod_cast hlt
      · exact (div_eq_iff hp.ne').mpr (heq.trans (mul_comm _ _))
    obtain ⟨r, hr, hb⟩ := ray_ball k y Z s j (j+1) ⟨hstrict, Int.lt_floor_add_one _⟩
    refine ⟨e, he, r, hr, fun t _ => line_increment Y Z s t, fun x hx => ?_⟩
    have hrow (w : E3) (hw : w ∈ ball (line Y Z s) r) :
        medium k w = rowIndexValue k j ⌊scale k * y⌋ := by
      obtain ⟨h0, h1⟩ := hb w hw
      exact medium_on_row k w _ _ (Int.floor_eq_iff.mpr ⟨h0.1.le, h0.2⟩) h1
    exact (hrow x hx).trans (hrow _ (mem_ball_self hr)).symm
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    let t := (j : ℝ) / scale k
    have ht : scale k * t = j := by dsimp [t]; field_simp
    have hinterval : scale k * t ∈ Ioo ((j : ℝ)-1) ((j : ℝ)+1) := by
      rw [ht]
      constructor <;> linarith
    obtain ⟨r, hr, hb⟩ := ray_ball k y Z t _ _ hinterval
    refine ⟨e, e, e, rowIndexValue k (j-1) ⌊scale k * y⌋,
      rowIndexValue k j ⌊scale k * y⌋, r, he, he, he, hr,
      fun σ _ => line_increment Y Z t σ, fun σ _ => line_increment Y Z t σ, ?_, ?_,
      hee, hee, ⟨_, (sub_smul _ _ _).symm⟩⟩
    · intro x hx hneg
      obtain ⟨h0, h1⟩ := hb x hx
      apply medium_on_row k x _ _ _ h1
      rw [Int.floor_eq_iff]
      rw [hi, PiLp.sub_apply] at hneg
      change x 0 - t < 0 at hneg
      have hlt : scale k * x 0 < j := ht ▸ mul_lt_mul_of_pos_left (sub_neg.mp hneg) hp
      push_cast
      constructor <;> linarith [h0.1]
    · intro x hx hpos
      obtain ⟨h0, h1⟩ := hb x hx
      apply medium_on_row k x _ _ _ h1
      rw [Int.floor_eq_iff]
      rw [hi, PiLp.sub_apply] at hpos
      change 0 < x 0 - t at hpos
      have hgt : (j : ℝ) < scale k * x 0 := ht ▸ mul_lt_mul_of_pos_left (sub_pos.mp hpos) hp
      exact ⟨hgt.le, h0.2⟩

/-! ## Uniform limits of parallel rows and the caustic-free family -/

noncomputable def familyEquiv : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] E3 :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

lemma family_apply (s : ℝ) (u : Fin 2 → ℝ) : familyEquiv (s,u) = line (u 0) (u 1) s := by
  ext i
  fin_cases i <;> rfl

lemma center_lim (v : ℝ) : Tendsto (fun k => center k v) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.1 width_zero).2 ε hε] with k hk
  apply lt_of_le_of_lt _ hk
  rw [Real.dist_eq, abs_le]
  have h₁ := Int.floor_le (scale k * v)
  have h₂ := Int.lt_floor_add_one (scale k * v)
  have hp := scale_pos k
  constructor <;> unfold center <;> field_simp [hp] <;> nlinarith

lemma row_lim (y z : ℝ) : TendstoUniformlyOn
    (fun k => line (center k y) (center k z)) (line y z) atTop (Icc 0 1) := by
  have hv : Tendsto (fun k => ![center k y, center k z]) atTop (𝓝 ![y,z]) := by
    apply tendsto_pi_nhds.2
    intro i
    fin_cases i
    · exact center_lim y
    · exact center_lim z
  have hvec := (familyEquiv.continuous.tendsto ((0 : ℝ), ![y,z])).comp
    ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hv)
  have hline : Tendsto (fun k => line (center k y) (center k z) 0) atTop (𝓝 (line y z 0)) := by
    simpa only [Function.comp_def, family_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      using hvec
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hline) ε hε] with k hk s _
  rw [line_affine y z s, line_affine (center k y) (center k z) s, dist_add_right, dist_comm]
  exact hk

lemma caustic (hsnell : ∀ (k : ℕ) (y z : ℝ),
    IsSnellRay (medium k) 1 1 (line (center k y) (center k z))) :
    IsCausticFree medium 1 1 (line 0 0) := by
  refine ⟨1, fun s u => familyEquiv (s,u), one_pos, fun s _ => family_apply s 0,
    familyEquiv.contDiff.contDiffOn, fun s _ => ⟨familyEquiv, familyEquiv.hasFDerivAt⟩, ?_⟩
  intro u _
  refine ⟨_, fun k => hsnell k (u 0) (u 1), ?_⟩
  simpa only [family_apply] using row_lim (u 0) (u 1)

lemma line_regular : ContDiffOn ℝ 2 (line 0 0) (Ioo 0 1) := by
  rw [show line 0 0 = (fun t : ℝ => line 0 0 0 + t • vec 1 0 0) from funext (line_affine 0 0)]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

lemma line_unit (s : ℝ) : ‖deriv (line 0 0) s‖ = 1 := by
  rw [line_deriv, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  norm_num [vec, Matrix.cons_val_fin_one]
  rfl

lemma mesh_zero : Tendsto h atTop (𝓝 0) := by
  change Tendsto (fun k => 3 / scale k) atTop (𝓝 0)
  simpa [div_eq_mul_inv] using width_zero.const_mul 3

/-! ## Uniform approximation, transversality, and failure of the ray equation -/

lemma tanh_quotient : Real.sinh / Real.cosh = Real.tanh := funext fun x => (Real.tanh_eq_sinh_div_cosh (x := x)).symm

lemma tanh_derivative (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  simpa [tanh_quotient, ← sq, Real.cosh_sq_sub_sinh_sq] using
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'

lemma tanh_lipschitz : LipschitzWith 1 Real.tanh := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (tanh_derivative x).differentiableAt)
  intro x
  change ‖deriv Real.tanh x‖ ≤ (1 : ℝ)
  rw [(tanh_derivative x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (by nlinarith [Real.cosh_sq x, sq_nonneg (Real.sinh x)])

lemma index_smooth : ContDiff ℝ ∞ index := by
  have ht : ContDiff ℝ ∞ Real.tanh := by
    simpa [tanh_quotient] using
      (Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne')
  exact (contDiff_const.add (ht.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).add
    (contDiff_const.mul (ht.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff))

lemma index_pos (x : E3) : 0 < index x := by
  unfold index
  linarith [Real.neg_one_lt_tanh (x 0), Real.neg_one_lt_tanh (x 1)]

lemma medium_pos (k : ℕ) (x : E3) : 0 < medium k x := by
  unfold medium
  linarith [Real.neg_one_lt_tanh (sample k x 0), Real.neg_one_lt_tanh (sample k x 1)]

lemma index_bounded : ∃ C, ∀ x, index x ≤ C := by
  refine ⟨17 / 4, fun x => ?_⟩
  unfold index
  linarith [Real.tanh_lt_one (x 0), Real.tanh_lt_one (x 1)]

lemma sample_close (k : ℕ) (x : E3) (i : Fin 3) : dist (x i) (sample k x i) ≤ 1 / scale k := by
  have hl := Int.floor_le (scale k * x i)
  have hu := Int.lt_floor_add_one (scale k * x i)
  have hs := scale_pos k
  rw [Real.dist_eq, sample, idx, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by linarith)))]
  apply (le_div_iff₀ hs).mpr
  rw [sub_mul, div_mul_cancel₀ _ hs.ne']
  linarith

lemma medium_uniform : TendstoUniformly medium index atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 width_zero).2 (ε / 2) (by linarith)] with k hk x
  have hd (i : Fin 3) : |Real.tanh (x i) - Real.tanh (sample k x i)| ≤ 1 / scale k := by
    simpa [Real.dist_eq] using (tanh_lipschitz.dist_le_mul (x i) (sample k x i)).trans
      (by simpa using sample_close k x i : (1 : ℝ) * dist (x i) (sample k x i) ≤ 1 / scale k)
  rw [Real.dist_eq, abs_lt]
  have h0 := abs_le.mp (hd 0)
  have h1 := abs_le.mp (hd 1)
  unfold index medium
  constructor <;> linarith

noncomputable def indexDerivative (x : E3) : StrongDual ℝ E3 :=
  (1 / Real.cosh (x 0) ^ 2) • EuclideanSpace.proj 0 +
    (1 / 4 : ℝ) • ((1 / Real.cosh (x 1) ^ 2) • EuclideanSpace.proj 1)

lemma index_hasFDerivAt (x : E3) : HasFDerivAt index (indexDerivative x) x := by
  have hd (i : Fin 3) := (tanh_derivative (x i)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact ((hd 0).const_add 3).add ((hd 1).const_mul (1/4 : ℝ))

lemma index_gradient (x v : E3) : ⟪gradient index x, v⟫ = indexDerivative x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, (index_hasFDerivAt x).fderiv]

lemma transverse (s : ℝ) (_ : s ∈ Ioo (0:ℝ) 1) :
    ⟪gradient index (line 0 0 s), deriv (line 0 0) s⟫ ≠ 0 := by
  rw [line_deriv, index_gradient]
  simp [indexDerivative, vec, line, (Real.cosh_pos s).ne']

lemma contradict_equation : ¬ (∀ s ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun σ => index (line 0 0 σ) • deriv (line 0 0) σ)
      (gradient index (line 0 0 s)) s) := by
  intro hyp
  obtain h := hyp (1/2) ⟨by norm_num, by norm_num⟩
  simp only [line_deriv] at h
  have hd := (index_hasFDerivAt (line 0 0 (1/2))).comp_hasDerivAt (1/2) (line_hasDerivAt 0 0 (1/2))
  have eq := congrArg (fun v : E3 => ⟪v, vec 0 1 0⟫) (h.unique (hd.smul_const (vec 1 0 0)))
  rw [index_gradient, real_inner_smul_left] at eq
  norm_num [indexDerivative, line, vec, PiLp.inner_apply, Fin.sum_univ_three] at eq
  change 1 / 4 = (Real.cosh (1 / 2) ^ 2)⁻¹ * (0 * 0) at eq
  norm_num at eq

end SnellGrid

open SnellGrid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500956.main) := by
  intro claim
  exact contradict_equation
    (claim index index_smooth index_pos index_bounded cells medium h step medium_pos refines
      mesh_zero medium_uniform 1 1 (fun k => line (center k 0) (center k 0)) (line 0 0)
      one_pos one_pos (fun k => snell k 0 0) (row_lim 0 0) (caustic snell)
      line_regular (fun s _ => line_unit s) transverse)
