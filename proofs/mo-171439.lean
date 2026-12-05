import OMAStatements.S_mo_171439

/-!
# mo-171439: a light inside a polyhedron sees part of four faces (Q1) and of six edges (Q2)

Q1 (namespace `Rays`). Every ray from the light `X` leaves the bounded component of the complement, so it has a first hit
on the surface, and that point is seen from `X`. Directions towards a planar face lie in a closed cap strictly inside a
half-space (light off the face's plane) or in a great circle (light on the plane). If at most three faces had a seen part of
positive area, three caps would leave an open set of directions uncovered; a pinhole camera at `X` looking at a small
square of that set would see only seen points of flat faces (a line on the screen) or of faces whose seen part has zero
area (a Lipschitz image of a null set), so the square would be null, a contradiction.

Q2 (namespaces `SphereGeometry`, `Q2Rays`, `Q2`). The directions from `X` form the sphere `S2`. Label a direction by the
face holding its first hit; off finitely many great circles (the planes through `X` and the edges, circles through the
edge ends and a few more) the label is locally constant and each label class lies in a cap inside an open hemisphere.
The arcs of the arrangement that separate two labels form a geodesic drawing on the sphere in which no vertex has degree
one and every face lies in a cap. Without any Jordan curve theorem (separation by a half-area invariant, a sum of
arguments of `1 + y⬝a + a⬝b + b⬝y + i det[y, a, b]` that telescopes through quaternions), Euler's bound and three convex
corners per face give `6 + Σ passes ≤ E` for such drawings. Every separating arc is carried by an edge seen in positive
length; at most one carrier passes straight through a vertex (the two-faces condition: the nearer edge would have a
face hiding the farther one), so counting free arc ends gives twelve of them. An edge with at most two free ends counts
once; an edge with three or more is seen in two separate pieces, and then the points of its circle where separating arcs
leave the circle, together with the edges in its plane, give six edges (each closed half-circle holds such a point, and
every free end of the edge is one, unless it is a common end with the next carrier). The theorem (six edges) is
Tóth, Urrutia and Viglietta's (Graphs and Combinatorics 39, 2023, Theorem 2); this route through the spherical drawing
and corner counting, and all the Lean code, are new.
-/

-- lean-lib/Q2lib.lean: 404 of 433 declarations (tools/amalgamate.py)
section
open Matrix Set Filter Topology Complex
namespace SphereGeometry
/-- Vectors of `ℝ³`. -/
abbrev V3 := Fin 3 → ℝ
/-- The unit sphere. -/
def S2 : Set V3 := {x | x ⬝ᵥ x = 1}
/-- Normalisation to the unit sphere. -/
noncomputable def nrm (v : V3) : V3 := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
/-- The minor great-circle arc from `a` to `b`. -/
def sarc (a b : V3) : Set V3 :=
  {x | x ∈ S2 ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), x = c • ((1 - t) • a + t • b)}
/-- The determinant `det [y, a, b]`. -/
def det3 (y a b : V3) : ℝ := y ⬝ᵥ (a ⨯₃ b)
/-- A complex number whose argument is half the signed area of the spherical triangle `y a b`. -/
def zt (y a b : V3) : ℂ := ⟨1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y, det3 y a b⟩
/-- The sum of these half areas over a list of arcs. -/
noncomputable def areaSum (E : List (V3 × V3)) (y : V3) : ℝ := (E.map fun e => arg (zt y e.1 e.2)).sum
/-- The arcs of the closed polygon through the points of `l`, in order and closing up. -/
def cycEdges (l : List V3) : List (V3 × V3) := l.zip (l.rotate 1)
/-- The union of the arcs of a list. -/
def arcUnion (E : List (V3 × V3)) : Set V3 := ⋃ e ∈ E, sarc e.1 e.2
theorem nrm_mem_S2 {v : V3} (hv : v ≠ 0) : nrm v ∈ S2 := by
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  have hs : Real.sqrt (v ⬝ᵥ v) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  change ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1
  rw [smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp
  nlinarith [Real.sq_sqrt hn]
theorem isClosed_sarc {a b : V3} (hab : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ 0) :
    IsClosed (sarc a b) := by
  let w : ℝ → V3 := fun t => (1 - t) • a + t • b
  have hw : Continuous w := by
    dsimp [w]
    fun_prop
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t ⬝ᵥ w t := by
    intro t ht
    have hnonneg : 0 ≤ w t ⬝ᵥ w t :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (w t i)
    exact lt_of_le_of_ne hnonneg (fun h => hab t ht (dotProduct_self_eq_zero.mp h.symm))
  have hc : ContinuousOn (fun t => nrm (w t)) (Icc (0 : ℝ) 1) := by
    unfold nrm
    exact ((hw.dotProduct hw).sqrt.continuousOn.inv₀
      (fun t ht => ne_of_gt (Real.sqrt_pos.2 (hpos t ht)))).smul hw.continuousOn
  have heq : sarc a b = (fun t => nrm (w t)) '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨hx, t, ht, c, hc, hxc⟩
      refine ⟨t, ht, ?_⟩
      have hu : (c • w t) ⬝ᵥ (c • w t) = 1 := by
        change x ⬝ᵥ x = 1 at hx
        simpa only [hxc] using hx
      have hu' : c ^ 2 * (w t ⬝ᵥ w t) = 1 := by
        simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc] using hu
      have hs : 0 < Real.sqrt (w t ⬝ᵥ w t) := Real.sqrt_pos.2 (hpos t ht)
      have hp : c * Real.sqrt (w t ⬝ᵥ w t) = 1 := by
        have h := congrArg Real.sqrt hu'
        simpa only [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_one] using h
      have hci : c = (Real.sqrt (w t ⬝ᵥ w t))⁻¹ := by
        apply mul_right_cancel₀ hs.ne'
        rw [inv_mul_cancel₀ hs.ne']
        exact hp
      rw [hxc]
      change (Real.sqrt (w t ⬝ᵥ w t))⁻¹ • w t = c • w t
      rw [hci]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨nrm_mem_S2 (hab t ht), t, ht, (Real.sqrt (w t ⬝ᵥ w t))⁻¹, ?_, rfl⟩
      exact inv_pos.2 (Real.sqrt_pos.2 (hpos t ht))
  rw [heq]
  exact (isCompact_Icc.image_of_continuousOn hc).isClosed
namespace CodexW23432
lemma norm_nonneg (v : V3) : 0 ≤ v ⬝ᵥ v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
lemma coeff_nonpos {p u v : ℝ} (hp : p < 1) (hs : u + v ≤ -1)
    (hn : u ^ 2 + v ^ 2 + 2 * u * v * p = 1) : u ≤ 0 := by
  by_contra h
  have hu : 0 < u := lt_of_not_ge h
  have hv : v < 0 := by linarith
  have huv : u * v < 0 := mul_neg_of_pos_of_neg hu hv
  have hh : 0 < (u * v) * (p - 1) := mul_pos_of_neg_of_neg huv (by linarith)
  have hs' : 1 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u + v + 1)]
  nlinarith
lemma plane_repr {y a b : V3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hi : y ⬝ᵥ (a ⨯₃ b) = 0) (hd : 1 - (a ⬝ᵥ b) ^ 2 ≠ 0) :
    y = ((y ⬝ᵥ a - (a ⬝ᵥ b) * (y ⬝ᵥ b)) / (1 - (a ⬝ᵥ b) ^ 2)) • a +
      ((y ⬝ᵥ b - (a ⬝ᵥ b) * (y ⬝ᵥ a)) / (1 - (a ⬝ᵥ b) ^ 2)) • b := by
  have hn : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 - (a ⬝ᵥ b) ^ 2 := by
    rw [cross_dot_cross, ha, hb, dotProduct_comm b a]
    ring
  have h := cross_cross_eq_smul_sub_smul' (a ⨯₃ b) y (a ⨯₃ b)
  rw [hn, hi, zero_smul, sub_zero, cross_cross_eq_smul_sub_smul' y a b] at h
  rw [map_sub, map_smul, map_smul, cross_cross_eq_smul_sub_smul,
    cross_cross_eq_smul_sub_smul, ha, hb, dotProduct_comm b a,
    dotProduct_comm a y] at h
  ext i
  have hh := congrFun h i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hh
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  nlinarith [hh]
end CodexW23432
/-- `zt y a b` is off the closed negative real axis unless `-y` lies on the arc from `a` to `b`. -/
theorem zt_mem_slitPlane {y a b : V3} (hy : y ∈ S2) (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    (hny : -y ∉ sarc a b) : zt y a b ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  change (1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y ≤ 0) ∧ det3 y a b = 0 at h
  have hr : 1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y ≤ 0 := h.1
  have hi : y ⬝ᵥ (a ⨯₃ b) = 0 := h.2
  change y ⬝ᵥ y = 1 at hy
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have hba : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  have hya : a ⬝ᵥ y = y ⬝ᵥ a := dotProduct_comm _ _
  have hyb : b ⬝ᵥ y = y ⬝ᵥ b := dotProduct_comm _ _
  have hsum : 0 < (a + b) ⬝ᵥ (a + b) :=
    lt_of_le_of_ne (CodexW23432.norm_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hab))
  have hdiff := CodexW23432.norm_nonneg (a - b)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, ha, hb, hba] at hsum hdiff
  have hp : -1 < a ⬝ᵥ b := by linarith
  have hp' : a ⬝ᵥ b ≤ 1 := by linarith
  apply hny
  have hneg : -y ∈ S2 := by simp [S2, neg_dotProduct, dotProduct_neg, hy]
  by_cases he : a ⬝ᵥ b = 1
  · have heq : a = b := by
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      simp [sub_dotProduct, dotProduct_sub, ha, hb, hba, he]
    subst b
    have hay : a + y = 0 := by
      apply dotProduct_self_eq_zero.mp
      have hh := CodexW23432.norm_nonneg (a + y)
      simp only [add_dotProduct, dotProduct_add, ha, hy, hya] at hh ⊢
      rw [ha, hya] at hr
      linarith
    have hyeq : -y = a := (eq_neg_of_add_eq_zero_left hay).symm
    exact ⟨hneg, 0, ⟨le_rfl, zero_le_one⟩, 1, zero_lt_one, by simpa using hyeq⟩
  · have hplt : a ⬝ᵥ b < 1 := lt_of_le_of_ne hp' he
    have hdpos : 0 < 1 - (a ⬝ᵥ b) ^ 2 := by nlinarith
    let u := (y ⬝ᵥ a - (a ⬝ᵥ b) * (y ⬝ᵥ b)) / (1 - (a ⬝ᵥ b) ^ 2)
    let v := (y ⬝ᵥ b - (a ⬝ᵥ b) * (y ⬝ᵥ a)) / (1 - (a ⬝ᵥ b) ^ 2)
    have hyrep : y = u • a + v • b := CodexW23432.plane_repr ha hb hi (ne_of_gt hdpos)
    have hnorm : u ^ 2 + v ^ 2 + 2 * u * v * (a ⬝ᵥ b) = 1 := by
      rw [hyrep] at hy
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        ha, hb, hba, smul_eq_mul] at hy
      nlinarith [hy]
    have hreal : (1 + a ⬝ᵥ b) * (1 + u + v) ≤ 0 := by
      rw [hyrep] at hr
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        ha, hb, hba, smul_eq_mul] at hr
      nlinarith [hr]
    have hs : u + v ≤ -1 := by
      by_contra hh
      have ht : 0 < (1 + a ⬝ᵥ b) * (1 + u + v) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hu : u ≤ 0 := CodexW23432.coeff_nonpos hplt hs hnorm
    have hv : v ≤ 0 := CodexW23432.coeff_nonpos (u := v) (v := u) hplt (by linarith) (by nlinarith [hnorm])
    have hc : 0 < -(u + v) := by linarith
    refine ⟨hneg, v / (u + v), ⟨?_, ?_⟩, -(u + v), hc, ?_⟩
    · exact div_nonneg_of_nonpos hv (by linarith)
    · apply (div_le_iff_of_neg (by linarith : u + v < 0)).2
      linarith
    · rw [hyrep]
      ext i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have huv : u + v ≠ 0 := by linarith
      field_simp [huv]
      <;> ring
theorem continuousOn_areaSum (E : List (V3 × V3)) :
    ContinuousOn (areaSum E) {y | ∀ e ∈ E, zt y e.1 e.2 ∈ slitPlane} := by
  have hz : ∀ a b : V3, Continuous (fun y => zt y a b) := by
    intro a b
    change Continuous (fun y => Complex.equivRealProdCLM.symm
      (1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y, det3 y a b))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    unfold det3 dotProduct
    fun_prop
  have h : ∀ (L : List (V3 × V3)) (y : V3),
      (∀ e ∈ L, zt y e.1 e.2 ∈ slitPlane) → ContinuousAt (areaSum L) y := by
    intro L
    induction L with
    | nil =>
        intro y hy
        change ContinuousAt (fun _ : V3 => (0 : ℝ)) y
        exact continuousAt_const
    | cons e L ih =>
        intro y hy
        have he : ContinuousAt (fun w => arg (zt w e.1 e.2)) y :=
          (Complex.continuousAt_arg (hy e List.mem_cons_self)).comp
            (f := fun w : V3 => zt w e.1 e.2) (hz e.1 e.2).continuousAt
        change ContinuousAt (fun w => arg (zt w e.1 e.2) + areaSum L w) y
        exact he.add (ih y (fun f hf => hy f (List.mem_cons_of_mem e hf)))
  intro y hy
  exact (h E y hy).continuousWithinAt
namespace CodexW68991
def Q (a b : V3) : Quaternion ℝ :=
  ⟨1 + a ⬝ᵥ b, (a ⨯₃ b) 0, (a ⨯₃ b) 1, (a ⨯₃ b) 2⟩
def J (y : V3) (z : ℂ) : Quaternion ℝ :=
  ⟨z.re, z.im * y 0, z.im * y 1, z.im * y 2⟩
def out (a : V3) (q : Quaternion ℝ) : ℂ :=
  ⟨q.re, q.imI * a 0 + q.imJ * a 1 + q.imK * a 2⟩
theorem unit_coords {a : V3} (ha : a ∈ S2) :
    a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := by
  simpa [S2, dotProduct, Fin.sum_univ_succ, add_assoc] using ha
theorem J_mul {y : V3} (hy : y ∈ S2) (z w : ℂ) :
    J y (z * w) = J y z * J y w := by
  have h := unit_coords hy
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [J, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Complex.mul_re, Complex.mul_im]
  · linear_combination z.im * w.im * h
  all_goals ring
theorem out_J {a : V3} (ha : a ∈ S2) (z : ℂ) : out a (J a z) = z := by
  have h := unit_coords ha
  apply Complex.ext
  · rfl
  · dsimp [out, J]
    linear_combination z.im * h
theorem out_smul (a : V3) (r : ℝ) (q : Quaternion ℝ) :
    out a (r • q) = (r : ℂ) * out a q := by
  apply Complex.ext <;> simp [out, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul] <;> ring
theorem move {y a : V3} (hy : y ∈ S2) (ha : a ∈ S2) (z : ℂ) :
    Q y a * J y z = J a z * Q y a := by
  have hy := unit_coords hy
  have ha := unit_coords ha
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [Q, J, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, dotProduct, Fin.sum_univ_succ, cross_apply]
  · ring
  · linear_combination z.im * a 0 * hy - z.im * y 0 * ha
  · linear_combination z.im * a 1 * hy - z.im * y 1 * ha
  · linear_combination z.im * a 2 * hy - z.im * y 2 * ha
theorem edge {y a b : V3} (hy : y ∈ S2) (ha : a ∈ S2) (hb : b ∈ S2) :
    (1 + y ⬝ᵥ b) • (Q a b * Q y a) = Q y b * J y (zt y a b) := by
  have ha := unit_coords ha
  have hy := unit_coords hy
  have hb := unit_coords hb
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [Q, J, zt, det3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, dotProduct, Fin.sum_univ_succ, cross_apply]
  · linear_combination
      ((y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2)) * ha
  · linear_combination
      ((1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (y 1 * b 2 - y 2 * b 1)) * ha +
      (-b 0 * (y 0 * (a 1 * b 2 - a 2 * b 1) +
        y 1 * (a 2 * b 0 - a 0 * b 2) + y 2 * (a 0 * b 1 - a 1 * b 0)) -
        (a 1 * b 2 - a 2 * b 1)) * hy +
      (a 1 * y 2 - a 2 * y 1) * hb
  · linear_combination
      ((1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (y 2 * b 0 - y 0 * b 2)) * ha +
      (-b 1 * (y 0 * (a 1 * b 2 - a 2 * b 1) +
        y 1 * (a 2 * b 0 - a 0 * b 2) + y 2 * (a 0 * b 1 - a 1 * b 0)) -
        (a 2 * b 0 - a 0 * b 2)) * hy +
      (a 2 * y 0 - a 0 * y 2) * hb
  · linear_combination
      ((1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (y 0 * b 1 - y 1 * b 0)) * ha +
      (-b 2 * (y 0 * (a 1 * b 2 - a 2 * b 1) +
        y 1 * (a 2 * b 0 - a 0 * b 2) + y 2 * (a 0 * b 1 - a 1 * b 0)) -
        (a 0 * b 1 - a 1 * b 0)) * hy +
      (a 0 * y 1 - a 1 * y 0) * hb
theorem pos {y a b : V3} (hy : y ∈ S2) (ha : a ∈ S2)
    (hz : zt y a b ≠ 0) : 0 < 1 + y ⬝ᵥ a := by
  have hy' : y ⬝ᵥ y = 1 := hy
  have ha' : a ⬝ᵥ a = 1 := ha
  have he : (y + a) ⬝ᵥ (y + a) = 2 * (1 + y ⬝ᵥ a) := by
    simp only [add_dotProduct, dotProduct_add, hy', ha', dotProduct_comm a y]
    ring
  have hn : 0 ≤ (y + a) ⬝ᵥ (y + a) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hn' : 0 ≤ 1 + y ⬝ᵥ a := by linarith
  apply lt_of_le_of_ne hn'
  intro h
  have hv : y + a = 0 := dotProduct_self_eq_zero.mp (by rw [he, ← h]; ring)
  have hv' : y = -a := eq_neg_of_add_eq_zero_left hv
  apply hz
  subst y
  apply Complex.ext <;>
    simp [zt, det3, neg_dotProduct, dotProduct_neg, ha', dotProduct_comm b a,
      dot_self_cross]
def path (a b : V3) : List V3 → List (V3 × V3)
  | [] => [(a, b)]
  | c :: l => (a, c) :: path c b l
noncomputable def W (E : List (V3 × V3)) : Quaternion ℝ :=
  (E.reverse.map fun e => Q e.1 e.2).prod
def P (E : List (V3 × V3)) (y : V3) : ℂ :=
  (E.map fun e => zt y e.1 e.2).prod
def R (E : List (V3 × V3)) (y : V3) : ℝ :=
  (E.map fun e => 1 + y ⬝ᵥ e.2).prod
theorem path_zip (a b : V3) (l : List V3) :
    path a b l = (a :: l).zip (l ++ [b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [path, ih]
theorem path_cyc (a : V3) (l : List V3) : path a a l = cycEdges (a :: l) := by
  rw [path_zip]
  simp [cycEdges, List.rotate_eq_drop_append_take]
theorem W_cons (e : V3 × V3) (E : List (V3 × V3)) :
    W (e :: E) = W E * Q e.1 e.2 := by
  simp [W, List.reverse_cons, List.map_append, List.prod_append]
theorem transport (y a b : V3) (l : List V3) (hy : y ∈ S2)
    (ha : a ∈ S2) (hb : b ∈ S2) (hl : ∀ c ∈ l, c ∈ S2) :
    R (path a b l) y • (W (path a b l) * Q y a) =
      Q y b * J y (P (path a b l) y) := by
  induction l generalizing a with
  | nil => simpa [path, R, W, P] using edge hy ha hb
  | cons c l ih =>
    have hc := hl c (by simp)
    have hi := ih c hc (fun d hd => hl d (by simp [hd]))
    let E := path c b l
    simp only [path, W_cons]
    change ((1 + y ⬝ᵥ c) * R E y) • ((W E * Q a c) * Q y a) =
      Q y b * J y (zt y a c * P E y)
    calc
      _ = R E y • (W E * ((1 + y ⬝ᵥ c) • (Q a c * Q y a))) := by
        simp only [mul_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        rw [smul_comm]
      _ = R E y • (W E * (Q y c * J y (zt y a c))) := by rw [edge hy ha hc]
      _ = (R E y • (W E * Q y c)) * J y (zt y a c) := by
        rw [← mul_assoc, smul_mul_assoc]
      _ = (Q y b * J y (P E y)) * J y (zt y a c) := by rw [hi]
      _ = Q y b * J y (zt y a c * P E y) := by
        rw [mul_assoc, ← J_mul hy, mul_comm (P E y)]
theorem path_units (a b : V3) (l : List V3) (ha : a ∈ S2) (hb : b ∈ S2)
    (hl : ∀ c ∈ l, c ∈ S2) : ∀ e ∈ path a b l, e.1 ∈ S2 ∧ e.2 ∈ S2 := by
  induction l generalizing a with
  | nil => simpa [path] using And.intro ha hb
  | cons c l ih =>
    intro e he
    simp only [path, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨ha, hl c (by simp)⟩
    · exact ih c (hl c (by simp)) (fun d hd => hl d (by simp [hd])) e he
theorem swap (y a b : V3) : zt y b a = star (zt y a b) := by
  apply Complex.ext
  · simp [zt, dotProduct_comm]
    ring
  · simp [zt, det3, dotProduct, Fin.sum_univ_succ, cross_apply]
    ring
theorem R_pos (E : List (V3 × V3)) {y : V3} (hy : y ∈ S2)
    (hu : ∀ e ∈ E, e.1 ∈ S2 ∧ e.2 ∈ S2)
    (hz : ∀ e ∈ E, zt y e.1 e.2 ≠ 0) : 0 < R E y := by
  apply List.prod_pos
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  apply pos hy (hu e he).2
  rw [swap]
  exact star_ne_zero.mpr (hz e he)
theorem arg_sum (E : List (V3 × V3)) (y : V3)
    (hz : ∀ e ∈ E, zt y e.1 e.2 ≠ 0) :
    (areaSum E y : Real.Angle) = (arg (P E y) : Real.Angle) := by
  induction E with
  | nil => simp [areaSum, P]
  | cons e E ih =>
    have he := hz e (by simp)
    have ht : ∀ f ∈ E, zt y f.1 f.2 ≠ 0 := fun f hf => hz f (by simp [hf])
    have hp : P E y ≠ 0 := by
      apply List.prod_ne_zero
      intro h
      obtain ⟨f, hf, hfz⟩ := List.mem_map.mp h
      exact ht f hf hfz
    change ((arg (zt y e.1 e.2) + areaSum E y : ℝ) : Real.Angle) =
      (arg (zt y e.1 e.2 * P E y) : Real.Angle)
    rw [Real.Angle.coe_add, Complex.arg_mul_coe_angle he hp, ih ht]
end CodexW68991
/-- For a closed polygon of unit vectors, all values of `areaSum` lie in one coset of `2πℤ`. -/
theorem areaSum_mem {l : List V3} (hl : ∀ p ∈ l, p ∈ S2) :
    ∃ κ : ℝ, ∀ y ∈ S2, (∀ e ∈ cycEdges l, zt y e.1 e.2 ≠ 0) →
      ∃ n : ℤ, areaSum (cycEdges l) y = κ + 2 * Real.pi * n := by
  cases l with
  | nil =>
    refine ⟨0, ?_⟩
    intro y hy hz
    exact ⟨0, by simp [cycEdges, areaSum]⟩
  | cons a l =>
    have ha : a ∈ S2 := hl a (by simp)
    have ht : ∀ c ∈ l, c ∈ S2 := fun c hc => hl c (by simp [hc])
    let E := CodexW68991.path a a l
    refine ⟨arg (CodexW68991.out a (CodexW68991.W E)), ?_⟩
    intro y hy hz
    rw [← CodexW68991.path_cyc] at hz ⊢
    change (∀ e ∈ E, zt y e.1 e.2 ≠ 0) at hz
    have hu := CodexW68991.path_units a a l ha ha ht
    have hr := CodexW68991.R_pos E hy hu hz
    have hq : CodexW68991.Q y a ≠ 0 := by
      have he : ∃ b, (a, b) ∈ E := by
        cases l with
        | nil => exact ⟨a, by simp [E, CodexW68991.path]⟩
        | cons b l => exact ⟨b, by simp [E, CodexW68991.path]⟩
      obtain ⟨b, hb⟩ := he
      have hp := CodexW68991.pos hy ha (hz (a, b) hb)
      intro h
      have h' := congrArg (fun q : Quaternion ℝ => q.re) h
      change 1 + y ⬝ᵥ a = 0 at h'
      linarith
    have hh : CodexW68991.R E y • CodexW68991.W E =
        CodexW68991.J a (CodexW68991.P E y) := by
      apply mul_right_cancel₀ hq
      rw [smul_mul_assoc]
      exact (CodexW68991.transport y a a l hy ha ha ht).trans
        (CodexW68991.move hy ha _)
    have hp : CodexW68991.P E y =
        (CodexW68991.R E y : ℂ) * CodexW68991.out a (CodexW68991.W E) := by
      have ho := congrArg (CodexW68991.out a) hh
      rw [CodexW68991.out_smul, CodexW68991.out_J ha] at ho
      exact ho.symm
    have hang := CodexW68991.arg_sum E y hz
    rw [hp, Complex.arg_real_mul _ hr] at hang
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
    exact ⟨n, by linarith⟩
/-- The invariant `x ↦ areaSum (cycEdges l) (-x)` is constant on preconnected sets missing the polygon. -/
theorem areaSum_eq_of_isPreconnected {l : List V3} (hl : ∀ p ∈ l, p ∈ S2)
    (hne : ∀ e ∈ cycEdges l, e.1 + e.2 ≠ 0) {K : Set V3} (hK : IsPreconnected K) (hKS : K ⊆ S2)
    (hKE : Disjoint K (arcUnion (cycEdges l))) {x y : V3} (hx : x ∈ K) (hy : y ∈ K) :
    areaSum (cycEdges l) (-x) = areaSum (cycEdges l) (-y) := by
  have hs : ∀ z ∈ K, -z ∈ S2 := by
    intro z hz
    simpa [S2] using hKS hz
  have hp : ∀ z ∈ K, ∀ e ∈ cycEdges l, zt (-z) e.1 e.2 ∈ slitPlane := by
    intro z hz e he
    have he' := List.of_mem_zip he
    apply zt_mem_slitPlane (hs z hz) (hl _ he'.1)
      (hl _ (List.mem_rotate.mp he'.2)) (hne e he)
    simpa only [neg_neg] using
      (fun hzarc => hKE.notMem_of_mem_left hz
        (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, hzarc⟩⟩))
  have hc : ContinuousOn (fun z => areaSum (cycEdges l) (-z)) K :=
    (continuousOn_areaSum (cycEdges l)).comp continuous_neg.continuousOn hp
  obtain ⟨κ, hκ⟩ := areaSum_mem hl
  have hr : (fun z => areaSum (cycEdges l) (-z)) '' K ⊆
      Set.range (fun n : ℤ => κ + 2 * Real.pi * (n : ℝ)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn⟩ := hκ (-z) (hs z hz)
      (fun e he => slitPlane_ne_zero (hp z hz e he))
    exact ⟨n, hn.symm⟩
  have ht := (Set.countable_range
    (fun n : ℤ => κ + 2 * Real.pi * (n : ℝ))).isTotallyDisconnected
  exact ht _ hr (hK.image _ hc) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
namespace CodexW27112
theorem dot_pos {v : V3} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact lt_of_le_of_ne hn (fun h => hv (dotProduct_self_eq_zero.mp h.symm))
theorem cont_nrm {v : V3} (hv : v ≠ 0) : ContinuousAt nrm v := by
  have hc : Continuous (fun w : V3 => w ⬝ᵥ w) := continuous_id.dotProduct continuous_id
  exact ((hc.continuousAt.sqrt).inv₀ (ne_of_gt (Real.sqrt_pos.2 (dot_pos hv)))).smul
    continuousAt_id
theorem cont_zt (a b : V3) : Continuous (fun y : V3 => zt y a b) := by
  simp only [zt, det3, Complex.mk_eq_add_mul_I]
  fun_prop
theorem cont_sum (E : List (V3 × V3)) {y : V3}
    (hy : ∀ e ∈ E, zt y e.1 e.2 ∈ slitPlane) : ContinuousAt (areaSum E) y := by
  induction E with
  | nil =>
    change ContinuousAt (fun _ : V3 => (0 : ℝ)) y
    exact continuousAt_const
  | cons e E ih =>
    have he := hy e (by simp)
    have hE : ∀ e ∈ E, zt y e.1 e.2 ∈ slitPlane := fun e he => hy e (by simp [he])
    change ContinuousAt (fun w => arg (zt w e.1 e.2) + areaSum E w) y
    exact ((Complex.continuousAt_arg he).comp (f := fun w => zt w e.1 e.2)
      (cont_zt e.1 e.2).continuousAt).add (ih hE)
theorem geom {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a ≠ b)
    (hab' : a + b ≠ 0) :
    (zt (-nrm (a + b)) a b).re < 0 ∧ 0 < (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := by
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have hc : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  have hs : (a + b) ⬝ᵥ (a + b) = 2 + 2 * (a ⬝ᵥ b) := by
    simp only [add_dotProduct, dotProduct_add, ha, hb, hc]
    ring
  have hd : (a - b) ⬝ᵥ (a - b) = 2 - 2 * (a ⬝ᵥ b) := by
    simp only [sub_dotProduct, dotProduct_sub, ha, hb, hc]
    ring
  have hp := dot_pos hab'
  have hn := dot_pos (sub_ne_zero.mpr hab)
  rw [hs] at hp
  rw [hd] at hn
  have hlow : -1 < a ⬝ᵥ b := by linarith
  have hhigh : a ⬝ᵥ b < 1 := by linarith
  constructor
  · have hrpos : 0 < Real.sqrt ((a + b) ⬝ᵥ (a + b)) := Real.sqrt_pos.2 (dot_pos hab')
    have hrsq := Real.sq_sqrt (le_of_lt (dot_pos hab'))
    have hrsq' : Real.sqrt ((a + b) ⬝ᵥ (a + b)) ^ 2 = 2 + 2 * (a ⬝ᵥ b) := hrsq.trans hs
    have hrlt : Real.sqrt ((a + b) ⬝ᵥ (a + b)) < 2 := by
      nlinarith
    have hre : (zt (-nrm (a + b)) a b).re =
        1 + a ⬝ᵥ b - (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ *
          ((a + b) ⬝ᵥ (a + b)) := by
      simp only [zt, nrm, neg_dotProduct, dotProduct_neg, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, add_dotProduct, dotProduct_add, ha, hb, hc]
      ring
    rw [hre]
    have hi : (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ *
        ((a + b) ⬝ᵥ (a + b)) = Real.sqrt ((a + b) ⬝ᵥ (a + b)) := by
      calc
        _ = (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ * Real.sqrt ((a + b) ⬝ᵥ (a + b)) ^ 2 :=
          congrArg (fun x => (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ * x) hrsq.symm
        _ = _ := by field_simp
    rw [hi]
    nlinarith [mul_pos hrpos (sub_pos.mpr hrlt)]
  · rw [cross_dot_cross, ha, hb, hc]
    nlinarith [mul_pos (sub_pos.mpr hhigh) (show 0 < 1 + a ⬝ᵥ b by linarith)]
theorem path_ne {a b : V3} (hab : a + b ≠ 0) (t : ℝ) :
    a + b + t • (a ⨯₃ b) ≠ 0 := by
  have hc : (a ⨯₃ b) ⬝ᵥ (a + b) = 0 := by
    rw [dotProduct_comm, add_dotProduct, dot_self_cross, dot_cross_self, add_zero]
  intro h
  have hh := congrArg (fun v : V3 => v ⬝ᵥ (a + b)) h
  simp only [add_dotProduct, smul_dotProduct, hc, smul_eq_mul, mul_zero, add_zero,
    zero_dotProduct] at hh
  exact (ne_of_gt (dot_pos hab)) (by simpa only [add_dotProduct] using hh)
theorem im_formula (a b : V3) (t : ℝ) :
    (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).im =
      -(Real.sqrt ((a + b + t • (a ⨯₃ b)) ⬝ᵥ (a + b + t • (a ⨯₃ b))))⁻¹ *
        (t * ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))) := by
  simp [zt, det3, nrm, neg_dotProduct, smul_dotProduct, add_dotProduct,
    dot_self_cross, dot_cross_self]
theorem im_sign {a b : V3} (hab : a + b ≠ 0)
    (hc : 0 < (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)) {t : ℝ} (ht : 0 < t) :
    (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).im < 0 ∧
      0 < (zt (-nrm (a + b - t • (a ⨯₃ b))) a b).im := by
  have hp (s : ℝ) : 0 < (Real.sqrt
      ((a + b + s • (a ⨯₃ b)) ⬝ᵥ (a + b + s • (a ⨯₃ b))))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.2 (dot_pos (path_ne hab s)))
  constructor
  · rw [im_formula]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hp t)) (mul_pos ht hc)
  · have he : a + b - t • (a ⨯₃ b) = a + b + (-t) • (a ⨯₃ b) := by
      simp [sub_eq_add_neg]
    rw [he, im_formula]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hp (-t)))
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hc)
end CodexW27112
/-- The invariant jumps across an arc at its midpoint when the midpoint lies on no other arc. -/
theorem areaSum_jump (L₁ L₂ : List (V3 × V3)) {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a ≠ b)
    (hab' : a + b ≠ 0) (hL : ∀ e ∈ L₁ ++ L₂, e.1 ∈ S2 ∧ e.2 ∈ S2 ∧ e.1 + e.2 ≠ 0)
    (hm : nrm (a + b) ∉ arcUnion (L₁ ++ L₂)) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      areaSum (L₁ ++ (a, b) :: L₂) (-nrm (a + b + t • (a ⨯₃ b))) ≠
        areaSum (L₁ ++ (a, b) :: L₂) (-nrm (a + b - t • (a ⨯₃ b))) := by
  have hg := CodexW27112.geom ha hb hab hab'
  have hc : ContinuousAt (areaSum (L₁ ++ L₂)) (-nrm (a + b)) := by
    apply CodexW27112.cont_sum
    intro e he
    obtain ⟨he₁, he₂, he₃⟩ := hL e he
    refine zt_mem_slitPlane ?_ he₁ he₂ he₃ ?_
    · change (-nrm (a + b)) ⬝ᵥ (-nrm (a + b)) = 1
      have hu := nrm_mem_S2 hab'
      change nrm (a + b) ⬝ᵥ nrm (a + b) = 1 at hu
      simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hu
    · simpa only [neg_neg] using (show nrm (a + b) ∉ sarc e.1 e.2 from
        fun h => hm (mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨he, h⟩⟩))
  have hp : ContinuousAt (fun t : ℝ => -nrm (a + b + t • (a ⨯₃ b))) 0 := by
    apply ContinuousAt.neg
    apply ContinuousAt.comp (g := nrm) (f := fun t : ℝ => a + b + t • (a ⨯₃ b))
    · simpa using CodexW27112.cont_nrm hab'
    · fun_prop
  have hn : ContinuousAt (fun t : ℝ => -nrm (a + b - t • (a ⨯₃ b))) 0 := by
    apply ContinuousAt.neg
    apply ContinuousAt.comp (g := nrm) (f := fun t : ℝ => a + b - t • (a ⨯₃ b))
    · simpa using CodexW27112.cont_nrm hab'
    · fun_prop
  have hpR : ContinuousAt (fun t : ℝ =>
      (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((CodexW27112.cont_zt a b).continuousAt.comp hp)
  have hnR : ContinuousAt (fun t : ℝ =>
      (zt (-nrm (a + b - t • (a ⨯₃ b))) a b).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((CodexW27112.cont_zt a b).continuousAt.comp hn)
  have hep : ∀ᶠ t : ℝ in 𝓝 0,
      (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).re < 0 :=
    hpR.eventually_lt continuousAt_const (by simpa using hg.1)
  have hen : ∀ᶠ t : ℝ in 𝓝 0,
      (zt (-nrm (a + b - t • (a ⨯₃ b))) a b).re < 0 :=
    hnR.eventually_lt continuousAt_const (by simpa using hg.1)
  have hcp : ContinuousAt (fun t : ℝ =>
      areaSum (L₁ ++ L₂) (-nrm (a + b + t • (a ⨯₃ b)))) 0 := by
    apply ContinuousAt.comp (g := areaSum (L₁ ++ L₂))
      (f := fun t : ℝ => -nrm (a + b + t • (a ⨯₃ b))) _ hp
    simpa using hc
  have hcn : ContinuousAt (fun t : ℝ =>
      areaSum (L₁ ++ L₂) (-nrm (a + b - t • (a ⨯₃ b)))) 0 := by
    apply ContinuousAt.comp (g := areaSum (L₁ ++ L₂))
      (f := fun t : ℝ => -nrm (a + b - t • (a ⨯₃ b))) _ hn
    simpa using hc
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      areaSum (L₁ ++ L₂) (-nrm (a + b + t • (a ⨯₃ b))) -
      areaSum (L₁ ++ L₂) (-nrm (a + b - t • (a ⨯₃ b))) < Real.pi := by
    apply (hcp.sub hcn).eventually_lt continuousAt_const
    simpa using Real.pi_pos
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp (hep.and (hen.and he))
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have htε : dist t 0 < ε := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  obtain ⟨hrp, hrn, hdiff⟩ := hε' htε
  obtain ⟨hip, hin⟩ := CodexW27112.im_sign hab' hg.2 ht.1
  have hap : arg (zt (-nrm (a + b + t • (a ⨯₃ b))) a b) < -(Real.pi / 2) :=
    lt_of_not_ge (fun h => (Complex.neg_pi_div_two_le_arg_iff.mp h).elim
      (not_le.mpr hrp) (not_le.mpr hip))
  have han : Real.pi / 2 < arg (zt (-nrm (a + b - t • (a ⨯₃ b))) a b) :=
    lt_of_not_ge (fun h => (Complex.arg_le_pi_div_two_iff.mp h).elim
      (not_le.mpr hrn) (not_lt.mpr hin.le))
  intro heq
  simp only [areaSum, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons] at heq hdiff
  linarith
variable {α : Type*}
/-- A geodesic drawing of a simple graph `G` on the sphere: vertices go to distinct unit vectors, the two
ends of an edge are not antipodal (so the edge is the minor arc), no vertex lies on an edge except at its
ends, and two different edges meet at most in a common end. -/
structure IsSphereDrawing (G : SimpleGraph α) (pos : α → V3) : Prop where
  unit : ∀ v, pos v ∈ S2
  inj : Function.Injective pos
  anti : ∀ ⦃u v : α⦄, G.Adj u v → pos u + pos v ≠ 0
  vert : ∀ ⦃u v w : α⦄, G.Adj u v → pos w ∈ sarc (pos u) (pos v) → w = u ∨ w = v
  edge : ∀ ⦃u v u' v' : α⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ z ∈ sarc (pos u) (pos v), z ∈ sarc (pos u') (pos v') →
      ∃ w, z = pos w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')
/-- The drawing as a subset of the sphere: the vertex points and the edge arcs. -/
def drawSet (G : SimpleGraph α) (pos : α → V3) : Set V3 :=
  range pos ∪ ⋃ (u : α) (v : α) (_ : G.Adj u v), sarc (pos u) (pos v)
/-- The point at offset `t` to the left of the midpoint of the arc from `u` to `v` (seen from outside). -/
noncomputable def leftPt (pos : α → V3) (u v : α) (t : ℝ) : V3 :=
  nrm (pos u + pos v + t • (pos u ⨯₃ pos v))
open Classical in
/-- A positive offset keeping the left points off the drawing (chosen once; `1` if there is none). -/
noncomputable def leftT (G : SimpleGraph α) (pos : α → V3) (u v : α) : ℝ :=
  if h : ∃ ε > 0, ∀ t ∈ Ioc (0 : ℝ) ε, leftPt pos u v t ∉ drawSet G pos then Classical.choose h else 1
/-- The face to the left of the arc from `u` to `v`: the component of the sphere minus the drawing that
contains the points just to the left of the midpoint. -/
noncomputable def leftFace (G : SimpleGraph α) (pos : α → V3) (u v : α) : Set V3 :=
  connectedComponentIn (S2 \ drawSet G pos) (leftPt pos u v (leftT G pos u v))
/-- The number of faces next to an edge. -/
noncomputable def nFaces (G : SimpleGraph α) (pos : α → V3) : ℕ :=
  (Set.range fun d : G.Dart => leftFace G pos d.fst d.snd).ncard
theorem IsSphereDrawing.mono {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) : IsSphereDrawing H pos := by
  refine ⟨h.unit, h.inj, ?_, ?_, ?_⟩
  · intro u v huv
    exact h.anti (hHG huv)
  · intro u v w huv hw
    exact h.vert (hHG huv) hw
  · intro u v u' v' huv huv' hne z hz hz'
    exact h.edge (hHG huv) (hHG huv') hne z hz hz'
theorem isClosed_drawSet [Finite α] {G : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos) :
    IsClosed (drawSet G pos) := by
  unfold drawSet
  refine (Set.finite_range pos).isClosed.union ?_
  refine isClosed_iUnion_of_finite fun u => ?_
  refine isClosed_iUnion_of_finite fun v => ?_
  refine isClosed_iUnion_of_finite fun huv => ?_
  apply isClosed_sarc
  intro t ht heq
  have hu : pos u ⬝ᵥ pos u = 1 := h.unit u
  have hv : pos v ⬝ᵥ pos v = 1 := h.unit v
  have hz := congrArg (fun x : V3 => (pos u + pos v) ⬝ᵥ x) heq
  apply h.anti huv
  apply dotProduct_self_eq_zero.mp
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_zero, hu, hv, dotProduct_comm (pos v) (pos u)] at hz ⊢
  nlinarith [hz]
namespace CodexW69834
theorem self_pos {x : V3} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact lt_of_le_of_ne hn (Ne.symm (fun he => hx (dotProduct_self_eq_zero.mp he)))
theorem cross_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hab : a ≠ b) (hp : a + b ≠ 0) : a ⨯₃ b ≠ 0 := by
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  intro hz
  have hc := cross_dot_cross a b a b
  rw [hz, zero_dotProduct, ha, hb, dotProduct_comm b a] at hc
  have hd : a ⬝ᵥ b = 1 ∨ a ⬝ᵥ b = -1 := by
    apply sq_eq_one_iff.mp
    nlinarith
  rcases hd with hd | hd
  · apply hab
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp [sub_dotProduct, dotProduct_sub, ha, hb, dotProduct_comm b a, hd]
  · apply hp
    apply dotProduct_self_eq_zero.mp
    simp [add_dotProduct, dotProduct_add, ha, hb, dotProduct_comm b a, hd]
theorem chord_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hp : a + b ≠ 0) (s : ℝ) : a + s • (b-a) ≠ 0 := by
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have hh := self_pos hp
  simp only [add_dotProduct, dotProduct_add, ha, hb, dotProduct_comm b a] at hh
  intro hz
  have he := congrArg (fun x : V3 => x ⬝ᵥ (a+b)) hz
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, sub_dotProduct,
    ha, hb, dotProduct_comm b a, zero_dotProduct, smul_eq_mul] at he
  nlinarith
theorem chord_mem {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hp : a + b ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    nrm (a + s • (b-a)) ∈ sarc a b := by
  have hn := chord_ne ha hb hp s
  refine ⟨nrm_mem_S2 hn, s, hs, (Real.sqrt ((a+s • (b-a)) ⬝ᵥ
    (a+s • (b-a))))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (self_pos hn)), ?_⟩
  unfold nrm
  congr 1
  module
theorem arc_dot {a b x : V3} (hx : x ∈ sarc a b) : x ⬝ᵥ (a ⨯₃ b) = 0 := by
  obtain ⟨_, s, _, c, _, rfl⟩ := hx
  simp [smul_dotProduct, add_dotProduct, dot_self_cross, dot_cross_self]
theorem strip_ne {a b : V3} (hn : a ⨯₃ b ≠ 0) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    a + s • (b-a) + t • (a ⨯₃ b) ≠ 0 := by
  intro hz
  have he := congrArg (fun x : V3 => x ⬝ᵥ (a ⨯₃ b)) hz
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, dot_self_cross,
    dot_cross_self, zero_dotProduct, sub_self, smul_zero, zero_add] at he
  exact (ne_of_gt (mul_pos ht (self_pos hn))) he
theorem nrm_dot_zero {x m : V3} (hx : x ≠ 0) (he : nrm x ⬝ᵥ m = 0) : x ⬝ᵥ m = 0 := by
  have hp := inv_pos.mpr (Real.sqrt_pos.mpr (self_pos hx))
  simp only [nrm, smul_dotProduct, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hp)
theorem basis_dot {a b m : V3} (hn : a ⨯₃ b ≠ 0) (hm : m ≠ 0)
    (ha : a ⬝ᵥ m = 0) (hb : b ⬝ᵥ m = 0) : (a ⨯₃ b) ⬝ᵥ m ≠ 0 := by
  have hc : (a ⨯₃ b) ⨯₃ m = 0 := by
    rw [cross_cross_eq_smul_sub_smul, ha, hb, zero_smul, zero_smul, sub_self]
  intro he
  have hh := cross_dot_cross (a ⨯₃ b) m (a ⨯₃ b) m
  rw [hc, zero_dotProduct, he, zero_mul, sub_zero] at hh
  exact (ne_of_gt (mul_pos (self_pos hn) (self_pos hm))) hh.symm
theorem continuous_nrm {x : V3} (hx : x ≠ 0) : ContinuousAt nrm x := by
  have hc : Continuous (fun y : V3 => y ⬝ᵥ y) := by fun_prop
  exact (hc.continuousAt.sqrt.inv₀ (ne_of_gt (Real.sqrt_pos.mpr (self_pos hx)))).smul
    continuousAt_id
theorem closed_strip {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hp : a+b ≠ 0)
    {K : Set V3} (hK : IsClosed K) (hd : Disjoint (sarc a b) K) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
      nrm (a+s • (b-a)+t • (a ⨯₃ b)) ∉ K := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      nrm (a+s • (b-a)+t • (a ⨯₃ b)) ∉ K := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hc : ContinuousAt (fun p : ℝ × ℝ => nrm (a+p.2 • (b-a)+p.1 • (a ⨯₃ b))) (0,s) := by
      apply ContinuousAt.comp (continuous_nrm ?_) (by fun_prop)
      simpa using chord_ne ha hb hp s
    have hm : nrm (a+s • (b-a)+(0:ℝ) • (a ⨯₃ b)) ∈ Kᶜ := by
      simp only [zero_smul, add_zero, mem_compl_iff]
      exact fun hh => Set.disjoint_left.mp hd (chord_mem ha hb hp hs) hh
    exact hc.eventually (hK.isOpen_compl.mem_nhds hm)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, ?_⟩
  intro s hs t ht
  apply he _ s ⟨hs.1.le, hs.2.le⟩
  have hm : min s (1-s) ≤ 1 := (min_le_left _ _).trans hs.2.le
  have htε := ht.2.trans_le (mul_le_mul_of_nonneg_left hm hε.le)
  simpa [Real.dist_eq, abs_of_pos ht.1] using htε
theorem slope {D C : ℝ} (hD : D ≠ 0) :
    ∃ ε > 0, ∀ r > 0, ∀ t > 0, t < ε*r → r*D+t*C ≠ 0 := by
  let ε := |D| / (|C|+1)
  have hp : 0 < |C|+1 := by positivity
  have he : ε * (|C|+1) = |D| := div_mul_cancel₀ _ (ne_of_gt hp)
  refine ⟨ε, div_pos (abs_pos.mpr hD) hp, ?_⟩
  intro r hr t ht htr hz
  have hbound := mul_lt_mul_of_pos_right htr hp
  have heq : |r*D| = |t*C| := by rw [show r*D = -(t*C) by linarith, abs_neg]
  rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos ht] at heq
  nlinarith
theorem scalar_strip {A B C : ℝ} (hz : A = 0 ∨ B = 0)
    (hn : A = 0 → B = 0 → C ≠ 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
      A+s*(B-A)+t*C ≠ 0 := by
  by_cases hA : A = 0
  · by_cases hB : B = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      intro s hs t ht
      simpa [hA, hB] using mul_ne_zero (ne_of_gt ht.1) (hn hA hB)
    · obtain ⟨ε, he, hh⟩ := slope (C := C) hB
      refine ⟨ε, he, ?_⟩
      intro s hs t ht
      simpa [hA] using hh s hs.1 t ht.1
        (ht.2.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le))
  · have hB : B = 0 := hz.resolve_left hA
    obtain ⟨ε, he, hh⟩ := slope (C := C) hA
    refine ⟨ε, he, ?_⟩
    intro s hs t ht hz'
    apply hh (1-s) (sub_pos.mpr hs.2) t ht.1
      (ht.2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le))
    rw [hB] at hz'
    nlinarith
theorem plane_strip {a b m : V3} (hn : a ⨯₃ b ≠ 0) (hm : m ≠ 0)
    (hz : a ⬝ᵥ m = 0 ∨ b ⬝ᵥ m = 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
      nrm (a+s • (b-a)+t • (a ⨯₃ b)) ⬝ᵥ m ≠ 0 := by
  obtain ⟨ε, he, hh⟩ := scalar_strip hz (basis_dot hn hm)
  refine ⟨ε, he, ?_⟩
  intro s hs t ht hz'
  have hh' := nrm_dot_zero (strip_ne hn s ht.1) hz'
  apply hh s hs t ht
  simpa only [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul] using hh'
theorem eventual_strip {P : ℝ → ℝ → Prop}
    (hh : ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)), P s t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)), P s t := by
  obtain ⟨δ, hδ, hh⟩ := hh
  filter_upwards [eventually_lt_nhds hδ |>.filter_mono nhdsWithin_le_nhds] with ε hε
  intro s hs t ht
  exact hh s hs t ⟨ht.1, ht.2.trans_le (mul_le_mul_of_nonneg_right hε.le
    (le_min hs.1.le (sub_nonneg.mpr hs.2.le)))⟩
end CodexW69834
/-- A thin open triangle on the left of an arc misses the drawing. -/
theorem exists_left_strip [Finite α] {G : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    {u v : α} (huv : G.Adj u v) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      nrm (pos u + s • (pos v - pos u) + t • (pos u ⨯₃ pos v)) ∉ drawSet G pos := by
  classical
  have hn : pos u ⨯₃ pos v ≠ 0 :=
    CodexW69834.cross_ne (h.unit u) (h.unit v) (fun he => huv.ne (h.inj he)) (h.anti huv)
  have each_vertex (w : α) :
      ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        nrm (pos u+s • (pos v-pos u)+t • (pos u ⨯₃ pos v)) ≠ pos w := by
    by_cases hw : w = u ∨ w = v
    · obtain ⟨ε, he, hh⟩ := CodexW69834.plane_strip hn hn
        (Or.inl (dot_self_cross (pos u) (pos v)))
      refine ⟨ε, he, ?_⟩
      intro s hs t ht heq
      apply hh s hs t ht
      rw [heq]
      rcases hw with rfl | rfl
      · exact dot_self_cross _ _
      · exact dot_cross_self _ _
    · have hd : Disjoint (sarc (pos u) (pos v)) {pos w} := by
        rw [Set.disjoint_left]
        intro z hz hzw
        have heq : z = pos w := hzw
        exact hw (h.vert huv (heq ▸ hz))
      simpa only [mem_singleton_iff] using CodexW69834.closed_strip
        (h.unit u) (h.unit v) (h.anti huv) isClosed_singleton hd
  have each_edge (a b : α) (hab : G.Adj a b) :
      ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        nrm (pos u+s • (pos v-pos u)+t • (pos u ⨯₃ pos v)) ∉ sarc (pos a) (pos b) := by
    by_cases he : a = u ∨ a = v ∨ b = u ∨ b = v
    · have hm : pos a ⨯₃ pos b ≠ 0 :=
        CodexW69834.cross_ne (h.unit a) (h.unit b) (fun he => hab.ne (h.inj he)) (h.anti hab)
      have hz : pos u ⬝ᵥ (pos a ⨯₃ pos b) = 0 ∨ pos v ⬝ᵥ (pos a ⨯₃ pos b) = 0 := by
        rcases he with rfl | rfl | rfl | rfl <;> simp [dot_self_cross, dot_cross_self]
      obtain ⟨ε, he, hh⟩ := CodexW69834.plane_strip hn hm hz
      refine ⟨ε, he, ?_⟩
      intro s hs t ht hm'
      exact hh s hs t ht (CodexW69834.arc_dot hm')
    · have hne : s(u,v) ≠ s(a,b) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact he (Or.inl h₁.symm)
        · exact he (Or.inr (Or.inr (Or.inl h₁.symm)))
      have hd : Disjoint (sarc (pos u) (pos v)) (sarc (pos a) (pos b)) := by
        rw [Set.disjoint_left]
        intro z hz hz'
        obtain ⟨w, _, hw, hw'⟩ := h.edge huv hab hne z hz hz'
        rcases hw with rfl | rfl <;> rcases hw' with hw' | hw' <;> simp_all
      have hc : IsClosed (sarc (pos a) (pos b)) := by
        apply isClosed_sarc
        intro r hr
        have heq : (1-r) • pos a+r • pos b = pos a+r • (pos b-pos a) := by module
        rw [heq]
        exact CodexW69834.chord_ne (h.unit a) (h.unit b) (h.anti hab) r
      exact CodexW69834.closed_strip (h.unit u) (h.unit v) (h.anti huv) hc hd
  have evv := Filter.eventually_all.mpr (fun w => CodexW69834.eventual_strip (each_vertex w))
  have eve (a b : α) : ∀ᶠ ε : ℝ in 𝓝[>] 0, G.Adj a b →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        nrm (pos u+s • (pos v-pos u)+t • (pos u ⨯₃ pos v)) ∉ sarc (pos a) (pos b) := by
    by_cases hab : G.Adj a b
    · exact (CodexW69834.eventual_strip (each_edge a b hab)).mono (fun ε hε _ => hε)
    · exact Filter.Eventually.of_forall (fun _ hh => (hab hh).elim)
  have evall := Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (eve a))
  have evpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hv, he⟩ := (evpos.and (evv.and evall)).exists
  refine ⟨ε, hε, ?_⟩
  intro s hs t ht hm
  rcases hm with ⟨w, hw⟩ | hm
  · exact hv w s hs t ht hw.symm
  · obtain ⟨a, hm⟩ := mem_iUnion.mp hm
    obtain ⟨b, hm⟩ := mem_iUnion.mp hm
    obtain ⟨hab, hm⟩ := mem_iUnion.mp hm
    exact he a b hab s hs t ht hm
namespace CodexW57800
lemma nrm_scale (v : V3) {c : ℝ} (hc : 0 < c) : nrm (c • v) = nrm v := by
  unfold nrm
  rw [smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le,
    _root_.mul_inv_rev, smul_smul]
  congr 1
  simp [mul_assoc, hc.ne']
lemma offset_ne {a b : V3} (hab : a + b ≠ 0) (t : ℝ) :
    a + b + t • (a ⨯₃ b) ≠ 0 := by
  intro hz
  have ho : (a + b) ⬝ᵥ (a ⨯₃ b) = 0 := by
    rw [add_dotProduct, dot_self_cross, dot_cross_self, add_zero]
  have hh := congrArg (fun w => (a + b) ⬝ᵥ w) hz
  rw [dotProduct_add, dotProduct_smul, ho, smul_zero, add_zero,
    dotProduct_zero] at hh
  exact hab (dotProduct_self_eq_zero.mp hh)
lemma continuous_offset {a b : V3} (hab : a + b ≠ 0) :
    Continuous (fun t : ℝ => nrm (a + b + t • (a ⨯₃ b))) := by
  have hf : Continuous (fun t : ℝ => a + b + t • (a ⨯₃ b)) := by fun_prop
  unfold nrm
  have hn : ∀ t : ℝ, Real.sqrt ((a + b + t • (a ⨯₃ b)) ⬝ᵥ
      (a + b + t • (a ⨯₃ b))) ≠ 0 := by
    intro t
    apply (Real.sqrt_ne_zero (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))).2
    exact fun hz => offset_ne hab t (dotProduct_self_eq_zero.mp hz)
  exact (((hf.dotProduct hf).sqrt).inv₀ hn).smul hf
end CodexW57800
theorem exists_leftPt_mem [Finite α] {G : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    {u v : α} (huv : G.Adj u v) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, leftPt pos u v t ∈ leftFace G pos u v := by
  classical
  obtain ⟨δ, hδ, hstrip⟩ := exists_left_strip h huv
  have hex : ∃ ε > 0, ∀ t ∈ Ioc (0 : ℝ) ε, leftPt pos u v t ∉ drawSet G pos := by
    refine ⟨δ / 2, by positivity, ?_⟩
    intro t ht
    have ht' : t / 2 ∈ Ioo (0 : ℝ) (δ * min (1 / 2 : ℝ) (1 - 1 / 2)) := by
      constructor
      · exact div_pos ht.1 (by norm_num)
      · norm_num
        linarith [ht.2]
    have hs := hstrip (1 / 2) (by norm_num) (t / 2) ht'
    have he : pos u + pos v + t • (pos u ⨯₃ pos v) =
        (2 : ℝ) • (pos u + (1 / 2 : ℝ) • (pos v - pos u) +
          (t / 2) • (pos u ⨯₃ pos v)) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa only [leftPt, he, CodexW57800.nrm_scale _ (by norm_num : (0 : ℝ) < 2)] using hs
  have hT : 0 < leftT G pos u v ∧
      ∀ t ∈ Ioc (0 : ℝ) (leftT G pos u v), leftPt pos u v t ∉ drawSet G pos := by
    simpa only [leftT, dif_pos hex] using Classical.choose_spec hex
  refine ⟨leftT G pos u v, hT.1, ?_⟩
  intro t ht
  have hc : Continuous (leftPt pos u v) := CodexW57800.continuous_offset (h.anti huv)
  have hp : IsPreconnected (leftPt pos u v '' Ioc (0 : ℝ) (leftT G pos u v)) :=
    isPreconnected_Ioc.image _ hc.continuousOn
  apply hp.subset_connectedComponentIn
    (x := leftPt pos u v (leftT G pos u v))
    (F := S2 \ drawSet G pos)
    ⟨leftT G pos u v, ⟨hT.1, le_rfl⟩, rfl⟩
    (by
      rintro z ⟨s, hs, rfl⟩
      exact ⟨nrm_mem_S2 (CodexW57800.offset_ne (h.anti huv) s), hT.2 s hs⟩)
  exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
theorem one_le_nFaces [Finite α] {G : SimpleGraph α} {pos : α → V3} {u v : α} (huv : G.Adj u v) :
    1 ≤ nFaces G pos := by
  letI : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  unfold nFaces
  apply (Set.ncard_pos (Set.finite_range _)).2
  exact ⟨leftFace G pos u v, ⟨⟨(u, v), huv⟩, rfl⟩⟩
theorem leftFace_subset [Finite α] {G H H' : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHH' : H ≤ H') (hH'G : H' ≤ G) {u v : α} (huv : H.Adj u v) :
    leftFace H' pos u v ⊆ leftFace H pos u v := by
  obtain ⟨ε, hε, hmem⟩ := exists_leftPt_mem (h.mono (hHH'.trans hH'G)) huv
  obtain ⟨δ, hδ, hmem'⟩ := exists_leftPt_mem (h.mono hH'G) (hHH' huv)
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε hδ)
  have htH := hmem t ⟨ht0, lt_of_lt_of_le ht (min_le_left ε δ)⟩
  have htH' := hmem' t ⟨ht0, lt_of_lt_of_le ht (min_le_right ε δ)⟩
  have hd : drawSet H pos ⊆ drawSet H' pos := by
    intro z hz
    simp only [drawSet, mem_union, mem_iUnion] at hz ⊢
    rcases hz with hz | ⟨a, b, hab, hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨a, b, hHH' hab, hz⟩
  dsimp only [leftFace] at htH htH' ⊢
  rw [connectedComponentIn_eq htH', connectedComponentIn_eq htH]
  exact connectedComponentIn_mono _ (fun z hz => ⟨hz.1, fun hzH => hz.2 (hd hzH)⟩)
namespace CodexW98621
theorem mid_ne_left {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hne : a ≠ b) :
    nrm (a + b) ≠ a := by
  intro he
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have h₁ := congrArg (fun x : V3 => x ⬝ᵥ a) he
  have h₂ := congrArg (fun x : V3 => x ⬝ᵥ b) he
  simp only [nrm, smul_dotProduct, add_dotProduct, smul_eq_mul, ha, hb,
    dotProduct_comm b a] at h₁ h₂
  have hab : a ⬝ᵥ b = 1 := by nlinarith [h₁, h₂]
  apply hne
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ha, hb, dotProduct_comm b a, hab]
  norm_num
theorem mid_mem {a b : V3} (hab : a + b ≠ 0) : nrm (a + b) ∈ sarc a b := by
  have hp : 0 < (a + b) ⬝ᵥ (a + b) := by
    have hnn : 0 ≤ (a + b) ⬝ᵥ (a + b) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg ((a + b) i))
    exact lt_of_le_of_ne hnn (fun he => hab (dotProduct_self_eq_zero.mp he.symm))
  refine ⟨nrm_mem_S2 hab, 1 / 2, by norm_num,
    2 * (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹, by positivity, ?_⟩
  ext i
  simp only [nrm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring
end CodexW98621
theorem mid_not_mem_drawSet {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) :
    nrm (pos u + pos v) ∉ drawSet H pos := by
  have hne : pos u ≠ pos v := fun he => huv.ne (h.inj he)
  have hm := CodexW98621.mid_mem (h.anti huv)
  have hmu := CodexW98621.mid_ne_left (h.unit u) (h.unit v) hne
  have hmv : nrm (pos u + pos v) ≠ pos v := by
    rw [add_comm]
    exact CodexW98621.mid_ne_left (h.unit v) (h.unit u) hne.symm
  have hnv : ∀ w, nrm (pos u + pos v) ≠ pos w := by
    intro w he
    have hw := h.vert huv (he ▸ hm)
    rcases hw with rfl | rfl
    · exact hmu he
    · exact hmv he
  intro hz
  rcases hz with hz | hz
  · obtain ⟨w, hw⟩ := hz
    exact hnv w hw.symm
  · simp only [mem_iUnion] at hz
    obtain ⟨a, b, hab, hz⟩ := hz
    have hdiff : s(u, v) ≠ s(a, b) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn hab
      · exact hn hab.symm
    obtain ⟨w, hw, _⟩ := h.edge huv (hHG hab) hdiff _ hm hz
    exact hnv w hw
theorem leftFace_new_subset [Finite α] {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) :
    leftFace (H ⊔ SimpleGraph.edge u v) pos u v ⊆
        connectedComponentIn (S2 \ drawSet H pos) (nrm (pos u + pos v)) ∧
      leftFace (H ⊔ SimpleGraph.edge u v) pos v u ⊆
        connectedComponentIn (S2 \ drawSet H pos) (nrm (pos u + pos v)) := by
  let K := H ⊔ SimpleGraph.edge u v
  have hHK : H ≤ K := le_sup_left
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsSphereDrawing K pos := h.mono hKG
  have hdraw : drawSet H pos ⊆ drawSet K pos := by
    simp only [drawSet, Set.subset_def, mem_union, mem_iUnion]
    rintro z (hz | ⟨a, b, hab, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨a, b, hHK hab, hz⟩
  have hside : ∀ a b, K.Adj a b → nrm (pos a + pos b) ∉ drawSet H pos →
      leftFace K pos a b ⊆
        connectedComponentIn (S2 \ drawSet H pos) (nrm (pos a + pos b)) := by
    intro a b hab hm
    have hsub : leftFace K pos a b ⊆ S2 \ drawSet H pos := by
      intro z hz
      have hzK := connectedComponentIn_subset _ _ hz
      exact ⟨hzK.1, fun hzH => hzK.2 (hdraw hzH)⟩
    obtain ⟨ε, hε, ht⟩ := exists_leftPt_mem hK hab
    have hc : ContinuousAt (leftPt pos a b) 0 := by
      let f : ℝ → V3 := fun t => pos a + pos b + t • (pos a ⨯₃ pos b)
      have hf : Continuous f := by
        dsimp [f]
        fun_prop
      have hd : Continuous (fun t => f t ⬝ᵥ f t) := by
        unfold dotProduct
        fun_prop
      have hnz : Real.sqrt (f 0 ⬝ᵥ f 0) ≠ 0 := by
        apply (Real.sqrt_ne_zero (by
          unfold dotProduct
          exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)).2
        apply mt dotProduct_self_eq_zero.mp
        simpa [f] using hK.anti hab
      exact ((Real.continuous_sqrt.comp hd).continuousAt.inv₀ hnz).smul hf.continuousAt
    have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) ε) := by
      rw [closure_Ioo hε.ne]
      exact ⟨le_rfl, hε.le⟩
    have hmid : nrm (pos a + pos b) ∈ closure (leftFace K pos a b) := by
      have hi : leftPt pos a b '' Ioo (0 : ℝ) ε ⊆ leftFace K pos a b := by
        rintro z ⟨t, ht', rfl⟩
        exact ht t ht'
      have hz := closure_mono hi (mem_closure_image hc hzero)
      simpa only [leftPt, zero_smul, add_zero] using hz
    have hp : IsPreconnected (insert (nrm (pos a + pos b)) (leftFace K pos a b)) := by
      apply (isPreconnected_connectedComponentIn (F := S2 \ drawSet K pos)
        (x := leftPt pos a b (leftT K pos a b))).subset_closure
      · exact subset_insert _ _
      · exact insert_subset hmid subset_closure
    exact (subset_insert _ _).trans
      (hp.subset_connectedComponentIn (mem_insert _ _)
        (insert_subset ⟨nrm_mem_S2 (hK.anti hab), hm⟩ hsub))
  have huvK : K.Adj u v := by
    apply (show SimpleGraph.edge u v ≤ K from le_sup_right)
    exact (SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
  have hm := mid_not_mem_drawSet h hHG huv hn
  constructor
  · exact hside u v huvK hm
  · simpa only [add_comm (pos v) (pos u)] using
      hside v u huvK.symm (by simpa only [add_comm (pos v) (pos u)] using hm)
namespace CodexW67078
theorem zip_close {β γ : Type*} (l : List β) (f g : β → γ) (a b : γ) :
    (l.map f ++ [a]).zip (l.map g ++ [b]) =
      l.map (fun x => (f x, g x)) ++ [(a, b)] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa using congrArg (List.cons (f x, g x)) ih
theorem walk_edges {H : SimpleGraph α} {u v : α} (p : H.Walk u v) (pos : α → V3) :
    cycEdges (p.support.map pos) =
      p.darts.map (fun d => (pos d.fst, pos d.snd)) ++ [(pos v, pos u)] := by
  unfold cycEdges
  have hr : (p.support.map pos).rotate 1 =
      p.darts.map (fun d => pos d.snd) ++ [pos u] := by
    rw [← p.cons_map_snd_darts]
    simp
  rw [hr, ← p.map_fst_darts_append]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
  exact CodexW67078.zip_close _ _ _ _ _
end CodexW67078
theorem leftFace_ne_of_reachable [Finite α] {G H : SimpleGraph α} {pos : α → V3}
    (h : IsSphereDrawing G pos) (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v)
    (hr : H.Reachable u v) :
    leftFace (H ⊔ SimpleGraph.edge u v) pos u v ≠ leftFace (H ⊔ SimpleGraph.edge u v) pos v u := by
  classical
  let K := H ⊔ SimpleGraph.edge u v
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsSphereDrawing K pos := h.mono hKG
  have hk : K.Adj u v := Or.inr ((SimpleGraph.edge_adj u v u v).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩)
  let p : H.Walk u v := hr.some
  let L : List (V3 × V3) := p.darts.map fun d => (pos d.fst, pos d.snd)
  let E : List (V3 × V3) := L ++ [(pos v, pos u)]
  have hcycle : cycEdges (p.support.map pos) = E := CodexW67078.walk_edges p pos
  have hL : arcUnion L ⊆ drawSet H pos := by
    intro z hz
    simp only [arcUnion, Set.mem_iUnion] at hz
    rcases hz with ⟨e, he, hz⟩
    rcases List.mem_map.mp he with ⟨d, hd, rfl⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨d.fst, Set.mem_iUnion.mpr
      ⟨d.snd, Set.mem_iUnion.mpr ⟨d.adj, hz⟩⟩⟩)
  have hdraw : drawSet H pos ⊆ drawSet K pos := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · simp only [Set.mem_iUnion] at hz
      rcases hz with ⟨a, b, hab, hz⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
        ⟨b, Set.mem_iUnion.mpr ⟨Or.inl hab, hz⟩⟩⟩)
  have hE : arcUnion E ⊆ drawSet K pos := by
    intro z hz
    simp only [arcUnion, Set.mem_iUnion] at hz
    rcases hz with ⟨e, he, hz⟩
    rcases List.mem_append.mp he with he | he
    · exact hdraw (hL (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he, hz⟩⟩))
    · have heq : e = (pos v, pos u) := List.mem_singleton.mp he
      subst e
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr
        ⟨u, Set.mem_iUnion.mpr ⟨hk.symm, hz⟩⟩⟩)
  have hgood : ∀ e ∈ L ++ [], e.1 ∈ S2 ∧ e.2 ∈ S2 ∧ e.1 + e.2 ≠ 0 := by
    intro e he
    simp only [List.append_nil] at he
    rcases List.mem_map.mp he with ⟨d, hd, rfl⟩
    exact ⟨h.unit _, h.unit _, h.anti (hHG d.adj)⟩
  have hmid : nrm (pos v + pos u) ∉ arcUnion (L ++ []) := by
    simpa only [List.append_nil, add_comm] using
      (fun hz => mid_not_mem_drawSet h hHG huv hn (hL hz))
  obtain ⟨ε, hε, hjump⟩ := areaSum_jump L [] (h.unit v) (h.unit u)
    (fun he => huv.ne (h.inj he).symm) (h.anti huv.symm) hgood hmid
  obtain ⟨δ, hδ, hleft⟩ := exists_leftPt_mem hK hk
  obtain ⟨η, hη, hright⟩ := exists_leftPt_mem hK hk.symm
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε (lt_min hδ hη))
  have htε : t < ε := lt_of_lt_of_le ht (min_le_left _ _)
  have htδ : t < δ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have htη : t < η := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  intro heq
  have hdis : Disjoint (leftFace K pos u v) (arcUnion (cycEdges (p.support.map pos))) := by
    rw [hcycle]
    apply Set.disjoint_left.mpr
    intro z hz hzE
    exact (connectedComponentIn_subset _ _ hz).2 (hE hzE)
  have hunit : ∀ x ∈ p.support.map pos, x ∈ S2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
    exact h.unit w
  have hanti : ∀ e ∈ cycEdges (p.support.map pos), e.1 + e.2 ≠ 0 := by
    rw [hcycle]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (hgood e (by simpa using he)).2.2
    · have heq : e = (pos v, pos u) := List.mem_singleton.mp he
      subst e
      exact h.anti huv.symm
  have hequal := areaSum_eq_of_isPreconnected hunit hanti
    (K := leftFace K pos u v) isPreconnected_connectedComponentIn
    (fun z hz => (connectedComponentIn_subset _ _ hz).1) hdis
    (x := leftPt pos v u t) (y := leftPt pos u v t)
    (by rw [heq]; exact hright t ⟨ht0, htη⟩) (hleft t ⟨ht0, htδ⟩)
  rw [hcycle] at hequal
  apply hjump t ⟨ht0, htε⟩
  convert hequal using 1
  · rfl
  · congr 2
    unfold leftPt
    congr 1
    rw [← cross_anticomm (pos u) (pos v), smul_neg, sub_neg_eq_add, add_comm (pos v) (pos u)]
namespace CodexW92893
theorem face_nonempty [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (h : IsSphereDrawing G pos) {u v : α} (huv : G.Adj u v) :
    (leftFace G pos u v).Nonempty := by
  obtain ⟨ε, hε, ht⟩ := exists_leftPt_mem h huv
  exact ⟨leftPt pos u v (ε / 2), ht (ε / 2) ⟨by linarith, by linarith⟩⟩
theorem component_eq {S : Set V3} {x y z : V3}
    (hx : z ∈ connectedComponentIn S x) (hy : z ∈ connectedComponentIn S y) :
    connectedComponentIn S x = connectedComponentIn S y :=
  (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm
end CodexW92893
theorem nFaces_add_edge [Finite α] {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) (hr : H.Reachable u v) :
    nFaces H pos + 1 ≤ nFaces (H ⊔ SimpleGraph.edge u v) pos := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let K := H ⊔ SimpleGraph.edge u v
  have hHK : H ≤ K := le_sup_left
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsSphereDrawing K pos := h.mono hKG
  have huvK : K.Adj u v :=
    Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩)
  let A := Set.range fun d : H.Dart => leftFace H pos d.fst d.snd
  let B := Set.range fun d : K.Dart => leftFace K pos d.fst d.snd
  letI : Fintype A := (Set.finite_range fun d : H.Dart =>
    leftFace H pos d.fst d.snd).fintype
  letI : Fintype B := (Set.finite_range fun d : K.Dart =>
    leftFace K pos d.fst d.snd).fintype
  let d : A → H.Dart := fun R => Classical.choose R.property
  have hd (R : A) : leftFace H pos (d R).fst (d R).snd = R.val :=
    Classical.choose_spec R.property
  let f : A → B := fun R =>
    ⟨leftFace K pos (d R).fst (d R).snd,
      ⟨⟨((d R).fst, (d R).snd), hHK (d R).adj⟩, rfl⟩⟩
  have hfsub (R : A) : (f R).val ⊆ R.val := by
    rw [← hd R]
    exact leftFace_subset h hHK hKG (d R).adj
  have hfne (R : A) : ((f R).val).Nonempty :=
    CodexW92893.face_nonempty hK (hHK (d R).adj)
  have hfinj : Function.Injective f := by
    intro R S heq
    obtain ⟨z, hz⟩ := hfne R
    have hzR : z ∈ R.val := hfsub R hz
    have hzS : z ∈ S.val := hfsub S (by simpa only [heq] using hz)
    apply Subtype.ext
    rw [← hd R] at hzR
    rw [← hd S] at hzS
    rw [← hd R, ← hd S]
    exact CodexW92893.component_eq hzR hzS
  let a : B := ⟨leftFace K pos u v, ⟨⟨(u, v), huvK⟩, rfl⟩⟩
  let b : B := ⟨leftFace K pos v u, ⟨⟨(v, u), huvK.symm⟩, rfl⟩⟩
  have hab : a ≠ b := by
    intro heq
    exact leftFace_ne_of_reachable h hHG huv hn hr (congrArg Subtype.val heq)
  let C := connectedComponentIn (S2 \ drawSet H pos) (nrm (pos u + pos v))
  have hac : a.val ⊆ C := (leftFace_new_subset h hHG huv hn).1
  have hbc : b.val ⊆ C := (leftFace_new_subset h hHG huv hn).2
  have hnot : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨R, hR⟩ := hs a
    obtain ⟨S, hS⟩ := hs b
    have hRC : R.val = C := by
      obtain ⟨z, hz⟩ := hfne R
      have hzR := hfsub R hz
      have hzC : z ∈ C := hac (by simpa only [hR] using hz)
      rw [← hd R] at hzR ⊢
      exact CodexW92893.component_eq hzR hzC
    have hSC : S.val = C := by
      obtain ⟨z, hz⟩ := hfne S
      have hzS := hfsub S hz
      have hzC : z ∈ C := hbc (by simpa only [hS] using hz)
      rw [← hd S] at hzS ⊢
      exact CodexW92893.component_eq hzS hzC
    have hRS : R = S := Subtype.ext (hRC.trans hSC.symm)
    exact hab (hR.symm.trans ((congrArg f hRS).trans hS))
  have hcard := Fintype.card_lt_of_injective_not_surjective f hfinj hnot
  have hA : Fintype.card A = nFaces H pos := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  have hB : Fintype.card B = nFaces K pos := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  rw [hA, hB] at hcard
  exact hcard
/-- A unit vector orthogonal to `v`, chosen by a fixed rule. -/
noncomputable def frame1 (v : V3) : V3 :=
  if v ⨯₃ ![0, 0, 1] ≠ 0 then nrm (v ⨯₃ ![0, 0, 1]) else nrm (v ⨯₃ ![1, 0, 0])
/-- The direction of `w` seen from `v`, as an angle in the tangent plane at `v` (frame `frame1 v`,
`v ⨯₃ frame1 v`; counterclockwise seen from outside). -/
noncomputable def ang (pos : α → V3) (v w : α) : ℝ :=
  arg ⟨pos w ⬝ᵥ frame1 (pos v), pos w ⬝ᵥ (pos v ⨯₃ frame1 (pos v))⟩
/-- The clockwise turn at `v` from the arc towards `u` to the arc towards `w`, in `(0, 2π]`. -/
noncomputable def gap (pos : α → V3) (v u w : α) : ℝ :=
  toIocMod Real.two_pi_pos 0 (ang pos v u - ang pos v w)
open Classical in
/-- The first neighbour of `v` clockwise after `u` (`u` itself when it is the only neighbour). -/
noncomputable def nextNb [Fintype α] (G : SimpleGraph α) (pos : α → V3) (v u : α) : α :=
  if h : (Finset.univ.filter (G.Adj v)).Nonempty then
    Classical.choose ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) h)
  else u
theorem nextNb_adj [Fintype α] {G : SimpleGraph α} {pos : α → V3} {v u : α} (h : G.Adj v u) :
    G.Adj v (nextNb G pos v u) := by
  classical
  have hn : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨u, by simp [h]⟩
  rw [nextNb, dif_pos hn]
  exact (Finset.mem_filter.mp
    (Classical.choose_spec
      ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) hn)).1).2
theorem gap_nextNb_le [Fintype α] {G : SimpleGraph α} {pos : α → V3} {v u w : α} (h : G.Adj v u)
    (hw : G.Adj v w) : gap pos v u (nextNb G pos v u) ≤ gap pos v u w := by
  classical
  have hn : (Finset.univ.filter (G.Adj v)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩
  rw [nextNb, dif_pos hn]
  exact (Classical.choose_spec
    ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) hn)).2 w
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
namespace CodexW63033
lemma frame_good {v : V3} (hv : v ∈ S2) :
    frame1 v ∈ S2 ∧ v ⬝ᵥ frame1 v = 0 := by
  have hn : v ≠ 0 := by
    intro he
    simpa [S2, he] using hv
  have hx : v ⨯₃ ![0, 0, 1] = 0 → v ⨯₃ ![1, 0, 0] ≠ 0 := by
    intro hz he
    apply hn
    have h0 := congrFun hz 1
    have h1 := congrFun hz 0
    have h2 := congrFun he 1
    simp [cross_apply] at h0 h1 h2
    ext i
    fin_cases i <;> simp_all
  unfold frame1
  split_ifs with hh
  · exact ⟨nrm_mem_S2 hh, by simp [nrm]⟩
  · exact ⟨nrm_mem_S2 (hx (not_ne_iff.mp hh)), by simp [nrm]⟩
lemma expand {v f : V3} (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f = 1)
    (ho : v ⬝ᵥ f = 0) (x : V3) :
    x = (x ⬝ᵥ v) • v + (x ⬝ᵥ f) • f + (x ⬝ᵥ (v ⨯₃ f)) • (v ⨯₃ f) := by
  have ho' : f ⬝ᵥ v = 0 := by rw [dotProduct_comm, ho]
  have hg : (v ⨯₃ f) ⬝ᵥ (v ⨯₃ f) = 1 := by
    rw [cross_dot_cross, hv, hf, ho, ho']
    norm_num
  have hgv : (v ⨯₃ f) ⨯₃ v = f := by
    rw [cross_cross_eq_smul_sub_smul, hv, ho']
    simp
  have hgf : (v ⨯₃ f) ⨯₃ f = -v := by
    rw [cross_cross_eq_smul_sub_smul, ho, hf]
    simp
  have he := cross_cross_eq_smul_sub_smul' (v ⨯₃ f) x (v ⨯₃ f)
  rw [hg, one_smul, cross_cross_eq_smul_sub_smul' x v f,
    map_sub, map_smul, map_smul, hgv, hgf] at he
  ext i
  have hi := congrFun he i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
  rw [dotProduct_comm v x] at hi
  linarith
lemma tangent_ne {v x f : V3} (hv : v ∈ S2) (hx : x ∈ S2)
    (hf : f ∈ S2) (ho : v ⬝ᵥ f = 0) (hne : x ≠ v) (ha : v + x ≠ 0) :
    (⟨x ⬝ᵥ f, x ⬝ᵥ (v ⨯₃ f)⟩ : ℂ) ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [Complex.zero_re, Complex.zero_im] at hr hi
  have he := CodexW63033.expand hv hf ho x
  simp only [hr, hi, zero_smul, add_zero] at he
  have hn : (x ⬝ᵥ v) * (x ⬝ᵥ v) = 1 := by
    have hh : x ⬝ᵥ x = 1 := hx
    rw [he, smul_dotProduct, dotProduct_smul, hv] at hh
    simpa using hh
  rcases mul_self_eq_one_iff.mp hn with hp | hp
  · apply hne
    simpa [hp] using he
  · apply ha
    rw [he, hp]
    simp
lemma cone_mem {v x y : V3} (hy : y ∈ S2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (he : y = a • v + b • x) : y ∈ sarc v x := by
  have hs : 0 < a + b := by linarith
  refine ⟨hy, b / (a + b), ⟨div_nonneg hb.le hs.le, (div_le_one hs).mpr ?_⟩,
    a + b, hs, ?_⟩
  · linarith
  · rw [he]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
end CodexW63033
theorem ang_ne {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos) {v u w : α}
    (hu : G.Adj v u) (hw : G.Adj v w) (hne : u ≠ w) : ang pos v u ≠ ang pos v w := by
  intro heq
  obtain ⟨hf, ho⟩ := CodexW63033.frame_good (hd.unit v)
  let f := frame1 (pos v)
  let zu : ℂ := ⟨pos u ⬝ᵥ f, pos u ⬝ᵥ (pos v ⨯₃ f)⟩
  let zw : ℂ := ⟨pos w ⬝ᵥ f, pos w ⬝ᵥ (pos v ⨯₃ f)⟩
  have hzu : zu ≠ 0 := CodexW63033.tangent_ne (hd.unit v) (hd.unit u) hf ho
    (fun hh => hu.ne (hd.inj hh).symm) (hd.anti hu)
  have hzw : zw ≠ 0 := CodexW63033.tangent_ne (hd.unit v) (hd.unit w) hf ho
    (fun hh => hw.ne (hd.inj hh).symm) (hd.anti hw)
  have harg : zw.arg = zu.arg := heq.symm
  let c : ℝ := ‖zu‖ / ‖zw‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hzu) (norm_pos_iff.mpr hzw)
  have he : c • zw = zu := by
    simpa only [c, Complex.real_smul, Complex.ofReal_div] using
      (Complex.arg_eq_arg_iff hzw hzu).mp harg
  have hr : c * (pos w ⬝ᵥ f) = pos u ⬝ᵥ f := by
    simpa [zu, zw] using congrArg Complex.re he
  have hi : c * (pos w ⬝ᵥ (pos v ⨯₃ f)) = pos u ⬝ᵥ (pos v ⨯₃ f) :=
    by simpa [zu, zw] using congrArg Complex.im he
  let a : ℝ := pos u ⬝ᵥ pos v - c * (pos w ⬝ᵥ pos v)
  have hrel : pos u = a • pos v + c • pos w := by
    have hu' := CodexW63033.expand (hd.unit v) hf ho (pos u)
    have hw' := CodexW63033.expand (hd.unit v) hf ho (pos w)
    ext i
    have hui := congrFun hu' i
    have hwi := congrFun hw' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hui hwi ⊢
    change pos u i = a * pos v i + c * pos w i
    dsimp [a]
    dsimp [f] at hr hi
    rw [← hr, ← hi] at hui
    nlinarith [hui, hwi]
  rcases le_or_gt 0 a with ha | ha
  · have hm := CodexW63033.cone_mem (hd.unit u) ha hc hrel
    rcases hd.vert hw hm with hh | hh
    · exact hu.ne hh.symm
    · exact hne hh
  · have hrel' : pos w = (-a / c) • pos v + (1 / c) • pos u := by
      ext i
      have hh := congrFun hrel i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
      field_simp
      nlinarith
    have hm := CodexW63033.cone_mem (hd.unit w)
      (div_nonneg (by linarith) hc.le) (div_pos zero_lt_one hc) hrel'
    rcases hd.vert hu hm with hh | hh
    · exact hw.ne hh.symm
    · exact hne hh.symm
theorem nextNb_eq_self [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {v u : α} (h : G.Adj v u) (he : nextNb G pos v u = u) : ∀ w, G.Adj v w → w = u := by
  intro w hw
  by_contra hwu
  have hne := ang_ne hd h hw (Ne.symm hwu)
  have hmin := gap_nextNb_le (pos := pos) h hw
  rw [he] at hmin
  have hself : gap pos v u u = 2 * Real.pi := by
    simp only [gap, sub_self, toIocMod_apply_left, zero_add]
  rw [hself] at hmin
  have hu₁ : -Real.pi < ang pos v u := Complex.neg_pi_lt_arg _
  have hu₂ : ang pos v u ≤ Real.pi := Complex.arg_le_pi _
  have hw₁ : -Real.pi < ang pos v w := Complex.neg_pi_lt_arg _
  have hw₂ : ang pos v w ≤ Real.pi := Complex.arg_le_pi _
  have hlt : gap pos v u w < 2 * Real.pi := by
    unfold gap
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [← toIocMod_add_right Real.two_pi_pos 0 (ang pos v u - ang pos v w)]
      rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      linarith
    · rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      linarith
  exact (not_lt_of_ge hmin) hlt
/-- The next dart along the face on the left. -/
noncomputable def phi [Fintype α] (G : SimpleGraph α) (pos : α → V3) (d : G.Dart) : G.Dart :=
  ⟨(d.snd, nextNb G pos d.snd d.fst), nextNb_adj d.adj.symm⟩
/-- The sector at `v` of radius `ρ` (in the tangent plane) swept counterclockwise from direction `θ`
through the angle `γ`, pushed to the sphere. -/
def sector (v : V3) (ρ θ γ : ℝ) : Set V3 :=
  {z | ∃ r ∈ Ioo (0 : ℝ) ρ, ∃ β ∈ Ioo (0 : ℝ) γ,
    z = nrm (v + r • (Real.cos (θ + β) • frame1 v + Real.sin (θ + β) • (v ⨯₃ frame1 v)))}
theorem isPreconnected_sector (v : V3) (ρ θ γ : ℝ) : IsPreconnected (sector v ρ θ γ) := by
  let F : ℝ × ℝ → V3 := fun p =>
    v + p.1 • (Real.cos (θ + p.2) • frame1 v +
      Real.sin (θ + p.2) • (v ⨯₃ frame1 v))
  have he : sector v ρ θ γ =
      (fun p => nrm (F p)) '' (Ioo (0 : ℝ) ρ ×ˢ Ioo (0 : ℝ) γ) := by
    ext z
    constructor
    · rintro ⟨r, hr, β, hβ, hz⟩
      exact ⟨(r, β), ⟨hr, hβ⟩, hz.symm⟩
    · rintro ⟨⟨r, β⟩, ⟨hr, hβ⟩, hz⟩
      exact ⟨r, hr, β, hβ, hz.symm⟩
  rw [he]
  apply (isPreconnected_Ioo.prod isPreconnected_Ioo).image
  apply Continuous.continuousOn
  by_cases hv : v = 0
  · subst v
    simpa [F, frame1, nrm] using
      (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : V3)))
  · have hf : v ⬝ᵥ frame1 v = 0 := by
      unfold frame1
      split <;> simp [nrm, dotProduct_smul, dot_self_cross]
    have hn : ∀ p, F p ≠ 0 := by
      intro p hp
      have hd := congrArg (fun w : V3 => v ⬝ᵥ w) hp
      have hz : v ⬝ᵥ v = 0 := by
        simpa [F, dotProduct_add, dotProduct_smul, hf, dot_self_cross] using hd
      exact hv (dotProduct_self_eq_zero.mp hz)
    have hc : Continuous F := by
      dsimp [F]
      fun_prop
    have hd : Continuous (fun p => F p ⬝ᵥ F p) := hc.dotProduct hc
    have hs : ∀ p, Real.sqrt (F p ⬝ᵥ F p) ≠ 0 := by
      intro p
      apply (Real.sqrt_ne_zero (Finset.sum_nonneg fun i _ => mul_self_nonneg (F p i))).2
      exact fun h => hn p (dotProduct_self_eq_zero.mp h)
    exact ((Real.continuous_sqrt.comp hd).inv₀ hs).smul hc
namespace CodexW76254
theorem frame_facts {v : V3} (hv : v ∈ S2) :
    frame1 v ⬝ᵥ frame1 v = 1 ∧ v ⬝ᵥ frame1 v = 0 := by
  have hn : v ⨯₃ ![0, 0, 1] ≠ 0 ∨ v ⨯₃ ![1, 0, 0] ≠ 0 := by
    by_contra hh
    push Not at hh
    have h0 := congrFun hh.1 0
    have h1 := congrFun hh.1 1
    have h2 := congrFun hh.2 1
    simp [cross_apply] at h0 h1 h2
    have hz : v = 0 := by
      ext i
      fin_cases i <;> simp_all
    simpa [S2, hz] using hv
  unfold frame1
  split_ifs with hh
  · exact ⟨nrm_mem_S2 hh, by simp [nrm, dotProduct_smul]⟩
  · exact ⟨nrm_mem_S2 (hn.resolve_left hh), by simp [nrm, dotProduct_smul]⟩
noncomputable def coord (v x : V3) : ℂ :=
  ⟨x ⬝ᵥ frame1 v, x ⬝ᵥ (v ⨯₃ frame1 v)⟩
theorem coord_add (v x y : V3) : coord v (x + y) = coord v x + coord v y := by
  apply Complex.ext <;> simp [coord, add_dotProduct]
theorem coord_smul (v x : V3) (r : ℝ) : coord v (r • x) = (r : ℂ) * coord v x := by
  apply Complex.ext <;> simp [coord, smul_dotProduct]
theorem coord_self {v : V3} (hv : v ∈ S2) : coord v v = 0 := by
  apply Complex.ext <;> simp [coord, (frame_facts hv).2]
theorem coord_dir {v : V3} (hv : v ∈ S2) (θ : ℝ) :
    coord v (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)) =
      Complex.exp ((θ : ℂ) * I) := by
  have hf := frame_facts hv
  have hfv : frame1 v ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hf.2
  have hvg : (v ⨯₃ frame1 v) ⬝ᵥ frame1 v = 0 := by
    rw [dotProduct_comm]; exact dot_cross_self _ _
  have hg : (v ⨯₃ frame1 v) ⬝ᵥ (v ⨯₃ frame1 v) = 1 := by
    rw [cross_dot_cross, hf.1, hf.2, hfv]
    change (v ⬝ᵥ v) * 1 - 0 * 0 = 1
    rw [show v ⬝ᵥ v = 1 from hv]
    norm_num
  apply Complex.ext <;> simp [coord, add_dotProduct, smul_dotProduct, hf.1, hvg, hg,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
theorem dir_ne {v : V3} (hv : v ∈ S2) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    v + r • (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)) ≠ 0 := by
  intro he
  have hc := congrArg (coord v) he
  rw [coord_add, coord_self hv, coord_smul, coord_dir hv, zero_add] at hc
  have hz : coord v 0 = 0 := by apply Complex.ext <;> simp [coord]
  rw [hz] at hc
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)) hc
theorem scale_pos {x : V3} (hx : x ≠ 0) : 0 < (Real.sqrt (x ⬝ᵥ x))⁻¹ := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  have hnon : 0 ≤ x ⬝ᵥ x := by
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  exact lt_of_le_of_ne hnon (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
theorem chord_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    (t : ℝ) : (1 - t) • a + t • b ≠ 0 := by
  intro he
  have hh := congrArg (fun x => (a + b) ⬝ᵥ x) he
  have hba : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  simp only [dotProduct_add, dotProduct_smul, add_dotProduct, dotProduct_zero] at hh
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  rw [ha', hb', hba] at hh
  simp only [smul_eq_mul] at hh
  apply hab
  apply dotProduct_self_eq_zero.mp
  simp only [add_dotProduct, dotProduct_add, ha', hb', hba]
  nlinarith
theorem sarc_swap {a b z : V3} (hz : z ∈ sarc a b) : z ∈ sarc b a := by
  rcases hz with ⟨hz, t, ht, c, hc, he⟩
  refine ⟨hz, 1-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, c, hc, ?_⟩
  convert he using 1 <;> congr 1
  module
theorem angle_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {β : ℝ} (hb : 0 < β) (hbg : β < gap pos v u (nextNb G pos v u)) :
    exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ≠
      exp ((ang pos v x : ℂ) * I) := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hn' := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hn'
  have hg := toIocMod_mem_Ioc Real.two_pi_pos 0
    (ang pos v u - ang pos v (nextNb G pos v u))
  change 0 < gap pos v u (nextNb G pos v u) ∧
    gap pos v u (nextNb G pos v u) ≤ 0 + 2 * Real.pi at hg
  obtain ⟨m, hm⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp
    (rfl : toIocMod Real.two_pi_pos 0
      (ang pos v u - ang pos v (nextNb G pos v u)) =
      gap pos v u (nextNb G pos v u))).2
  have hq : gap pos v u x = gap pos v u (nextNb G pos v u) - β := by
    apply (toIocMod_eq_iff Real.two_pi_pos).mpr
    refine ⟨⟨by linarith, by linarith⟩, m + n, ?_⟩
    change ang pos v u - ang pos v (nextNb G pos v u) =
      gap pos v u (nextNb G pos v u) + m • (2 * Real.pi) at hm
    simp only [zsmul_eq_mul, Int.cast_add] at hm ⊢
    nlinarith
  have hmin := gap_nextNb_le (pos := pos) h hx
  rw [hq] at hmin
  linarith
theorem ray_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {r β t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hb : 0 < β) (hbg : β < gap pos v u (nextNb G pos v u)) :
    (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ≠
      (t : ℂ) * coord (pos v) (pos x) := by
  intro he
  have ha := congrArg Complex.arg he
  rw [Complex.arg_real_mul _ hr, Complex.arg_real_mul _ ht] at ha
  apply angle_exclusion h hx hb hbg
  have hh := Complex.norm_mul_exp_arg_mul_I
    (exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I))
  rw [Complex.norm_exp_ofReal_mul_I, ofReal_one, one_mul, ha] at hh
  exact hh.symm
theorem arc_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {r β : ℝ} (hr : 0 < r) (hb : 0 < β)
    (hbg : β < gap pos v u (nextNb G pos v u)) :
    nrm (pos v + r • (Real.cos (ang pos v (nextNb G pos v u) + β) • frame1 (pos v) +
      Real.sin (ang pos v (nextNb G pos v u) + β) • (pos v ⨯₃ frame1 (pos v)))) ∉
      sarc (pos v) (pos x) := by
  let θ := ang pos v (nextNb G pos v u) + β
  let y := pos v + r • (Real.cos θ • frame1 (pos v) +
    Real.sin θ • (pos v ⨯₃ frame1 (pos v)))
  have hy : y ≠ 0 := dir_ne (hd.unit v) hr θ
  have hs := scale_pos hy
  rintro ⟨_, t, ht, c, hc, he⟩
  have he' := congrArg (coord (pos v)) he
  change coord (pos v) (nrm y) = _ at he'
  simp only [nrm, coord_smul, coord_add, coord_self (hd.unit v), mul_zero, zero_add] at he'
  have hey : coord (pos v) y = (r : ℂ) * exp ((θ : ℂ) * I) := by
    simp only [y, coord_add, coord_self (hd.unit v), coord_smul, coord_dir (hd.unit v), zero_add]
  rw [hey] at he'
  have heq : (((Real.sqrt (y ⬝ᵥ y))⁻¹ * r : ℝ) : ℂ) * exp ((θ : ℂ) * I) =
      ((c * t : ℝ) : ℂ) * coord (pos v) (pos x) := by
    simpa only [ofReal_mul, mul_assoc] using he'
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with ht0 | ht0
    · have hezero : (((Real.sqrt (y ⬝ᵥ y))⁻¹ * r : ℝ) : ℂ) * exp ((θ : ℂ) * I) = 0 := by
        simpa [← ht0] using heq
      exact False.elim ((mul_ne_zero (ofReal_ne_zero.mpr (mul_pos hs hr).ne')
        (exp_ne_zero _)) hezero)
    · exact ht0
  exact ray_exclusion h hx (mul_pos hs hr) (mul_pos hc ht') hb hbg heq
end CodexW76254
theorem exists_sector [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {v u : α} (h : G.Adj v u) :
    ∃ ρ > 0, sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) ⊆
      S2 \ drawSet G pos := by
  classical
  have hv : ∀ᶠ z in 𝓝 (pos v), ∀ x : α, z = pos x → x = v := by
    rw [Filter.eventually_all]
    intro x
    by_cases hx : x = v
    · exact Filter.Eventually.of_forall (fun _ _ => hx)
    · filter_upwards [eventually_ne_nhds (hd.inj.ne (Ne.symm hx))] with z hz he
      exact (hz he).elim
  have he : ∀ᶠ z in 𝓝 (pos v), ∀ a b : α, G.Adj a b → a ≠ v → b ≠ v →
      z ∉ sarc (pos a) (pos b) := by
    simp only [Filter.eventually_all]
    intro a b hab hav hbv
    have hc : IsClosed (sarc (pos a) (pos b)) :=
      isClosed_sarc (fun t _ => CodexW76254.chord_ne (hd.unit a) (hd.unit b) (hd.anti hab) t)
    apply hc.isOpen_compl.mem_nhds
    intro hm
    rcases hd.vert hab hm with ha | hb
    · exact hav ha.symm
    · exact hbv hb.symm
  have hvv : pos v ⬝ᵥ pos v = 1 := hd.unit v
  have hnv : nrm (pos v) = pos v := by simp [nrm, hvv]
  have hc : ContinuousAt nrm (pos v) := by
    have hs : Continuous (fun x : V3 => Real.sqrt (x ⬝ᵥ x)) := by
      unfold dotProduct
      fun_prop
    exact (hs.continuousAt.inv₀ (by simp [hvv])).smul continuousAt_id
  have hn := hc.eventually (show ∀ᶠ z in 𝓝 (nrm (pos v)),
    (∀ x : α, z = pos x → x = v) ∧
    (∀ a b : α, G.Adj a b → a ≠ v → b ≠ v → z ∉ sarc (pos a) (pos b)) by
      rw [hnv]
      exact hv.and he)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let K := ‖frame1 (pos v)‖ + ‖pos v ⨯₃ frame1 (pos v)‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨δ / K, div_pos hδ hK, ?_⟩
  rintro z ⟨r, hr, β, hb, rfl⟩
  let θ := ang pos v (nextNb G pos v u) + β
  let d := Real.cos θ • frame1 (pos v) + Real.sin θ • (pos v ⨯₃ frame1 (pos v))
  let y := pos v + r • d
  have hy : y ≠ 0 := CodexW76254.dir_ne (hd.unit v) hr.1 θ
  have hdle : ‖d‖ ≤ ‖frame1 (pos v)‖ + ‖pos v ⨯₃ frame1 (pos v)‖ := by
    calc
      ‖d‖ ≤ ‖Real.cos θ • frame1 (pos v)‖ +
          ‖Real.sin θ • (pos v ⨯₃ frame1 (pos v))‖ := norm_add_le _ _
      _ = |Real.cos θ| * ‖frame1 (pos v)‖ +
          |Real.sin θ| * ‖pos v ⨯₃ frame1 (pos v)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖frame1 (pos v)‖ + ‖pos v ⨯₃ frame1 (pos v)‖ := by
        nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ,
          norm_nonneg (frame1 (pos v)), norm_nonneg (pos v ⨯₃ frame1 (pos v))]
  have hyball : y ∈ Metric.ball (pos v) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖pos v + r • d - pos v‖ < δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    have hrK := (lt_div_iff₀ hK).mp hr.2
    dsimp [K] at hrK
    nlinarith [mul_le_mul_of_nonneg_left hdle hr.1.le, hr.1]
  have hloc := hball hyball
  have hzv : nrm y ≠ pos v := by
    intro hh
    have hh' := congrArg (CodexW76254.coord (pos v)) hh
    have hyc : CodexW76254.coord (pos v) y = (r : ℂ) * exp ((θ : ℂ) * I) := by
      simp only [y, d, CodexW76254.coord_add, CodexW76254.coord_self (hd.unit v),
        CodexW76254.coord_smul, CodexW76254.coord_dir (hd.unit v), zero_add]
    rw [nrm, CodexW76254.coord_smul, hyc, CodexW76254.coord_self (hd.unit v)] at hh'
    exact (mul_ne_zero (ofReal_ne_zero.mpr (CodexW76254.scale_pos hy).ne')
      (mul_ne_zero (ofReal_ne_zero.mpr hr.1.ne') (exp_ne_zero _))) hh'
  refine ⟨nrm_mem_S2 hy, ?_⟩
  intro hz
  rcases hz with ⟨x, hx⟩ | hz
  · have hxv := hloc.1 x hx.symm
    subst x
    exact hzv hx.symm
  · simp only [mem_iUnion] at hz
    obtain ⟨a, b, hab, hz⟩ := hz
    by_cases ha : a = v
    · subst a
      exact CodexW76254.arc_exclusion hd h hab hr.1 hb.1 hb.2 hz
    by_cases hb' : b = v
    · subst b
      exact CodexW76254.arc_exclusion hd h hab.symm hr.1 hb.1 hb.2
        (CodexW76254.sarc_swap hz)
    exact hloc.2 a b hab ha hb' hz
namespace CodexW34201
lemma frame (b : V3) (hb : b ∈ S2) :
    frame1 b ⬝ᵥ frame1 b = 1 ∧ b ⬝ᵥ frame1 b = 0 := by
  have aux (c : V3) (hc : b ⨯₃ c ≠ 0) :
      nrm (b ⨯₃ c) ⬝ᵥ nrm (b ⨯₃ c) = 1 ∧ b ⬝ᵥ nrm (b ⨯₃ c) = 0 := by
    refine ⟨nrm_mem_S2 hc, ?_⟩
    simp [nrm, dotProduct_smul, dot_self_cross]
  unfold frame1
  split_ifs with h
  · exact aux _ h
  · apply aux
    intro he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    have h3 := congrFun (not_not.mp h) 0
    have h4 := congrFun (not_not.mp h) 1
    simp [cross_apply] at h0 h1 h2 h3 h4
    change b ⬝ᵥ b = 1 at hb
    simp [dotProduct, Fin.sum_univ_succ, h1, h2, h3, h4] at hb
lemma expand (b f a : V3) (hb : b ⬝ᵥ b = 1) (hf : f ⬝ᵥ f = 1)
    (hbf : b ⬝ᵥ f = 0) :
    a = (a ⬝ᵥ b) • b + (a ⬝ᵥ f) • f + (a ⬝ᵥ (b ⨯₃ f)) • (b ⨯₃ f) := by
  have hfb : f ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbf]
  have hg : (b ⨯₃ f) ⬝ᵥ (b ⨯₃ f) = 1 := by
    rw [cross_dot_cross, hb, hf, hbf, hfb]; norm_num
  have he := cross_cross_eq_smul_sub_smul' (b ⨯₃ f) a (b ⨯₃ f)
  rw [hg, one_smul, cross_cross_eq_smul_sub_smul' a b f, map_sub, map_smul,
    map_smul, cross_cross_eq_smul_sub_smul, cross_cross_eq_smul_sub_smul,
    hb, hf, hbf, hfb] at he
  simp only [one_smul, zero_smul, sub_zero, zero_sub, smul_neg] at he
  rw [dotProduct_comm b a] at he
  calc
    a = ((a ⬝ᵥ f) • f - -((a ⬝ᵥ b) • b)) +
        (a ⬝ᵥ (b ⨯₃ f)) • (b ⨯₃ f) := (sub_eq_iff_eq_add).mp he.symm
    _ = _ := by module
lemma scale (c : ℝ) (hc : 0 < c) (x : V3) : nrm (c • x) = nrm x := by
  have he : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold nrm
  rw [he, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc,
    _root_.mul_inv_rev, smul_smul]
  congr 1
  field_simp [hc.ne']
end CodexW34201
theorem strip_end_mem_sector [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (h : G.Adj u v) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      nrm (pos u + s • (pos v - pos u) + t • (pos u ⨯₃ pos v)) ∈
        sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) := by
  let b := pos v
  let a := pos u
  let f := frame1 b
  let g := b ⨯₃ f
  let z : ℂ := ⟨a ⬝ᵥ f, a ⬝ᵥ g⟩
  let L := ‖z‖
  let d := a ⬝ᵥ b
  have hb : b ⬝ᵥ b = 1 := hd.unit v
  have ha : a ⬝ᵥ a = 1 := hd.unit u
  obtain ⟨hf, hbf⟩ := CodexW34201.frame b (hd.unit v)
  have hex : a = d • b + z.re • f + z.im • g :=
    CodexW34201.expand b f a hb hf hbf
  have hz : z ≠ 0 := by
    intro he
    have hx : a = d • b := by simpa [he] using hex
    have hd2 : d * d = 1 := by
      rw [hx, smul_dotProduct, dotProduct_smul, hb] at ha
      simpa using ha
    have hd1 : d = 1 ∨ d = -1 := by
      have hh : (d - 1) * (d + 1) = 0 := by nlinarith [hd2]
      rcases mul_eq_zero.mp hh with hh | hh
      · left; linarith
      · right; linarith
    rcases hd1 with he | he
    · have hab : pos u = pos v := by simpa [he] using hx
      exact h.ne (hd.inj hab)
    · apply hd.anti h
      change a + b = 0
      rw [hx, he]
      simp
  have hL : 0 < L := norm_pos_iff.mpr hz
  have hcos : L * Real.cos (ang pos v u) = z.re := Complex.norm_mul_cos_arg z
  have hsin : L * Real.sin (ang pos v u) = z.im := Complex.norm_mul_sin_arg z
  have hexa : a = d • b + L •
      (Real.cos (ang pos v u) • f + Real.sin (ang pos v u) • g) := by
    rw [smul_add, smul_smul, smul_smul, hcos, hsin]
    simpa only [add_assoc] using hex
  have hcross : a ⨯₃ b = L •
      (Real.sin (ang pos v u) • f - Real.cos (ang pos v u) • g) := by
    have he := congrArg (fun x : V3 => x ⨯₃ b) hex
    have hfb : f ⨯₃ b = -g := (cross_anticomm b f).symm
    have hgb : g ⨯₃ b = f := by
      dsimp [g]
      rw [cross_cross_eq_smul_sub_smul, hb, dotProduct_comm f b, hbf]
      simp
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cross_self, smul_zero, zero_add, hfb, hgb] at he
    rw [he, smul_sub, smul_smul, smul_smul, hcos, hsin]
    module
  let w := nextNb G pos v u
  let γ := gap pos v u w
  let θ := ang pos v w
  have hγ : 0 < γ := left_lt_toIocMod Real.two_pi_pos 0 _
  have hc : ∀ᶠ q : ℝ in 𝓝 0, 0 < Real.cos q :=
    continuousAt_const.eventually_lt Real.continuous_cos.continuousAt (by simp)
  have he : ∀ᶠ q : ℝ in 𝓝 0, Real.sin q < ε * Real.cos q :=
    Real.continuous_sin.continuousAt.eventually_lt
      (continuousAt_const.mul Real.continuous_cos.continuousAt) (by simpa using hε)
  have hqex : ∀ᶠ q : ℝ in 𝓝[>] 0,
      q ∈ Ioo 0 γ ∧ q < Real.pi ∧ 0 < Real.cos q ∧ Real.sin q < ε * Real.cos q := by
    filter_upwards [Ioo_mem_nhdsGT hγ, Ioo_mem_nhdsGT Real.pi_pos,
      hc.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds]
      with q hq hp hc' he'
    exact ⟨hq, hp.2, hc', he'⟩
  obtain ⟨q, hq, hqp, hqc, hqe⟩ := hqex.exists
  have hqs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq.1 hqp
  let k : ℝ → ℝ := fun δ => 1 + δ * Real.cos q * (d - 1)
  have hkcont : ContinuousAt k 0 := by dsimp [k]; fun_prop
  have hk0 : k 0 = 1 := by simp [k]
  have hke : ∀ᶠ δ : ℝ in 𝓝 0, 0 < k δ :=
    continuousAt_const.eventually_lt hkcont (by rw [hk0]; norm_num)
  have hrcont : ContinuousAt (fun δ : ℝ => δ * L / k δ) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · exact hkcont
    · rw [hk0]; norm_num
  have hre : ∀ᶠ δ : ℝ in 𝓝 0, δ * L / k δ < ρ :=
    hrcont.eventually_lt continuousAt_const (by simpa using hρ)
  have hδex : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ ∈ Ioo 0 (1 / 2) ∧ 0 < k δ ∧ δ * L / k δ < ρ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hke.filter_mono nhdsWithin_le_nhds, hre.filter_mono nhdsWithin_le_nhds]
      with δ hδ hk hr
    exact ⟨hδ, hk, hr⟩
  obtain ⟨δ, hδ, hk, hr⟩ := hδex.exists
  have hdc : 0 < δ * Real.cos q := mul_pos hδ.1 hqc
  have hdc' : δ * Real.cos q < 1 / 2 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hδ.1.le (Real.cos_le_one q)) hδ.2
  refine ⟨1 - δ * Real.cos q, ⟨by linarith, by linarith⟩,
    δ * Real.sin q, ⟨mul_pos hδ.1 hqs, ?_⟩, ?_⟩
  · rw [min_eq_right (by linarith :
        1 - (1 - δ * Real.cos q) ≤ 1 - δ * Real.cos q)]
    nlinarith [mul_lt_mul_of_pos_left hqe hδ.1]
  · have hct : Real.cos (θ + γ) = Real.cos (ang pos v u) := by
      dsimp [θ, γ, gap]
      rw [toIocMod]
      have heq : ang pos v w + (ang pos v u - ang pos v w -
          toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) • (2 * Real.pi)) =
          ang pos v u - (toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) : ℝ) * (2 * Real.pi) := by
        simp only [zsmul_eq_mul]
        ring
      rw [heq, Real.cos_sub_int_mul_two_pi]
    have hst : Real.sin (θ + γ) = Real.sin (ang pos v u) := by
      dsimp [θ, γ, gap]
      rw [toIocMod]
      have heq : ang pos v w + (ang pos v u - ang pos v w -
          toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) • (2 * Real.pi)) =
          ang pos v u - (toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) : ℝ) * (2 * Real.pi) := by
        simp only [zsmul_eq_mul]
        ring
      rw [heq, Real.sin_sub_int_mul_two_pi]
    have hct' : Real.cos (θ + (γ - q)) =
        Real.cos (ang pos v u) * Real.cos q + Real.sin (ang pos v u) * Real.sin q := by
      rw [show θ + (γ - q) = (θ + γ) - q by ring, Real.cos_sub, hct, hst]
    have hst' : Real.sin (θ + (γ - q)) =
        Real.sin (ang pos v u) * Real.cos q - Real.cos (ang pos v u) * Real.sin q := by
      rw [show θ + (γ - q) = (θ + γ) - q by ring, Real.sin_sub, hct, hst]
    refine ⟨δ * L / k δ, ⟨div_pos (mul_pos hδ.1 hL) hk, hr⟩,
      γ - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩
    change nrm (a + (1 - δ * Real.cos q) • (b - a) + (δ * Real.sin q) • (a ⨯₃ b)) =
      nrm (b + (δ * L / k δ) •
        (Real.cos (θ + (γ - q)) • f + Real.sin (θ + (γ - q)) • g))
    conv_rhs => rw [← CodexW34201.scale (k δ) hk]
    congr 1
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hk.ne', hct', hst', hcross]
    simp only [hexa]
    dsimp [k]
    module
namespace CodexW12176
theorem frame_ok {v : V3} (hv : v ∈ S2) :
    frame1 v ⬝ᵥ frame1 v = 1 ∧ v ⬝ᵥ frame1 v = 0 := by
  have hvv : v ⬝ᵥ v = 1 := hv
  have hn : v ⨯₃ ![1, 0, 0] ≠ 0 ∨ v ⨯₃ ![0, 0, 1] ≠ 0 := by
    by_contra hh
    push Not at hh
    have h0 := congrFun hh.1 0
    have h1 := congrFun hh.1 1
    have h2 := congrFun hh.1 2
    have h3 := congrFun hh.2 0
    have h4 := congrFun hh.2 1
    simp [cross_apply] at h0 h1 h2 h3 h4
    simp [dotProduct, Fin.sum_univ_succ, h1, h2, h3, h4] at hvv
  unfold frame1
  split_ifs with hc
  · exact ⟨nrm_mem_S2 hc, by simp [nrm, dotProduct_smul, dot_self_cross]⟩
  · exact ⟨nrm_mem_S2 (hn.resolve_right hc),
      by simp [nrm, dotProduct_smul, dot_self_cross]⟩
theorem basis (v e w : V3) (hv : v ⬝ᵥ v = 1) (he : e ⬝ᵥ e = 1)
    (hve : v ⬝ᵥ e = 0) :
    w = (w ⬝ᵥ v) • v + (w ⬝ᵥ e) • e + (w ⬝ᵥ (v ⨯₃ e)) • (v ⨯₃ e) := by
  have hid : ((v ⬝ᵥ v) * (e ⬝ᵥ e) - (v ⬝ᵥ e) ^ 2) • w =
      ((e ⬝ᵥ e) * (w ⬝ᵥ v) - (v ⬝ᵥ e) * (w ⬝ᵥ e)) • v +
      ((v ⬝ᵥ v) * (w ⬝ᵥ e) - (v ⬝ᵥ e) * (w ⬝ᵥ v)) • e +
      (w ⬝ᵥ (v ⨯₃ e)) • (v ⨯₃ e) := by
    ext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ, cross_apply] <;> ring
  simpa [hv, he, hve] using hid
theorem nrm_scale (v : V3) {c : ℝ} (hc : 0 < c) : nrm (c • v) = nrm v := by
  have hh : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
    simp [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold nrm
  rw [hh, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc]
  rw [_root_.mul_inv_rev, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
theorem tangent_ne {v w : V3} (hv : v ∈ S2) (hw : w ∈ S2)
    (hne : w ≠ v) (hanti : v + w ≠ 0) :
    (⟨w ⬝ᵥ frame1 v, w ⬝ᵥ (v ⨯₃ frame1 v)⟩ : ℂ) ≠ 0 := by
  intro hz
  have hre : w ⬝ᵥ frame1 v = 0 := congrArg Complex.re hz
  have him : w ⬝ᵥ (v ⨯₃ frame1 v) = 0 := congrArg Complex.im hz
  obtain ⟨he, hve⟩ := CodexW12176.frame_ok hv
  have hb := CodexW12176.basis v (frame1 v) w hv he hve
  simp only [hre, him, zero_smul, add_zero] at hb
  have hw' : w ⬝ᵥ w = 1 := hw
  rw [hb, smul_dotProduct, dotProduct_smul] at hw'
  have hv' : v ⬝ᵥ v = 1 := hv
  simp only [hv', smul_eq_mul, mul_one] at hw'
  have hd : (w ⬝ᵥ v - 1) * (w ⬝ᵥ v + 1) = 0 := by nlinarith [hw']
  rcases mul_eq_zero.mp hd with hd | hd
  · have hd' : w ⬝ᵥ v = 1 := by linarith
    exact hne (by simpa [hd'] using hb)
  · have hd' : w ⬝ᵥ v = -1 := by linarith
    apply hanti
    rw [hb, hd']
    simp
end CodexW12176
theorem strip_start_mem_sector [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (h : G.Adj u v) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      nrm (pos v + s • (pos (nextNb G pos v u) - pos v) + t • (pos v ⨯₃ pos (nextNb G pos v u))) ∈
        sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) := by
  let w := nextNb G pos v u
  let γ := gap pos v u w
  let V := pos v
  let W := pos w
  let e := frame1 V
  let f := V ⨯₃ e
  let z : ℂ := ⟨W ⬝ᵥ e, W ⬝ᵥ f⟩
  let L := ‖z‖
  let θ := arg z
  let d := W ⬝ᵥ V
  have hv : V ⬝ᵥ V = 1 := hd.unit v
  have hw : W ⬝ᵥ W = 1 := hd.unit w
  obtain ⟨he, hve⟩ := CodexW12176.frame_ok (hd.unit v)
  have hγ : 0 < γ := left_lt_toIocMod Real.two_pi_pos 0 _
  have hn : 0 < L := norm_pos_iff.mpr
    (CodexW12176.tangent_ne (hd.unit v) (hd.unit w)
      (hd.inj.ne (nextNb_adj h.symm).ne.symm) (hd.anti (nextNb_adj h.symm)))
  have hcθ : L * Real.cos θ = W ⬝ᵥ e := Complex.norm_mul_cos_arg z
  have hsθ : L * Real.sin θ = W ⬝ᵥ f := Complex.norm_mul_sin_arg z
  have hW : W = d • V + L • (Real.cos θ • e + Real.sin θ • f) := by
    rw [smul_add, smul_smul, smul_smul, hcθ, hsθ]
    simpa only [add_assoc] using CodexW12176.basis V e W hv he hve
  have hcross : V ⨯₃ W = L • (-Real.sin θ • e + Real.cos θ • f) := by
    have hVV : V ⨯₃ f = -e := by
      dsimp [f]
      rw [cross_cross_eq_smul_sub_smul', hve, hv]
      simp
    calc
      V ⨯₃ W = V ⨯₃ (d • V + L • (Real.cos θ • e + Real.sin θ • f)) :=
        congrArg (fun x => V ⨯₃ x) hW
      _ = L • (-Real.sin θ • e + Real.cos θ • f) := by
        simp only [map_add, map_smul, cross_self, smul_zero, zero_add, hVV]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        change L * (Real.cos θ * f i + Real.sin θ * -e i) =
          L * (-Real.sin θ * e i + Real.cos θ * f i)
        ring
  have hc : ∀ᶠ b : ℝ in 𝓝 0, 0 < Real.cos b :=
    continuousAt_const.eventually_lt Real.continuous_cos.continuousAt (by simp)
  have ht : ∀ᶠ b : ℝ in 𝓝 0, Real.sin b < ε * Real.cos b :=
    Real.continuous_sin.continuousAt.eventually_lt
      (continuousAt_const.mul Real.continuous_cos.continuousAt) (by simpa using hε)
  have hg : ∀ᶠ b : ℝ in 𝓝 0, b < γ :=
    continuousAt_id.eventually_lt continuousAt_const hγ
  have hp : ∀ᶠ b : ℝ in 𝓝 0, b < Real.pi :=
    continuousAt_id.eventually_lt continuousAt_const Real.pi_pos
  have hall : ∀ᶠ b : ℝ in 𝓝[>] 0,
      0 < b ∧ b < γ ∧ b < Real.pi ∧ 0 < Real.cos b ∧ Real.sin b < ε * Real.cos b := by
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono nhdsWithin_le_nhds,
      hp.filter_mono nhdsWithin_le_nhds, hc.filter_mono nhdsWithin_le_nhds,
      ht.filter_mono nhdsWithin_le_nhds] with b hb hbg hbp hbc hbt
    exact ⟨hb, hbg, hbp, hbc, hbt⟩
  obtain ⟨b, hb0, hbg, hbp, hbc, hbt⟩ := hall.exists
  have hbs : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hbp
  let q : ℝ → ℝ := fun a => 1 + a * Real.cos b * (d - 1)
  have hq : ContinuousAt q 0 := by dsimp [q]; fun_prop
  have hq0 : q 0 = 1 := by simp [q]
  have hqp : ∀ᶠ a : ℝ in 𝓝 0, 0 < q a :=
    continuousAt_const.eventually_lt hq (by rw [hq0]; norm_num)
  have hqr : ∀ᶠ a : ℝ in 𝓝 0, a * L < ρ * q a :=
    (continuousAt_id.mul continuousAt_const).eventually_lt
      (continuousAt_const.mul hq) (by simpa [hq0] using hρ)
  have ha2 : ∀ᶠ a : ℝ in 𝓝 0, a < 1 / 2 :=
    continuousAt_id.eventually_lt continuousAt_const (by norm_num)
  have haa : ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < a ∧ a < 1 / 2 ∧ 0 < q a ∧ a * L < ρ * q a := by
    filter_upwards [self_mem_nhdsWithin, ha2.filter_mono nhdsWithin_le_nhds,
      hqp.filter_mono nhdsWithin_le_nhds, hqr.filter_mono nhdsWithin_le_nhds]
      with a ha ha2 hqa hqar
    exact ⟨ha, ha2, hqa, hqar⟩
  obtain ⟨a, ha, ha2, hqa, hqar⟩ := haa.exists
  have hs0 : 0 < a * Real.cos b := mul_pos ha hbc
  have hs2 : a * Real.cos b < 1 / 2 :=
    lt_of_le_of_lt (by nlinarith [Real.cos_le_one b]) ha2
  have hst : a * Real.sin b < ε * (a * Real.cos b) := by
    nlinarith [mul_lt_mul_of_pos_left hbt ha]
  refine ⟨a * Real.cos b, ⟨hs0, by linarith⟩,
    a * Real.sin b, ⟨mul_pos ha hbs, ?_⟩, ?_⟩
  · rw [min_eq_left (by linarith)]
    exact hst
  · change nrm (V + (a * Real.cos b) • (W - V) + (a * Real.sin b) • (V ⨯₃ W)) ∈
      sector V ρ θ γ
    refine ⟨a * L / q a, ⟨div_pos (mul_pos ha hn) hqa,
      (div_lt_iff₀ hqa).mpr hqar⟩, b, ⟨hb0, hbg⟩, ?_⟩
    have hid : V + (a * Real.cos b) • (W - V) + (a * Real.sin b) • (V ⨯₃ W) =
        q a • (V + (a * L / q a) •
          (Real.cos (θ + b) • e + Real.sin (θ + b) • f)) := by
      rw [hcross, hW]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Real.cos_add, Real.sin_add]
      dsimp [q]
      field_simp [show 1 + a * Real.cos b * (d - 1) ≠ 0 from hqa.ne']
      ring
    rw [hid, CodexW12176.nrm_scale _ hqa]
namespace CodexW18681
theorem vec_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    (s t : ℝ) : a + s • (b - a) + t • (a ⨯₃ b) ≠ 0 := by
  intro hz
  have hz' := congrArg (fun x : V3 => (a + b) ⬝ᵥ x) hz
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hab' : (a + b) ⬝ᵥ (a + b) ≠ 0 := fun h => hab (dotProduct_self_eq_zero.mp h)
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, dotProduct_smul,
    dot_self_cross, dot_cross_self, dotProduct_zero, smul_eq_mul, ha', hb',
    dotProduct_comm b a] at hz' hab'
  apply hab'
  nlinarith
theorem nrm_scale (v : V3) {c : ℝ} (hc : 0 < c) : nrm (c • v) = nrm v := by
  have he : (c • v) ⬝ᵥ (c • v) = (c * c) * (v ⬝ᵥ v) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold nrm
  rw [he, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
theorem nrm_cont {v : V3} (hv : v ≠ 0) : ContinuousAt nrm v := by
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (fun h => hv (dotProduct_self_eq_zero.mp h)))
  have hc : Continuous (fun x : V3 => x ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  exact (hc.continuousAt.sqrt.inv₀ (ne_of_gt (Real.sqrt_pos.2 hp))).smul continuousAt_id
def strip (a b : V3) (ε : ℝ) : Set V3 :=
  {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
    z = nrm (a + s • (b - a) + t • (a ⨯₃ b))}
theorem strip_preconnected {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hab : a + b ≠ 0) {ε : ℝ} (hε : 0 < ε) : IsPreconnected (strip a b ε) := by
  let D : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧
    p.2 < ε * p.1 ∧ p.2 < ε * (1 - p.1)}
  have hD : Convex ℝ D := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy c d hc hd hcd
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
    change 0 < c * x.1 + d * y.1 ∧ c * x.1 + d * y.1 < 1 ∧
      0 < c * x.2 + d * y.2 ∧
      c * x.2 + d * y.2 < ε * (c * x.1 + d * y.1) ∧
      c * x.2 + d * y.2 < ε * (1 - (c * x.1 + d * y.1))
    have he : ε * c + ε * d = ε := by nlinarith [congrArg (fun r : ℝ => ε * r) hcd]
    refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
    · nlinarith [mul_pos hc (sub_pos.mpr hx2), mul_pos hd (sub_pos.mpr hy2)]
    · nlinarith [mul_pos hc (sub_pos.mpr hx4), mul_pos hd (sub_pos.mpr hy4)]
    · nlinarith [mul_pos hc (sub_pos.mpr hx5), mul_pos hd (sub_pos.mpr hy5)]
  have heq : strip a b ε =
      (fun p : ℝ × ℝ => nrm (a + p.1 • (b - a) + p.2 • (a ⨯₃ b))) '' D := by
    ext z
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨(s, t), ?_, rfl⟩
      have ht' : t < ε * s ∧ t < ε * (1 - s) := by
        simpa only [mul_min_of_nonneg _ _ hε.le, lt_min_iff] using ht.2
      exact ⟨hs.1, hs.2, ht.1, ht'.1, ht'.2⟩
    · rintro ⟨⟨s, t⟩, hp, rfl⟩
      refine ⟨s, ⟨hp.1, hp.2.1⟩, t, ⟨hp.2.2.1, ?_⟩, rfl⟩
      simpa only [mul_min_of_nonneg _ _ hε.le, lt_min_iff] using hp.2.2.2
  rw [heq]
  apply hD.isPreconnected.image
  intro p hp
  apply ContinuousAt.continuousWithinAt
  exact (nrm_cont (vec_ne ha hb hab p.1 p.2)).comp
    (f := fun q : ℝ × ℝ => a + q.1 • (b - a) + q.2 • (a ⨯₃ b)) (by fun_prop)
theorem strip_subset_face [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {u v : α} (huv : G.Adj u v) {ε : ℝ}
    (hε : 0 < ε) (hs : strip (pos u) (pos v) ε ⊆ S2 \ drawSet G pos) :
    strip (pos u) (pos v) ε ⊆ leftFace G pos u v := by
  obtain ⟨δ, hδ, hm⟩ := exists_leftPt_mem hd huv
  let t : ℝ := min δ ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by
    have := min_le_left δ ε
    dsimp [t] at *
    linarith
  have htε : t < ε := by
    have := min_le_right δ ε
    dsimp [t] at *
    linarith
  have hmstrip : leftPt pos u v t ∈ strip (pos u) (pos v) ε := by
    refine ⟨1 / 2, by norm_num, t / 2, ⟨by positivity, ?_⟩, ?_⟩
    · norm_num
      linarith
    · unfold leftPt
      have he : pos u + (1 / 2 : ℝ) • (pos v - pos u) + (t / 2) • (pos u ⨯₃ pos v) =
          (1 / 2 : ℝ) • (pos u + pos v + t • (pos u ⨯₃ pos v)) := by
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he, nrm_scale _ (by norm_num)]
  have hmf := hm t ⟨ht, htδ⟩
  have heq := connectedComponentIn_eq hmf
  change leftFace G pos u v = _ at heq
  rw [heq]
  exact (strip_preconnected (hd.unit u) (hd.unit v) (hd.anti huv) hε).subset_connectedComponentIn hmstrip hs
end CodexW18681
theorem leftFace_phi [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    (d : G.Dart) :
    leftFace G pos (phi G pos d).fst (phi G pos d).snd = leftFace G pos d.fst d.snd := by
  classical
  let u := d.fst
  let v := d.snd
  let w := nextNb G pos v u
  have huv : G.Adj u v := d.adj
  have hvw : G.Adj v w := nextNb_adj huv.symm
  obtain ⟨ε₁, hε₁, hs₁⟩ := exists_left_strip hd huv
  obtain ⟨ε₂, hε₂, hs₂⟩ := exists_left_strip hd hvw
  have hT₁ : CodexW18681.strip (pos u) (pos v) ε₁ ⊆ leftFace G pos u v := by
    apply CodexW18681.strip_subset_face hd huv hε₁
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti huv) s t), hs₁ s hs t ht⟩
  have hT₂ : CodexW18681.strip (pos v) (pos w) ε₂ ⊆ leftFace G pos v w := by
    apply CodexW18681.strip_subset_face hd hvw hε₂
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit v) (hd.unit w) (hd.anti hvw) s t), hs₂ s hs t ht⟩
  obtain ⟨ρ, hρ, hS⟩ := exists_sector hd huv.symm
  obtain ⟨s₁, hs₁', t₁, ht₁, hx⟩ := strip_end_mem_sector hd huv hε₁ hρ
  obtain ⟨s₂, hs₂', t₂, ht₂, hy⟩ := strip_start_mem_sector hd huv hε₂ hρ
  have hxF : nrm (pos u + s₁ • (pos v - pos u) + t₁ • (pos u ⨯₃ pos v)) ∈ leftFace G pos u v :=
    hT₁ ⟨s₁, hs₁', t₁, ht₁, rfl⟩
  have hyF : nrm (pos v + s₂ • (pos w - pos v) + t₂ • (pos v ⨯₃ pos w)) ∈ leftFace G pos v w :=
    hT₂ ⟨s₂, hs₂', t₂, ht₂, rfl⟩
  have hxy := (isPreconnected_sector (pos v) ρ (ang pos v w) (gap pos v u w)).subset_connectedComponentIn hx hS hy
  change leftFace G pos v w = leftFace G pos u v
  exact (connectedComponentIn_eq hyF).trans
    ((connectedComponentIn_eq hxy).symm.trans (connectedComponentIn_eq hxF).symm)
/-- The corner of the dart `u → v` at `v`, between the arcs to `u` and to the next neighbour clockwise, is
convex: the turn is less than `π`. -/
def IsConvexCorner [Fintype α] (G : SimpleGraph α) (pos : α → V3) (u v : α) : Prop :=
  gap pos v u (nextNb G pos v u) < Real.pi
/-- The central (gnomonic) projection to the plane `{y | y ⬝ᵥ c = 1}`. -/
noncomputable def gnom (c x : V3) : V3 := (x ⬝ᵥ c)⁻¹ • x
/-- If two points `q ± r τ` (with `τ` not a multiple of `q`) project into `K`, the projection of `q` is not an
extreme point of the convex hull of `K`. -/
theorem gnom_not_extreme {c q τ : V3} {r : ℝ} {K : Set V3} (hq : 0 < q ⬝ᵥ c) (hr : 0 < r)
    (hp : 0 < (q + r • τ) ⬝ᵥ c) (hm : 0 < (q - r • τ) ⬝ᵥ c) (hτ : ∀ a : ℝ, τ ≠ a • q)
    (h₁ : gnom c (q + r • τ) ∈ K) (h₂ : gnom c (q - r • τ) ∈ K) :
    gnom c q ∉ extremePoints ℝ (convexHull ℝ K) := by
  let A : ℝ := q ⬝ᵥ c
  let B : ℝ := τ ⬝ᵥ c
  have hA : 0 < A := hq
  have hp' : 0 < A + r * B := by
    simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using hp
  have hm' : 0 < A - r * B := by
    simpa only [sub_dotProduct, smul_dotProduct, smul_eq_mul] using hm
  have hs : gnom c q ∈ openSegment ℝ
      (gnom c (q + r • τ)) (gnom c (q - r • τ)) := by
    refine ⟨(A + r * B) / (2 * A), (A - r * B) / (2 * A),
      div_pos hp' (by positivity), div_pos hm' (by positivity), ?_, ?_⟩
    · field_simp
      <;> ring
    · ext i
      simp only [gnom, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        add_dotProduct, sub_dotProduct, smul_dotProduct]
      change (A + r * B) / (2 * A) * ((A + r * B)⁻¹ * (q i + r * τ i)) +
        (A - r * B) / (2 * A) * ((A - r * B)⁻¹ * (q i - r * τ i)) = A⁻¹ * q i
      field_simp [hA.ne', hp'.ne', hm'.ne']
      <;> ring
  intro he
  have heq := (mem_extremePoints_iff_left.mp he).2 _
    (subset_convexHull ℝ K h₁) _ (subset_convexHull ℝ K h₂) hs
  apply hτ (B / A)
  ext i
  have hi := congrFun heq i
  simp only [gnom, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    add_dotProduct, smul_dotProduct] at hi
  change (A + r * B)⁻¹ * (q i + r * τ i) = A⁻¹ * q i at hi
  have hi' : A * (q i + r * τ i) = (A + r * B) * q i := by
    have hd : (q i + r * τ i) / (A + r * B) = q i / A := by
      simpa only [div_eq_mul_inv, mul_comm] using hi
    simpa only [mul_comm] using (div_eq_div_iff hp'.ne' hA.ne').mp hd
  have hz : r * (A * τ i - B * q i) = 0 := by nlinarith [hi']
  have hz' : A * τ i - B * q i = 0 := (mul_eq_zero.mp hz).resolve_left hr.ne'
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hA.ne']
  nlinarith [hz']
namespace CodexW52732
lemma compact_hull {K : Set V3} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let A (n : ℕ) : Set V3 :=
    (fun t : (Fin n → ℝ) × (Fin n → V3) => ∑ i, t.1 i • t.2 i) ''
      (stdSimplex ℝ (Fin n) ×ˢ {v : Fin n → V3 | ∀ i, v i ∈ K})
  have hA (n : ℕ) : IsCompact (A n) := by
    apply ((isCompact_stdSimplex ℝ (Fin n)).prod
      (isCompact_pi_infinite (fun _ : Fin n => hK))).image
    fun_prop
  have heq : convexHull ℝ K = ⋃ n : Fin 5, A n.val := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨ι, hι, z, w, hz, hi, hw, hsum, he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hv
      letI := hι
      have hcard : Fintype.card ι ≤ 4 := by
        calc
          Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (range z)) + 1 :=
            hi.card_le_finrank_succ
          _ ≤ Module.finrank ℝ V3 + 1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
          _ = 4 := by simp
      let e := (Fintype.equivFin ι).symm
      apply mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι, by omega⟩, ?_⟩
      refine ⟨⟨w ∘ e, z ∘ e⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact fun i => (hw (e i)).le
      · change ∑ i, w (e i) = 1
        rw [e.sum_comp, hsum]
      · exact fun i => hz (mem_range_self (e i))
      · change ∑ i, w (e i) • z (e i) = v
        rw [e.sum_comp (fun i => w i • z i), he]
    · intro v hv
      obtain ⟨n, t, ht, rfl⟩ := mem_iUnion.mp hv
      exact mem_convexHull_of_exists_fintype t.1 t.2 ht.1.1 ht.1.2 ht.2 rfl
  rw [heq]
  exact isCompact_iUnion (fun n : Fin 5 => hA n.val)
end CodexW52732
/-- A compact set containing three non-collinear points has three different extreme points of its hull. -/
theorem three_extremePoints {K : Set V3} (hK : IsCompact K) {x y z : V3} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) (hxyz : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    ∃ p₁ ∈ extremePoints ℝ (convexHull ℝ K), ∃ p₂ ∈ extremePoints ℝ (convexHull ℝ K),
      ∃ p₃ ∈ extremePoints ℝ (convexHull ℝ K), p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  classical
  have hc : IsCompact (convexHull ℝ K) := CodexW52732.compact_hull hK
  have hkm := closure_convexHull_extremePoints hc (convex_convexHull ℝ K)
  have hnot : ∀ p q : V3,
      ¬ extremePoints ℝ (convexHull ℝ K) ⊆ ({p, q} : Set V3) := by
    intro p q hpq
    have hsub : convexHull ℝ K ⊆ (affineSpan ℝ ({p, q} : Set V3) : Set V3) := by
      rw [← hkm]
      apply closure_minimal
      · exact convexHull_min (hpq.trans (subset_affineSpan ℝ _))
          (affineSpan ℝ ({p, q} : Set V3)).convex
      · exact (affineSpan ℝ ({p, q} : Set V3)).closed_of_finiteDimensional
    have hline : Collinear ℝ (affineSpan ℝ ({p, q} : Set V3) : Set V3) := by
      unfold Collinear
      rw [← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ p q
    apply hxyz
    apply hline.subset
    have hk := (subset_convexHull ℝ K).trans hsub
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hk hx
    · exact hk hy
    · exact hk hz
  obtain ⟨p₁, hp₁⟩ := hc.extremePoints_nonempty ⟨x, subset_convexHull ℝ K hx⟩
  obtain ⟨p₂, hp₂, hn₂⟩ := Set.not_subset.mp (hnot p₁ p₁)
  obtain ⟨p₃, hp₃, hn₃⟩ := Set.not_subset.mp (hnot p₁ p₂)
  refine ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, ?_, ?_, ?_⟩
  · intro h
    apply hn₂
    simp [h]
  · intro h
    apply hn₃
    simp [h]
  · intro h
    apply hn₃
    simp [h]
/-- Faces are open in the sphere. -/
theorem isOpen_face [Finite α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos) (x : V3) :
    ∃ U : Set V3, IsOpen U ∧ U ∩ S2 = connectedComponentIn (S2 \ drawSet G pos) x := by
  let R := connectedComponentIn (S2 \ drawSet G pos) x
  have hfix {y : V3} (hy : y ∈ S2) : nrm y = y := by
    change y ⬝ᵥ y = 1 at hy
    simp [nrm, hy]
  have hnz {y : V3} (hy : y ∈ S2) : y ≠ 0 := by
    intro he
    change y ⬝ᵥ y = 1 at hy
    simp [he] at hy
  refine ⟨interior (nrm ⁻¹' R), isOpen_interior, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    have hm : y ∈ nrm ⁻¹' R := interior_subset hy
    change nrm y ∈ R at hm
    simpa only [hfix hys] using hm
  · intro hy
    have hys := connectedComponentIn_subset (S2 \ drawSet G pos) x hy
    refine ⟨?_, hys.1⟩
    have hn : {z : V3 | z ≠ 0} ∈ 𝓝 y := isOpen_ne.mem_nhds (hnz hys.1)
    have hc : nrm ⁻¹' (drawSet G pos)ᶜ ∈ 𝓝 y :=
      (CodexW18681.nrm_cont (hnz hys.1)).preimage_mem_nhds
        ((isClosed_drawSet hd).isOpen_compl.mem_nhds (by
          simpa only [mem_compl_iff, hfix hys.1] using hys.2))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hc)
    have hcont : ContinuousOn nrm (Metric.ball y ε) := by
      intro z hz
      exact (CodexW18681.nrm_cont (hb hz).1).continuousWithinAt
    have hp : IsPreconnected (nrm '' Metric.ball y ε) :=
      (convex_ball y ε).isPreconnected.image nrm hcont
    have hyb : y ∈ nrm '' Metric.ball y ε :=
      ⟨y, Metric.mem_ball_self hε, hfix hys.1⟩
    have hs : nrm '' Metric.ball y ε ⊆ S2 \ drawSet G pos := by
      rintro z ⟨w, hw, rfl⟩
      exact ⟨nrm_mem_S2 (hb hw).1, (hb hw).2⟩
    have hsub : nrm '' Metric.ball y ε ⊆ R := by
      dsimp [R]
      rw [connectedComponentIn_eq hy]
      exact hp.subset_connectedComponentIn hyb hs
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨ε, hε, ?_⟩
    intro z hz
    exact hsub ⟨z, hz, rfl⟩
/-- An open subset of the sphere inside an open hemisphere projects onto a set with three non-collinear points. -/
theorem gnom_three_noncollinear {c : V3} {U : Set V3} (hU : IsOpen U) {x : V3} (hx : x ∈ U ∩ S2)
    (hxc : 0 < x ⬝ᵥ c) :
    ∃ y₁ ∈ U ∩ S2, ∃ y₂ ∈ U ∩ S2, ∃ y₃ ∈ U ∩ S2,
      ¬ Collinear ℝ ({gnom c y₁, gnom c y₂, gnom c y₃} : Set V3) := by
  have hxx : x ⬝ᵥ x = 1 := hx.2
  have hx0 : x ≠ 0 := by
    intro he
    simpa [he] using hxx
  have hnx : nrm x = x := by simp [nrm, hxx]
  let e : V3 := frame1 x
  let f : V3 := x ⨯₃ e
  have hee : e ⬝ᵥ e = 1 := (CodexW12176.frame_ok hx.2).1
  have hxe : x ⬝ᵥ e = 0 := (CodexW12176.frame_ok hx.2).2
  have hex : e ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hxe
  have hxf : x ⬝ᵥ f = 0 := dot_self_cross x e
  have hef : e ⬝ᵥ f = 0 := dot_cross_self x e
  have hff : f ⬝ᵥ f = 1 := by
    dsimp [f]
    rw [cross_dot_cross, hxx, hee, hxe, hex]
    norm_num
  have hnear (v : V3) :
      ∀ᶠ r : ℝ in 𝓝 0, nrm (x + r • v) ∈ U ∧ 0 < (x + r • v) ⬝ᵥ c := by
    have hc : ContinuousAt (fun r : ℝ => x + r • v) 0 := by fun_prop
    have hn : ContinuousAt (fun r : ℝ => nrm (x + r • v)) 0 := by
      have hn0 : ContinuousAt nrm (x + (0 : ℝ) • v) := by
        simpa using CodexW69834.continuous_nrm hx0
      exact hn0.comp (f := fun r : ℝ => x + r • v) hc
    have hu : ∀ᶠ r : ℝ in 𝓝 0, nrm (x + r • v) ∈ U := by
      apply hn.eventually
      simpa [hnx] using hU.mem_nhds hx.1
    have hd : ContinuousAt (fun r : ℝ => (x + r • v) ⬝ᵥ c) 0 := by fun_prop
    have hp : ∀ᶠ r : ℝ in 𝓝 0, 0 < (x + r • v) ⬝ᵥ c := by
      apply (continuousAt_const.eventually_lt hd)
      simpa using hxc
    exact hu.and hp
  have hboth : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (nrm (x + r • e) ∈ U ∧ 0 < (x + r • e) ⬝ᵥ c) ∧
      (nrm (x + r • f) ∈ U ∧ 0 < (x + r • f) ⬝ᵥ c) :=
    ((hnear e).and (hnear f)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, ⟨h₁, h₂⟩, hr⟩ := (hboth.and hpos).exists
  have hv₁ : x + r • e ≠ 0 := by
    intro he
    simpa [he] using h₁.2
  have hv₂ : x + r • f ≠ 0 := by
    intro he
    simpa [he] using h₂.2
  have hgn (v : V3) (hv : v ≠ 0) : gnom c (nrm v) = gnom c v := by
    have hs : Real.sqrt (v ⬝ᵥ v) ≠ 0 := by
      apply (Real.sqrt_ne_zero (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).2
      exact fun h => hv (dotProduct_self_eq_zero.mp h)
    simp [gnom, nrm, smul_dotProduct, smul_eq_mul, _root_.mul_inv_rev, smul_smul,
      mul_assoc, hs]
  refine ⟨x, hx, nrm (x + r • e), ⟨h₁.1, nrm_mem_S2 hv₁⟩,
    nrm (x + r • f), ⟨h₂.1, nrm_mem_S2 hv₂⟩, ?_⟩
  rw [hgn _ hv₁, hgn _ hv₂]
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem
    (show gnom c x ∈ ({gnom c x, gnom c (x + r • e), gnom c (x + r • f)} : Set V3)
      from by simp)).mp hcol
  obtain ⟨a, ha⟩ := hv (gnom c (x + r • e)) (by simp)
  obtain ⟨b, hb⟩ := hv (gnom c (x + r • f)) (by simp)
  change gnom c (x + r • e) = a • v + gnom c x at ha
  change gnom c (x + r • f) = b • v + gnom c x at hb
  have hae := congrArg (fun w : V3 => w ⬝ᵥ e) ha
  have haf := congrArg (fun w : V3 => w ⬝ᵥ f) ha
  have hbf := congrArg (fun w : V3 => w ⬝ᵥ f) hb
  simp only [gnom, smul_dotProduct, add_dotProduct, smul_eq_mul, hxe, hee,
    hxf, hef, hff, mul_zero, mul_one, zero_add, add_zero] at hae haf hbf
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hae
    apply (mul_ne_zero (inv_ne_zero h₁.2.ne') hr.ne')
    simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using hae
  have hvf : v ⬝ᵥ f = 0 := (mul_eq_zero.mp haf.symm).resolve_left ha0
  rw [hvf, mul_zero] at hbf
  apply (mul_ne_zero (inv_ne_zero h₂.2.ne') hr.ne')
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using hbf
/-- The sector next to the dart `u → v` at `v` lies in the face on the left of that dart. -/
theorem sector_subset_leftFace [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (h : G.Adj u v) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) ⊆
      S2 \ drawSet G pos) :
    sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) ⊆
      leftFace G pos u v := by
  obtain ⟨ε, hε, hstrip⟩ := exists_left_strip hd h
  have hT : CodexW18681.strip (pos u) (pos v) ε ⊆ leftFace G pos u v := by
    apply CodexW18681.strip_subset_face hd h hε
    rintro z ⟨s, hs', t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti h) s t),
      hstrip s hs' t ht⟩
  obtain ⟨s, hs', t, ht, hx⟩ := strip_end_mem_sector hd h hε hρ
  have hxF : nrm (pos u + s • (pos v - pos u) + t • (pos u ⨯₃ pos v)) ∈
      leftFace G pos u v := hT ⟨s, hs', t, ht, rfl⟩
  have heq := connectedComponentIn_eq hxF
  change leftFace G pos u v = _ at heq
  rw [heq]
  exact (isPreconnected_sector (pos v) ρ (ang pos v (nextNb G pos v u))
    (gap pos v u (nextNb G pos v u))).subset_connectedComponentIn hx hs
namespace CodexW81113
lemma angles [Fintype α] {G : SimpleGraph α} {pos : α → V3} {w : α}
    (hw : ∃ u, G.Adj w u) {θ : ℝ}
    (ht : ∀ u : α, ∀ n : ℤ, θ ≠ ang pos w u + n * (2 * Real.pi)) :
    ∃ u, G.Adj w u ∧ ∃ β ∈ Ioo (0 : ℝ) (gap pos w u (nextNb G pos w u)),
      Real.cos θ = Real.cos (ang pos w (nextNb G pos w u) + β) ∧
      Real.sin θ = Real.sin (ang pos w (nextNb G pos w u) + β) := by
  classical
  let D := fun u => toIocMod Real.two_pi_pos 0 (ang pos w u - θ)
  have hn : (Finset.univ.filter (G.Adj w)).Nonempty := by
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, by simp [hu]⟩
  obtain ⟨u, hu, hmin⟩ := (Finset.univ.filter (G.Adj w)).exists_min_image D hn
  have hu' : G.Adj w u := (Finset.mem_filter.mp hu).2
  let v := nextNb G pos w u
  let g := gap pos w u v
  have hg : 0 < g ∧ g ≤ 2 * Real.pi := by
    simpa [g, gap] using toIocMod_mem_Ioc Real.two_pi_pos 0 (ang pos w u - ang pos w v)
  have hd : 0 < D u ∧ D u ≤ 2 * Real.pi := by
    simpa [D] using toIocMod_mem_Ioc Real.two_pi_pos 0 (ang pos w u - θ)
  obtain ⟨m, hm⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp (rfl :
    toIocMod Real.two_pi_pos 0 (ang pos w u - θ) = D u)).2
  obtain ⟨n, hn⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp (rfl :
    toIocMod Real.two_pi_pos 0 (ang pos w u - ang pos w v) = g)).2
  change ang pos w u - θ = D u + m • (2 * Real.pi) at hm
  change ang pos w u - ang pos w v = g + n • (2 * Real.pi) at hn
  simp only [zsmul_eq_mul] at hm hn
  have hlt : D u < g := by
    by_contra hh
    have hle : g ≤ D u := le_of_not_gt hh
    have hne : g ≠ D u := by
      intro he
      apply ht v (n - m)
      push_cast
      nlinarith
    have hstrict : g < D u := lt_of_le_of_ne hle hne
    have he : D v = D u - g := by
      apply (toIocMod_eq_iff Real.two_pi_pos).mpr
      refine ⟨⟨by linarith, by linarith⟩, m - n, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_sub]
      nlinarith
    have hm' := hmin v (by simp [v, nextNb_adj hu'])
    rw [he] at hm'
    linarith
  have he : θ = (ang pos w v + (g - D u)) + (n - m : ℤ) * (2 * Real.pi) := by
    push_cast
    nlinarith
  refine ⟨u, hu', g - D u, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [he, Real.cos_add_int_mul_two_pi]
  · rw [he, Real.sin_add_int_mul_two_pi]
lemma chart {v y : V3} (hv : v ∈ S2) (hy : y ∈ S2) (ha : 0 < y ⬝ᵥ v)
    (hne : y ≠ v) :
    ∃ r > 0, r = ‖CodexW76254.coord v y‖ / (y ⬝ᵥ v) ∧ ∃ θ : ℝ,
      y = nrm (v + r • (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v))) := by
  have hf := CodexW76254.frame_facts hv
  have hanti : v + y ≠ 0 := by
    intro he
    have hh := congrArg (fun z : V3 => z ⬝ᵥ v) he
    simp only [add_dotProduct, zero_dotProduct, show v ⬝ᵥ v = 1 from hv] at hh
    linarith
  have hz : CodexW76254.coord v y ≠ 0 := CodexW12176.tangent_ne hv hy hne hanti
  let z := CodexW76254.coord v y
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨‖z‖ / (y ⬝ᵥ v), div_pos hnorm ha, rfl, z.arg, ?_⟩
  have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
  have him := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, mul_zero,
    sub_zero, zero_add, add_zero] at hre him
  have hex := CodexW63033.expand hv hf.1 hf.2 y
  have he : (y ⬝ᵥ v) • (v + (‖z‖ / (y ⬝ᵥ v)) •
      (Real.cos z.arg • frame1 v + Real.sin z.arg • (v ⨯₃ frame1 v))) = y := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne', smul_add, smul_smul, smul_smul,
      hre, him]
    simpa only [z, CodexW76254.coord, add_assoc] using hex.symm
  have hny : nrm y = y := by simp [nrm, show y ⬝ᵥ y = 1 from hy]
  exact hny.symm.trans ((congrArg nrm he.symm).trans (CodexW34201.scale _ ha _))
end CodexW81113
/-- A face whose closure contains a vertex `w` contains a whole sector at `w`, so it is the face on the left of a
dart ending at `w`. -/
theorem exists_dart_of_vertex_mem_closure [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {x : V3} {w : α} (hw : ∃ u, G.Adj w u)
    (hcl : pos w ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x)) :
    ∃ u, G.Adj u w ∧ ∃ ρ > 0,
      sector (pos w) ρ (ang pos w (nextNb G pos w u)) (gap pos w u (nextNb G pos w u)) ⊆
        connectedComponentIn (S2 \ drawSet G pos) x ∧
      leftFace G pos u w = connectedComponentIn (S2 \ drawSet G pos) x := by
  classical
  have hrho : ∀ u : α, ∃ ρ : ℝ, 0 < ρ ∧ (G.Adj w u →
      sector (pos w) ρ (ang pos w (nextNb G pos w u)) (gap pos w u (nextNb G pos w u)) ⊆
        S2 \ drawSet G pos) := by
    intro u
    by_cases hu : G.Adj w u
    · obtain ⟨ρ, hρ, hs⟩ := exists_sector hd hu
      exact ⟨ρ, hρ, fun _ => hs⟩
    · exact ⟨1, zero_lt_one, fun h => (hu h).elim⟩
  choose ρ hρ hs using hrho
  let R := connectedComponentIn (S2 \ drawSet G pos) x
  let v := pos w
  let rad : V3 → ℝ := fun y => ‖CodexW76254.coord v y‖ / (y ⬝ᵥ v)
  have hv : v ∈ S2 := hd.unit w
  have hvv : v ⬝ᵥ v = 1 := hv
  have hc : Continuous (fun y : V3 => CodexW76254.coord v y) := by
    simp only [CodexW76254.coord, Complex.mk_eq_add_mul_I]
    fun_prop
  have hdot : Continuous (fun y : V3 => y ⬝ᵥ v) := by fun_prop
  have hrad : ContinuousAt rad v := hc.norm.continuousAt.div hdot.continuousAt (by rw [hvv]; norm_num)
  have hrad0 : rad v = 0 := by simp [rad, CodexW76254.coord_self hv]
  have hnear : ∀ᶠ y in 𝓝 v, 0 < y ⬝ᵥ v ∧ ∀ u : α, rad y < ρ u := by
    apply Filter.Eventually.and
    · exact hdot.continuousAt.eventually (Ioi_mem_nhds (by simpa only [hvv] using zero_lt_one (α := ℝ)))
    · rw [Filter.eventually_all]
      intro u
      exact hrad.eventually (Iio_mem_nhds (by rw [hrad0]; exact hρ u))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨y, hyball, hyR⟩ := mem_closure_iff.mp hcl (Metric.ball v ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hloc := hball hyball
  have hyS := connectedComponentIn_subset _ _ hyR
  have hyne : y ≠ v := by
    intro he
    apply hyS.2
    exact Or.inl ⟨w, he.symm⟩
  obtain ⟨r, hr, hre, θ, hye⟩ := CodexW81113.chart hv hyS.1 hloc.1 hyne
  have hrsmall : ∀ u : α, r < ρ u := by
    intro u
    rw [hre]
    exact hloc.2 u
  obtain ⟨U, hU, hUR⟩ := isOpen_face hd x
  let F : ℝ → V3 := fun t => nrm (v + r •
    (Real.cos t • frame1 v + Real.sin t • (v ⨯₃ frame1 v)))
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hraw : Continuous (fun s : ℝ => v + r •
        (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v))) := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ => v + r •
      (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v)))
      (CodexW69834.continuous_nrm (CodexW76254.dir_ne hv hr t)) hraw.continuousAt
  have hFU : IsOpen (F ⁻¹' U) := hU.preimage hF
  have hθ : θ ∈ F ⁻¹' U := by
    have hyU : y ∈ U ∩ S2 := by rw [hUR]; exact hyR
    simpa only [mem_preimage, F, ← hye] using hyU.1
  let A : Set ℝ := range (fun p : α × ℤ => ang pos w p.1 + p.2 * (2 * Real.pi))
  have hA : A.Countable := Set.countable_range _
  obtain ⟨t, htU, htA⟩ := (hA.dense_compl ℝ).inter_open_nonempty _ hFU ⟨θ, hθ⟩
  have ht : ∀ u : α, ∀ n : ℤ, t ≠ ang pos w u + n * (2 * Real.pi) := by
    intro u n he
    exact htA ⟨(u, n), he.symm⟩
  obtain ⟨u, hu, β, hβ, hcos, hsin⟩ := CodexW81113.angles hw ht
  have htsec : F t ∈ sector (pos w) (ρ u) (ang pos w (nextNb G pos w u))
      (gap pos w u (nextNb G pos w u)) := by
    refine ⟨r, ⟨hr, hrsmall u⟩, β, hβ, ?_⟩
    simp only [F, v, hcos, hsin]
  have htR : F t ∈ R := by
    change F t ∈ connectedComponentIn (S2 \ drawSet G pos) x
    rw [← hUR]
    exact ⟨htU, nrm_mem_S2 (CodexW76254.dir_ne hv hr t)⟩
  have hleft := sector_subset_leftFace hd hu.symm (hρ u) (hs u hu)
  have heq : leftFace G pos u w = R :=
    CodexW92893.component_eq (hleft htsec) htR
  exact ⟨u, hu.symm, ρ u, hρ u, fun z hz => heq.subset (hleft hz), heq⟩
namespace CodexW30487
lemma angle_mem {v : V3} (hv : v ∈ S2) {ρ θ γ r β : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) ρ) (hγ : 0 < γ) (hβ : β ∈ Icc (0 : ℝ) γ) :
    nrm (v + r • (Real.cos (θ + β) • frame1 v +
      Real.sin (θ + β) • (v ⨯₃ frame1 v))) ∈ closure (sector v ρ θ γ) := by
  let F : ℝ → V3 := fun t => nrm (v + r • (Real.cos (θ + t) • frame1 v +
    Real.sin (θ + t) • (v ⨯₃ frame1 v)))
  have hc : ContinuousAt F β :=
    (CodexW69834.continuous_nrm (CodexW76254.dir_ne hv hr.1 (θ + β))).comp
      (f := fun t : ℝ => v + r • (Real.cos (θ + t) • frame1 v +
        Real.sin (θ + t) • (v ⨯₃ frame1 v))) (by fun_prop)
  have hb : β ∈ closure (Ioo (0 : ℝ) γ) := by
    rw [closure_Ioo hγ.ne]
    exact hβ
  apply closure_mono (s := F '' Ioo (0 : ℝ) γ) _ (mem_closure_image hc hb)
  rintro z ⟨t, ht, rfl⟩
  exact ⟨r, hr, t, ht, rfl⟩
end CodexW30487
/-- If a sector at `v` turns by at least `π`, its closure contains two points `nrm (pos v ± r τ)`. -/
theorem sector_opposite {v : V3} (hv : v ∈ S2) {ρ θ γ : ℝ} (hρ : 0 < ρ) (hγ : Real.pi ≤ γ) :
    ∃ τ : V3, (∀ a : ℝ, τ ≠ a • v) ∧ ∃ r > 0, (∀ s ∈ Icc (0 : ℝ) 1, 0 < (v + (s * r) • τ) ⬝ᵥ v) ∧
      nrm (v + r • τ) ∈ closure (sector v ρ θ γ) ∧ nrm (v - r • τ) ∈ closure (sector v ρ θ γ) ∧
      ∀ r' ∈ Ioc (0 : ℝ) r, nrm (v + r' • τ) ∈ closure (sector v ρ θ γ) ∧
        nrm (v - r' • τ) ∈ closure (sector v ρ θ γ) := by
  let τ : V3 := Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)
  have hτ : ∀ a : ℝ, τ ≠ a • v := by
    intro a he
    have hh := congrArg (CodexW76254.coord v) he
    change CodexW76254.coord v
      (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)) =
      CodexW76254.coord v (a • v) at hh
    rw [CodexW76254.coord_dir hv, CodexW76254.coord_smul,
      CodexW76254.coord_self hv, mul_zero] at hh
    exact Complex.exp_ne_zero _ hh
  have horth : τ ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]
    dsimp [τ]
    simp [dotProduct_add, dotProduct_smul, (CodexW76254.frame_facts hv).2,
      dot_self_cross]
  have hpos : ∀ t : ℝ, 0 < (v + t • τ) ⬝ᵥ v := by
    intro t
    simp [add_dotProduct, smul_dotProduct, horth, show v ⬝ᵥ v = 1 from hv]
  have hγpos : 0 < γ := lt_of_lt_of_le Real.pi_pos hγ
  have hboth : ∀ r' ∈ Ioo (0 : ℝ) ρ,
      nrm (v + r' • τ) ∈ closure (sector v ρ θ γ) ∧
      nrm (v - r' • τ) ∈ closure (sector v ρ θ γ) := by
    intro r' hr'
    constructor
    · simpa [τ] using
        (CodexW30487.angle_mem hv (θ := θ) hr' hγpos
          (show (0 : ℝ) ∈ Icc (0 : ℝ) γ from ⟨le_rfl, hγpos.le⟩))
    · have hh := CodexW30487.angle_mem hv (θ := θ) hr' hγpos
          (show Real.pi ∈ Icc (0 : ℝ) γ from ⟨Real.pi_pos.le, hγ⟩)
      have he : Real.cos (θ + Real.pi) • frame1 v +
          Real.sin (θ + Real.pi) • (v ⨯₃ frame1 v) = -τ := by
        simp [τ, Real.cos_add_pi, Real.sin_add_pi, add_comm]
      rw [he, smul_neg, ← sub_eq_add_neg] at hh
      exact hh
  refine ⟨τ, hτ, ρ / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact hpos (s * (ρ / 2))
  · exact (hboth (ρ / 2) ⟨by positivity, by linarith⟩).1
  · exact (hboth (ρ / 2) ⟨by positivity, by linarith⟩).2
  · intro r' hr'
    exact hboth r' ⟨hr'.1, by linarith [hr'.2]⟩
namespace CodexW37217
noncomputable def A (a b y : V3) : ℝ :=
  (y ⬝ᵥ a - (a ⬝ᵥ b) * (y ⬝ᵥ b)) / (1 - (a ⬝ᵥ b)^2)
noncomputable def C (a b y : V3) : ℝ :=
  (y ⬝ᵥ (a ⨯₃ b)) / (1 - (a ⬝ᵥ b)^2)
lemma coords {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hn : a ⨯₃ b ≠ 0) :
    (∀ y, y = A a b y • a + A b a y • b + C a b y • (a ⨯₃ b)) ∧
    (∀ r s t : ℝ, A a b (r • a + s • b + t • (a ⨯₃ b)) = r ∧
      A b a (r • a + s • b + t • (a ⨯₃ b)) = s ∧
      C a b (r • a + s • b + t • (a ⨯₃ b)) = t) := by
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hn' : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 - (a ⬝ᵥ b)^2 := by
    rw [cross_dot_cross, ha', hb', dotProduct_comm b a]
    ring
  have hD : 1 - (a ⬝ᵥ b)^2 ≠ 0 := by
    rw [← hn']
    exact (ne_of_gt (CodexW69834.self_pos hn))
  have hna : (a ⨯₃ b) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have hnb : (a ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self _ _
  constructor
  · intro y
    apply sub_eq_zero.mp
    by_contra hz
    apply CodexW69834.basis_dot hn hz
      (by
        rw [dotProduct_comm]
        simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
          ha', hb', hna, hnb, mul_zero, add_zero, mul_one, A, dotProduct_comm b a]
        field_simp
        <;> ring)
      (by
        rw [dotProduct_comm]
        simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
          ha', hb', hna, hnb, mul_zero, add_zero, mul_one, A, dotProduct_comm b a]
        field_simp
        <;> ring)
    rw [dotProduct_comm]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dot_self_cross, dot_cross_self, mul_zero, zero_add, hn', C]
    rw [div_mul_cancel₀ _ hD, sub_self]
  · intro r s t
    simp only [A, C, add_dotProduct, smul_dotProduct, smul_eq_mul, ha', hb', hna,
      hnb, dot_self_cross, dot_cross_self, hn', dotProduct_comm b a]
    constructor
    · field_simp
      <;> ring
    constructor
    · field_simp
      <;> ring
    · field_simp
      <;> ring
lemma unit_nrm {y : V3} (hy : y ∈ S2) : nrm y = y := by
  have h : y ⬝ᵥ y = 1 := hy
  simp [nrm, h]
lemma boundary {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    nrm (a + s • (b-a)) ∈ closure (CodexW18681.strip a b ε) := by
  have hp : 0 < ε * min s (1-s) := mul_pos hε (lt_min hs.1 (sub_pos.mpr hs.2))
  have hc : ContinuousAt (fun t : ℝ => nrm (a+s • (b-a)+t • (a ⨯₃ b))) 0 := by
    apply ContinuousAt.comp (CodexW18681.nrm_cont ?_) (by fun_prop)
    simpa using CodexW69834.chord_ne ha hb hab s
  apply mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact ⟨s, hs, t, ⟨ht, ht'⟩, rfl⟩
lemma cone_eq (a b : V3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    r • a + s • b + t • (a ⨯₃ b) =
      (r+s) • (a + (s/(r+s)) • (b-a) + (t/(r+s)) • (a ⨯₃ b)) := by
  have hh : r+s ≠ 0 := ne_of_gt (add_pos hr hs)
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  <;> ring
lemma cone_strip (a b : V3) {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (he : t < ε * min r s) :
    nrm (r • a+s • b+t • (a ⨯₃ b)) ∈ CodexW18681.strip a b ε := by
  have hh : 0 < r+s := add_pos hr hs
  rw [cone_eq a b hr hs t, CodexW18681.nrm_scale _ hh]
  refine ⟨s/(r+s), ⟨div_pos hs hh, (div_lt_one hh).mpr (by linarith)⟩,
    t/(r+s), ⟨div_pos ht hh, ?_⟩, rfl⟩
  have heq : min (s/(r+s)) (1-s/(r+s)) = min r s / (r+s) := by
    rw [show 1-s/(r+s) = r/(r+s) by field_simp; ring]
    rw [min_div_div_right hh.le, min_comm]
  rw [heq, ← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hh).mpr he
lemma cone_arc {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : nrm (r • a+s • b) ∈ sarc a b := by
  have he := cone_eq a b hr hs 0
  simp only [zero_smul, add_zero, zero_div] at he
  rw [he, CodexW18681.nrm_scale _ (add_pos hr hs)]
  apply CodexW69834.chord_mem ha hb hab
  exact ⟨(div_pos hs (add_pos hr hs)).le,
    ((div_lt_one (add_pos hr hs)).mpr (by linarith)).le⟩
lemma strip_closure [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {u v : α} (huv : G.Adj u v) {ε : ℝ} (hε : 0 < ε)
    (hs : CodexW18681.strip (pos u) (pos v) ε ⊆ S2 \ drawSet G pos)
    {x y : V3} (hy : y ∈ connectedComponentIn (S2 \ drawSet G pos) x)
    (hy' : y ∈ CodexW18681.strip (pos u) (pos v) ε) :
    ∀ r s : ℝ, 0 < r → 0 < s → nrm (r • pos u+s • pos v) ∈
      closure (connectedComponentIn (S2 \ drawSet G pos) x) := by
  have hh : CodexW18681.strip (pos u) (pos v) ε ⊆
      connectedComponentIn (S2 \ drawSet G pos) x := by
    rw [connectedComponentIn_eq hy]
    exact (CodexW18681.strip_preconnected (hd.unit u) (hd.unit v)
      (hd.anti huv) hε).subset_connectedComponentIn hy' hs
  intro r s hr hs'
  have he := cone_eq (pos u) (pos v) hr hs' 0
  simp only [zero_smul, add_zero, zero_div] at he
  rw [he, CodexW18681.nrm_scale _ (add_pos hr hs')]
  apply closure_mono hh
  exact boundary (hd.unit u) (hd.unit v) (hd.anti huv) hε
    ⟨div_pos hs' (add_pos hr hs'), (div_lt_one (add_pos hr hs')).mpr (by linarith)⟩
lemma meet {a b q : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    (hn : a ⨯₃ b ≠ 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : q = r • a+s • b) {R : Set V3} (hR : R ⊆ S2 \ sarc a b)
    (hcl : q ∈ closure R) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ y ∈ R, y ∈ CodexW18681.strip a b ε ∨ y ∈ CodexW18681.strip b a δ := by
  obtain ⟨hrep, hval⟩ := coords ha hb hn
  have hq' : q = r • a+s • b+(0 : ℝ) • (a ⨯₃ b) := by simpa using hq
  have hvals := hval r s 0
  rw [← hq'] at hvals
  have hA : Continuous (A a b) := by unfold A; fun_prop
  have hB : Continuous (A b a) := by unfold A; fun_prop
  have hC : Continuous (C a b) := by unfold C; fun_prop
  let U : Set V3 := {y | 0 < A a b y ∧ 0 < A b a y ∧
    |C a b y| < min ε δ * min (A a b y) (A b a y)}
  have hU : IsOpen U := (isOpen_lt continuous_const hA).inter
    ((isOpen_lt continuous_const hB).inter
      (isOpen_lt hC.abs (continuous_const.mul (hA.min hB))))
  have hqU : q ∈ U := by
    change 0 < A a b q ∧ 0 < A b a q ∧
      |C a b q| < min ε δ * min (A a b q) (A b a q)
    rw [hvals.1, hvals.2.1, hvals.2.2, abs_zero]
    exact ⟨hr, hs, mul_pos (lt_min hε hδ) (lt_min hr hs)⟩
  obtain ⟨y, hyU, hyR⟩ := mem_closure_iff_nhds.mp hcl U (hU.mem_nhds hqU)
  obtain ⟨hyA, hyB, hyC⟩ := hyU
  have hyS := (hR hyR).1
  have hyN := (hR hyR).2
  have hyrep := hrep y
  have hcy : C a b y ≠ 0 := by
    intro hz
    have he : y = A a b y • a+A b a y • b := by simpa [hz] using hyrep
    apply hyN
    rw [← unit_nrm hyS, he]
    exact cone_arc ha hb hab hyA hyB
  refine ⟨y, hyR, ?_⟩
  rcases lt_or_gt_of_ne hcy with ht | ht
  · right
    have he : y = A b a y • b+A a b y • a+(-C a b y) • (b ⨯₃ a) := by
      calc
        y = A a b y • a+A b a y • b+C a b y • (a ⨯₃ b) := hyrep
        _ = _ := by rw [← cross_anticomm a b]; module
    rw [← unit_nrm hyS, he]
    apply cone_strip b a hyB hyA (neg_pos.mpr ht)
    have hh : min ε δ * min (A a b y) (A b a y) ≤
        δ * min (A a b y) (A b a y) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min hyA.le hyB.le)
    rw [abs_of_neg ht] at hyC
    simpa [min_comm] using hyC.trans_le hh
  · left
    rw [← unit_nrm hyS, hyrep]
    apply cone_strip a b hyA hyB ht
    have hh : min ε δ * min (A a b y) (A b a y) ≤
        ε * min (A a b y) (A b a y) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min hyA.le hyB.le)
    rw [abs_of_pos ht] at hyC
    exact hyC.trans_le hh
lemma opposite {a b q : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hn : a ⨯₃ b ≠ 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : q = r • a+s • b) {R : Set V3}
    (hR : ∀ c d : ℝ, 0 < c → 0 < d → nrm (c • a+d • b) ∈ R) :
    ∃ τ : V3, (∀ k : ℝ, τ ≠ k • q) ∧ ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε,
      nrm (q+t • τ) ∈ R ∧ nrm (q-t • τ) ∈ R := by
  refine ⟨b-a, ?_, ?_⟩
  · intro k he
    have hval := (coords ha hb hn).2
    have hleft : b-a = (-1 : ℝ) • a+(1 : ℝ) • b+(0 : ℝ) • (a ⨯₃ b) := by module
    have hright : k • q = (k*r) • a+(k*s) • b+(0 : ℝ) • (a ⨯₃ b) := by rw [hq]; module
    have h1 := congrArg (A a b) he
    have h2 := congrArg (A b a) he
    rw [hleft, hright, (hval (-1) 1 0).1, (hval (k*r) (k*s) 0).1] at h1
    rw [hleft, hright, (hval (-1) 1 0).2.1, (hval (k*r) (k*s) 0).2.1] at h2
    have hk : 0 < k := (mul_pos_iff_of_pos_right hs).mp (by linarith)
    nlinarith [mul_pos hk hr]
  · intro ε hε
    let t := min ε (min r s) / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htε : t < ε := by have := min_le_left ε (min r s); dsimp [t]; linarith
    have htr : t < r := by
      have := (min_le_right ε (min r s)).trans (min_le_left r s)
      dsimp [t]
      linarith
    have hts : t < s := by
      have := (min_le_right ε (min r s)).trans (min_le_right r s)
      dsimp [t]
      linarith
    refine ⟨t, ⟨ht, htε⟩, ?_, ?_⟩
    · rw [show q+t • (b-a) = (r-t) • a+(s+t) • b by rw [hq]; module]
      exact hR (r-t) (s+t) (by linarith) (by linarith)
    · rw [show q-t • (b-a) = (r+t) • a+(s-t) • b by rw [hq]; module]
      exact hR (r+t) (s-t) (by linarith) (by linarith)
end CodexW37217
/-- A point inside an edge (not a vertex) that lies in the closure of a face has, on both sides along the edge,
points of that closure. -/
theorem edge_point_opposite [Finite α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {x q : V3} (hq : q ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x)) (hq₁ : q ∈ drawSet G pos)
    (hq₂ : q ∉ range pos) :
    ∃ τ : V3, (∀ a : ℝ, τ ≠ a • q) ∧ ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) ε,
      nrm (q + r • τ) ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x) ∧
      nrm (q - r • τ) ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x) := by
  classical
  rcases hq₁ with hv | he
  · exact (hq₂ hv).elim
  obtain ⟨u, he⟩ := mem_iUnion.mp he
  obtain ⟨v, he⟩ := mem_iUnion.mp he
  obtain ⟨huv, hqarc⟩ := mem_iUnion.mp he
  have hn : pos u ⨯₃ pos v ≠ 0 := CodexW69834.cross_ne (hd.unit u) (hd.unit v)
    (fun he => huv.ne (hd.inj he)) (hd.anti huv)
  obtain ⟨hqS, p, hp, c, hc, he⟩ := hqarc
  have hp0 : 0 < p := by
    apply lt_of_le_of_ne hp.1
    intro hz
    have hqv : q = pos u := by
      calc
        q = nrm q := (CodexW37217.unit_nrm hqS).symm
        _ = pos u := by
          rw [he, ← hz]
          simp only [sub_zero, one_smul, zero_smul, add_zero]
          rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit u)]
    exact hq₂ ⟨u, hqv.symm⟩
  have hp1 : p < 1 := by
    apply lt_of_le_of_ne hp.2
    intro hz
    have hqv : q = pos v := by
      calc
        q = nrm q := (CodexW37217.unit_nrm hqS).symm
        _ = pos v := by
          rw [he, hz]
          simp only [sub_self, zero_smul, one_smul, zero_add]
          rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit v)]
    exact hq₂ ⟨v, hqv.symm⟩
  have hqr : q = (c*(1-p)) • pos u+(c*p) • pos v := by rw [he]; module
  have hr : 0 < c*(1-p) := mul_pos hc (sub_pos.mpr hp1)
  have hs : 0 < c*p := mul_pos hc hp0
  obtain ⟨ε, hε, hstrip⟩ := exists_left_strip hd huv
  obtain ⟨δ, hδ, hstrip'⟩ := exists_left_strip hd huv.symm
  have hsub : CodexW18681.strip (pos u) (pos v) ε ⊆ S2 \ drawSet G pos := by
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti huv) s t),
      hstrip s hs t ht⟩
  have hsub' : CodexW18681.strip (pos v) (pos u) δ ⊆ S2 \ drawSet G pos := by
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit v) (hd.unit u) (hd.anti huv.symm) s t),
      hstrip' s hs t ht⟩
  have hface : connectedComponentIn (S2 \ drawSet G pos) x ⊆
      S2 \ sarc (pos u) (pos v) := by
    intro y hy
    have hy' := connectedComponentIn_subset (F := S2 \ drawSet G pos) (x := x) hy
    refine ⟨hy'.1, ?_⟩
    intro hya
    exact hy'.2 (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr
      ⟨v, mem_iUnion.mpr ⟨huv, hya⟩⟩⟩))
  obtain ⟨y, hy, hy'⟩ := CodexW37217.meet (hd.unit u) (hd.unit v) (hd.anti huv)
    hn hr hs hqr hface hq hε hδ
  apply CodexW37217.opposite (hd.unit u) (hd.unit v) hn hr hs hqr
  rcases hy' with hleft | hright
  · exact CodexW37217.strip_closure hd huv hε hsub hy hleft
  · intro r s hr hs
    simpa [add_comm] using CodexW37217.strip_closure hd huv.symm hδ hsub' hy hright s r hs hr
namespace CodexW16071
lemma sphere_closed : IsClosed S2 := by
  exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
lemma sphere_compact : IsCompact S2 := by
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3 => (-1 : ℝ))
    (fun _ : Fin 3 => (1 : ℝ)))).of_isClosed_subset sphere_closed
  intro x hx
  have hx' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    simpa [S2, dotProduct, Fin.sum_univ_succ, add_assoc] using hx
  constructor <;> intro i <;> fin_cases i <;>
    dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
lemma norm_eq {q : V3} (hq : q ∈ S2) : nrm q = q := by
  simp [nrm, show q ⬝ᵥ q = 1 from hq]
lemma norm_ne {q : V3} (hq : q ∈ S2) : q ≠ 0 := by
  intro he
  simpa [S2, he] using hq
lemma proj_scale (c x : V3) {a : ℝ} (ha : a ≠ 0) :
    gnom c (a • x) = gnom c x := by
  simp [gnom, smul_dotProduct, smul_smul, _root_.mul_inv_rev, mul_assoc, ha]
lemma pair_not_extreme {R : Set V3} {c q τ : V3} {r : ℝ}
    (hcap : ∀ x ∈ R, 0 < x ⬝ᵥ c) (hq : 0 < q ⬝ᵥ c)
    (hr : 0 < r) (hτ : ∀ a : ℝ, τ ≠ a • q)
    (hp : nrm (q + r • τ) ∈ R) (hm : nrm (q - r • τ) ∈ R) :
    gnom c q ∉ extremePoints ℝ (convexHull ℝ (gnom c '' R)) := by
  have aux : ∀ x : V3, nrm x ∈ R →
      0 < x ⬝ᵥ c ∧ gnom c x ∈ gnom c '' R := by
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      have := hcap (nrm x) hx
      simp [he, nrm] at this
    have hs : 0 < (Real.sqrt (x ⬝ᵥ x))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (CodexW27112.dot_pos hn))
    have hd := hcap (nrm x) hx
    rw [nrm, smul_dotProduct] at hd
    refine ⟨(mul_pos_iff_of_pos_left hs).mp hd, ?_⟩
    refine ⟨nrm x, hx, ?_⟩
    exact proj_scale c x (ne_of_gt hs)
  exact gnom_not_extreme hq hr (aux _ hp).1 (aux _ hm).1 hτ
    (aux _ hp).2 (aux _ hm).2
lemma open_pair {U : Set V3} (hU : IsOpen U) {q : V3} (hq : q ∈ U ∩ S2) :
    ∃ τ : V3, (∀ a : ℝ, τ ≠ a • q) ∧ ∃ r : ℝ, 0 < r ∧
      nrm (q + r • τ) ∈ U ∩ S2 ∧ nrm (q - r • τ) ∈ U ∩ S2 := by
  let τ := frame1 q
  obtain ⟨hτunit, hτorth⟩ := CodexW76254.frame_facts hq.2
  have hind : ∀ a : ℝ, τ ≠ a • q := by
    intro a he
    have he' : frame1 q = a • q := he
    have ha : a = 0 := by
      rw [he', dotProduct_smul, show q ⬝ᵥ q = 1 from hq.2] at hτorth
      simpa using hτorth
    simp [he', ha] at hτunit
  have hn := norm_ne hq.2
  have hc₁ : ContinuousAt (fun t : ℝ => nrm (q + t • τ)) 0 := by
    apply (CodexW27112.cont_nrm (v := q + (0 : ℝ) • τ) (by simpa using hn)).comp (f := fun t : ℝ => q + t • τ) (x := 0)
    fun_prop
  have hc₂ : ContinuousAt (fun t : ℝ => nrm (q - t • τ)) 0 := by
    apply (CodexW27112.cont_nrm (v := q - (0 : ℝ) • τ) (by simpa using hn)).comp (f := fun t : ℝ => q - t • τ) (x := 0)
    fun_prop
  have he₁ : ∀ᶠ t in 𝓝 (0 : ℝ), nrm (q + t • τ) ∈ U :=
    hc₁.eventually (hU.mem_nhds (by simpa [norm_eq hq.2] using hq.1))
  have he₂ : ∀ᶠ t in 𝓝 (0 : ℝ), nrm (q - t • τ) ∈ U :=
    hc₂.eventually (hU.mem_nhds (by simpa [norm_eq hq.2] using hq.1))
  have hn₁ : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • τ ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => q + t • τ) 0 := by fun_prop
    exact hc.eventually (isOpen_ne.mem_nhds (by simpa using hn))
  have hn₂ : ∀ᶠ t in 𝓝 (0 : ℝ), q - t • τ ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => q - t • τ) 0 := by fun_prop
    exact hc.eventually (isOpen_ne.mem_nhds (by simpa using hn))
  have he := (he₁.and he₂).and (hn₁.and hn₂)
  obtain ⟨ε, hε, heε⟩ := Metric.eventually_nhds_iff.mp he
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hdist : dist r 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    dsimp [r]
    linarith
  have hh := heε (y := r) hdist
  exact ⟨τ, hind, r, hr, ⟨hh.1.1, nrm_mem_S2 hh.2.1⟩,
    ⟨hh.1.2, nrm_mem_S2 hh.2.2⟩⟩
lemma closure_mem_face [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {x q : V3}
    (hq : q ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x))
    (hs : q ∈ S2 \ drawSet G pos) :
    q ∈ connectedComponentIn (S2 \ drawSet G pos) x := by
  obtain ⟨U, hU, heU⟩ := isOpen_face hd q
  have hqq : q ∈ connectedComponentIn (S2 \ drawSet G pos) q :=
    mem_connectedComponentIn hs
  have hqU : q ∈ U := (heU ▸ hqq).1
  obtain ⟨z, hzU, hzx⟩ := mem_closure_iff.mp hq U hU hqU
  have hzq : z ∈ connectedComponentIn (S2 \ drawSet G pos) q := by
    rw [← heU]
    exact ⟨hzU, (connectedComponentIn_subset _ _ hzx).1⟩
  rw [CodexW92893.component_eq hzx hzq]
  exact hqq
end CodexW16071
/-- **Three convex corners.** In a geodesic drawing with no isolated vertex, a face next to an edge that lies in a
closed cap of an open hemisphere is on the left of three darts with convex corners at three different vertices. -/
theorem three_convexCorners [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    (hdeg : ∀ w, ∃ u, G.Adj w u) (d : G.Dart) {c : V3} {δ : ℝ} (hδ : 0 < δ)
    (hcap : leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c}) :
    ∃ d₁ d₂ d₃ : G.Dart, d₁.snd ≠ d₂.snd ∧ d₁.snd ≠ d₃.snd ∧ d₂.snd ≠ d₃.snd ∧
      ∀ e ∈ ({d₁, d₂, d₃} : Set G.Dart), leftFace G pos e.fst e.snd = leftFace G pos d.fst d.snd ∧
        IsConvexCorner G pos e.fst e.snd := by
  classical
  let R := leftFace G pos d.fst d.snd
  have hRS : R ⊆ S2 := fun x hx => (connectedComponentIn_subset _ _ hx).1
  have hclS : closure R ⊆ S2 := closure_minimal hRS CodexW16071.sphere_closed
  have hclcap : closure R ⊆ {x | δ ≤ x ⬝ᵥ c} :=
    closure_minimal hcap (isClosed_le continuous_const (continuous_id.dotProduct continuous_const))
  have hpos : ∀ x ∈ closure R, 0 < x ⬝ᵥ c := fun x hx => lt_of_lt_of_le hδ (hclcap hx)
  let K := gnom c '' closure R
  have hcompact : IsCompact K := by
    apply (CodexW16071.sphere_compact.of_isClosed_subset isClosed_closure hclS).image_of_continuousOn
    intro x hx
    exact (((continuous_id.dotProduct continuous_const).continuousAt.inv₀
      (ne_of_gt (hpos x hx))).smul continuousAt_id).continuousWithinAt
  obtain ⟨U, hU, heU⟩ := isOpen_face hd (leftPt pos d.fst d.snd (leftT G pos d.fst d.snd))
  have heR : U ∩ S2 = R := heU
  obtain ⟨x, hx⟩ := CodexW92893.face_nonempty hd d.adj
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hnon⟩ :=
    gnom_three_noncollinear hU (heR ▸ hx) (hpos x (subset_closure hx))
  have hyK : ∀ y ∈ U ∩ S2, gnom c y ∈ K := by
    intro y hy
    exact ⟨y, subset_closure (heR ▸ hy), rfl⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
    three_extremePoints hcompact (hyK _ hy₁) (hyK _ hy₂) (hyK _ hy₃) hnon
  have corner : ∀ p ∈ extremePoints ℝ (convexHull ℝ K),
      ∃ e : G.Dart, gnom c (pos e.snd) = p ∧ leftFace G pos e.fst e.snd = R ∧
        IsConvexCorner G pos e.fst e.snd := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := extremePoints_convexHull_subset hp
    have hqR : q ∉ R := by
      intro hh
      obtain ⟨τ, hτ, r, hr, hplus, hminus⟩ := CodexW16071.open_pair hU (heR ▸ hh)
      exact CodexW16071.pair_not_extreme hpos (hpos q hq) hr hτ
        (subset_closure (heR ▸ hplus)) (subset_closure (heR ▸ hminus)) hp
    have hdraw : q ∈ drawSet G pos := by
      by_contra hn
      exact hqR (CodexW16071.closure_mem_face hd hq ⟨hclS hq, hn⟩)
    have hvert : q ∈ range pos := by
      by_contra hn
      obtain ⟨τ, hτ, hh⟩ := edge_point_opposite hd hq hdraw hn
      obtain ⟨r, hr, hplus, hminus⟩ := hh 1 zero_lt_one
      exact CodexW16071.pair_not_extreme hpos (hpos q hq) hr.1 hτ hplus hminus hp
    obtain ⟨w, rfl⟩ := hvert
    obtain ⟨u, huw, ρ, hρ, hsec, hface⟩ := exists_dart_of_vertex_mem_closure hd (hdeg w) hq
    refine ⟨⟨(u, w), huw⟩, rfl, hface, ?_⟩
    change gap pos w u (nextNb G pos w u) < Real.pi
    by_contra hn
    obtain ⟨τ, hτ, r, hr, _, hplus, hminus, _⟩ :=
      sector_opposite (hd.unit w) hρ (le_of_not_gt hn)
    exact CodexW16071.pair_not_extreme hpos (hpos (pos w) hq) hr hτ
      (closure_mono hsec hplus) (closure_mono hsec hminus) hp
  obtain ⟨d₁, he₁, hf₁, hc₁⟩ := corner p₁ hp₁
  obtain ⟨d₂, he₂, hf₂, hc₂⟩ := corner p₂ hp₂
  obtain ⟨d₃, he₃, hf₃, hc₃⟩ := corner p₃ hp₃
  refine ⟨d₁, d₂, d₃, ?_, ?_, ?_, ?_⟩
  · intro hh
    apply h12
    rw [← he₁, ← he₂, hh]
  · intro hh
    apply h13
    rw [← he₁, ← he₃, hh]
  · intro hh
    apply h23
    rw [← he₂, ← he₃, hh]
  · intro e he
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hf₁, hc₁⟩
    · exact ⟨hf₂, hc₂⟩
    · exact ⟨hf₃, hc₃⟩
/-- When every face next to an edge lies in a closed cap of an open hemisphere, there are at least three convex
corners per face. -/
theorem three_mul_nFaces_le_convex [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hdeg : ∀ w, ∃ u, G.Adj w u)
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c}) :
    3 * nFaces G pos ≤ {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard := by
  classical
  let f : G.Dart → Set V3 := fun d => leftFace G pos d.fst d.snd
  let s : Finset G.Dart := Finset.univ.filter fun d => IsConvexCorner G pos d.fst d.snd
  have hfaces : nFaces G pos = (Finset.univ.image f).card := by
    have hset : Set.range f = (↑(Finset.univ.image f) : Set (Set V3)) := by
      ext x
      simp
    change (Set.range f).ncard = _
    rw [hset, Set.ncard_coe_finset]
  have hcorners : {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard = s.card := by
    have hset : {d : G.Dart | IsConvexCorner G pos d.fst d.snd} = (↑s : Set G.Dart) := by
      ext d
      simp [s]
    rw [hset, Set.ncard_coe_finset]
  rw [hfaces, hcorners]
  apply Finset.mul_card_image_le_card_of_maps_to (f := f)
    (fun d _ => Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩)
  intro F hF
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨c, δ, hδ, hδcap⟩ := hcap d
  obtain ⟨d₁, d₂, d₃, h12, h13, h23, hmem⟩ := three_convexCorners hd hdeg d hδ hδcap
  have hd12 : d₁ ≠ d₂ := fun h => h12 (congrArg (fun e : G.Dart => e.snd) h)
  have hd13 : d₁ ≠ d₃ := fun h => h13 (congrArg (fun e : G.Dart => e.snd) h)
  have hd23 : d₂ ≠ d₃ := fun h => h23 (congrArg (fun e : G.Dart => e.snd) h)
  have hcard : ({d₁, d₂, d₃} : Finset G.Dart).card = 3 := by
    simp [hd12, hd13, hd23]
  rw [← hcard]
  apply Finset.card_le_card
  intro e he
  have he' : e ∈ ({d₁, d₂, d₃} : Set G.Dart) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using he
  obtain ⟨hf, hc⟩ := hmem e he'
  simpa [s, f] using And.intro hc hf
/-- The edges from `v` to `a` and to `b` leave `v` in opposite directions. -/
def IsStraightAt (pos : α → V3) (v a b : α) : Prop := gap pos v a b = Real.pi ∧ gap pos v b a = Real.pi
open Classical in
/-- `1` if some pair of edges passes straight through `v`, else `0`. -/
noncomputable def passes (G : SimpleGraph α) (pos : α → V3) (v : α) : ℕ :=
  if ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ IsStraightAt pos v a b then 1 else 0
/-- The number of convex corners at `v`. -/
noncomputable def convAt [Fintype α] (G : SimpleGraph α) (pos : α → V3) (v : α) : ℕ :=
  {u | G.Adj u v ∧ IsConvexCorner G pos u v}.ncard
theorem convAt_le_degree [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3} (v : α) :
    convAt G pos v ≤ G.degree v := by
  classical
  calc
    convAt G pos v ≤ (G.neighborFinset v : Set α).ncard := by
      apply Set.ncard_le_ncard
      · intro u hu
        exact (G.mem_neighborFinset v u).mpr hu.1.symm
      · exact (G.neighborFinset v).finite_toSet
    _ = G.degree v := by
      rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]
/-- The two clockwise turns at a vertex of degree two add up to a full turn. -/
theorem gap_add_gap {pos : α → V3} {v a b : α} (hab : ang pos v a ≠ ang pos v b) :
    gap pos v a b + gap pos v b a = 2 * Real.pi := by
  have ha₁ : -Real.pi < ang pos v a := Complex.neg_pi_lt_arg _
  have ha₂ : ang pos v a ≤ Real.pi := Complex.arg_le_pi _
  have hb₁ : -Real.pi < ang pos v b := Complex.neg_pi_lt_arg _
  have hb₂ : ang pos v b ≤ Real.pi := Complex.arg_le_pi _
  unfold gap
  rcases lt_or_gt_of_ne hab with h | h
  · have h₁ : toIocMod Real.two_pi_pos 0 (ang pos v a - ang pos v b) =
        ang pos v a - ang pos v b + 2 * Real.pi := by
      apply (toIocMod_eq_iff Real.two_pi_pos).2
      refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
      simp
    have h₂ : toIocMod Real.two_pi_pos 0 (ang pos v b - ang pos v a) =
        ang pos v b - ang pos v a := by
      apply (toIocMod_eq_self Real.two_pi_pos).2
      exact ⟨by linarith, by linarith⟩
    rw [h₁, h₂]
    ring
  · have h₁ : toIocMod Real.two_pi_pos 0 (ang pos v a - ang pos v b) =
        ang pos v a - ang pos v b := by
      apply (toIocMod_eq_self Real.two_pi_pos).2
      exact ⟨by linarith, by linarith⟩
    have h₂ : toIocMod Real.two_pi_pos 0 (ang pos v b - ang pos v a) =
        ang pos v b - ang pos v a + 2 * Real.pi := by
      apply (toIocMod_eq_iff Real.two_pi_pos).2
      refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
      simp
    rw [h₁, h₂]
    ring
/-- At a vertex of degree two without a straight passage, at most one corner is convex. -/
theorem convAt_two [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h2 : G.degree v = 2) (hp : passes G pos v = 0) :
    convAt G pos v ≤ 1 := by
  classical
  obtain ⟨a, b, hab, hn⟩ := Finset.card_eq_two.mp
    (show (G.neighborFinset v).card = 2 by
      simpa only [SimpleGraph.card_neighborFinset_eq_degree] using h2)
  have hnb : ∀ u, G.Adj v u ↔ u = a ∨ u = b := by
    intro u
    rw [← G.mem_neighborFinset, hn]
    simp
  have hva : G.Adj v a := (hnb a).2 (Or.inl rfl)
  have hvb : G.Adj v b := (hnb b).2 (Or.inr rfl)
  have hna : nextNb G pos v a = b := by
    rcases (hnb _).1 (nextNb_adj (pos := pos) hva) with he | he
    · exact False.elim (hab (nextNb_eq_self hd hva he b hvb).symm)
    · exact he
  have hnb' : nextNb G pos v b = a := by
    rcases (hnb _).1 (nextNb_adj (pos := pos) hvb) with he | he
    · exact he
    · exact False.elim (hab (nextNb_eq_self hd hvb he a hva))
  have hsum := gap_add_gap (ang_ne hd hva hvb hab)
  have hnot : ¬ (IsConvexCorner G pos a v ∧ IsConvexCorner G pos b v) := by
    rintro ⟨ha, hb⟩
    unfold IsConvexCorner at ha hb
    rw [hna] at ha
    rw [hnb'] at hb
    linarith
  unfold convAt
  rw [Set.ncard_le_one]
  rintro x ⟨hx, hcx⟩ y ⟨hy, hcy⟩
  rcases (hnb x).1 hx.symm with rfl | rfl <;>
    rcases (hnb y).1 hy.symm with rfl | rfl
  · rfl
  · exact False.elim (hnot ⟨hcx, hcy⟩)
  · exact False.elim (hnot ⟨hcy, hcx⟩)
  · rfl
/-- At a vertex of degree two with a straight passage, no corner is convex. -/
theorem convAt_two_straight [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h2 : G.degree v = 2) (hp : passes G pos v = 1) :
    convAt G pos v = 0 := by
  classical
  have hex : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ IsStraightAt pos v a b := by
    by_contra hn
    simp only [passes, if_neg hn, Nat.zero_ne_one] at hp
  obtain ⟨a, b, ha, hb, hab, hstraight⟩ := hex
  have hpair : ({a, b} : Finset α) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (G.mem_neighborFinset v _).mpr ha
      · have hw' : w = b := Finset.mem_singleton.mp hw
        subst w
        exact (G.mem_neighborFinset v _).mpr hb
    · change G.degree v ≤ ({a, b} : Finset α).card
      simp [h2, hab]
  have hall : ∀ w, G.Adj v w → w = a ∨ w = b := by
    intro w hw
    have hm := (G.mem_neighborFinset v _).mpr hw
    rw [← hpair] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnexta : nextNb G pos v a = b := by
    rcases hall _ (nextNb_adj (pos := pos) ha) with he | he
    · exact False.elim (hab ((nextNb_eq_self hd ha he b hb).symm))
    · exact he
  have hnextb : nextNb G pos v b = a := by
    rcases hall _ (nextNb_adj (pos := pos) hb) with he | he
    · exact he
    · exact False.elim (hab (nextNb_eq_self hd hb he a ha))
  have hempty : {u | G.Adj u v ∧ IsConvexCorner G pos u v} = (∅ : Set α) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    rcases hu with ⟨hu, hc⟩
    rcases hall u hu.symm with rfl | rfl
    · have hg := hstraight.1
      simp only [IsConvexCorner, hnexta, hg, lt_self_iff_false] at hc
    · have hg := hstraight.2
      simp only [IsConvexCorner, hnextb, hg, lt_self_iff_false] at hc
  unfold convAt
  rw [hempty]
  exact Set.ncard_empty _
namespace CodexW63392
lemma gap_cases {pos : α → V3} (v a b : α) :
    gap pos v a b = ang pos v a - ang pos v b ∨
      gap pos v a b = ang pos v a - ang pos v b + 2 * Real.pi := by
  have ha₁ : -Real.pi < ang pos v a := Complex.neg_pi_lt_arg _
  have ha₂ : ang pos v a ≤ Real.pi := Complex.arg_le_pi _
  have hb₁ : -Real.pi < ang pos v b := Complex.neg_pi_lt_arg _
  have hb₂ : ang pos v b ≤ Real.pi := Complex.arg_le_pi _
  by_cases h : 0 < ang pos v a - ang pos v b
  · left
    exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨h, by linarith⟩
  · right
    unfold gap
    rw [← toIocMod_add_right Real.two_pi_pos 0 (ang pos v a - ang pos v b)]
    exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩
lemma opposed {pos : α → V3} {v a b c : α}
    (hab : gap pos v a b = Real.pi)
    (hac : gap pos v a c < Real.pi) (hbc : gap pos v b c < Real.pi) : False := by
  have ha : 0 < gap pos v a c :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hb : 0 < gap pos v b c :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  rcases CodexW63392.gap_cases (pos := pos) v a b with h₁ | h₁ <;>
    rcases CodexW63392.gap_cases (pos := pos) v a c with h₂ | h₂ <;>
    rcases CodexW63392.gap_cases (pos := pos) v b c with h₃ | h₃ <;> linarith
end CodexW63392
/-- At a vertex of degree three with a straight passage, at most two corners are convex (the corner on the
empty side of the passage is a straight angle). -/
theorem convAt_three_straight [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h3 : G.degree v = 3) (hp : passes G pos v = 1) :
    convAt G pos v ≤ 2 := by
  classical
  have hex : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ IsStraightAt pos v a b := by
    by_contra hn
    rw [passes, if_neg hn] at hp
    omega
  obtain ⟨a, b, hva, hvb, hab, hs⟩ := hex
  have hnot : ∃ u, G.Adj v u ∧ ¬ IsConvexCorner G pos u v := by
    by_contra! hall
    have ha : gap pos v a (nextNb G pos v a) < Real.pi := hall a hva
    have hb : gap pos v b (nextNb G pos v b) < Real.pi := hall b hvb
    let c := nextNb G pos v a
    let d := nextNb G pos v b
    have hc : G.Adj v c := nextNb_adj hva
    have hd' : G.Adj v d := nextNb_adj hvb
    have hca : c ≠ a := by
      intro he
      change gap pos v a c < Real.pi at ha
      rw [he] at ha
      simp only [gap, sub_self, toIocMod_apply_left, zero_add] at ha
      linarith [Real.pi_pos]
    have hcb : c ≠ b := by
      intro he
      change gap pos v a c < Real.pi at ha
      rw [he, hs.1] at ha
      exact lt_irrefl _ ha
    have hda : d ≠ a := by
      intro he
      change gap pos v b d < Real.pi at hb
      rw [he, hs.2] at hb
      exact lt_irrefl _ hb
    have hdb : d ≠ b := by
      intro he
      change gap pos v b d < Real.pi at hb
      rw [he] at hb
      simp only [gap, sub_self, toIocMod_apply_left, zero_add] at hb
      linarith [Real.pi_pos]
    have hcd : c = d := by
      by_contra hne
      have hsub : ({a, b, c, d} : Finset α) ⊆ G.neighborFinset v := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · simpa only [SimpleGraph.mem_neighborFinset] using hva
        · simpa only [SimpleGraph.mem_neighborFinset] using hvb
        · simpa only [SimpleGraph.mem_neighborFinset] using hc
        · simpa only [SimpleGraph.mem_neighborFinset] using hd'
      have hcard := Finset.card_le_card hsub
      have hfour : ({a, b, c, d} : Finset α).card = 4 := by
        simp [hab, Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb, hne]
      rw [hfour, G.card_neighborFinset_eq_degree, h3] at hcard
      omega
    apply CodexW63392.opposed hs.1 ha
    change gap pos v b d < Real.pi at hb
    rwa [← hcd] at hb
  obtain ⟨u, hu, hnu⟩ := hnot
  have hsub : {w | G.Adj w v ∧ IsConvexCorner G pos w v} ⊂ G.neighborSet v := by
    refine ⟨?_, ?_⟩
    · intro w hw
      exact hw.1.symm
    · intro hh
      exact hnu (hh hu).2
  have hlt := Set.ncard_lt_ncard hsub
  have hn : (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card']
    exact G.card_neighborFinset_eq_degree v
  rw [hn, h3] at hlt
  change convAt G pos v < 3 at hlt
  omega
/-- The per-vertex budget. -/
theorem budget [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h0 : G.degree v ≠ 0) (h1 : G.degree v ≠ 1) :
    2 * convAt G pos v + 6 + 2 * passes G pos v ≤ 4 * G.degree v := by
  classical
  have hp : passes G pos v = 0 ∨ passes G pos v = 1 := by
    unfold passes
    split <;> simp
  have hc : convAt G pos v ≤ G.degree v := convAt_le_degree v
  by_cases h2 : G.degree v = 2
  · rcases hp with hp | hp
    · have ht := convAt_two hd h2 hp
      omega
    · have ht := convAt_two_straight hd h2 hp
      omega
  · by_cases h3 : G.degree v = 3
    · rcases hp with hp | hp
      · omega
      · have ht := convAt_three_straight hd h3 hp
        omega
    · omega
theorem sum_convAt [Fintype α] {G : SimpleGraph α} {pos : α → V3} :
    ∑ v, convAt G pos v = {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard := by
  classical
  let e : (Σ v, {u // G.Adj u v ∧ IsConvexCorner G pos u v}) ≃
      {d : G.Dart // IsConvexCorner G pos d.fst d.snd} :=
    { toFun := fun x => ⟨⟨(x.2.1, x.1), x.2.2.1⟩, x.2.2.2⟩
      invFun := fun d => ⟨d.1.snd, d.1.fst, d.1.adj, d.2⟩
      left_inv := by
        rintro ⟨v, u, hu⟩
        rfl
      right_inv := by
        rintro ⟨⟨⟨u, v⟩, huv⟩, hd⟩
        rfl }
  calc
    ∑ v, convAt G pos v =
        ∑ v, Fintype.card {u // G.Adj u v ∧ IsConvexCorner G pos u v} := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (Set.fintypeCard_eq_ncard {u | G.Adj u v ∧ IsConvexCorner G pos u v}).symm
    _ = Fintype.card (Σ v, {u // G.Adj u v ∧ IsConvexCorner G pos u v}) :=
      Fintype.card_sigma.symm
    _ = Fintype.card {d : G.Dart // IsConvexCorner G pos d.fst d.snd} :=
      Fintype.card_congr e
    _ = _ := Set.fintypeCard_eq_ncard _
theorem nFaces_le_of_le_reach [Fintype α] [DecidableEq α] {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {pos : α → V3} (h : IsSphereDrawing G pos) (hHG : H ≤ G)
    (hreach : H.Reachable = G.Reachable) :
    nFaces H pos + (G.edgeFinset.card - H.edgeFinset.card) ≤ nFaces G pos := by
  classical
  suffices aux : ∀ n (K : SimpleGraph α) [DecidableRel K.Adj],
      K ≤ G → K.Reachable = G.Reachable → G.edgeFinset.card - K.edgeFinset.card = n →
      nFaces K pos + n ≤ nFaces G pos by
    exact aux _ H hHG hreach rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K inst hKG hK hn
    by_cases he : K = G
    · subst K
      have hn0 : n = 0 := by
        simpa only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card', Nat.sub_self]
          using hn.symm
      simp only [hn0, Nat.add_zero, le_refl]
    · have hex : ∃ u v, G.Adj u v ∧ ¬ K.Adj u v := by
        by_contra! hh
        apply he
        apply le_antisymm hKG
        intro u v huv
        exact hh u v huv
      obtain ⟨u, v, huv, hnot⟩ := hex
      let L := K ⊔ SimpleGraph.edge u v
      have hKL : K ≤ L := le_sup_left
      have hLG : L ≤ G := sup_le hKG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
      have hL : L.Reachable = G.Reachable := by
        funext a b
        apply propext
        constructor
        · intro hab
          exact hab.mono hLG
        · intro hab
          have habK : K.Reachable a b := by
            rw [hK]
            exact hab
          exact habK.mono hKL
      have hc : L.edgeFinset.card = K.edgeFinset.card + 1 :=
        K.card_edgeFinset_sup_edge hnot huv.ne
      have hcard : L.edgeFinset.card ≤ G.edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono hLG)
      have hlt : G.edgeFinset.card - L.edgeFinset.card < n := by omega
      have hi := ih (G.edgeFinset.card - L.edgeFinset.card) hlt L hLG hL (by
        simp only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'])
      have hr : K.Reachable u v := by
        rw [hK]
        exact huv.reachable
      have hf := nFaces_add_edge h hKG huv hnot hr
      change nFaces K pos + 1 ≤ nFaces L pos at hf
      omega
theorem card_edgeFinset_add_one_le_of_isAcyclic [Fintype α] [DecidableEq α] [Nonempty α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    T.edgeFinset.card + 1 ≤ Fintype.card α := by
  classical
  obtain ⟨F, hTF, _, hF⟩ :=
    SimpleGraph.Connected.exists_isTree_le_of_le_of_isAcyclic
      (SimpleGraph.connected_top : (⊤ : SimpleGraph α).Connected) le_top hT
  calc
    T.edgeFinset.card + 1 ≤ F.edgeFinset.card + 1 :=
      Nat.add_le_add_right (Finset.card_le_card (SimpleGraph.edgeFinset_mono hTF)) 1
    _ = Fintype.card α := hF.card_edgeFinset
/-- **Euler's bound** for any geodesic drawing with at least one edge. -/
theorem euler_lower_general [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (h : IsSphereDrawing G pos) (hE : 1 ≤ G.edgeFinset.card) :
    G.edgeFinset.card + 2 ≤ Fintype.card α + nFaces G pos := by
  classical
  have hG : G ≠ ⊥ := G.edgeFinset_nonempty.mp (Finset.card_pos.mp (by omega))
  obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  letI : Nonempty α := ⟨u⟩
  obtain ⟨T, hTG, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hTr : T.Reachable u v := by
    rw [hreach]
    exact huv.reachable
  have hTne : T ≠ ⊥ := by
    intro he
    rw [he, SimpleGraph.reachable_bot] at hTr
    exact huv.ne hTr
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hTne
  have hfaces : 1 ≤ nFaces T pos := one_le_nFaces hab
  have hbound := nFaces_le_of_le_reach h hTG hreach
  have hcard := card_edgeFinset_add_one_le_of_isAcyclic hT
  have hle : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG)
  omega
theorem corner_excess_general [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hE : 1 ≤ G.edgeFinset.card)
    (hdeg : ∀ w, ∃ u, G.Adj w u)
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c}) :
    3 * (G.edgeFinset.card + 2) ≤
      3 * Fintype.card α + {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard := by
  have he := euler_lower_general hd hE
  have hc := three_mul_nFaces_le_convex hd hdeg hcap
  omega
/-- **Six pieces**, any drawing: faces in caps, every vertex of degree at least two. -/
theorem six_pieces_general [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) [Nonempty α]
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c})
    (hdeg0 : ∀ v, G.degree v ≠ 0) (hdeg1 : ∀ v, G.degree v ≠ 1) :
    6 + ∑ v, passes G pos v ≤ G.edgeFinset.card := by
  classical
  have hdeg : ∀ v, ∃ u, G.Adj v u := fun v =>
    (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero (hdeg0 v))
  have hE : 1 ≤ G.edgeFinset.card := by
    obtain ⟨v⟩ := ‹Nonempty α›
    obtain ⟨u, hu⟩ := hdeg v
    apply Finset.card_pos.mpr
    exact ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hu⟩
  have hc := corner_excess_general hd hE hdeg hcap
  have hb :
      2 * (∑ v, convAt G pos v) + 6 * Fintype.card α +
        2 * (∑ v, passes G pos v) ≤ 4 * (∑ v, G.degree v) := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun v _ => budget hd (hdeg0 v) (hdeg1 v))
    simpa only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using h
  rw [sum_convAt, G.sum_degrees_eq_twice_card_edges] at hb
  omega
/-- The great circle with normal `n`. -/
def gcircle (n : V3) : Set V3 := {x | x ∈ S2 ∧ x ⬝ᵥ n = 0}
open Classical in
/-- The points where two of the circles meet. -/
noncomputable def arrPts (N : Finset V3) : Finset V3 :=
  ((N ×ˢ N).filter fun p => p.1 ⨯₃ p.2 ≠ 0).image fun p => nrm (p.1 ⨯₃ p.2)
/-- The arrangement graph: two points are joined when they lie on a common circle, are not antipodal, and no other
point of the arrangement lies on the arc between them. -/
def arrGraph (N : Finset V3) : SimpleGraph {p // p ∈ arrPts N} :=
  SimpleGraph.fromRel fun p q => p.1 + q.1 ≠ 0 ∧ (∃ n ∈ N, p.1 ⬝ᵥ n = 0 ∧ q.1 ⬝ᵥ n = 0) ∧
    ∀ r ∈ arrPts N, r ∈ sarc p.1 q.1 → r = p.1 ∨ r = q.1
theorem sarc_comm (a b : V3) : sarc a b = sarc b a := by
  ext x
  constructor <;> rintro ⟨hx, t, ht, c, hc, rfl⟩
  all_goals
    refine ⟨hx, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, c, hc, ?_⟩
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
namespace CodexW52400
lemma unit {N : Finset V3} {p : V3} (hp : p ∈ arrPts N) : p ∈ S2 := by
  obtain ⟨⟨n, m⟩, h, rfl⟩ := Finset.mem_image.mp hp
  exact nrm_mem_S2 (Finset.mem_filter.mp h).2
lemma ray {a z : V3} (ha : a ∈ S2) (hz : z ∈ S2) {c : ℝ}
    (hc : 0 ≤ c) (he : z = c • a) : z = a := by
  have hh : c * c = 1 := by
    have h : z ⬝ᵥ z = 1 := hz
    rw [he, smul_dotProduct, dotProduct_smul] at h
    simpa only [smul_eq_mul, show a ⬝ᵥ a = 1 from ha, mul_one] using h
  have : c = 1 := by nlinarith
  simpa [this] using he
lemma cone {a b z : V3} (hz : z ∈ S2) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : z = r • a + s • b) : z ∈ sarc a b := by
  by_cases hp : 0 < s
  · exact CodexW63033.cone_mem hz hr hp he
  have hsz : s = 0 := by linarith
  have hp : 0 < r := by
    by_contra hh
    have hrz : r = 0 := by linarith
    have : z = 0 := by simpa [hrz, hsz] using he
    have h : z ⬝ᵥ z = 1 := hz
    simp [this] at h
  rw [sarc_comm]
  apply CodexW63033.cone_mem hz hs hp
  simpa [add_comm] using he
lemma strict_cone {a b z : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hz : z ∈ sarc a b) (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ z = r • a + s • b := by
  obtain ⟨hz, t, ht, c, hc, he⟩ := hz
  have he' : z = (c * (1-t)) • a + (c*t) • b := by rw [he]; module
  have hr : 0 ≤ c * (1-t) := mul_nonneg hc.le (sub_nonneg.mpr ht.2)
  have hs : 0 ≤ c*t := mul_nonneg hc.le ht.1
  refine ⟨c*(1-t), c*t, lt_of_le_of_ne hr ?_, lt_of_le_of_ne hs ?_, he'⟩
  · intro h
    apply hzb
    exact ray hb hz hs (by simpa [← h] using he')
  · intro h
    apply hza
    exact ray ha hz hr (by simpa [← h] using he')
lemma arc_plane {a b z n : V3} (ha : a ⬝ᵥ n = 0) (hb : b ⬝ᵥ n = 0)
    (hz : z ∈ sarc a b) : z ⬝ᵥ n = 0 := by
  obtain ⟨_, t, _, c, _, rfl⟩ := hz
  simp [smul_dotProduct, add_dotProduct, ha, hb]
lemma parallel {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hc : a ⨯₃ b = 0) : a = b ∨ a = -b := by
  by_cases h : a = b
  · exact Or.inl h
  right
  have hp : a + b = 0 := by
    by_contra hp
    exact CodexW69834.cross_ne ha hb h hp hc
  exact eq_neg_of_add_eq_zero_left hp
lemma meet_arr {N : Finset V3} {n m z : V3} (hn : n ∈ N) (hm : m ∈ N)
    (hc : n ⨯₃ m ≠ 0) (hz : z ∈ S2) (hzn : z ⬝ᵥ n = 0) (hzm : z ⬝ᵥ m = 0) :
    z ∈ arrPts N := by
  have hp : z ⨯₃ nrm (n ⨯₃ m) = 0 := by
    simp [nrm, cross_cross_eq_smul_sub_smul', hzn, hzm, dotProduct_comm n z]
  have hswap : m ⨯₃ n = -(n ⨯₃ m) := (cross_anticomm n m).symm
  have hm' : m ⨯₃ n ≠ 0 := by rw [hswap]; exact neg_ne_zero.mpr hc
  rcases parallel hz (nrm_mem_S2 hc) hp with he | he
  · apply Finset.mem_image.mpr
    exact ⟨(n,m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm⟩,hc⟩, he.symm⟩
  · have he' : nrm (m ⨯₃ n) = z := by
      rw [hswap]
      simpa only [nrm, neg_dotProduct, dotProduct_neg, neg_neg, smul_neg] using he.symm
    exact Finset.mem_image.mpr ⟨(m,n),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩,hm'⟩, he'⟩
lemma plane_rep {a b n y : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hab : a ⨯₃ b ≠ 0) (hn : n ≠ 0) (han : a ⬝ᵥ n = 0)
    (hbn : b ⬝ᵥ n = 0) (hyn : y ⬝ᵥ n = 0) :
    y = CodexW37217.A a b y • a + CodexW37217.A b a y • b := by
  have he := (CodexW37217.coords ha hb hab).1 y
  have hd := congrArg (fun x : V3 => x ⬝ᵥ n) he
  simp only [hyn, add_dotProduct, smul_dotProduct, han, hbn, smul_eq_mul,
    mul_zero, zero_add] at hd
  have hC : CodexW37217.C a b y = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_right (CodexW69834.basis_dot hab hn han hbn)
  simpa [hC] using he
lemma same_plane {n m y : V3} (hn : n ≠ 0) (hc : n ⨯₃ m = 0)
    (hym : y ⬝ᵥ m = 0) (hm : m ≠ 0) : y ⬝ᵥ n = 0 := by
  have he := cross_cross_eq_smul_sub_smul' y n m
  rw [hc] at he
  simp only [map_zero, hym, zero_smul, zero_sub, dotProduct_comm n y] at he
  have hh := congrArg (fun x : V3 => x ⬝ᵥ m) he
  simp only [zero_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
    eq_neg_iff_add_eq_zero, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt (CodexW69834.self_pos hm))
lemma coeff_eq {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a ⨯₃ b ≠ 0)
    {r s u v : ℝ} (he : r • a + s • b = u • a + v • b) : r = u ∧ s = v := by
  have h₁ := (CodexW37217.coords ha hb hab).2 r s 0
  have h₂ := (CodexW37217.coords ha hb hab).2 u v 0
  simp only [zero_smul, add_zero] at h₁ h₂
  rw [he] at h₁
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.1.symm.trans h₂.2.1⟩
lemma first_nonneg {a b c d : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hd : d ∈ S2) (hab : a ⨯₃ b ≠ 0)
    {A B C D r s u v : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    (hc : c = A • a + B • b) (hdd : d = C • a + D • b)
    (he : r • a + s • b = u • c + v • d)
    (ed : d ∈ sarc a b → d = a ∨ d = b)
    (eb : b ∈ sarc c d → b = c ∨ b = d) : 0 ≤ A := by
  have hh : r = u*A+v*C ∧ s = u*B+v*D := by
    apply coeff_eq ha hb hab
    calc
      r • a+s • b = u • c+v • d := he
      _ = (u*A+v*C) • a+(u*B+v*D) • b := by rw [hc,hdd]; module
  by_contra hn
  have hA : A < 0 := lt_of_not_ge hn
  have hC : 0 < C := by
    by_contra hn
    have : C ≤ 0 := le_of_not_gt hn
    have := mul_nonpos_of_nonneg_of_nonpos hv.le this
    have := mul_neg_of_pos_of_neg hu hA
    nlinarith [hh.1]
  have hD : D ≤ 0 := by
    by_contra hn
    have hD : 0 < D := lt_of_not_ge hn
    rcases ed (cone hd hC.le hD.le hdd) with he | he
    · have hcoef : C = 1 ∧ D = 0 := coeff_eq ha hb hab (by simpa [he] using hdd.symm)
      linarith [hcoef.2]
    · have hcoef : C = 0 ∧ D = 1 := coeff_eq ha hb hab (by simpa [he] using hdd.symm)
      linarith [hcoef.1]
  have hK : 0 < B*C-A*D := by
    have hpos : 0 < C*s-D*r := by
      have := mul_pos hC hs
      have := mul_nonpos_of_nonpos_of_nonneg hD hr.le
      linarith
    have heq : C*s-D*r = u*(B*C-A*D) := by rw [hh.1,hh.2]; ring
    rw [heq] at hpos
    exact (mul_pos_iff_of_pos_left hu).mp hpos
  have hbcd : b ∈ sarc c d := by
    apply cone hb (div_pos hC hK).le (div_pos (neg_pos.mpr hA) hK).le
    rw [hc,hdd]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      b i = ((B*C-A*D)*(B*C-A*D)⁻¹)*b i := by rw [mul_inv_cancel₀ (ne_of_gt hK), one_mul]
      _ = _ := by ring
  rcases eb hbcd with he | he
  · have hcoef : A = 0 ∧ B = 1 := coeff_eq ha hb hab (by simpa [← he] using hc.symm)
    linarith [hcoef.1]
  · have hcoef : C = 0 ∧ D = 1 := coeff_eq ha hb hab (by simpa [← he] using hdd.symm)
    linarith [hcoef.1]
lemma same_circle {a b c d z n : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hc : c ∈ S2) (hd : d ∈ S2) (hab : a ⨯₃ b ≠ 0) (hn : n ≠ 0)
    (han : a ⬝ᵥ n = 0) (hbn : b ⬝ᵥ n = 0) (hcn : c ⬝ᵥ n = 0) (hdn : d ⬝ᵥ n = 0)
    (hz : z ∈ sarc a b) (hz' : z ∈ sarc c d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    (ea : a ∈ sarc c d → a = c ∨ a = d) (eb : b ∈ sarc c d → b = c ∨ b = d)
    (ec : c ∈ sarc a b → c = a ∨ c = b) (ed : d ∈ sarc a b → d = a ∨ d = b) :
    (c = a ∨ c = b) ∧ (d = a ∨ d = b) := by
  obtain ⟨r,s,hr,hs,he⟩ := strict_cone ha hb hz hza hzb
  obtain ⟨u,v,hu,hv,he'⟩ := strict_cone hc hd hz' hzc hzd
  have hcr := plane_rep ha hb hab hn han hbn hcn
  have hdr := plane_rep ha hb hab hn han hbn hdn
  have heq := he.symm.trans he'
  have hab' : b ⨯₃ a ≠ 0 := by rw [← cross_anticomm a b]; exact neg_ne_zero.mpr hab
  have hA := first_nonneg ha hb hd hab hr hs hu hv hcr hdr heq ed eb
  have hB := first_nonneg hb ha hd hab'
    (A := CodexW37217.A b a c) (B := CodexW37217.A a b c)
    (C := CodexW37217.A b a d) (D := CodexW37217.A a b d) hs hr hu hv
    (by simpa [add_comm] using hcr) (by simpa [add_comm] using hdr)
    (by simpa [add_comm] using heq)
    (by simpa only [sarc_comm b a, or_comm] using ed) ea
  have hC := first_nonneg ha hb hc hab hr hs hv hu hdr hcr
    (by simpa [add_comm] using heq) ec
    (by simpa only [sarc_comm d c, or_comm] using eb)
  have hD := first_nonneg hb ha hc hab'
    (A := CodexW37217.A b a d) (B := CodexW37217.A a b d)
    (C := CodexW37217.A b a c) (D := CodexW37217.A a b c) hs hr hv hu
    (by simpa [add_comm] using hdr) (by simpa [add_comm] using hcr)
    (by simpa [add_comm] using heq)
    (by simpa only [sarc_comm b a, or_comm] using ec)
    (by simpa only [sarc_comm d c, or_comm] using ea)
  exact ⟨ec (cone hc hA hB hcr), ed (cone hd hC hD hdr)⟩
lemma adj {N : Finset V3} {p q : {p // p ∈ arrPts N}} (h : (arrGraph N).Adj p q) :
    p.1 + q.1 ≠ 0 ∧ (∃ n ∈ N, p.1 ⬝ᵥ n = 0 ∧ q.1 ⬝ᵥ n = 0) ∧
      ∀ r ∈ arrPts N, r ∈ sarc p.1 q.1 → r = p.1 ∨ r = q.1 := by
  rcases h with ⟨_, h | h⟩
  · exact h
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [add_comm] using h.1
    · obtain ⟨n,hn,hqn,hpn⟩ := h.2.1
      exact ⟨n,hn,hpn,hqn⟩
    · intro r hr hmem
      exact (h.2.2 r hr (by rwa [sarc_comm] at hmem)).symm
end CodexW52400
theorem isSphereDrawing_arr {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    IsSphereDrawing (arrGraph N) Subtype.val := by
  classical
  refine ⟨fun v => CodexW52400.unit v.property, Subtype.val_injective, ?_, ?_, ?_⟩
  · intro u v huv
    exact (CodexW52400.adj huv).1
  · intro u v w huv hw
    exact ((CodexW52400.adj huv).2.2 w w.property hw).imp Subtype.ext Subtype.ext
  · intro u v u' v' huv huv' hne z hz hz'
    have hu := CodexW52400.unit u.property
    have hv := CodexW52400.unit v.property
    have hu' := CodexW52400.unit u'.property
    have hv' := CodexW52400.unit v'.property
    have he := CodexW52400.adj huv
    have he' := CodexW52400.adj huv'
    have hmem : z ∈ arrPts N := by
      by_contra hnot
      obtain ⟨n, hn, hun, hvn⟩ := he.2.1
      obtain ⟨m, hm, hum, hvm⟩ := he'.2.1
      by_cases hcross : n ⨯₃ m = 0
      · have hab : u.val ⨯₃ v.val ≠ 0 :=
          CodexW69834.cross_ne hu hv (fun h => huv.ne (Subtype.ext h)) he.1
        have hcu : u'.val ⬝ᵥ n = 0 := CodexW52400.same_plane (hN n hn) hcross hum (hN m hm)
        have hcv : v'.val ⬝ᵥ n = 0 := CodexW52400.same_plane (hN n hn) hcross hvm (hN m hm)
        have ha : z ≠ u.val := fun h => hnot (h ▸ u.property)
        have hb : z ≠ v.val := fun h => hnot (h ▸ v.property)
        have hc : z ≠ u'.val := fun h => hnot (h ▸ u'.property)
        have hd : z ≠ v'.val := fun h => hnot (h ▸ v'.property)
        obtain ⟨hc',hd'⟩ := CodexW52400.same_circle hu hv hu' hv' hab (hN n hn)
          hun hvn hcu hcv hz hz' ha hb hc hd
          (he'.2.2 _ u.property) (he'.2.2 _ v.property)
          (he.2.2 _ u'.property) (he.2.2 _ v'.property)
        have hc'' : u' = u ∨ u' = v := hc'.imp Subtype.ext Subtype.ext
        have hd'' : v' = u ∨ v' = v := hd'.imp Subtype.ext Subtype.ext
        rcases hc'' with h₁ | h₁ <;> rcases hd'' with h₂ | h₂
        · exact huv'.ne (h₁.trans h₂.symm)
        · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨h₁.symm,h₂.symm⟩))
        · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨h₂.symm,h₁.symm⟩))
        · exact huv'.ne (h₁.trans h₂.symm)
      · exact hnot (CodexW52400.meet_arr hn hm hcross hz.1
          (CodexW52400.arc_plane hun hvn hz) (CodexW52400.arc_plane hum hvm hz'))
    refine ⟨⟨z,hmem⟩, rfl, ?_, ?_⟩
    · exact (he.2.2 _ hmem hz).imp Subtype.ext Subtype.ext
    · exact (he'.2.2 _ hmem hz').imp Subtype.ext Subtype.ext
theorem drawSet_arr_subset {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    drawSet (arrGraph N) Subtype.val ⊆ ⋃ n ∈ N, gcircle n := by
  classical
  intro x hx
  simp only [drawSet, Set.mem_union, Set.mem_range, Set.mem_iUnion] at hx
  simp only [Set.mem_iUnion]
  rcases hx with ⟨p, rfl⟩ | ⟨p, q, hpq, hx⟩
  · obtain ⟨⟨n, m⟩, hnm, heq⟩ := Finset.mem_image.mp p.property
    obtain ⟨hmem, hcross⟩ := Finset.mem_filter.mp hnm
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp hmem
    refine ⟨n, hn, ?_⟩
    change p.val ∈ S2 ∧ p.val ⬝ᵥ n = 0
    rw [← heq]
    refine ⟨nrm_mem_S2 hcross, ?_⟩
    have hz : (n ⨯₃ m) ⬝ᵥ n = 0 := by
      rw [dotProduct_comm]
      exact dot_self_cross n m
    simp [nrm, smul_dotProduct, hz]
  · have hc : ∃ n ∈ N, p.val ⬝ᵥ n = 0 ∧ q.val ⬝ᵥ n = 0 := by
      rcases hpq.2 with h | h
      · exact h.2.1
      · obtain ⟨n, hn, hq, hp⟩ := h.2.1
        exact ⟨n, hn, hp, hq⟩
    obtain ⟨n, hn, hp, hq⟩ := hc
    refine ⟨n, hn, hx.1, ?_⟩
    obtain ⟨t, ht, c, hc, rfl⟩ := hx.2
    simp [smul_dotProduct, add_dotProduct, hp, hq]
namespace CodexW79356
lemma unit_ne {x : V3} (hx : x ∈ S2) : x ≠ 0 := by
  intro h
  have h' : x ⬝ᵥ x = 1 := hx
  simp [h] at h'
lemma cone {x a b : V3} (hx : x ∈ S2) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : x = r • a + s • b) : x ∈ sarc a b := by
  have hp : 0 < r + s := by
    by_contra h
    have hr0 : r = 0 := by linarith
    have hs0 : s = 0 := by linarith
    exact unit_ne hx (by simpa [hr0, hs0] using he)
  refine ⟨hx, s / (r+s), ⟨div_nonneg hs hp.le, (div_le_one hp).mpr (by linarith)⟩,
    r+s, hp, ?_⟩
  rw [he]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  <;> ring
noncomputable def path (a b : V3) (t : ℝ) : V3 := nrm ((1-t) • a + t • b)
lemma path_unit {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0) (t : ℝ) :
    path a b t ∈ S2 :=
  nrm_mem_S2 (CodexW76254.chord_ne ha hb hab t)
lemma norm_eq {x v : V3} (hx : x ∈ S2) {c : ℝ} (hc : 0 < c) (he : x = c • v) :
    nrm v = x := by
  rw [← CodexW18681.nrm_scale v hc, ← he]
  exact CodexW37217.unit_nrm hx
lemma arc_path {a b x : V3} (hx : x ∈ sarc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, path a b t = x := by
  obtain ⟨hx, t, ht, c, hc, he⟩ := hx
  exact ⟨t, ht, norm_eq hx hc he⟩
lemma path_dot {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0) (t : ℝ) :
    0 < path a b t ⬝ᵥ (a+b) := by
  have hpos := CodexW69834.self_pos hab
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hd : 0 < 1 + a ⬝ᵥ b := by
    simp only [add_dotProduct, dotProduct_add, ha', hb', dotProduct_comm b a] at hpos
    linarith
  have hscale := CodexW76254.scale_pos (CodexW76254.chord_ne ha hb hab t)
  unfold path nrm
  rw [smul_dotProduct]
  simp only [smul_eq_mul]
  apply mul_pos hscale
  simp only [add_dotProduct, smul_dotProduct, dotProduct_add, ha', hb',
    dotProduct_comm b a, smul_eq_mul]
  nlinarith
lemma path_inj {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    (hne : a ≠ b) : Function.Injective (path a b) := by
  intro u v he
  let k := fun t : ℝ => (Real.sqrt (((1-t) • a + t • b) ⬝ᵥ ((1-t) • a + t • b)))⁻¹
  have hk : ∀ t, 0 < k t := fun t => CodexW76254.scale_pos (CodexW76254.chord_ne ha hb hab t)
  have hd := congrArg (fun z : V3 => z ⬝ᵥ (a+b)) he
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hp := CodexW69834.self_pos hab
  simp only [add_dotProduct, dotProduct_add, ha', hb', dotProduct_comm b a] at hp
  change (k u • ((1-u) • a+u • b)) ⬝ᵥ (a+b) =
    (k v • ((1-v) • a+v • b)) ⬝ᵥ (a+b) at hd
  simp only [smul_dotProduct, add_dotProduct, dotProduct_add, ha', hb',
    dotProduct_comm b a, smul_eq_mul] at hd
  have hkv : k u = k v := by nlinarith
  change k u • ((1-u) • a+u • b) = k v • ((1-v) • a+v • b) at he
  rw [hkv] at he
  have he' := (smul_right_injective _ (hk v).ne').eq_iff.mp he
  have hz : (u-v) • (b-a) = 0 := by
    calc
      _ = ((1-u) • a+u • b) - ((1-v) • a+v • b) := by module
      _ = 0 := sub_eq_zero.mpr he' 
  rcases smul_eq_zero.mp hz with hz | hz
  · linarith
  · exact (hne (sub_eq_zero.mp hz).symm).elim
lemma between {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    {u v : ℝ} (huv : u < v) {x : V3} :
    x ∈ sarc (path a b u) (path a b v) ↔ ∃ t ∈ Icc u v, path a b t = x := by
  let k := fun t : ℝ => (Real.sqrt (((1-t) • a + t • b) ⬝ᵥ ((1-t) • a + t • b)))⁻¹
  have hk : ∀ t, 0 < k t := fun t => CodexW76254.scale_pos (CodexW76254.chord_ne ha hb hab t)
  have hf : ∀ t, path a b t = k t • ((1-t) • a+t • b) := fun _ => rfl
  constructor
  · rintro ⟨hx, s, hs, c, hc, he⟩
    let d := (1-s)*k u+s*k v
    have hd : 0 < d := by
      dsimp [d]
      nlinarith [hk u, hk v, mul_nonneg (sub_nonneg.mpr hs.2) (hk u).le,
        mul_nonneg hs.1 (hk v).le]
    let t := ((1-s)*k u*u+s*k v*v)/d
    have ht : t ∈ Icc u v := by
      dsimp [t]
      constructor
      · apply (le_div_iff₀ hd).mpr
        dsimp [d]
        nlinarith [mul_nonneg (mul_nonneg hs.1 (hk v).le) (sub_nonneg.mpr huv.le)]
      · apply (div_le_iff₀ hd).mpr
        dsimp [d]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hk u).le)
          (sub_nonneg.mpr huv.le)]
    refine ⟨t, ht, norm_eq hx (mul_pos hc hd) ?_⟩
    rw [he, hf u, hf v]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    dsimp [t]
    field_simp
    dsimp [d]
    ring
  · rintro ⟨t, ht, rfl⟩
    apply cone (path_unit ha hb hab t)
      (r := k t*(v-t)/(k u*(v-u))) (s := k t*(t-u)/(k v*(v-u)))
    · exact div_nonneg (mul_nonneg (hk t).le (sub_nonneg.mpr ht.2))
        (mul_nonneg (hk u).le (sub_nonneg.mpr huv.le))
    · exact div_nonneg (mul_nonneg (hk t).le (sub_nonneg.mpr ht.1))
        (mul_nonneg (hk v).le (sub_nonneg.mpr huv.le))
    · rw [hf t, hf u, hf v]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp [(hk u).ne', (hk v).ne', sub_ne_zero.mpr huv.ne']
      <;> ring
lemma cover_arc {N : Finset V3} {n a b x : V3} (hn : n ∈ N)
    (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0) (hne : a ≠ b)
    (haN : a ∈ arrPts N) (hbN : b ∈ arrPts N)
    (han : a ⬝ᵥ n = 0) (hbn : b ⬝ᵥ n = 0) (hx : x ∈ sarc a b) :
    x ∈ drawSet (arrGraph N) Subtype.val := by
  classical
  by_cases hxN : x ∈ arrPts N
  · exact Or.inl ⟨⟨x, hxN⟩, rfl⟩
  have hinj := path_inj ha hb hab hne
  have hfin := Set.Finite.preimage hinj.injOn (arrPts N).finite_toSet
  let T := hfin.toFinset
  have hT : ∀ t, t ∈ T ↔ path a b t ∈ arrPts N := by
    intro t
    exact hfin.mem_toFinset
  have hzero : path a b 0 = a := by simp [path, CodexW37217.unit_nrm ha]
  have hone : path a b 1 = b := by simp [path, CodexW37217.unit_nrm hb]
  obtain ⟨t, ht, htx⟩ := arc_path hx
  have hnot : t ∉ T := by simpa [hT, htx] using hxN
  obtain ⟨u, hu, humax⟩ := Finset.exists_max_image (T.filter (· ≤ t)) id
    ⟨0, Finset.mem_filter.mpr ⟨(hT 0).mpr (by rw [hzero]; exact haN), ht.1⟩⟩
  obtain ⟨v, hv, hvmin⟩ := Finset.exists_min_image (T.filter (t ≤ ·)) id
    ⟨1, Finset.mem_filter.mpr ⟨(hT 1).mpr (by rw [hone]; exact hbN), ht.2⟩⟩
  obtain ⟨huT, hut⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvT, htv⟩ := Finset.mem_filter.mp hv
  have hut' : u < t := lt_of_le_of_ne hut (fun he => hnot (he ▸ huT))
  have htv' : t < v := lt_of_le_of_ne htv (fun he => hnot (he.symm ▸ hvT))
  have huv : u < v := hut'.trans htv'
  let p : {p // p ∈ arrPts N} := ⟨path a b u, (hT u).mp huT⟩
  let q : {p // p ∈ arrPts N} := ⟨path a b v, (hT v).mp hvT⟩
  have hpq : (arrGraph N).Adj p q := by
    refine ⟨?_, Or.inl ⟨?_, ⟨n, hn, ?_, ?_⟩, ?_⟩⟩
    · intro he
      exact huv.ne (hinj (congrArg Subtype.val he))
    · intro he
      have hz := congrArg (fun z : V3 => z ⬝ᵥ (a+b)) he
      have hu := path_dot ha hb hab u
      have hv := path_dot ha hb hab v
      change (path a b u+path a b v) ⬝ᵥ (a+b) = 0 ⬝ᵥ (a+b) at hz
      rw [add_dotProduct, zero_dotProduct] at hz
      linarith
    · change path a b u ⬝ᵥ n = 0
      simp [path, nrm, smul_dotProduct, add_dotProduct, han, hbn]
    · change path a b v ⬝ᵥ n = 0
      simp [path, nrm, smul_dotProduct, add_dotProduct, han, hbn]
    · intro r hr hrarc
      obtain ⟨w, hw, hwr⟩ := (between ha hb hab huv).mp hrarc
      have hwT : w ∈ T := (hT w).mpr (by rw [hwr]; exact hr)
      rcases le_total w t with hwt | htw
      · have hwu := humax w (Finset.mem_filter.mpr ⟨hwT, hwt⟩)
        have he : w = u := le_antisymm hwu hw.1
        exact Or.inl (by simpa [p, he] using hwr.symm)
      · have hvw := hvmin w (Finset.mem_filter.mpr ⟨hwT, htw⟩)
        have he : w = v := le_antisymm hw.2 hvw
        exact Or.inr (by simpa [q, he] using hwr.symm)
  exact Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q,
    mem_iUnion.mpr ⟨hpq, (between ha hb hab huv).mpr ⟨t, ⟨hut, htv⟩, htx⟩⟩⟩⟩)
lemma neg_mem {N : Finset V3} {a : V3} (ha : a ∈ arrPts N) : -a ∈ arrPts N := by
  classical
  obtain ⟨⟨n, m⟩, hnm, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hnm, hne⟩ := Finset.mem_filter.mp hnm
  obtain ⟨hn, hm⟩ := Finset.mem_product.mp hnm
  apply Finset.mem_image.mpr
  refine ⟨(m,n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩, ?_⟩, ?_⟩
  · simpa only [← cross_anticomm n m, neg_ne_zero] using hne
  · change nrm (m ⨯₃ n) = -nrm (n ⨯₃ m)
    rw [← cross_anticomm n m]
    simp only [nrm, neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]
lemma signed_cover {N : Finset V3} {n a b x : V3} (hn : n ∈ N)
    (ha : a ∈ S2) (hb : b ∈ S2) (hc : a ⨯₃ b ≠ 0)
    (haN : a ∈ arrPts N) (hbN : b ∈ arrPts N)
    (han : a ⬝ᵥ n = 0) (hbn : b ⬝ᵥ n = 0) (hx : x ∈ S2)
    {r s : ℝ} (he : x = r • a + s • b) :
    x ∈ drawSet (arrGraph N) Subtype.val := by
  classical
  let p := if 0 ≤ r then a else -a
  let q := if 0 ≤ s then b else -b
  have hp : p = a ∨ p = -a := by dsimp [p]; split_ifs <;> simp
  have hq : q = b ∨ q = -b := by dsimp [q]; split_ifs <;> simp
  have hpunit : p ∈ S2 := by
    rcases hp with h | h
    · rw [h]; exact ha
    · rw [h]; simpa [S2] using ha
  have hqunit : q ∈ S2 := by
    rcases hq with h | h
    · rw [h]; exact hb
    · rw [h]; simpa [S2] using hb
  have hpN : p ∈ arrPts N := hp.elim (fun h => h.symm ▸ haN) (fun h => h.symm ▸ neg_mem haN)
  have hqN : q ∈ arrPts N := hq.elim (fun h => h.symm ▸ hbN) (fun h => h.symm ▸ neg_mem hbN)
  have hpn : p ⬝ᵥ n = 0 := by rcases hp with h | h <;> simp [h, han]
  have hqn : q ⬝ᵥ n = 0 := by rcases hq with h | h <;> simp [h, hbn]
  have hpq : p ⨯₃ q ≠ 0 := by
    rcases hp with h | h <;> rcases hq with h' | h' <;>
      simpa only [h, h', map_neg, LinearMap.neg_apply, neg_neg, neg_ne_zero] using hc
  have hne : p ≠ q := by intro h; apply hpq; simp [h]
  have hanti : p+q ≠ 0 := by
    intro h
    have he : p = -q := eq_neg_of_add_eq_zero_left h
    apply hpq
    simp [he]
  apply cover_arc hn hpunit hqunit hanti hne hpN hqN hpn hqn
  apply cone hx (abs_nonneg r) (abs_nonneg s)
  have hrp : |r| • p = r • a := by
    dsimp [p]
    split_ifs with hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg (lt_of_not_ge hr)]
      simp
  have hsq : |s| • q = s • b := by
    dsimp [q]
    split_ifs with hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg (lt_of_not_ge hs)]
      simp
  rw [hrp, hsq]
  exact he
lemma crosses {n m m' : V3} :
    (n ⨯₃ m) ⨯₃ (n ⨯₃ m') = det3 n m m' • n := by
  rw [cross_cross_eq_smul_sub_smul']
  rw [dot_self_cross, zero_smul, sub_zero]
  congr 1
  rw [dotProduct_comm, triple_product_permutation]
  rfl
lemma initial {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) {n m m' : V3}
    (hn : n ∈ N) (hm : m ∈ N) (hm' : m' ∈ N) (hind : det3 n m m' ≠ 0)
    {x : V3} (hx : x ∈ gcircle n) : x ∈ drawSet (arrGraph N) Subtype.val := by
  classical
  have hc : (n ⨯₃ m) ⨯₃ (n ⨯₃ m') ≠ 0 := by
    rw [crosses]
    exact smul_ne_zero hind (hN n hn)
  have ha0 : n ⨯₃ m ≠ 0 := by intro h; apply hc; simp [h]
  have hb0 : n ⨯₃ m' ≠ 0 := by intro h; apply hc; simp [h]
  let a := nrm (n ⨯₃ m)
  let b := nrm (n ⨯₃ m')
  have ha : a ∈ S2 := nrm_mem_S2 ha0
  have hb : b ∈ S2 := nrm_mem_S2 hb0
  have haN : a ∈ arrPts N := Finset.mem_image.mpr
    ⟨(n,m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm⟩, ha0⟩, rfl⟩
  have hbN : b ∈ arrPts N := Finset.mem_image.mpr
    ⟨(n,m'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm'⟩, hb0⟩, rfl⟩
  have han : a ⬝ᵥ n = 0 := by simp [a, nrm, smul_dotProduct, dotProduct_comm _ n, dot_self_cross]
  have hbn : b ⬝ᵥ n = 0 := by simp [b, nrm, smul_dotProduct, dotProduct_comm _ n, dot_self_cross]
  have hab : a ⨯₃ b ≠ 0 := by
    dsimp [a, b, nrm]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_ne_zero (CodexW76254.scale_pos hb0).ne'
      (smul_ne_zero (CodexW76254.scale_pos ha0).ne' hc)
  have hxc : x ⬝ᵥ (a ⨯₃ b) = 0 := by
    dsimp [a, b, nrm]
    simp only [map_smul, LinearMap.smul_apply, crosses]
    simp [dotProduct_smul, hx.2]
  have hD : 1 - (a ⬝ᵥ b)^2 ≠ 0 := by
    have hh := CodexW69834.self_pos hab
    have ha' : a ⬝ᵥ a = 1 := ha
    have hb' : b ⬝ᵥ b = 1 := hb
    rw [cross_dot_cross, ha', hb', dotProduct_comm b a] at hh
    nlinarith
  exact signed_cover hn ha hb hab haN hbN han hbn hx.1
    (CodexW23432.plane_repr ha hb hxc hD)
end CodexW79356
theorem gcircle_subset_drawSet_arr {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) {n m m' : V3} (hn : n ∈ N)
    (hm : m ∈ N) (hm' : m' ∈ N) (hind : det3 n m m' ≠ 0) :
    gcircle n ⊆ drawSet (arrGraph N) Subtype.val := by
  intro x hx
  exact CodexW79356.initial hN hn hm hm' hind hx
section Labels
variable {β : Type*}
/-- The union of the circles of the arrangement. -/
def circUnion (N : Finset V3) : Set V3 := ⋃ n ∈ N, gcircle n
/-- `L` is locally constant on the sphere off the circles. -/
def LocConstOff (N : Finset V3) (L : V3 → β) : Prop :=
  ∀ x ∈ S2, x ∉ circUnion N → ∃ ε > 0, ∀ y ∈ S2, y ∉ circUnion N → dist y x < ε → L y = L x
/-- Every circle meets two others in different pairs of points. -/
def Covers (N : Finset V3) : Prop := ∀ n ∈ N, ∃ m ∈ N, ∃ m' ∈ N, det3 n m m' ≠ 0
/-- The arc from `p` to `q` separates two labels: the points just left and just right of its midpoint differ. -/
def SepArc (N : Finset V3) (L : V3 → β) (p q : {p // p ∈ arrPts N}) : Prop :=
  L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) ≠
    L (leftPt Subtype.val q p (leftT (arrGraph N) Subtype.val q p))
/-- The separating arcs. -/
def sepGraph (N : Finset V3) (L : V3 → β) : SimpleGraph {p // p ∈ arrPts N} :=
  SimpleGraph.fromRel fun p q => (arrGraph N).Adj p q ∧ SepArc N L p q
/-- The vertices touched by separating arcs. -/
def SepV (N : Finset V3) (L : V3 → β) : Type := {p : {p // p ∈ arrPts N} // ∃ q, (sepGraph N L).Adj p q}
/-- The drawing of the separating arcs on the vertices they touch. -/
def sepG (N : Finset V3) (L : V3 → β) : SimpleGraph (SepV N L) := (sepGraph N L).comap Subtype.val
/-- Positions of `SepV`. -/
def sepPos (N : Finset V3) (L : V3 → β) : SepV N L → V3 := fun p => p.1.1
noncomputable instance (N : Finset V3) (L : V3 → β) : Fintype (SepV N L) := by
  classical
  unfold SepV
  infer_instance
/-- Near an inner point of an edge, the points off the drawing lie in the faces on the two sides of the edge. -/
theorem exists_two_sides [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (huv : G.Adj u v) {x : V3} (hx : x ∈ sarc (pos u) (pos v)) (hxu : x ≠ pos u) (hxv : x ≠ pos v) :
    ∃ ε > 0, ∀ y ∈ S2 \ drawSet G pos, dist y x < ε → y ∈ leftFace G pos u v ∨ y ∈ leftFace G pos v u := by
  classical
  have hn : pos u ⨯₃ pos v ≠ 0 := CodexW69834.cross_ne (hd.unit u) (hd.unit v)
    (fun he => huv.ne (hd.inj he)) (hd.anti huv)
  obtain ⟨hxS, p, hp, c, hc, he⟩ := hx
  have hp0 : 0 < p := by
    apply lt_of_le_of_ne hp.1
    intro hz
    apply hxu
    calc
      x = nrm x := (CodexW37217.unit_nrm hxS).symm
      _ = pos u := by
        rw [he, ← hz]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit u)]
  have hp1 : p < 1 := by
    apply lt_of_le_of_ne hp.2
    intro hz
    apply hxv
    calc
      x = nrm x := (CodexW37217.unit_nrm hxS).symm
      _ = pos v := by
        rw [he, hz]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit v)]
  have hxr : x = (c*(1-p)) • pos u+(c*p) • pos v := by rw [he]; module
  have hr : 0 < c*(1-p) := mul_pos hc (sub_pos.mpr hp1)
  have hs : 0 < c*p := mul_pos hc hp0
  obtain ⟨ε, hε, hstrip⟩ := exists_left_strip hd huv
  obtain ⟨δ, hδ, hstrip'⟩ := exists_left_strip hd huv.symm
  have hleft : CodexW18681.strip (pos u) (pos v) ε ⊆ leftFace G pos u v := by
    apply CodexW18681.strip_subset_face hd huv hε
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti huv) s t),
      hstrip s hs t ht⟩
  have hright : CodexW18681.strip (pos v) (pos u) δ ⊆ leftFace G pos v u := by
    apply CodexW18681.strip_subset_face hd huv.symm hδ
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit v) (hd.unit u) (hd.anti huv.symm) s t),
      hstrip' s hs t ht⟩
  obtain ⟨hrep, hval⟩ := CodexW37217.coords (hd.unit u) (hd.unit v) hn
  have hx' : x = (c*(1-p)) • pos u+(c*p) • pos v+(0 : ℝ) • (pos u ⨯₃ pos v) := by
    simpa using hxr
  have hvals := hval (c*(1-p)) (c*p) 0
  rw [← hx'] at hvals
  have hA : Continuous (CodexW37217.A (pos u) (pos v)) := by
    unfold CodexW37217.A
    fun_prop
  have hB : Continuous (CodexW37217.A (pos v) (pos u)) := by
    unfold CodexW37217.A
    fun_prop
  have hC : Continuous (CodexW37217.C (pos u) (pos v)) := by
    unfold CodexW37217.C
    fun_prop
  let U : Set V3 := {y | 0 < CodexW37217.A (pos u) (pos v) y ∧
    0 < CodexW37217.A (pos v) (pos u) y ∧
    |CodexW37217.C (pos u) (pos v) y| < min ε δ *
      min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y)}
  have hU : IsOpen U := (isOpen_lt continuous_const hA).inter
    ((isOpen_lt continuous_const hB).inter
      (isOpen_lt hC.abs (continuous_const.mul (hA.min hB))))
  have hxU : x ∈ U := by
    change 0 < CodexW37217.A (pos u) (pos v) x ∧
      0 < CodexW37217.A (pos v) (pos u) x ∧
      |CodexW37217.C (pos u) (pos v) x| < min ε δ *
        min (CodexW37217.A (pos u) (pos v) x) (CodexW37217.A (pos v) (pos u) x)
    rw [hvals.1, hvals.2.1, hvals.2.2, abs_zero]
    exact ⟨hr, hs, mul_pos (lt_min hε hδ) (lt_min hr hs)⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  refine ⟨ρ, hρ, ?_⟩
  intro y hy hdist
  obtain ⟨hyA, hyB, hyC⟩ := hball hdist
  have hyrep := hrep y
  have hyN : y ∉ sarc (pos u) (pos v) := by
    intro hya
    exact hy.2 (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr
      ⟨v, mem_iUnion.mpr ⟨huv, hya⟩⟩⟩))
  have hcy : CodexW37217.C (pos u) (pos v) y ≠ 0 := by
    intro hz
    have he : y = CodexW37217.A (pos u) (pos v) y • pos u+
        CodexW37217.A (pos v) (pos u) y • pos v := by simpa [hz] using hyrep
    apply hyN
    rw [← CodexW37217.unit_nrm hy.1, he]
    exact CodexW37217.cone_arc (hd.unit u) (hd.unit v) (hd.anti huv) hyA hyB
  rcases lt_or_gt_of_ne hcy with ht | ht
  · right
    apply hright
    have he : y = CodexW37217.A (pos v) (pos u) y • pos v+
        CodexW37217.A (pos u) (pos v) y • pos u+
        (-CodexW37217.C (pos u) (pos v) y) • (pos v ⨯₃ pos u) := by
      calc
        y = CodexW37217.A (pos u) (pos v) y • pos u+
            CodexW37217.A (pos v) (pos u) y • pos v+
            CodexW37217.C (pos u) (pos v) y • (pos u ⨯₃ pos v) := hyrep
        _ = _ := by rw [← cross_anticomm (pos u) (pos v)]; module
    rw [← CodexW37217.unit_nrm hy.1, he]
    apply CodexW37217.cone_strip (pos v) (pos u) hyB hyA (neg_pos.mpr ht)
    have hh : min ε δ * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) ≤
        δ * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min hyA.le hyB.le)
    rw [abs_of_neg ht] at hyC
    simpa [min_comm] using hyC.trans_le hh
  · left
    apply hleft
    rw [← CodexW37217.unit_nrm hy.1, hyrep]
    apply CodexW37217.cone_strip (pos u) (pos v) hyA hyB ht
    have hh : min ε δ * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) ≤
        ε * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min hyA.le hyB.le)
    rw [abs_of_pos ht] at hyC
    exact hyC.trans_le hh
/-- Near a vertex with a neighbour, the points off the drawing lie in faces on the left of darts ending there. -/
theorem exists_vertex_faces [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {p : α} (hp : ∃ u, G.Adj p u) :
    ∃ ε > 0, ∀ y ∈ S2 \ drawSet G pos, dist y (pos p) < ε → ∃ u, G.Adj u p ∧ y ∈ leftFace G pos u p := by
  classical
  have hrho : ∀ u : α, ∃ ρ : ℝ, 0 < ρ ∧ (G.Adj p u →
      sector (pos p) ρ (ang pos p (nextNb G pos p u)) (gap pos p u (nextNb G pos p u)) ⊆
        S2 \ drawSet G pos) := by
    intro u
    by_cases hu : G.Adj p u
    · obtain ⟨ρ, hρ, hs⟩ := exists_sector hd hu
      exact ⟨ρ, hρ, fun _ => hs⟩
    · exact ⟨1, zero_lt_one, fun h => (hu h).elim⟩
  choose ρ hρ hs using hrho
  let v := pos p
  let rad : V3 → ℝ := fun y => ‖CodexW76254.coord v y‖ / (y ⬝ᵥ v)
  have hv : v ∈ S2 := hd.unit p
  have hvv : v ⬝ᵥ v = 1 := hv
  have hc : Continuous (fun y : V3 => CodexW76254.coord v y) := by
    simp only [CodexW76254.coord, Complex.mk_eq_add_mul_I]
    fun_prop
  have hdot : Continuous (fun y : V3 => y ⬝ᵥ v) := by fun_prop
  have hrad : ContinuousAt rad v := hc.norm.continuousAt.div hdot.continuousAt (by rw [hvv]; norm_num)
  have hrad0 : rad v = 0 := by simp [rad, CodexW76254.coord_self hv]
  have hnear : ∀ᶠ y in 𝓝 v, 0 < y ⬝ᵥ v ∧ ∀ u : α, rad y < ρ u := by
    apply Filter.Eventually.and
    · exact hdot.continuousAt.eventually (Ioi_mem_nhds (by simpa only [hvv] using zero_lt_one (α := ℝ)))
    · rw [Filter.eventually_all]
      intro u
      exact hrad.eventually (Iio_mem_nhds (by rw [hrad0]; exact hρ u))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε, hε, ?_⟩
  intro y hyS hyball
  have hloc := hball hyball
  let R := connectedComponentIn (S2 \ drawSet G pos) y
  have hyR : y ∈ R := mem_connectedComponentIn hyS
  have hyne : y ≠ v := by
    intro he
    apply hyS.2
    exact Or.inl ⟨p, he.symm⟩
  obtain ⟨r, hr, hre, θ, hye⟩ := CodexW81113.chart hv hyS.1 hloc.1 hyne
  have hrsmall : ∀ u : α, r < ρ u := by
    intro u
    rw [hre]
    exact hloc.2 u
  obtain ⟨U, hU, hUR⟩ := isOpen_face hd y
  let F : ℝ → V3 := fun t => nrm (v + r •
    (Real.cos t • frame1 v + Real.sin t • (v ⨯₃ frame1 v)))
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hraw : Continuous (fun s : ℝ => v + r •
        (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v))) := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ => v + r •
      (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v)))
      (CodexW69834.continuous_nrm (CodexW76254.dir_ne hv hr t)) hraw.continuousAt
  have hFU : IsOpen (F ⁻¹' U) := hU.preimage hF
  have hθ : θ ∈ F ⁻¹' U := by
    have hyU : y ∈ U ∩ S2 := by rw [hUR]; exact hyR
    simpa only [mem_preimage, F, ← hye] using hyU.1
  let A : Set ℝ := range (fun q : α × ℤ => ang pos p q.1 + q.2 * (2 * Real.pi))
  have hA : A.Countable := Set.countable_range _
  obtain ⟨t, htU, htA⟩ := (hA.dense_compl ℝ).inter_open_nonempty _ hFU ⟨θ, hθ⟩
  have ht : ∀ u : α, ∀ n : ℤ, t ≠ ang pos p u + n * (2 * Real.pi) := by
    intro u n he
    exact htA ⟨(u, n), he.symm⟩
  obtain ⟨u, hu, β, hβ, hcos, hsin⟩ := CodexW81113.angles hp ht
  have htsec : F t ∈ sector (pos p) (ρ u) (ang pos p (nextNb G pos p u))
      (gap pos p u (nextNb G pos p u)) := by
    refine ⟨r, ⟨hr, hrsmall u⟩, β, hβ, ?_⟩
    simp only [F, v, hcos, hsin]
  have htR : F t ∈ R := by
    change F t ∈ connectedComponentIn (S2 \ drawSet G pos) y
    rw [← hUR]
    exact ⟨htU, nrm_mem_S2 (CodexW76254.dir_ne hv hr t)⟩
  have hleft := sector_subset_leftFace hd hu.symm (hρ u) (hs u hu)
  have heq : leftFace G pos u p = R :=
    CodexW92893.component_eq (hleft htsec) htR
  exact ⟨u, hu.symm, heq.symm.subset hyR⟩
namespace CodexW9125
lemma gap_shrink {pos : α → V3} {v a b c : α}
    (hbc : ang pos v b ≠ ang pos v c)
    (hle : gap pos v a b ≤ gap pos v a c) :
    gap pos v b c < gap pos v a c := by
  have hab : 0 < gap pos v a b :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hac : gap pos v a c ≤ 2 * Real.pi := by
    simpa only [gap, zero_add] using
      (toIocMod_mem_Ioc Real.two_pi_pos 0 (ang pos v a - ang pos v c)).2
  have hpos : 0 < gap pos v b c :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hrev : 0 < gap pos v c b :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hsum := gap_add_gap hbc
  rcases CodexW63392.gap_cases (pos := pos) v a b with h₁ | h₁ <;>
    rcases CodexW63392.gap_cases (pos := pos) v a c with h₂ | h₂ <;>
    rcases CodexW63392.gap_cases (pos := pos) v b c with h₃ | h₃ <;> linarith
end CodexW9125
/-- Turning clockwise around a vertex reaches every neighbour. -/
theorem nextNb_orbit [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {p u w : α} (hu : G.Adj p u) (hw : G.Adj p w) : ∃ k : ℕ, (nextNb G pos p)^[k] u = w := by
  classical
  let f := nextNb G pos p
  let S := Finset.univ.filter (fun x => ∃ k : ℕ, f^[k] u = x)
  have hS : S.Nonempty := ⟨u, by simp [S]; exact ⟨0, rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun x => gap pos p x w) hS
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp ha).2
  have hadj : ∀ n : ℕ, G.Adj p (f^[n] u) := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextNb_adj ih
  have ha' : G.Adj p a := hk ▸ hadj k
  by_cases haw : a = w
  · exact ⟨k, hk.trans haw⟩
  have hnext : f^[k + 1] u = f a := by
    rw [Function.iterate_succ_apply', hk]
  by_cases hnw : f a = w
  · exact ⟨k + 1, hnext.trans hnw⟩
  have hn : f a ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, k + 1, hnext⟩
  have hle := hmin (f a) hn
  have hlt := CodexW9125.gap_shrink (ang_ne hd (nextNb_adj ha') hw hnw)
    (gap_nextNb_le (pos := pos) ha' hw)
  exact False.elim (not_lt_of_ge hle hlt)
/-- With every circle covered, faces of the arrangement miss the circles, so the labelling is constant on them. -/
theorem label_const_leftFace {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) {p q : {p // p ∈ arrPts N}} (hpq : (arrGraph N).Adj p q) :
    ∀ y ∈ leftFace (arrGraph N) Subtype.val p q,
      L y = L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) := by
  have hcover : circUnion N ⊆ drawSet (arrGraph N) Subtype.val := by
    intro z hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨hn, hz⟩
    obtain ⟨m, hm, m', hm', hind⟩ := hcov n hn
    exact gcircle_subset_drawSet_arr hN hn hm hm' hind hz
  let S := S2 \ drawSet (arrGraph N) Subtype.val
  have hlocal : IsLocallyConstant (fun z : S => L z.val) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro z
    obtain ⟨ε, hε, heq⟩ := hL z.val z.property.1 (fun hz => z.property.2 (hcover hz))
    refine ⟨Metric.ball z ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
    intro w hw
    exact heq w.val w.property.1 (fun hw => w.property.2 (hcover hw)) hw
  intro y hy
  change y ∈ connectedComponentIn S
    (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) at hy
  have hx := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact hlocal.apply_eq_of_isPreconnected isPreconnected_connectedComponent hz
    mem_connectedComponent
namespace CodexW39870
theorem circle_neighbor [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {p : α} {n : V3} (hn : n ≠ 0)
    (hp : pos p ∈ gcircle n) (hc : gcircle n ⊆ drawSet G pos) :
    ∃ u, G.Adj p u := by
  classical
  let a := pos p
  let d := n ⨯₃ a
  have haa : a ⬝ᵥ a = 1 := hp.1
  have han : a ⬝ᵥ n = 0 := hp.2
  have hna : n ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact han
  have hda : d ⬝ᵥ a = 0 := by simp [d, dotProduct_comm, dot_cross_self]
  have hdn : d ⬝ᵥ n = 0 := by simp [d, dotProduct_comm, dot_self_cross]
  have hdd : 0 < d ⬝ᵥ d := by
    dsimp [d]
    rw [cross_dot_cross, haa, han, hna]
    simpa using CodexW69834.self_pos hn
  have hw (t : ℝ) : a + t • d ≠ 0 := by
    intro he
    have hh := congrArg (fun v : V3 => v ⬝ᵥ a) he
    simpa [add_dotProduct, smul_dotProduct, haa, hda] using hh
  let f : ℝ → V3 := fun t => nrm (a + t • d)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (CodexW69834.continuous_nrm (hw t)).comp
      (f := fun r : ℝ => a + r • d) (by fun_prop)
  have hproj (t : ℝ) : gnom a (f t) = a + t • d := by
    have hs : Real.sqrt ((a + t • d) ⬝ᵥ (a + t • d)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (CodexW69834.self_pos (hw t)))
    have ha : (a + t • d) ⬝ᵥ a = 1 := by
      simp [add_dotProduct, smul_dotProduct, haa, hda]
    simp only [f, gnom, nrm, smul_dotProduct, ha, smul_eq_mul, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hinj : Function.Injective f := by
    intro s t he
    have hh := congrArg (fun x => gnom a x) he
    rw [hproj, hproj] at hh
    have he' := congrArg (fun v : V3 => v ⬝ᵥ d) (add_left_cancel hh)
    simp only [smul_dotProduct, smul_eq_mul] at he'
    exact mul_right_cancel₀ (ne_of_gt hdd) he'
  let E : Set V3 := ⋃ (u : α) (v : α) (_ : G.Adj u v), sarc (pos u) (pos v)
  have hE : IsClosed E := by
    apply isClosed_iUnion_of_finite
    intro u
    apply isClosed_iUnion_of_finite
    intro v
    apply isClosed_iUnion_of_finite
    intro huv
    apply isClosed_sarc
    intro t ht
    have hh := CodexW69834.chord_ne (hd.unit u) (hd.unit v) (hd.anti huv) t
    convert hh using 1 <;> module
  have hfin : (f ⁻¹' range pos).Finite :=
    Set.Finite.preimage hinj.injOn (Set.finite_range pos)
  have hdense : Dense (f ⁻¹' range pos)ᶜ := hfin.countable.dense_compl ℝ
  have hsub : (f ⁻¹' range pos)ᶜ ⊆ f ⁻¹' E := by
    intro t ht
    have hft : f t ∈ gcircle n := by
      refine ⟨nrm_mem_S2 (hw t), ?_⟩
      simp [f, nrm, smul_dotProduct, add_dotProduct, han, hdn]
    exact (hc hft).resolve_left ht
  have hpE : f 0 ∈ E :=
    (hE.preimage hf).closure_subset (closure_mono hsub (hdense 0))
  have haE : pos p ∈ E := by simpa [f, nrm, haa, a] using hpE
  obtain ⟨u, hu⟩ := mem_iUnion.mp haE
  obtain ⟨v, hv⟩ := mem_iUnion.mp hu
  obtain ⟨huv, hpv⟩ := mem_iUnion.mp hv
  rcases hd.vert huv hpv with rfl | rfl
  · exact ⟨v, huv⟩
  · exact ⟨u, huv.symm⟩
theorem sep_adj {N : Finset V3} {L : V3 → β} {p q : {p // p ∈ arrPts N}}
    (hpq : (arrGraph N).Adj p q) (hs : SepArc N L p q) : (sepGraph N L).Adj p q := by
  exact ⟨hpq.ne, Or.inl ⟨hpq, hs⟩⟩
theorem sep_arc_mem {N : Finset V3} {L : V3 → β} {p q : {p // p ∈ arrPts N}}
    (hpq : (arrGraph N).Adj p q) (hs : SepArc N L p q) {z : V3}
    (hz : z ∈ sarc p.val q.val) : z ∈ drawSet (sepG N L) (sepPos N L) := by
  have he := sep_adj hpq hs
  let P : SepV N L := ⟨p, q, he⟩
  let Q : SepV N L := ⟨q, p, he.symm⟩
  exact Or.inr (mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨Q,
    mem_iUnion.mpr ⟨he, hz⟩⟩⟩)
theorem vertex_labels {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N)
    {L : V3 → β} (hL : LocConstOff N L) {p : {p // p ∈ arrPts N}}
    (hs : ∀ q, (arrGraph N).Adj p q → ¬ SepArc N L p q)
    {u w : {p // p ∈ arrPts N}} (hu : (arrGraph N).Adj p u) (hw : (arrGraph N).Adj p w) :
    L (leftPt Subtype.val w p (leftT (arrGraph N) Subtype.val w p)) =
      L (leftPt Subtype.val u p (leftT (arrGraph N) Subtype.val u p)) := by
  classical
  let G := arrGraph N
  let c := fun v => L (leftPt Subtype.val v p (leftT G Subtype.val v p))
  have hd := isSphereDrawing_arr hN
  have hstep (v : {p // p ∈ arrPts N}) (hv : G.Adj p v) :
      c (nextNb G Subtype.val p v) = c v := by
    let q := nextNb G Subtype.val p v
    have hpq : G.Adj p q := nextNb_adj hv
    have he : L (leftPt Subtype.val p q (leftT G Subtype.val p q)) = c q :=
      not_not.mp (hs q hpq)
    have hface : leftFace G Subtype.val p q = leftFace G Subtype.val v p :=
      leftFace_phi hd ⟨(v, p), hv.symm⟩
    obtain ⟨ε, hε, hm⟩ := exists_leftPt_mem hd hv.symm
    have hmem := hm (ε / 2) (show ε / 2 ∈ Ioo (0 : ℝ) ε by constructor <;> linarith)
    have hmem' : leftPt Subtype.val v p (ε / 2) ∈ leftFace G Subtype.val p q := by
      rw [hface]
      exact hmem
    have h₁ := label_const_leftFace hN hcov hL hpq _ hmem'
    have h₂ := label_const_leftFace hN hcov hL hv.symm _ hmem
    exact he.symm.trans (h₁.symm.trans h₂)
  have hiter (k : ℕ) : G.Adj p ((nextNb G Subtype.val p)^[k] u) ∧
      c ((nextNb G Subtype.val p)^[k] u) = c u := by
    induction k with
    | zero => exact ⟨hu, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨nextNb_adj ih.1, (hstep _ ih.1).trans ih.2⟩
  obtain ⟨k, hk⟩ := nextNb_orbit hd hu hw
  change c w = c u
  rw [← hk]
  exact (hiter k).2
end CodexW39870
/-- Off the separating drawing, the labelling is locally constant up to the circles. -/
theorem locally_one_label {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) {z : V3} (hz : z ∈ S2 \ drawSet (sepG N L) (sepPos N L)) :
    ∃ ε > 0, ∃ b : β, ∀ y ∈ S2, y ∉ circUnion N → dist y z < ε → L y = b := by
  classical
  by_cases hzc : z ∈ circUnion N
  · have hd := isSphereDrawing_arr hN
    have hcover : circUnion N ⊆ drawSet (arrGraph N) Subtype.val := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨hnN, hxn⟩ := mem_iUnion.mp hn
      obtain ⟨m, hm, m', hm', hi⟩ := hcov n hnN
      exact gcircle_subset_drawSet_arr hN hnN hm hm' hi hxn
    have hoff (y : V3) (hy : y ∈ S2) (hyc : y ∉ circUnion N) :
        y ∈ S2 \ drawSet (arrGraph N) Subtype.val :=
      ⟨hy, fun he => hyc (drawSet_arr_subset hN he)⟩
    by_cases hv : z ∈ range (Subtype.val : {p // p ∈ arrPts N} → V3)
    · obtain ⟨p, rfl⟩ := hv
      have hs (q : {p // p ∈ arrPts N}) (hpq : (arrGraph N).Adj p q) :
          ¬ SepArc N L p q := by
        intro he
        have hsep := CodexW39870.sep_adj hpq he
        exact hz.2 (Or.inl ⟨⟨p, q, hsep⟩, rfl⟩)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hzc
      obtain ⟨hnN, hpn⟩ := mem_iUnion.mp hn
      have hcn : gcircle n ⊆ drawSet (arrGraph N) Subtype.val := by
        intro x hx
        exact hcover (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnN, hx⟩⟩)
      obtain ⟨u, hu⟩ := CodexW39870.circle_neighbor hd (hN n hnN) hpn hcn
      obtain ⟨ε, hε, hnear⟩ := exists_vertex_faces hd ⟨u, hu⟩
      refine ⟨ε, hε, L (leftPt Subtype.val u p (leftT (arrGraph N) Subtype.val u p)), ?_⟩
      intro y hy hyc hyd
      obtain ⟨w, hw, hyw⟩ := hnear y (hoff y hy hyc) hyd
      exact (label_const_leftFace hN hcov hL hw y hyw).trans
        (CodexW39870.vertex_labels hN hcov hL hs hu hw.symm)
    · have he := (hcover hzc).resolve_left hv
      obtain ⟨p, hp⟩ := mem_iUnion.mp he
      obtain ⟨q, hq⟩ := mem_iUnion.mp hp
      obtain ⟨hpq, hzarc⟩ := mem_iUnion.mp hq
      have hzp : z ≠ p.val := fun he => hv ⟨p, he.symm⟩
      have hzq : z ≠ q.val := fun he => hv ⟨q, he.symm⟩
      have hs : ¬ SepArc N L p q := fun hs => hz.2 (CodexW39870.sep_arc_mem hpq hs hzarc)
      have heq : L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) =
          L (leftPt Subtype.val q p (leftT (arrGraph N) Subtype.val q p)) := not_not.mp hs
      obtain ⟨ε, hε, hnear⟩ := exists_two_sides hd hpq hzarc hzp hzq
      refine ⟨ε, hε, L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)), ?_⟩
      intro y hy hyc hyd
      rcases hnear y (hoff y hy hyc) hyd with hyf | hyf
      · exact label_const_leftFace hN hcov hL hpq y hyf
      · exact (label_const_leftFace hN hcov hL hpq.symm y hyf).trans heq.symm
  · obtain ⟨ε, hε, hm⟩ := hL z hz.1 hzc
    exact ⟨ε, hε, L z, hm⟩
namespace CodexW37291
theorem dense_plane_compl {n : V3} (hn : n ≠ 0) :
    Dense {v : V3 | v ⬝ᵥ n ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  by_cases hxn : x ⬝ᵥ n = 0
  · have hc : ContinuousAt (fun t : ℝ => x + t • n) 0 := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • n ∈ U := by
      apply hc.eventually
      simpa using hU.mem_nhds hx
    have he' : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • n ∈ U :=
      he.filter_mono nhdsWithin_le_nhds
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htU, htpos⟩ := (he'.and ht).exists
    refine ⟨x + t • n, htU, ?_⟩
    simp only [mem_ofPred_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hxn, zero_add]
    exact (mul_pos htpos (CodexW69834.self_pos hn)).ne'
  · exact ⟨x, hx, hxn⟩
theorem near_off {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0)
    {z : V3} (hz : z ∈ S2) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ S2, w ∉ circUnion N ∧ dist w z < ε := by
  have hd : Dense (⋂ n ∈ (N : Set V3), {v : V3 | v ⬝ᵥ n ≠ 0}) := by
    apply dense_biInter_of_isOpen
    · intro n hn
      exact (isClosed_eq (by fun_prop : Continuous (fun v : V3 => v ⬝ᵥ n))
        continuous_const).isOpen_compl
    · exact N.finite_toSet.countable
    · intro n hn
      exact CodexW37291.dense_plane_compl (hN n hn)
  have hz0 : z ≠ 0 := by
    intro he
    have hzz : z ⬝ᵥ z = 1 := hz
    simp [he] at hzz
  have hfix : nrm z = z := by
    simp [nrm, show z ⬝ᵥ z = 1 from hz]
  have hc : ContinuousAt (fun v : V3 => dist (nrm v) z) z :=
    (CodexW69834.continuous_nrm hz0).dist continuousAt_const
  have hb : ∀ᶠ v : V3 in 𝓝 z, dist (nrm v) z < ε :=
    hc.eventually_lt continuousAt_const (by simpa [hfix] using hε)
  have hn : ∀ᶠ v : V3 in 𝓝 z, v ≠ 0 := isOpen_ne.mem_nhds hz0
  obtain ⟨v, hv, hv0, hvd⟩ := hd.inter_nhds_nonempty (hn.and hb)
  refine ⟨nrm v, nrm_mem_S2 hv0, ?_, hvd⟩
  intro hh
  obtain ⟨n, hn, hh⟩ := mem_iUnion₂.mp hh
  exact (mem_iInter₂.mp hv n hn) (CodexW69834.nrm_dot_zero hv0 hh.2)
end CodexW37291
/-- Each face of the separating drawing carries one label. -/
theorem label_const_face {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) (x₀ : V3) {x y : V3}
    (hx : x ∈ connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀)
    (hy : y ∈ connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀)
    (hxU : x ∉ circUnion N) (hyU : y ∉ circUnion N) : L x = L y := by
  classical
  let R := connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀
  have hsub : R ⊆ S2 \ drawSet (sepG N L) (sepPos N L) :=
    connectedComponentIn_subset _ _
  have hlocal (z : R) := locally_one_label hN hcov hL (hsub z.property)
  choose ε hε b hb using hlocal
  have heq (z w : R) (hw : dist (w : V3) (z : V3) < ε z) : b w = b z := by
    obtain ⟨p, hpS, hpU, hp⟩ := CodexW37291.near_off hN (hsub w.property).1
      (lt_min (hε w) (sub_pos.mpr hw))
    have hpw : dist p (w : V3) < ε w := lt_of_lt_of_le hp (min_le_left _ _)
    have hpz : dist p (z : V3) < ε z := by
      have hpd := lt_of_lt_of_le hp (min_le_right (ε w) (ε z - dist (w : V3) (z : V3)))
      have ht := dist_triangle p (w : V3) (z : V3)
      linarith
    exact (hb w p hpS hpU hpw).symm.trans (hb z p hpS hpU hpz)
  have hconst : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq b).mpr
    intro z
    filter_upwards [Metric.ball_mem_nhds z (hε z)] with w hw
    exact heq z w hw
  have hpre : IsPreconnected (Set.univ : Set R) :=
    (Subtype.preconnectedSpace (isPreconnected_connectedComponentIn : IsPreconnected R)).isPreconnected_univ
  have hxy : b ⟨x, hx⟩ = b ⟨y, hy⟩ :=
    hconst.apply_eq_of_isPreconnected hpre (Set.mem_univ _) (Set.mem_univ _)
  have hbx : L x = b ⟨x, hx⟩ := hb ⟨x, hx⟩ x (hsub hx).1 hxU (by simpa using hε ⟨x, hx⟩)
  have hby : L y = b ⟨y, hy⟩ := hb ⟨y, hy⟩ y (hsub hy).1 hyU (by simpa using hε ⟨y, hy⟩)
  exact hbx.trans (hxy.trans hby.symm)
namespace CodexW63390
theorem drawing {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (L : V3 → β) :
    IsSphereDrawing (sepG N L) (sepPos N L) := by
  have hd := isSphereDrawing_arr hN
  have hadj {u v : SepV N L} (h : (sepG N L).Adj u v) :
      (arrGraph N).Adj u.1 v.1 := by
    change u.1 ≠ v.1 ∧
      (((arrGraph N).Adj u.1 v.1 ∧ SepArc N L u.1 v.1) ∨
        ((arrGraph N).Adj v.1 u.1 ∧ SepArc N L v.1 u.1)) at h
    exact h.2.elim (fun h => h.1) (fun h => h.1.symm)
  refine ⟨fun v => hd.unit v.1, ?_, fun {_ _} h => hd.anti (hadj h), ?_, ?_⟩
  · intro u v h
    exact Subtype.ext (Subtype.ext h)
  · intro u v w h hw
    exact (hd.vert (hadj h) hw).imp Subtype.ext Subtype.ext
  · intro u v u' v' h h' hne z hz hz'
    have hne' : s(u.1, v.1) ≠ s(u'.1, v'.1) := by
      intro he
      apply hne
      rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩)
    obtain ⟨w, hzw, hw, hw'⟩ := hd.edge (hadj h) (hadj h') hne' z hz hz'
    rcases hw with rfl | rfl
    · exact ⟨u, hzw, Or.inl rfl, hw'.imp Subtype.ext Subtype.ext⟩
    · exact ⟨v, hzw, Or.inr rfl, hw'.imp Subtype.ext Subtype.ext⟩
theorem dense_plane {n : V3} (hn : n ≠ 0) : Dense {x : V3 | x ⬝ᵥ n ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  by_cases hxn : x ⬝ᵥ n = 0
  · have hc : ContinuousAt (fun t : ℝ => x + t • n) 0 := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • n ∈ U := by
      apply hc.eventually
      simpa using hU.mem_nhds hx
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htU, ht⟩ := ((he.filter_mono nhdsWithin_le_nhds).and hp).exists
    refine ⟨x + t • n, htU, ?_⟩
    change (x + t • n) ⬝ᵥ n ≠ 0
    rw [add_dotProduct, smul_dotProduct, hxn, zero_add]
    exact ne_of_gt (mul_pos ht (CodexW69834.self_pos hn))
  · exact ⟨x, hx, hxn⟩
theorem dense_planes {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    Dense {x : V3 | ∀ n ∈ N, x ⬝ᵥ n ≠ 0} := by
  have h := dense_biInter_of_isOpen
    (S := (N : Set V3)) (f := fun n => {x : V3 | x ⬝ᵥ n ≠ 0})
    (fun n _ => isOpen_ne_fun (by fun_prop) continuous_const)
    N.countable_toSet (fun n hn => CodexW63390.dense_plane (hN n hn))
  convert h using 1
  ext x
  simp
theorem face_dense {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0)
    {U : Set V3} (hU : IsOpen U) {x : V3} (hx : x ∈ U ∩ S2) :
    x ∈ closure ((U ∩ S2) \ circUnion N) := by
  have hx0 : x ≠ 0 := by
    intro he
    have hh : x ⬝ᵥ x = 1 := hx.2
    simp [he] at hh
  have hfix : nrm x = x := by
    simp [nrm, show x ⬝ᵥ x = 1 from hx.2]
  apply mem_closure_iff.mpr
  intro W hW hxW
  have hn : {z : V3 | z ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx0
  have hp : nrm ⁻¹' (U ∩ W) ∈ 𝓝 x :=
    (CodexW69834.continuous_nrm hx0).preimage_mem_nhds
      ((hU.inter hW).mem_nhds (by rw [hfix]; exact ⟨hx.1, hxW⟩))
  obtain ⟨z, hz, hz0, hzU, hzW⟩ := (CodexW63390.dense_planes hN).inter_nhds_nonempty (inter_mem hn hp)
  refine ⟨nrm z, hzW, ⟨hzU, nrm_mem_S2 hz0⟩, ?_⟩
  intro he
  obtain ⟨n, he⟩ := mem_iUnion.mp he
  obtain ⟨hnN, he⟩ := mem_iUnion.mp he
  exact hz n hnN (CodexW69834.nrm_dot_zero hz0 he.2)
end CodexW63390
/-- If every label class lies in a closed cap, so does every face of the separating drawing. -/
theorem sep_face_subset_cap {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L)
    (hcap : ∀ b : β, ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion N → L x = b → δ ≤ x ⬝ᵥ c)
    (d : (sepG N L).Dart) :
    ∃ c : V3, ∃ δ > 0, leftFace (sepG N L) (sepPos N L) d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c} := by
  classical
  let x₀ := leftPt (sepPos N L) d.fst d.snd (leftT (sepG N L) (sepPos N L) d.fst d.snd)
  obtain ⟨U, hU, hUR⟩ := isOpen_face (CodexW63390.drawing hN L) x₀
  change ∃ c : V3, ∃ δ > 0,
    connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀ ⊆ {x | δ ≤ x ⬝ᵥ c}
  rw [← hUR]
  by_cases hne : (U ∩ S2).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hxc := CodexW63390.face_dense hN hU hx
    obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hxc⟩
    obtain ⟨c, δ, hδ, hc⟩ := hcap (L y)
    refine ⟨c, δ, hδ, ?_⟩
    have hsub : (U ∩ S2) \ circUnion N ⊆ {z | δ ≤ z ⬝ᵥ c} := by
      intro z hz
      apply hc z hz.1.2 hz.2
      apply label_const_face hN hcov hL x₀
      · exact hUR ▸ hz.1
      · exact hUR ▸ hy.1
      · exact hz.2
      · exact hy.2
    have hclosed : IsClosed {z : V3 | δ ≤ z ⬝ᵥ c} :=
      isClosed_le continuous_const (by fun_prop)
    intro z hz
    exact closure_minimal hsub hclosed (CodexW63390.face_dense hN hU hz)
  · refine ⟨0, 1, zero_lt_one, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim
theorem isSphereDrawing_sep {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (L : V3 → β) :
    IsSphereDrawing (sepG N L) (sepPos N L) := by
  have hd := isSphereDrawing_arr hN
  have ha : ∀ {u v : SepV N L}, (sepG N L).Adj u v →
      (arrGraph N).Adj u.1 v.1 := by
    intro u v huv
    change u.1 ≠ v.1 ∧
      (((arrGraph N).Adj u.1 v.1 ∧ SepArc N L u.1 v.1) ∨
        ((arrGraph N).Adj v.1 u.1 ∧ SepArc N L v.1 u.1)) at huv
    rcases huv.2 with h | h
    · exact h.1
    · exact h.1.symm
  refine ⟨fun v => hd.unit v.1, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact Subtype.ext (Subtype.ext huv)
  · intro u v huv
    exact hd.anti (ha huv)
  · intro u v w huv hw
    exact (hd.vert (ha huv) hw).imp Subtype.ext Subtype.ext
  · intro u v u' v' huv huv' hne z hz hz'
    have hne' : s(u.1, v.1) ≠ s(u'.1, v'.1) := by
      intro he
      apply hne
      rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩)
    obtain ⟨w, hwz, hw, hw'⟩ := hd.edge (ha huv) (ha huv') hne' z hz hz'
    rcases hw with hw | hw
    · subst w
      exact ⟨u, hwz, Or.inl rfl, hw'.imp Subtype.ext Subtype.ext⟩
    · subst w
      exact ⟨v, hwz, Or.inr rfl, hw'.imp Subtype.ext Subtype.ext⟩
namespace CodexW89657
lemma sep_adj_iff {N : Finset V3} {L : V3 → β} {p q : {p // p ∈ arrPts N}} :
    (sepGraph N L).Adj p q ↔ (arrGraph N).Adj p q ∧ SepArc N L p q := by
  change (p ≠ q ∧ (((arrGraph N).Adj p q ∧ SepArc N L p q) ∨
    ((arrGraph N).Adj q p ∧ SepArc N L q p))) ↔ _
  constructor
  · rintro ⟨hne, h | h⟩
    · exact h
    · exact ⟨h.1.symm, Ne.symm h.2⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩
lemma turn_label {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N)
    {L : V3 → β} (hL : LocConstOff N L) {p u : {p // p ∈ arrPts N}}
    (hu : (arrGraph N).Adj p u) :
    L (leftPt Subtype.val p (nextNb (arrGraph N) Subtype.val p u)
      (leftT (arrGraph N) Subtype.val p (nextNb (arrGraph N) Subtype.val p u))) =
    L (leftPt Subtype.val u p (leftT (arrGraph N) Subtype.val u p)) := by
  have hd := isSphereDrawing_arr hN
  have he : leftFace (arrGraph N) Subtype.val p (nextNb (arrGraph N) Subtype.val p u) =
      leftFace (arrGraph N) Subtype.val u p :=
    leftFace_phi hd ⟨(u, p), hu.symm⟩
  obtain ⟨ε, hε, hm⟩ := exists_leftPt_mem hd hu.symm
  have hx := hm (ε / 2) (show ε / 2 ∈ Ioo (0 : ℝ) ε by constructor <;> linarith)
  have hy := hx
  rw [← he] at hy
  exact (label_const_leftFace hN hcov hL (nextNb_adj hu) _ hy).symm.trans
    (label_const_leftFace hN hcov hL hu.symm _ hx)
end CodexW89657
/-- No vertex of the separating drawing has degree one: going around it the label must change back. -/
theorem sep_degree_ne_one {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) [DecidableRel (sepG N L).Adj] (v : SepV N L) :
    (sepG N L).degree v ≠ 1 := by
  classical
  intro hdeg
  obtain ⟨w, hw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hwsep : (sepGraph N L).Adj v.1 w.1 := hw
  have hwarr := (CodexW89657.sep_adj_iff.mp hwsep).1
  have hwcut := (CodexW89657.sep_adj_iff.mp hwsep).2
  have honly (q : {p // p ∈ arrPts N}) (hq : (sepGraph N L).Adj v.1 q) : q = w.1 := by
    let z : SepV N L := ⟨q, v.1, hq.symm⟩
    have hz : (sepG N L).Adj v z := hq
    exact congrArg Subtype.val (huniq z hz)
  let f := nextNb (arrGraph N) Subtype.val v.1
  let B := fun p q : {p // p ∈ arrPts N} =>
    L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q))
  have hturn (u : {p // p ∈ arrPts N}) (hu : (arrGraph N).Adj v.1 u) :
      B v.1 (f u) = B u v.1 := CodexW89657.turn_label hN hcov hL hu
  have hadj (k : ℕ) : (arrGraph N).Adj v.1 (f^[k] w.1) := by
    induction k with
    | zero => exact hwarr
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact nextNb_adj ih
  have hequal (k : ℕ) : B (f^[k] w.1) v.1 = B w.1 v.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases he : f (f^[k] w.1) = w.1
      · rw [he]
      · have hn : ¬ SepArc N L v.1 (f (f^[k] w.1)) := by
          intro hs
          exact he (honly _ (CodexW89657.sep_adj_iff.mpr ⟨nextNb_adj (hadj k), hs⟩))
        have hb : B v.1 (f (f^[k] w.1)) = B (f (f^[k] w.1)) v.1 :=
          not_ne_iff.mp hn
        exact hb.symm.trans ((hturn _ (hadj k)).trans ih)
  obtain ⟨k, hk⟩ := nextNb_orbit (isSphereDrawing_arr hN) (nextNb_adj hwarr) hwarr
  have hreturn : f (f^[k] w.1) = w.1 := by
    exact (Function.iterate_succ_apply' f k w.1).symm.trans hk
  apply hwcut
  change B v.1 w.1 = B w.1 v.1
  calc
    B v.1 w.1 = B v.1 (f (f^[k] w.1)) := by rw [hreturn]
    _ = B (f^[k] w.1) v.1 := hturn _ (hadj k)
    _ = B w.1 v.1 := hequal k
theorem sep_degree_ne_zero {N : Finset V3} (L : V3 → β) [DecidableRel (sepG N L).Adj] (v : SepV N L) :
    (sepG N L).degree v ≠ 0 := by
  obtain ⟨q, hq⟩ := v.property
  apply Nat.ne_of_gt
  apply ((sepG N L).degree_pos_iff_exists_adj v).2
  exact ⟨⟨q, ⟨v.val, hq.symm⟩⟩, hq⟩
namespace CodexW91605
lemma sphere_preconnected : IsPreconnected S2 := by
  have hr : 1 < Module.rank ℝ V3 := by
    simp [V3, rank_fun']
  have hp := (isPathConnected_compl_singleton_of_one_lt_rank hr (0 : V3)).isConnected
  have hc : ContinuousOn nrm ({0}ᶜ : Set V3) := by
    intro x hx
    exact (CodexW27112.cont_nrm (by simpa using hx)).continuousWithinAt
  have he : nrm '' ({0}ᶜ : Set V3) = S2 := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact nrm_mem_S2 (by simpa using hx)
    · intro x hx
      exact ⟨x, by simpa using CodexW16071.norm_ne hx, CodexW16071.norm_eq hx⟩
  rw [← he]
  exact (hp.image nrm hc).isPreconnected
lemma exists_off {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    ∃ x ∈ S2, x ∉ circUnion N := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · norm_num [S2, dotProduct, Fin.sum_univ_succ] <;> rfl
    · simp [circUnion]
  let f : {n // n ∈ N} → Module.Dual ℝ V3 := fun n =>
    { toFun := fun x => x ⬝ᵥ n.1
      map_add' := fun x y => add_dotProduct x y n.1
      map_smul' := fun r x => by simp [smul_dotProduct] }
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f
    (fun m => ⟨m.1, ne_of_gt (CodexW27112.dot_pos (hN m.1 m.2))⟩)
  have hx0 : x ≠ 0 := by
    intro he
    exact hx ⟨n, hn⟩ (by simp [f, he])
  refine ⟨nrm x, nrm_mem_S2 hx0, ?_⟩
  intro h
  rcases mem_iUnion.mp h with ⟨m, hm⟩
  rcases mem_iUnion.mp hm with ⟨hmN, hm⟩
  exact hx ⟨m, hmN⟩ (CodexW69834.nrm_dot_zero hx0 hm.2)
end CodexW91605
/-- Some arc separates: otherwise one label would cover the whole sphere minus the circles, which lies in no cap. -/
theorem sepV_nonempty {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L)
    (hcap : ∀ b : β, ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion N → L x = b → δ ≤ x ⬝ᵥ c) :
    Nonempty (SepV N L) := by
  classical
  by_contra he
  have hempty : IsEmpty (SepV N L) := ⟨fun v => he ⟨v⟩⟩
  have hd : drawSet (sepG N L) (sepPos N L) = ∅ := by
    ext x
    simp [drawSet]
  obtain ⟨x, hx, hxU⟩ := CodexW91605.exists_off hN
  have hy : -x ∈ S2 := by
    simpa [S2, neg_dotProduct, dotProduct_neg] using hx
  have hyU : -x ∉ circUnion N := by
    intro h
    apply hxU
    rcases mem_iUnion.mp h with ⟨n, hn⟩
    rcases mem_iUnion.mp hn with ⟨hnN, hn⟩
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnN, hx, ?_⟩⟩
    simpa only [neg_dotProduct, neg_eq_zero] using hn.2
  have hcomp : connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x = S2 := by
    rw [hd, diff_empty]
    exact CodexW91605.sphere_preconnected.connectedComponentIn hx
  have heq : L (-x) = L x :=
    label_const_face hN hcov hL x (hcomp.symm ▸ hy) (hcomp.symm ▸ hx) hyU hxU
  obtain ⟨c, δ, hδ, hb⟩ := hcap (L x)
  have hpos := hb x hx hxU rfl
  have hneg := hb (-x) hy hyU heq
  rw [neg_dotProduct] at hneg
  linarith
/-- **Six pieces for labelled arrangements.** -/
theorem arrangement_six_pieces {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L)
    (hcap : ∀ b : β, ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion N → L x = b → δ ≤ x ⬝ᵥ c)
    [DecidableEq (SepV N L)] [DecidableRel (sepG N L).Adj] :
    6 + ∑ v, passes (sepG N L) (sepPos N L) v ≤ (sepG N L).edgeFinset.card := by
  letI : Nonempty (SepV N L) := sepV_nonempty hN hcov hL hcap
  exact six_pieces_general (isSphereDrawing_sep hN L)
    (sep_face_subset_cap hN hcov hL hcap)
    (sep_degree_ne_zero L) (sep_degree_ne_one hN hcov hL)
end Labels
end SphereGeometry
namespace Q2Rays
open Set
open scoped RealInnerProductSpace
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- First hit: if the ray from `X ∉ S` in direction `d` meets the closed set `S` at a parameter
`t₀ ≥ 0`, it has a first hit `t > 0`. -/
theorem exists_first_hit {S : Set E} (hS : IsClosed S) {X d : E} (hX : X ∉ S) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hhit : X + t₀ • d ∈ S) :
    ∃ t : ℝ, 0 < t ∧ X + t • d ∈ S ∧ ∀ s : ℝ, 0 ≤ s → s < t → X + s • d ∉ S := by
  have hc : Continuous (fun t : ℝ => X + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hT : IsCompact (Icc 0 t₀ ∩ (fun t : ℝ => X + t • d) ⁻¹' S) :=
    isCompact_Icc.inter_right (hS.preimage hc)
  obtain ⟨t, ⟨⟨ht0, htt₀⟩, htS⟩, hleast⟩ := hT.exists_isLeast ⟨t₀, ⟨⟨ht₀, le_rfl⟩, hhit⟩⟩
  have htS' : X + t • d ∈ S := htS
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero] at htS'
      exact hX htS'
  refine ⟨t, htpos, htS', fun s hs hst hsS => ?_⟩
  have : t ≤ s := hleast ⟨⟨hs, hst.le.trans htt₀⟩, hsS⟩
  linarith
/-- A ray from a point whose complementary component is bounded meets the set. -/
theorem ray_meets_of_isBounded {S : Set E} {X d : E} (hd : d ≠ 0) (hX : X ∉ S)
    (hB : Bornology.IsBounded (connectedComponentIn Sᶜ X)) :
    ∃ t : ℝ, 0 ≤ t ∧ X + t • d ∈ S := by
  by_contra hcon
  have hcon' : ∀ t : ℝ, 0 ≤ t → X + t • d ∉ S := fun t ht h => hcon ⟨t, ht, h⟩
  have hc : Continuous (fun t : ℝ => X + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hRpre : IsPreconnected ((fun t : ℝ => X + t • d) '' Ici 0) :=
    isPreconnected_Ici.image _ hc.continuousOn
  have hXR : X ∈ (fun t : ℝ => X + t • d) '' Ici 0 := ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
  have hRS : (fun t : ℝ => X + t • d) '' Ici 0 ⊆ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hcon' t ht
  have hsub := hRpre.subset_connectedComponentIn hXR hRS
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hB.subset hsub)
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have ht0 : 0 ≤ (|C| + ‖X‖ + 1) / ‖d‖ := by positivity
  have h1 := hC (X + ((|C| + ‖X‖ + 1) / ‖d‖) • d) ⟨_, ht0, rfl⟩
  have h2 : ‖((|C| + ‖X‖ + 1) / ‖d‖) • d‖ ≤ ‖X + ((|C| + ‖X‖ + 1) / ‖d‖) • d‖ + ‖X‖ := by
    calc ‖((|C| + ‖X‖ + 1) / ‖d‖) • d‖
        = ‖(X + ((|C| + ‖X‖ + 1) / ‖d‖) • d) - X‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖X + ((|C| + ‖X‖ + 1) / ‖d‖) • d‖ + ‖X‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hdn.ne'] at h2
  have := le_abs_self C
  linarith
/-- The first hit of a ray is visible from its origin (Mathlib's `IsVisible`). -/
theorem isVisible_of_first_hit {S : Set E} {X d : E} {t : ℝ} (ht : 0 < t)
    (hfirst : ∀ s : ℝ, 0 ≤ s → s < t → X + s • d ∉ S) :
    IsVisible ℝ S X (X + t • d) := by
  intro z hz hbtw
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hbtw.mem_image_Ioo
  have hline : AffineMap.lineMap X (X + t • d) l = X + (l * t) • d := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
      add_comm]
  rw [hline] at hz
  exact hfirst (l * t) (by positivity) (mul_lt_of_lt_one_left ht hl1) hz
end Normed
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Directions from `X` to a compact planar set `F ⊆ {⟪n, ·⟫ = c}`: if `X` is off the plane they
lie in a closed cap `δ ‖d‖ ≤ ⟪m, d⟫` with `δ > 0`; if `X` is on the plane they are orthogonal to
`n`. -/
theorem face_dirs {F : Set E} (hF : IsCompact F) {n : E} {c : ℝ}
    (hplane : ∀ p ∈ F, ⟪n, p⟫ = c) (X : E) :
    (∃ m : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∀ d : E, X + t • d ∈ F → δ * ‖d‖ ≤ ⟪m, d⟫) ∨
    (∀ t : ℝ, 0 < t → ∀ d : E, X + t • d ∈ F → ⟪n, d⟫ = 0) := by
  have key : ∀ t : ℝ, ∀ d : E, X + t • d ∈ F → t * ⟪n, d⟫ = c - ⟪n, X⟫ := by
    intro t d h
    have := hplane _ h
    rw [inner_add_right, real_inner_smul_right] at this
    linarith
  by_cases hX : ⟪n, X⟫ = c
  · right
    intro t ht d h
    have h' := key t d h
    rw [hX, sub_self] at h'
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' ht.ne'
    · exact h''
  · left
    have ha0 : c - ⟪n, X⟫ ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF.isBounded
    have hR : ∀ p ∈ F, ‖p - X‖ ≤ |C| + ‖X‖ + 1 := by
      intro p hp
      have h1 := hC p hp
      have h2 := norm_sub_le p X
      have h3 := le_abs_self C
      linarith
    have hRpos : 0 < |C| + ‖X‖ + 1 := by positivity
    have hapos : 0 < (c - ⟪n, X⟫) ^ 2 := by positivity
    refine ⟨(c - ⟪n, X⟫) • n, (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1), by positivity, ?_⟩
    intro t ht d h
    have hk := key t d h
    have htd : t * ‖d‖ ≤ |C| + ‖X‖ + 1 := by
      have := hR _ h
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at this
    rw [real_inner_smul_left]
    have hδR : (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (|C| + ‖X‖ + 1) = (c - ⟪n, X⟫) ^ 2 :=
      div_mul_cancel₀ _ hRpos.ne'
    have hδ : 0 ≤ (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) := by positivity
    have e1 : (c - ⟪n, X⟫) * ⟪n, d⟫ * t = (c - ⟪n, X⟫) ^ 2 := by
      rw [mul_assoc, mul_comm ⟪n, d⟫ t, hk]
      ring
    have e2 : (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * ‖d‖ * t ≤ (c - ⟪n, X⟫) ^ 2 := by
      calc (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * ‖d‖ * t
          = (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (t * ‖d‖) := by ring
        _ ≤ (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (|C| + ‖X‖ + 1) :=
          mul_le_mul_of_nonneg_left htd hδ
        _ = (c - ⟪n, X⟫) ^ 2 := hδR
    exact le_of_mul_le_mul_right (e2.trans e1.ge) ht
end Inner
end Q2Rays
namespace Q2
open OMA.S_mo_171439 SphereGeometry Q2Rays Set Matrix
open scoped RealInnerProductSpace
/-- The vector of `E3` with coordinates `d`. -/
def vec (d : V3) : E3 := WithLp.toLp 2 d
/-- The normal of the plane through `X` and the edge `e`. -/
noncomputable def enormal (X : E3) (e : E3 × E3) : V3 := WithLp.ofLp (e.1 - X) ⨯₃ WithLp.ofLp (e.2 - X)
open Classical in
/-- The circles: the planes through `X` and the edges, three circles through the direction of each edge whose line
passes through `X`, and the three coordinate circles. -/
noncomputable def normals (X : E3) (edges : Finset (E3 × E3)) : Finset V3 :=
  ((edges.image (enormal X)).filter (· ≠ 0)) ∪
  (((edges.filter fun e => enormal X e = 0).biUnion fun e =>
      (Finset.univ : Finset (Fin 3)).image fun i => WithLp.ofLp (e.1 - X) ⨯₃ Pi.single i 1).filter (· ≠ 0)) ∪
  (Finset.univ : Finset (Fin 3)).image fun i => (Pi.single i 1 : V3)
open Classical in
/-- The first-hit parameter in direction `d` (`0` if there is none). -/
noncomputable def tHit (S : Set E3) (X : E3) (d : V3) : ℝ :=
  if h : ∃ t : ℝ, 0 < t ∧ X + t • vec d ∈ S ∧ ∀ s : ℝ, 0 ≤ s → s < t → X + s • vec d ∉ S then
    Classical.choose h else 0
/-- The first hit in direction `d`. -/
noncomputable def hit (S : Set E3) (X : E3) (d : V3) : E3 := X + tHit S X d • vec d
open Classical in
/-- The label of direction `d`: a face containing the first hit off the edges (`∅` if there is none). -/
noncomputable def label (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) (X : E3) (d : V3) : Set E3 :=
  if h : ∃ F ∈ faces, hit (surface faces) X d ∈ F ∧ hit (surface faces) X d ∉ edgeUnion edges then
    Classical.choose h else ∅
theorem isCompact_surface {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) : IsCompact (surface faces) := by
  exact faces.isCompact_biUnion fun F hF => (hP.1 F hF).1
/-- Every direction has a first hit. -/
theorem hit_spec {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} (hP : IsPolyhedralSurface faces edges)
    {X : E3} (hX : IsInteriorPoint (surface faces) X) {d : V3} (hd : d ∈ S2) :
    0 < tHit (surface faces) X d ∧ hit (surface faces) X d ∈ surface faces ∧
      ∀ s : ℝ, 0 ≤ s → s < tHit (surface faces) X d → X + s • vec d ∉ surface faces := by
  classical
  have hdv : vec d ≠ 0 := by
    intro hz
    have hd0 : d = 0 := by
      simpa [vec] using congrArg WithLp.ofLp hz
    simpa [S2, hd0] using hd
  obtain ⟨t₀, ht₀, hh⟩ := ray_meets_of_isBounded hdv hX.1 hX.2
  have h := exists_first_hit (isCompact_surface hP).isClosed hX.1 ht₀ hh
  simpa only [hit, tHit, dif_pos h] using Classical.choose_spec h
theorem normals_ne_zero (X : E3) (edges : Finset (E3 × E3)) : ∀ n ∈ normals X edges, n ≠ 0 := by
  classical
  intro n hn
  unfold normals at hn
  rcases Finset.mem_union.mp hn with hn | hn
  · rcases Finset.mem_union.mp hn with hn | hn
    · exact (Finset.mem_filter.mp hn).2
    · exact (Finset.mem_filter.mp hn).2
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    intro h
    have hi := congrFun h i
    simpa using hi
/-- Off the circles, the first hit is on no edge. -/
theorem hit_not_mem_edgeUnion {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X) {d : V3}
    (hd : d ∈ S2) (hdU : d ∉ circUnion (normals X edges)) : hit (surface faces) X d ∉ edgeUnion edges := by
  classical
  intro hh
  obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hh
  obtain ⟨u, v, hu, hv, huv, heq⟩ := hseg
  let A : V3 := WithLp.ofLp (e.1 - X)
  let B : V3 := WithLp.ofLp (e.2 - X)
  have ht : tHit (surface faces) X d ≠ 0 := (hit_spec hP hX hd).1.ne'
  have hlin : tHit (surface faces) X d • d = u • A + v • B := by
    ext i
    have hi := congrArg (fun p : E3 => WithLp.ofLp p i) heq
    simp only [hit, vec, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [A, B, WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    nlinarith [congrArg (fun c : ℝ => c * WithLp.ofLp X i) huv]
  have horth (n : V3) (hA : A ⬝ᵥ n = 0) (hB : B ⬝ᵥ n = 0) : d ⬝ᵥ n = 0 := by
    have hn := congrArg (fun w : V3 => w ⬝ᵥ n) hlin
    simp only [smul_dotProduct, add_dotProduct, hA, hB, smul_eq_mul,
      mul_zero, add_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_left ht
  apply hdU
  by_cases hz : enormal X e = 0
  · have hA : A ≠ 0 := by
      intro h
      have heX : e.1 = X := sub_eq_zero.mp ((WithLp.ofLp_eq_zero 2).mp h)
      apply hX.1
      rw [← heX]
      exact (hP.2.1 e he).2 (left_mem_segment ℝ e.1 e.2)
    have hex : ∃ i : Fin 3, A ⨯₃ Pi.single i 1 ≠ 0 := by
      by_contra hn
      push Not at hn
      have h0 := congrFun (hn 0) 1
      have h1 := congrFun (hn 0) 2
      have h2 := congrFun (hn 1) 2
      simp [cross_apply, Pi.single_apply] at h0 h1 h2
      apply hA
      ext i
      fin_cases i <;> simp_all
    obtain ⟨i, hi⟩ := hex
    have hcross : A ⨯₃ B = 0 := hz
    have hBn : B ⬝ᵥ (A ⨯₃ Pi.single i 1) = 0 := by
      rw [← triple_product_permutation (Pi.single i 1) B A,
        ← cross_anticomm A B, hcross]
      simp
    have hn : A ⨯₃ Pi.single i 1 ∈ normals X edges := by
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_biUnion.mpr ?_, hi⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨he, hz⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hn, hd, horth _ (dot_self_cross _ _) hBn⟩
  · have hn : enormal X e ∈ normals X edges := by
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩, hz⟩
    exact Set.mem_iUnion₂.mpr
      ⟨_, hn, hd, horth _ (dot_self_cross A B) (dot_cross_self A B)⟩
/-- Off the circles, the label is a face containing the first hit, and it is the only one. -/
theorem label_spec {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} (hP : IsPolyhedralSurface faces edges)
    {X : E3} (hX : IsInteriorPoint (surface faces) X) {d : V3} (hd : d ∈ S2)
    (hdU : d ∉ circUnion (normals X edges)) :
    label faces edges X d ∈ faces ∧ hit (surface faces) X d ∈ label faces edges X d ∧
      ∀ F ∈ faces, hit (surface faces) X d ∈ F → F = label faces edges X d := by
  classical
  have hh := (hit_spec hP hX hd).2.1
  have he := hit_not_mem_edgeUnion hP hX hd hdU
  have hex : ∃ F ∈ faces, hit (surface faces) X d ∈ F ∧
      hit (surface faces) X d ∉ edgeUnion edges := by
    obtain ⟨F, hF, hp⟩ := Set.mem_iUnion₂.mp hh
    exact ⟨F, hF, hp, he⟩
  have hl : label faces edges X d ∈ faces ∧
      hit (surface faces) X d ∈ label faces edges X d ∧
      hit (surface faces) X d ∉ edgeUnion edges := by
    simpa only [label, dif_pos hex] using Classical.choose_spec hex
  refine ⟨hl.1, hl.2.1, ?_⟩
  intro F hF hp
  by_contra hne
  exact he (hP.2.2.1 F hF (label faces edges X d) hl.1 hne ⟨hp, hl.2.1⟩)
/-- **The label is locally constant off the circles.** Near a first hit in the relative interior of a face, the
surface is that face's plane, which the light is not on, so nearby rays first hit the same face. -/
theorem locConst_label {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} (hP : IsPolyhedralSurface faces edges)
    {X : E3} (hX : IsInteriorPoint (surface faces) X) :
    LocConstOff (normals X edges) (label faces edges X) := by
  classical
  intro d₀ hd₀ hd₀U
  let F := label faces edges X d₀
  let t := tHit (surface faces) X d₀
  let Y := hit (surface faces) X d₀
  have hspec := hit_spec hP hX hd₀
  have ht : 0 < t := hspec.1
  have hfirst : ∀ s : ℝ, 0 ≤ s → s < t → X + s • vec d₀ ∉ surface faces := hspec.2.2
  have hlabel := label_spec hP hX hd₀ hd₀U
  have hF : F ∈ faces := hlabel.1
  have hY : Y ∈ F := hlabel.2.1
  have hYE : Y ∉ edgeUnion edges := hit_not_mem_edgeUnion hP hX hd₀ hd₀U
  obtain ⟨hFc, n, hn, c, hplane, hrel⟩ := hP.1 F hF
  obtain ⟨ρ, hρ, hball⟩ := hrel Y hY hYE
  have hYeq : Y = X + t • vec d₀ := rfl
  have hplaneY : ⟪n, X⟫ + t * ⟪n, vec d₀⟫ = c := by
    have h := hplane Y hY
    simpa only [hYeq, inner_add_right, real_inner_smul_right] using h
  have hden : ⟪n, vec d₀⟫ ≠ 0 := by
    intro hz
    have hXplane : ⟪n, X⟫ = c := by simpa [hz] using hplaneY
    have hc : ContinuousAt (fun s : ℝ => X + s • vec d₀) t := by fun_prop
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc ρ hρ
    have hmax : max 0 (t - δ) < t := max_lt ht (by linarith)
    obtain ⟨s, hslo, hshi⟩ := exists_between hmax
    have hs0 : 0 ≤ s := (le_max_left 0 (t - δ)).trans hslo.le
    have hsδ : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hshi)]
      have := (le_max_right 0 (t - δ)).trans_lt hslo
      linarith
    have hsF : X + s • vec d₀ ∈ F := hball _
      (by simp [inner_add_right, real_inner_smul_right, hz, hXplane])
      (by simpa only [hYeq] using hclose hsδ)
    exact hfirst s hs0 hshi (mem_iUnion.2 ⟨F, mem_iUnion.2 ⟨hF, hsF⟩⟩)
  let B : Set E3 := ⋃ G ∈ faces.erase F, G
  have hBc : IsClosed B := by
    apply IsCompact.isClosed
    exact (faces.erase F).finite_toSet.isCompact_biUnion fun G hG =>
      (hP.1 G (Finset.mem_of_mem_erase hG)).1
  have havoid : ∀ u ∈ Icc (0 : ℝ) 1, X + u • (Y - X) ∉ B := by
    intro u hu hB
    obtain ⟨G, hmem⟩ := mem_iUnion.1 hB
    obtain ⟨hG, hmem⟩ := mem_iUnion.1 hmem
    have hGfaces := Finset.mem_of_mem_erase hG
    have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
    rcases hu.2.lt_or_eq with hult | hueq
    · have heq : X + u • (Y - X) = X + (u * t) • vec d₀ := by
        rw [hYeq, add_sub_cancel_left, smul_smul]
      rw [heq] at hmem
      exact hfirst (u * t) (mul_nonneg hu.1 ht.le)
        (by nlinarith) (mem_iUnion.2 ⟨G, mem_iUnion.2 ⟨hGfaces, hmem⟩⟩)
    · have hYG : Y ∈ G := by simpa [hueq] using hmem
      exact hGF (hlabel.2.2 G hGfaces hYG)
  have hnear : ∀ᶠ Z in 𝓝 Y, ∀ u ∈ Icc (0 : ℝ) 1, X + u • (Z - X) ∉ B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hc : Continuous (fun z : E3 × ℝ => X + z.2 • (z.1 - X)) := by fun_prop
    exact (hc.continuousAt (x := (Y, u))).preimage_mem_nhds
      (hBc.isOpen_compl.mem_nhds (havoid u hu))
  let τ : V3 → ℝ := fun d => (c - ⟪n, X⟫) / ⟪n, vec d⟫
  let p : V3 → E3 := fun d => X + τ d • vec d
  have ht₀ : τ d₀ = t := (div_eq_iff hden).2 (by linarith)
  have hp₀ : p d₀ = Y := by simp only [p, ht₀, hYeq]
  have hcv : Continuous vec := PiLp.continuous_toLp 2 _
  have hcd : ContinuousAt (fun d => ⟪n, vec d⟫) d₀ :=
    continuousAt_const.inner hcv.continuousAt
  have hct : ContinuousAt τ d₀ := continuousAt_const.div hcd hden
  have hcp : ContinuousAt p d₀ := continuousAt_const.add (hct.smul hcv.continuousAt)
  have hpt : Tendsto p (𝓝 d₀) (𝓝 Y) := by simpa only [hp₀] using hcp.tendsto
  have hpd : ∀ᶠ d in 𝓝 d₀, dist (p d) Y < ρ := hpt (Metric.ball_mem_nhds Y hρ)
  have hpa : ∀ᶠ d in 𝓝 d₀, ∀ u ∈ Icc (0 : ℝ) 1, X + u • (p d - X) ∉ B := hpt hnear
  have hpos : ∀ᶠ d in 𝓝 d₀, 0 < τ d := hct (Ioi_mem_nhds (by rwa [ht₀]))
  have hdn : ∀ᶠ d in 𝓝 d₀, ⟪n, vec d⟫ ≠ 0 := hcd.eventually_ne hden
  have hall : ∀ᶠ d in 𝓝 d₀, d ∈ S2 → d ∉ circUnion (normals X edges) →
      label faces edges X d = label faces edges X d₀ := by
    filter_upwards [hpd, hpa, hpos, hdn] with d hdist hav hτ hdne
    intro hd hdU
    have hpF : p d ∈ F := hball _ (by
      dsimp [p, τ]
      rw [inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ hdne]
      ring) hdist
    have hpS : p d ∈ surface faces := mem_iUnion.2 ⟨F, mem_iUnion.2 ⟨hF, hpF⟩⟩
    have hdspec := hit_spec hP hX hd
    have hle : tHit (surface faces) X d ≤ τ d := by
      by_contra h
      exact hdspec.2.2 (τ d) hτ.le (lt_of_not_ge h) hpS
    have hu : tHit (surface faces) X d / τ d ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hdspec.1.le hτ.le, (div_le_one hτ).2 hle⟩
    have heq : X + (tHit (surface faces) X d / τ d) • (p d - X) =
        hit (surface faces) X d := by
      dsimp [p, hit]
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hτ.ne']
    have hnot : hit (surface faces) X d ∉ B := by
      simpa only [heq] using hav _ hu
    have hdl := label_spec hP hX hd hdU
    by_contra hne
    exact hnot (mem_iUnion.2 ⟨label faces edges X d,
      mem_iUnion.2 ⟨Finset.mem_erase.mpr ⟨hne, hdl.1⟩, hdl.2.1⟩⟩)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨ε, hε, fun d hd hdU hdist => hεsub hdist hd hdU⟩
/-- **Each label class lies in a closed cap.** -/
theorem label_cap {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} (hP : IsPolyhedralSurface faces edges)
    {X : E3} (hX : IsInteriorPoint (surface faces) X) (b : Set E3) :
    ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion (normals X edges) → label faces edges X x = b → δ ≤ x ⬝ᵥ c := by
  classical
  have hunit : ∀ d ∈ S2, ‖vec d‖ = 1 := by
    intro d hd
    have hd' : d ⬝ᵥ d = 1 := hd
    rw [norm_eq_sqrt_real_inner]
    change Real.sqrt (d ⬝ᵥ d) = 1
    rw [hd', Real.sqrt_one]
  by_cases hex : ∃ x ∈ S2, x ∉ circUnion (normals X edges) ∧ label faces edges X x = b
  · obtain ⟨x, hx, hxU, hxb⟩ := hex
    obtain ⟨hb, hhit, _⟩ := label_spec hP hX hx hxU
    rw [hxb] at hb hhit
    obtain ⟨hcompact, n, hn, c₀, hplane, hrel⟩ := hP.1 b hb
    rcases Q2Rays.face_dirs hcompact hplane X with hcap | horth
    · obtain ⟨m, δ, hδ, hcap⟩ := hcap
      refine ⟨WithLp.ofLp m, δ, hδ, ?_⟩
      intro y hy hyU hyb
      have hyhit := (label_spec hP hX hy hyU).2.1
      rw [hyb] at hyhit
      have hbound := hcap (tHit (surface faces) X y) (hit_spec hP hX hy).1 (vec y) hyhit
      rw [hunit y hy, mul_one] at hbound
      simpa [vec, EuclideanSpace.inner_eq_star_dotProduct] using hbound
    · exfalso
      obtain ⟨ht, _, hfirst⟩ := hit_spec hP hX hx
      have hzero := horth (tHit (surface faces) X x) ht (vec x) hhit
      have hXplane : ⟪n, X⟫ = c₀ := by
        have hh := hplane _ hhit
        simpa [hit, inner_add_right, real_inner_smul_right, hzero] using hh
      obtain ⟨ε, hε, hball⟩ := hrel _ hhit (hit_not_mem_edgeUnion hP hX hx hxU)
      let a : ℝ := min (tHit (surface faces) X x / 2) (ε / 2)
      have ha : 0 < a := lt_min (by linarith) (by linarith)
      have hat : a ≤ tHit (surface faces) X x / 2 := min_le_left _ _
      have hae : a ≤ ε / 2 := min_le_right _ _
      have hs : 0 ≤ tHit (surface faces) X x - a := by linarith
      have hst : tHit (surface faces) X x - a < tHit (surface faces) X x := by linarith
      apply hfirst _ hs hst
      have hmem : X + (tHit (surface faces) X x - a) • vec x ∈ b := by
        apply hball
        · simp [inner_add_right, real_inner_smul_right, hzero, hXplane]
        · have heq : X + (tHit (surface faces) X x - a) • vec x - hit (surface faces) X x =
              (-a) • vec x := by
            simp only [hit, add_sub_add_left_eq_sub, ← sub_smul]
            congr 1
            ring
          rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha,
            hunit x hx, mul_one]
          linarith
      exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hb, hmem⟩⟩
  · refine ⟨0, 1, zero_lt_one, ?_⟩
    intro x hx hxU hxb
    exact False.elim (hex ⟨x, hx, hxU, hxb⟩)
open Classical in
/-- Great circles through the direction of every edge end. -/
noncomputable def endNormals (X : E3) (edges : Finset (E3 × E3)) : Finset V3 :=
  ((edges.biUnion fun e => ({e.1, e.2} : Finset E3)).biUnion fun a =>
    (Finset.univ : Finset (Fin 3)).image fun i => WithLp.ofLp (a - X) ⨯₃ Pi.single i 1).filter (· ≠ 0)
/-- The circles used for counting edges. -/
noncomputable def normals2 (X : E3) (edges : Finset (E3 × E3)) : Finset V3 :=
  normals X edges ∪ endNormals X edges
theorem locConstOff_mono {β : Type*} {N N' : Finset V3} (h : N ⊆ N') {L : V3 → β}
    (hL : LocConstOff N L) : LocConstOff N' L := by
  have hU : circUnion N ⊆ circUnion N' := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n, h hn, hxn⟩
  intro x hx hxU
  obtain ⟨ε, hε, hloc⟩ := hL x hx (fun hxN => hxU (hU hxN))
  refine ⟨ε, hε, ?_⟩
  intro y hy hyU hdist
  exact hloc y hy (fun hyN => hyU (hU hyN)) hdist
theorem normals2_ne_zero (X : E3) (edges : Finset (E3 × E3)) : ∀ n ∈ normals2 X edges, n ≠ 0 := by
  classical
  intro n hn
  rcases Finset.mem_union.mp hn with hn | hn
  · exact normals_ne_zero X edges n hn
  · exact (Finset.mem_filter.mp hn).2
theorem covers_normals2 (X : E3) (edges : Finset (E3 × E3)) : Covers (normals2 X edges) := by
  classical
  have hb (i : Fin 3) : (Pi.single i 1 : V3) ∈ normals2 X edges := by
    apply Finset.mem_union_left
    unfold normals
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  intro n hn
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, n k ≠ 0 := by
    by_contra h
    push Not at h
    exact normals2_ne_zero X edges n hn (funext h)
  fin_cases k
  · refine ⟨Pi.single 1 1, hb 1, Pi.single 2 1, hb 2, ?_⟩
    simpa [det3, cross_apply, Pi.single_apply, dotProduct, Fin.sum_univ_three] using hk
  · refine ⟨Pi.single 2 1, hb 2, Pi.single 0 1, hb 0, ?_⟩
    simpa [det3, cross_apply, Pi.single_apply, dotProduct, Fin.sum_univ_three] using hk
  · refine ⟨Pi.single 0 1, hb 0, Pi.single 1 1, hb 1, ?_⟩
    simpa [det3, cross_apply, Pi.single_apply, dotProduct, Fin.sum_univ_three] using hk
theorem label_cap2 {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} (hP : IsPolyhedralSurface faces edges)
    {X : E3} (hX : IsInteriorPoint (surface faces) X) (b : Set E3) :
    ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion (normals2 X edges) → label faces edges X x = b →
      δ ≤ x ⬝ᵥ c := by
  classical
  obtain ⟨c, δ, hδ, hcap⟩ := label_cap hP hX b
  refine ⟨c, δ, hδ, ?_⟩
  intro x hx hxU hxb
  apply hcap x hx _ hxb
  intro hxN
  apply hxU
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hxN
  exact mem_iUnion₂.mpr ⟨n, Finset.mem_union_left _ hn, hxn⟩
/-- **Six pieces** with the end circles. -/
theorem visibility_six_pieces2 {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    [DecidableEq (SepV (normals2 X edges) (label faces edges X))]
    [DecidableRel (sepG (normals2 X edges) (label faces edges X)).Adj] :
    6 + ∑ v, passes (sepG (normals2 X edges) (label faces edges X))
        (sepPos (normals2 X edges) (label faces edges X)) v ≤
      (sepG (normals2 X edges) (label faces edges X)).edgeFinset.card := by
  exact SphereGeometry.arrangement_six_pieces (normals2_ne_zero X edges)
    (covers_normals2 X edges)
    (locConstOff_mono Finset.subset_union_left (locConst_label hP hX))
    (label_cap2 hP hX)
/-- Near a direction whose first hit lies in a face off the edges, every direction off the circles has that face as
its label (the argument of `locConst_label`, without assuming the direction itself is off the circles). -/
theorem label_eq_near_relint {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X) {d : V3}
    (hd : d ∈ S2) {F : Set E3} (hF : F ∈ faces) (hhit : hit (surface faces) X d ∈ F)
    (hne : hit (surface faces) X d ∉ edgeUnion edges) :
    ∃ ε > 0, ∀ y ∈ S2, y ∉ circUnion (normals2 X edges) → dist y d < ε → label faces edges X y = F := by
  classical
  let t := tHit (surface faces) X d
  let Y := hit (surface faces) X d
  have hspec := hit_spec hP hX hd
  have ht : 0 < t := hspec.1
  have hfirst : ∀ s : ℝ, 0 ≤ s → s < t → X + s • vec d ∉ surface faces := hspec.2.2
  have hY : Y ∈ F := hhit
  have hYE : Y ∉ edgeUnion edges := hne
  obtain ⟨hFc, n, hn, c, hplane, hrel⟩ := hP.1 F hF
  obtain ⟨ρ, hρ, hball⟩ := hrel Y hY hYE
  have hYeq : Y = X + t • vec d := rfl
  have hplaneY : ⟪n, X⟫ + t * ⟪n, vec d⟫ = c := by
    have h := hplane Y hY
    simpa only [hYeq, inner_add_right, real_inner_smul_right] using h
  have hden : ⟪n, vec d⟫ ≠ 0 := by
    intro hz
    have hXplane : ⟪n, X⟫ = c := by simpa [hz] using hplaneY
    have hc : ContinuousAt (fun s : ℝ => X + s • vec d) t := by fun_prop
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc ρ hρ
    have hmax : max 0 (t - δ) < t := max_lt ht (by linarith)
    obtain ⟨s, hslo, hshi⟩ := exists_between hmax
    have hs0 : 0 ≤ s := (le_max_left 0 (t - δ)).trans hslo.le
    have hsδ : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hshi)]
      have := (le_max_right 0 (t - δ)).trans_lt hslo
      linarith
    have hsF : X + s • vec d ∈ F := hball _
      (by simp [inner_add_right, real_inner_smul_right, hz, hXplane])
      (by simpa only [hYeq] using hclose hsδ)
    exact hfirst s hs0 hshi (mem_iUnion.2 ⟨F, mem_iUnion.2 ⟨hF, hsF⟩⟩)
  let B : Set E3 := ⋃ G ∈ faces.erase F, G
  have hBc : IsClosed B := by
    apply IsCompact.isClosed
    exact (faces.erase F).finite_toSet.isCompact_biUnion fun G hG =>
      (hP.1 G (Finset.mem_of_mem_erase hG)).1
  have havoid : ∀ u ∈ Icc (0 : ℝ) 1, X + u • (Y - X) ∉ B := by
    intro u hu hB
    obtain ⟨G, hmem⟩ := mem_iUnion.1 hB
    obtain ⟨hG, hmem⟩ := mem_iUnion.1 hmem
    have hGfaces := Finset.mem_of_mem_erase hG
    have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
    rcases hu.2.lt_or_eq with hult | hueq
    · have heq : X + u • (Y - X) = X + (u * t) • vec d := by
        rw [hYeq, add_sub_cancel_left, smul_smul]
      rw [heq] at hmem
      exact hfirst (u * t) (mul_nonneg hu.1 ht.le)
        (by nlinarith) (mem_iUnion.2 ⟨G, mem_iUnion.2 ⟨hGfaces, hmem⟩⟩)
    · have hYG : Y ∈ G := by simpa [hueq] using hmem
      exact hYE (hP.2.2.1 G hGfaces F hF hGF ⟨hYG, hY⟩)
  have hnear : ∀ᶠ Z in 𝓝 Y, ∀ u ∈ Icc (0 : ℝ) 1, X + u • (Z - X) ∉ B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hc : Continuous (fun z : E3 × ℝ => X + z.2 • (z.1 - X)) := by fun_prop
    exact (hc.continuousAt (x := (Y, u))).preimage_mem_nhds
      (hBc.isOpen_compl.mem_nhds (havoid u hu))
  let τ : V3 → ℝ := fun d => (c - ⟪n, X⟫) / ⟪n, vec d⟫
  let p : V3 → E3 := fun d => X + τ d • vec d
  have ht₀ : τ d = t := (div_eq_iff hden).2 (by linarith)
  have hp₀ : p d = Y := by simp only [p, ht₀, hYeq]
  have hcv : Continuous vec := PiLp.continuous_toLp 2 _
  have hcd : ContinuousAt (fun d => ⟪n, vec d⟫) d :=
    continuousAt_const.inner hcv.continuousAt
  have hct : ContinuousAt τ d := continuousAt_const.div hcd hden
  have hcp : ContinuousAt p d := continuousAt_const.add (hct.smul hcv.continuousAt)
  have hpt : Tendsto p (𝓝 d) (𝓝 Y) := by simpa only [hp₀] using hcp.tendsto
  have hpd : ∀ᶠ d in 𝓝 d, dist (p d) Y < ρ := hpt (Metric.ball_mem_nhds Y hρ)
  have hpa : ∀ᶠ d in 𝓝 d, ∀ u ∈ Icc (0 : ℝ) 1, X + u • (p d - X) ∉ B := hpt hnear
  have hpos : ∀ᶠ d in 𝓝 d, 0 < τ d := hct (Ioi_mem_nhds (by rwa [ht₀]))
  have hdn : ∀ᶠ d in 𝓝 d, ⟪n, vec d⟫ ≠ 0 := hcd.eventually_ne hden
  have hall : ∀ᶠ d in 𝓝 d, d ∈ S2 → d ∉ circUnion (normals2 X edges) →
      label faces edges X d = F := by
    filter_upwards [hpd, hpa, hpos, hdn] with d hdist hav hτ hdne
    intro hd hdU
    have hdUold : d ∉ circUnion (normals X edges) := by
      intro hm
      obtain ⟨n, hn, hdg⟩ := Set.mem_iUnion₂.mp hm
      exact hdU (Set.mem_iUnion₂.mpr
        ⟨n, Finset.mem_union_left (endNormals X edges) hn, hdg⟩)
    have hpF : p d ∈ F := hball _ (by
      dsimp [p, τ]
      rw [inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ hdne]
      ring) hdist
    have hpS : p d ∈ surface faces := mem_iUnion.2 ⟨F, mem_iUnion.2 ⟨hF, hpF⟩⟩
    have hdspec := hit_spec hP hX hd
    have hle : tHit (surface faces) X d ≤ τ d := by
      by_contra h
      exact hdspec.2.2 (τ d) hτ.le (lt_of_not_ge h) hpS
    have hu : tHit (surface faces) X d / τ d ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hdspec.1.le hτ.le, (div_le_one hτ).2 hle⟩
    have heq : X + (tHit (surface faces) X d / τ d) • (p d - X) =
        hit (surface faces) X d := by
      dsimp [p, hit]
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hτ.ne']
    have hnot : hit (surface faces) X d ∉ B := by
      simpa only [heq] using hav _ hu
    have hdl := label_spec hP hX hd hdUold
    by_contra hne
    exact hnot (mem_iUnion.2 ⟨label faces edges X d,
      mem_iUnion.2 ⟨Finset.mem_erase.mpr ⟨hne, hdl.1⟩, hdl.2.1⟩⟩)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨ε, hε, fun d hd hdU hdist => hεsub hdist hd hdU⟩
namespace CodexW1718
lemma arc_closure {α : Type*} [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {u v : α} (huv : G.Adj u v)
    {x : V3} (hx : x ∈ sarc (pos u) (pos v))
    (hxu : x ≠ pos u) (hxv : x ≠ pos v) :
    x ∈ closure (leftFace G pos u v) := by
  obtain ⟨hxS, p, hp, c, hc, he⟩ := hx
  have hp0 : 0 < p := by
    apply lt_of_le_of_ne hp.1
    intro hz
    apply hxu
    calc
      x = nrm x := (SphereGeometry.CodexW37217.unit_nrm hxS).symm
      _ = pos u := by
        rw [he, ← hz]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [SphereGeometry.CodexW18681.nrm_scale _ hc,
          SphereGeometry.CodexW37217.unit_nrm (hd.unit u)]
  have hp1 : p < 1 := by
    apply lt_of_le_of_ne hp.2
    intro hz
    apply hxv
    calc
      x = nrm x := (SphereGeometry.CodexW37217.unit_nrm hxS).symm
      _ = pos v := by
        rw [he, hz]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        rw [SphereGeometry.CodexW18681.nrm_scale _ hc,
          SphereGeometry.CodexW37217.unit_nrm (hd.unit v)]
  obtain ⟨ε, hε, hstrip⟩ := exists_left_strip hd huv
  have hsub : SphereGeometry.CodexW18681.strip (pos u) (pos v) ε ⊆
      leftFace G pos u v := by
    apply SphereGeometry.CodexW18681.strip_subset_face hd huv hε
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (SphereGeometry.CodexW18681.vec_ne
      (hd.unit u) (hd.unit v) (hd.anti huv) s t), hstrip s hs t ht⟩
  have hrepr : x = nrm (pos u + p • (pos v - pos u)) := by
    calc
      x = nrm x := (SphereGeometry.CodexW37217.unit_nrm hxS).symm
      _ = nrm ((1 - p) • pos u + p • pos v) := by
        rw [he, SphereGeometry.CodexW18681.nrm_scale _ hc]
      _ = nrm (pos u + p • (pos v - pos u)) := by congr 1; module
  rw [hrepr]
  exact closure_mono hsub (SphereGeometry.CodexW37217.boundary
    (hd.unit u) (hd.unit v) (hd.anti huv) hε ⟨hp0, hp1⟩)
end CodexW1718
/-- Inside a separating arc of the arrangement, the first hit lies on an edge. -/
theorem hit_mem_edgeUnion_of_sep {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q)
    {x : V3} (hx : x ∈ sarc p.1 q.1) (hxp : x ≠ p.1) (hxq : x ≠ q.1) :
    hit (surface faces) X x ∈ edgeUnion edges := by
  classical
  by_contra hne
  have hxS : x ∈ S2 := hx.1
  obtain ⟨F, hF, hhit⟩ := Set.mem_iUnion₂.mp (hit_spec hP hX hxS).2.1
  obtain ⟨ε, hε, hlabel⟩ := label_eq_near_relint hP hX hxS hF hhit hne
  have hN := normals2_ne_zero X edges
  have hcov := covers_normals2 X edges
  have hd := isSphereDrawing_arr hN
  have hL : LocConstOff (normals2 X edges) (label faces edges X) :=
    locConstOff_mono (by intro n hn; exact Finset.mem_union_left _ hn)
      (locConst_label hP hX)
  have hcover : circUnion (normals2 X edges) ⊆
      drawSet (arrGraph (normals2 X edges)) Subtype.val := by
    intro z hz
    obtain ⟨n, hn, hzn⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨m, hm, m', hm', hind⟩ := hcov n hn
    exact gcircle_subset_drawSet_arr hN hn hm hm' hind hzn
  have hside : ∀ (u v : {p // p ∈ arrPts (normals2 X edges)}),
      (arrGraph (normals2 X edges)).Adj u v → x ∈ sarc u.1 v.1 →
      x ≠ u.1 → x ≠ v.1 →
      label faces edges X (leftPt Subtype.val u v
        (leftT (arrGraph (normals2 X edges)) Subtype.val u v)) = F := by
    intro u v huv hxuv hxu hxv
    have hcl := CodexW1718.arc_closure hd huv hxuv hxu hxv
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
    have hyS := connectedComponentIn_subset
      (S2 \ drawSet (arrGraph (normals2 X edges)) Subtype.val) _ hy
    have hyF := hlabel y hyS.1 (fun h => hyS.2 (hcover h))
      (by simpa only [dist_comm] using hdist)
    exact (label_const_leftFace hN hcov hL huv y hy).symm.trans hyF
  obtain ⟨hadj, hsep⟩ := SphereGeometry.CodexW89657.sep_adj_iff.mp hpq
  apply hsep
  exact (hside p q hadj hx hxp hxq).trans
    (hside q p hadj.symm (by simpa only [sarc_comm] using hx) hxq hxp).symm
namespace CodexW74780
lemma end_arr {X a : E3} {edges : Finset (E3 × E3)}
    (ha : ∃ e ∈ edges, a = e.1 ∨ a = e.2) (haX : a ≠ X)
    {d : V3} (hd : d ∈ S2) (hcross : WithLp.ofLp (a - X) ⨯₃ d = 0) :
    d ∈ arrPts (normals2 X edges) := by
  classical
  let A := WithLp.ofLp (a - X)
  have hA : A ≠ 0 := by
    intro h
    exact haX (sub_eq_zero.mp ((WithLp.ofLp_eq_zero 2).mp h))
  have hmem (i : Fin 3) (hi : A ⨯₃ Pi.single i 1 ≠ 0) :
      A ⨯₃ Pi.single i 1 ∈ normals2 X edges := by
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ?_, hi⟩
    obtain ⟨e, he, hae⟩ := ha
    refine ⟨a, Finset.mem_biUnion.mpr ⟨e, he, ?_⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    rcases hae with rfl | rfl <;> simp
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, A k ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (funext h)
  have hex : ∃ i j : Fin 3,
      (A ⨯₃ Pi.single i 1) ⨯₃ (A ⨯₃ Pi.single j 1) ≠ 0 := by
    fin_cases k
    · refine ⟨1, 2, ?_⟩
      intro h
      have hh := congrFun h 0
      simp [cross_apply, Pi.single_apply] at hh
      exact hk hh
    · refine ⟨2, 0, ?_⟩
      intro h
      have hh := congrFun h 1
      simp [cross_apply, Pi.single_apply] at hh
      exact hk hh
    · refine ⟨0, 1, ?_⟩
      intro h
      have hh := congrFun h 2
      simp [cross_apply, Pi.single_apply] at hh
      exact hk hh
  obtain ⟨i, j, hij⟩ := hex
  have hi : A ⨯₃ Pi.single i 1 ≠ 0 := by
    intro h
    apply hij
    simp [h]
  have hj : A ⨯₃ Pi.single j 1 ≠ 0 := by
    intro h
    apply hij
    rw [h, map_zero]
  have horth (k : Fin 3) : d ⬝ᵥ (A ⨯₃ Pi.single k 1) = 0 := by
    have hdA : d ⨯₃ A = 0 := by
      rw [← cross_anticomm A d, hcross, neg_zero]
    rw [triple_product_permutation, triple_product_permutation, hdA, dotProduct_zero]
  exact CodexW52400.meet_arr (hmem i hi) (hmem j hj) hij hd (horth i) (horth j)
lemma interior_not_arr {N : Finset V3} {p q : {p // p ∈ arrPts N}}
    (hpq : (arrGraph N).Adj p q) {x : V3}
    (hx : x ∈ sarc p.1 q.1) (hxp : x ≠ p.1) (hxq : x ≠ q.1) : x ∉ arrPts N := by
  intro h
  exact ((CodexW52400.adj hpq).2.2 x h hx).elim hxp hxq
lemma plane_on_arc {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0)
    {p q : {p // p ∈ arrPts N}} (hpq : (arrGraph N).Adj p q)
    {x n : V3} (hx : x ∈ sarc p.1 q.1) (hxp : x ≠ p.1) (hxq : x ≠ q.1)
    (hn : n ∈ N) (hxn : x ⬝ᵥ n = 0) :
    ∀ y ∈ sarc p.1 q.1, y ⬝ᵥ n = 0 := by
  obtain ⟨m, hm, hpm, hqm⟩ := (CodexW52400.adj hpq).2.1
  have hxm := CodexW52400.arc_plane hpm hqm hx
  have hnm : n ⨯₃ m = 0 := by
    by_contra h
    exact interior_not_arr hpq hx hxp hxq
      (CodexW52400.meet_arr hn hm h hx.1 hxn hxm)
  intro y hy
  exact CodexW52400.same_plane (hN n hn) hnm
    (CodexW52400.arc_plane hpm hqm hy) (hN m hm)
noncomputable def coef (A B d : V3) : ℝ :=
  ((d ⨯₃ B) ⬝ᵥ (A ⨯₃ B)) / ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B))
lemma coef_cont (A B : V3) : Continuous (coef A B) := by
  unfold coef
  simp only [cross_apply, vec3_dotProduct]
  fun_prop
lemma coef_vals {A B : V3} (hn : A ⨯₃ B ≠ 0) (r s : ℝ) :
    coef A B (r • A + s • B) = r := by
  have hk := (CodexW69834.self_pos hn).ne'
  simp only [coef, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero, add_zero,
    smul_dotProduct, smul_eq_mul]
  exact mul_div_cancel_right₀ r hk
lemma coef_repr {A B d : V3} (hn : A ⨯₃ B ≠ 0) (hd : d ⬝ᵥ (A ⨯₃ B) = 0) :
    d = coef A B d • A + coef B A d • B := by
  have hk := (CodexW69834.self_pos hn).ne'
  have hs : (B ⨯₃ A) ⬝ᵥ (B ⨯₃ A) = (A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) := by
    simp only [← cross_anticomm A B, neg_dotProduct, dotProduct_neg, neg_neg]
  have hid : ((d ⨯₃ B) ⬝ᵥ (A ⨯₃ B)) • A +
      ((d ⨯₃ A) ⬝ᵥ (B ⨯₃ A)) • B + (d ⬝ᵥ (A ⨯₃ B)) • (A ⨯₃ B) =
      ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)) • d := by
    ext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hd, zero_smul, add_zero] at hid
  apply (smul_right_injective _ hk)
  dsimp only
  rw [smul_add, smul_smul, smul_smul]
  simp only [coef, hs, mul_div_cancel₀ _ hk]
  exact hid.symm
lemma seg_ray {X : E3} {e : E3 × E3} {t : ℝ} {d : V3}
    (hh : X + t • vec d ∈ edgeSeg e) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
      u • e.1 + v • e.2 = X + t • vec d ∧
      t • d = u • WithLp.ofLp (e.1 - X) + v • WithLp.ofLp (e.2 - X) := by
  obtain ⟨u, v, hu, hv, huv, heq⟩ := hh
  refine ⟨u, v, hu, hv, huv, heq, ?_⟩
  ext i
  have hi := congrArg (fun p : E3 => WithLp.ofLp p i) heq
  simp only [vec, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [congrArg (fun c : ℝ => c * WithLp.ofLp X i) huv]
lemma hit_edge_data {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (arrGraph (normals2 X edges)).Adj p q) {x : V3}
    (hx : x ∈ sarc p.1 q.1) (hxp : x ≠ p.1) (hxq : x ≠ q.1)
    {e : E3 × E3} (he : e ∈ edges) (hh : hit (surface faces) X x ∈ edgeSeg e) :
    hit (surface faces) X x ≠ e.1 ∧ hit (surface faces) X x ≠ e.2 ∧ enormal X e ≠ 0 := by
  have ht := (hit_spec hP hX hx.1).1
  have haX : e.1 ≠ X := by
    intro h
    exact hX.1 (h ▸ (hP.2.1 e he).2 (left_mem_segment ℝ e.1 e.2))
  have hbX : e.2 ≠ X := by
    intro h
    exact hX.1 (h ▸ (hP.2.1 e he).2 (right_mem_segment ℝ e.1 e.2))
  have hend (a : E3) (ha : a = e.1 ∨ a = e.2) (haX : a ≠ X)
      (hhit : hit (surface faces) X x = a) : False := by
    apply interior_not_arr hpq hx hxp hxq
    apply end_arr ⟨e, he, ha⟩ haX hx.1
    rw [← hhit]
    simp [hit, vec, map_smul, cross_self]
  have ha := fun h => hend e.1 (Or.inl rfl) haX h
  have hb := fun h => hend e.2 (Or.inr rfl) hbX h
  refine ⟨ha, hb, ?_⟩
  intro hn
  obtain ⟨u, v, hu, hv, huv, heq, hlin⟩ := seg_ray hh
  have hc := congrArg (fun z : V3 => WithLp.ofLp (e.1 - X) ⨯₃ z) hlin
  have hz : WithLp.ofLp (e.1 - X) ⨯₃ x = 0 := by
    simp only [map_smul, map_add, cross_self, smul_zero,
      show WithLp.ofLp (e.1 - X) ⨯₃ WithLp.ofLp (e.2 - X) = 0 from hn,
      add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_left ht.ne'
  exact interior_not_arr hpq hx hxp hxq (end_arr ⟨e, he, Or.inl rfl⟩ haX hx.1 hz)
lemma normal_mem {X : E3} {edges : Finset (E3 × E3)} {e : E3 × E3}
    (he : e ∈ edges) (hn : enormal X e ≠ 0) : enormal X e ∈ normals2 X edges := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩, hn⟩)))
lemma seg_orth {X : E3} {e : E3 × E3} {t : ℝ} {d : V3}
    (ht : t ≠ 0) (hh : X + t • vec d ∈ edgeSeg e) : d ⬝ᵥ enormal X e = 0 := by
  obtain ⟨u, v, _, _, _, _, hlin⟩ := seg_ray hh
  have hh := congrArg (fun z : V3 => z ⬝ᵥ enormal X e) hlin
  simp only [enormal, smul_dotProduct, add_dotProduct, dot_self_cross, dot_cross_self,
    smul_eq_mul, mul_zero, add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left ht
lemma near_edge {X : E3} {e : E3 × E3} {x : V3} {t : ℝ} (ht : 0 < t)
    (hh : X + t • vec x ∈ edgeSeg e) (ha : X + t • vec x ≠ e.1)
    (hb : X + t • vec x ≠ e.2) (hn : enormal X e ≠ 0) :
    ∃ f : V3 → ℝ, ContinuousAt f x ∧ f x = t ∧
      ∀ᶠ d in 𝓝 x, 0 < f d ∧ (d ⬝ᵥ enormal X e = 0 → X + f d • vec d ∈ edgeSeg e) := by
  let A := WithLp.ofLp (e.1 - X)
  let B := WithLp.ofLp (e.2 - X)
  obtain ⟨u, v, hu, hv, huv, heq, hlin⟩ := seg_ray hh
  have hu' : 0 < u := by
    by_contra h
    have hz : u = 0 := by linarith
    have hv' : v = 1 := by linarith
    exact hb (by simpa [hz, hv'] using heq.symm)
  have hv' : 0 < v := by
    by_contra h
    have hz : v = 0 := by linarith
    have hu' : u = 1 := by linarith
    exact ha (by simpa [hz, hu'] using heq.symm)
  have hn' : B ⨯₃ A ≠ 0 := by
    rw [← cross_anticomm A B]
    exact neg_ne_zero.mpr hn
  have hxrep : x = (u / t) • A + (v / t) • B := by
    apply (smul_right_injective _ ht.ne')
    dsimp only
    rw [smul_add, smul_smul, smul_smul]
    simpa only [mul_div_cancel₀ _ ht.ne'] using hlin
  let r := coef A B
  let s := coef B A
  have hrx : r x = u / t := by
    rw [hxrep]
    exact coef_vals hn _ _
  have hsx : s x = v / t := by
    rw [hxrep, add_comm]
    exact coef_vals hn' _ _
  have hsum : r x + s x = t⁻¹ := by rw [hrx, hsx, ← add_div, huv, one_div]
  let f : V3 → ℝ := fun d => (r d + s d)⁻¹
  have hcf : ContinuousAt f x :=
    ((coef_cont A B).continuousAt.add (coef_cont B A).continuousAt).inv₀
      (by change r x + s x ≠ 0; rw [hsum]; exact inv_ne_zero ht.ne')
  have hfx : f x = t := by simp only [f, hsum, inv_inv]
  refine ⟨f, hcf, hfx, ?_⟩
  have hrpos : ∀ᶠ d in 𝓝 x, 0 < r d :=
    (coef_cont A B).continuousAt (Ioi_mem_nhds (by change 0 < r x; rw [hrx]; positivity))
  have hspos : ∀ᶠ d in 𝓝 x, 0 < s d :=
    (coef_cont B A).continuousAt (Ioi_mem_nhds (by change 0 < s x; rw [hsx]; positivity))
  filter_upwards [hrpos, hspos] with d hr hs
  have hfpos : 0 < f d := inv_pos.mpr (add_pos hr hs)
  refine ⟨hfpos, fun hd => ?_⟩
  have hweights : f d * r d + f d * s d = 1 := by
    rw [← mul_add]
    exact inv_mul_cancel₀ (add_pos hr hs).ne'
  have hrep : vec d = r d • (e.1 - X) + s d • (e.2 - X) := by
    have hh := congrArg (WithLp.toLp 2) (coef_repr hn hd)
    simpa only [vec, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_ofLp] using hh
  refine ⟨f d * r d, f d * s d, (mul_pos hfpos hr).le, (mul_pos hfpos hs).le, hweights, ?_⟩
  rw [hrep]
  calc
    _ = (f d * r d + f d * s d) • X + f d • (r d • (e.1 - X) + s d • (e.2 - X)) := by module
    _ = _ := by rw [hweights, one_smul]
lemma compact_edge (e : E3 × E3) : IsCompact (edgeSeg e) := by
  rw [edgeSeg, segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)
lemma coef_smul (A B d : V3) (t : ℝ) : coef A B (t • d) = t * coef A B d := by
  simp [coef, map_smul, LinearMap.smul_apply, smul_dotProduct, mul_div_assoc]
lemma ray_time {X : E3} {e : E3 × E3} {d : V3} {t : ℝ}
    (hn : enormal X e ≠ 0) (hh : X + t • vec d ∈ edgeSeg e) :
    t * (coef (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (e.2 - X)) d +
      coef (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (e.1 - X)) d) = 1 := by
  obtain ⟨u, v, hu, hv, huv, heq, hlin⟩ := seg_ray hh
  have hn' : WithLp.ofLp (e.2 - X) ⨯₃ WithLp.ofLp (e.1 - X) ≠ 0 := by
    rw [← cross_anticomm]
    exact neg_ne_zero.mpr hn
  have hr := congrArg (coef (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (e.2 - X))) hlin
  have hs := congrArg (coef (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (e.1 - X))) hlin
  rw [coef_smul, coef_vals hn] at hr
  rw [coef_smul, add_comm, coef_vals hn'] at hs
  nlinarith
lemma ray_unique {X : E3} {e : E3 × E3} {d : V3} {t s : ℝ}
    (hn : enormal X e ≠ 0) (ht : X + t • vec d ∈ edgeSeg e)
    (hs : X + s • vec d ∈ edgeSeg e) : t = s := by
  have h1 := ray_time hn ht
  have h2 := ray_time hn hs
  have hk : coef (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (e.2 - X)) d +
      coef (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (e.1 - X)) d ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    norm_num at h1
  exact mul_right_cancel₀ hk (h1.trans h2.symm)
lemma near_carrier {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q)
    {x : V3} (hx : x ∈ sarc p.1 q.1) (hxp : x ≠ p.1) (hxq : x ≠ q.1)
    {e : E3 × E3} (he : e ∈ edges) (hh : hit (surface faces) X x ∈ edgeSeg e) :
    ∃ P : V3 → E3, ContinuousAt P x ∧ P x = hit (surface faces) X x ∧
      ∀ᶠ d in 𝓝 x, d ∈ sarc p.1 q.1 → d ≠ p.1 → d ≠ q.1 →
        hit (surface faces) X d ∈ edgeSeg e ∧ hit (surface faces) X d = P d := by
  classical
  have hadj := (CodexW89657.sep_adj_iff.mp hpq).1
  obtain ⟨ha, hb, hn⟩ := hit_edge_data hP hX hadj hx hxp hxq he hh
  have hspec := hit_spec hP hX hx.1
  obtain ⟨f, hcf, hfx, hf⟩ := near_edge hspec.1 hh ha hb hn
  let Y := hit (surface faces) X x
  let P : V3 → E3 := fun d => X + f d • vec d
  have hcp : ContinuousAt P x :=
    continuousAt_const.add (hcf.smul (PiLp.continuous_toLp 2 _).continuousAt)
  have hpx : P x = Y := by simp only [P, hfx, Y, hit]
  let B : Set E3 := ⋃ g ∈ edges.erase e, edgeSeg g
  have hBc : IsClosed B :=
    ((edges.erase e).isCompact_biUnion fun g _ => compact_edge g).isClosed
  have havoid : ∀ u ∈ Icc (0 : ℝ) 1, X + u • (Y - X) ∉ B := by
    intro u hu hB
    obtain ⟨g, hg, hmem⟩ := mem_iUnion₂.mp hB
    have hgE := Finset.mem_of_mem_erase hg
    have hge := (Finset.mem_erase.mp hg).1
    rcases hu.2.lt_or_eq with hult | hueq
    · have heq : X + u • (Y - X) = X + (u * tHit (surface faces) X x) • vec x := by
        simp only [Y, hit, add_sub_cancel_left, smul_smul]
      rw [heq] at hmem
      exact hspec.2.2 _ (mul_nonneg hu.1 hspec.1.le) (by nlinarith)
        ((hP.2.1 g hgE).2 hmem)
    · have hYg : Y ∈ edgeSeg g := by simpa [hueq] using hmem
      exact ((hP.2.2.2.1 e he g hgE hge.symm Y ⟨hh, hYg⟩).1).elim ha hb
  have hnear : ∀ᶠ Z in 𝓝 Y, ∀ u ∈ Icc (0 : ℝ) 1, X + u • (Z - X) ∉ B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hc : Continuous (fun z : E3 × ℝ => X + z.2 • (z.1 - X)) := by fun_prop
    exact (hc.continuousAt (x := (Y, u))).preimage_mem_nhds
      (hBc.isOpen_compl.mem_nhds (havoid u hu))
  have hpt : Tendsto P (𝓝 x) (𝓝 Y) := by simpa only [hpx] using hcp.tendsto
  refine ⟨P, hcp, hpx, ?_⟩
  filter_upwards [hf, hpt hnear] with d hd hav
  intro hdarc hdp hdq
  have hdn : d ⬝ᵥ enormal X e = 0 :=
    plane_on_arc (normals2_ne_zero X edges) hadj hx hxp hxq (normal_mem he hn)
      (seg_orth hspec.1.ne' hh) d hdarc
  have hpE : P d ∈ edgeSeg e := hd.2 hdn
  have hdspec := hit_spec hP hX hdarc.1
  have hle : tHit (surface faces) X d ≤ f d := by
    by_contra h
    exact hdspec.2.2 (f d) hd.1.le (lt_of_not_ge h) ((hP.2.1 e he).2 hpE)
  have hu : tHit (surface faces) X d / f d ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hdspec.1.le hd.1.le, (div_le_one hd.1).2 hle⟩
  have heq : X + (tHit (surface faces) X d / f d) • (P d - X) = hit (surface faces) X d := by
    dsimp [P, hit]
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hd.1.ne']
  have hnot : hit (surface faces) X d ∉ B := by simpa only [heq] using hav _ hu
  obtain ⟨g, hg, hhit⟩ := mem_iUnion₂.mp (hit_mem_edgeUnion_of_sep hP hX hpq hdarc hdp hdq)
  have hge : g = e := by
    by_contra h
    exact hnot (mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨h, hg⟩, hhit⟩)
  subst g
  refine ⟨hhit, ?_⟩
  have ht := ray_unique hn hhit hpE
  change X + tHit (surface faces) X d • vec d = X + f d • vec d
  rw [ht]
lemma arc_path_facts {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    (hne : a ≠ b) :
    Continuous (CodexW79356.path a b) ∧
    {x | x ∈ sarc a b ∧ x ≠ a ∧ x ≠ b} = CodexW79356.path a b '' Ioo (0 : ℝ) 1 := by
  have h0 : CodexW79356.path a b 0 = a := by simp [CodexW79356.path, CodexW37217.unit_nrm ha]
  have h1 : CodexW79356.path a b 1 = b := by simp [CodexW79356.path, CodexW37217.unit_nrm hb]
  have hinj := CodexW79356.path_inj ha hb hab hne
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact ContinuousAt.comp (f := fun s : ℝ => (1 - s) • a + s • b) (x := t)
      (CodexW69834.continuous_nrm (CodexW76254.chord_ne ha hb hab t)) (by fun_prop)
  · ext x
    constructor
    · rintro ⟨hx, hxa, hxb⟩
      obtain ⟨t, ht, rfl⟩ := CodexW79356.arc_path hx
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · exact lt_of_le_of_ne ht.1 (fun h => hxa (h.symm ▸ h0))
      · exact lt_of_le_of_ne ht.2 (fun h => hxb (h ▸ h1))
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, fun h => ht.1.ne' (hinj (h.trans h0.symm)),
        fun h => ht.2.ne (hinj (h.trans h1.symm))⟩
      have hh := CodexW69834.chord_mem ha hb hab ⟨ht.1.le, ht.2.le⟩
      change nrm ((1 - t) • a + t • b) ∈ sarc a b
      have heq : (1 - t) • a + t • b = a + t • (b - a) := by module
      rwa [heq]
lemma continuous_hit {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q) :
    ContinuousOn (hit (surface faces) X) {x | x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1} := by
  intro x hx
  obtain ⟨e, he, hh⟩ := mem_iUnion₂.mp (hit_mem_edgeUnion_of_sep hP hX hpq hx.1 hx.2.1 hx.2.2)
  obtain ⟨P, hc, heq, hnear⟩ := near_carrier hP hX hpq hx.1 hx.2.1 hx.2.2 he hh
  apply hc.continuousWithinAt.congr_of_eventuallyEq _ heq.symm
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hd hdU
  exact (hd hdU.1 hdU.2.1 hdU.2.2).2
lemma carrier_edge {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q)
    (hU : IsPreconnected {x | x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1})
    (hne : {x | x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1}.Nonempty) :
    ∃ e ∈ edges, ∀ x ∈ sarc p.1 q.1, x ≠ p.1 → x ≠ q.1 → hit (surface faces) X x ∈ edgeSeg e := by
  classical
  let U := {x | x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1}
  have hex (z : U) : ∃ e ∈ edges, hit (surface faces) X z.1 ∈ edgeSeg e := by
    obtain ⟨e, he, hh⟩ := mem_iUnion₂.mp
      (hit_mem_edgeUnion_of_sep hP hX hpq z.2.1 z.2.2.1 z.2.2.2)
    exact ⟨e, he, hh⟩
  choose c hcE hc using hex
  have hconst : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq c).mpr
    intro z
    obtain ⟨P, hPcont, hPx, hnear⟩ :=
      near_carrier hP hX hpq z.2.1 z.2.2.1 z.2.2.2 (hcE z) (hc z)
    have hw : ∀ᶠ w : U in 𝓝 z,
        w.1 ∈ sarc p.1 q.1 → w.1 ≠ p.1 → w.1 ≠ q.1 →
          hit (surface faces) X w.1 ∈ edgeSeg (c z) ∧ hit (surface faces) X w.1 = P w.1 :=
      continuous_subtype_val.continuousAt hnear
    filter_upwards [hw] with w hw
    have hwE := (hw w.2.1 w.2.2.1 w.2.2.2).1
    by_contra hne
    have hadj := (CodexW89657.sep_adj_iff.mp hpq).1
    obtain ⟨ha, hb, _⟩ := hit_edge_data hP hX hadj w.2.1 w.2.2.1 w.2.2.2 (hcE w) (hc w)
    exact ((hP.2.2.2.1 (c w) (hcE w) (c z) (hcE z) hne _ ⟨hc w, hwE⟩).1).elim ha hb
  have hpre : IsPreconnected (Set.univ : Set U) :=
    (Subtype.preconnectedSpace hU).isPreconnected_univ
  obtain ⟨x, hx⟩ := hne
  let z : U := ⟨x, hx⟩
  refine ⟨c z, hcE z, ?_⟩
  intro y hy hyp hyq
  let w : U := ⟨y, hy, hyp, hyq⟩
  have heq : c w = c z := hconst.apply_eq_of_isPreconnected hpre (mem_univ _) (mem_univ _)
  rw [← heq]
  exact hc w
lemma hit_inj {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {x y : V3} (hx : x ∈ S2) (hy : y ∈ S2)
    (heq : hit (surface faces) X x = hit (surface faces) X y) : x = y := by
  have htx := (hit_spec hP hX hx).1
  have hty := (hit_spec hP hX hy).1
  have hvec : tHit (surface faces) X x • x = tHit (surface faces) X y • y := by
    have hh := congrArg (fun z : E3 => WithLp.ofLp (z - X)) heq
    simpa [hit, vec] using hh
  have hh := congrArg nrm hvec
  simpa only [CodexW18681.nrm_scale x htx, CodexW18681.nrm_scale y hty,
    CodexW37217.unit_nrm hx, CodexW37217.unit_nrm hy] using hh
lemma measure_pos {K : Set E3} (hK : IsPreconnected K) {a b : E3}
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    0 < MeasureTheory.Measure.hausdorffMeasure 1 K := by
  let f : E3 → ℝ := fun z => dist z a
  have hf : LipschitzWith 1 f := LipschitzWith.dist_left a
  have hconn := hK.image f hf.continuous.continuousOn
  have hz : (0 : ℝ) ∈ f '' K := ⟨a, ha, dist_self a⟩
  have hb' : dist b a ∈ f '' K := ⟨b, hb, rfl⟩
  have hsub : Icc (0 : ℝ) (dist b a) ⊆ f '' K := hconn.ordConnected.out hz hb'
  have hpos : 0 < MeasureTheory.Measure.hausdorffMeasure 1 (Icc (0 : ℝ) (dist b a)) := by
    rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_pos.mpr (dist_pos.mpr hab.symm)
  have hle : MeasureTheory.Measure.hausdorffMeasure 1 (f '' K) ≤
      MeasureTheory.Measure.hausdorffMeasure 1 K := by
    simpa using hf.hausdorffMeasure_image_le (d := 1) zero_le_one K
  exact (hpos.trans_le (MeasureTheory.measure_mono hsub)).trans_le hle
end CodexW74780
/-- **Carriers.** Every separating arc has one edge holding the first hit of every direction inside it, and that edge is
seen in positive length. -/
theorem exists_carrier {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q) :
    ∃ e ∈ edges, (∀ x ∈ sarc p.1 q.1, x ≠ p.1 → x ≠ q.1 → hit (surface faces) X x ∈ edgeSeg e) ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X) := by
  classical
  have hadj := (CodexW89657.sep_adj_iff.mp hpq).1
  have hp : p.1 ∈ S2 := CodexW52400.unit p.2
  have hq : q.1 ∈ S2 := CodexW52400.unit q.2
  have hanti := (CodexW52400.adj hadj).1
  have hne : p.1 ≠ q.1 := fun h => hadj.ne (Subtype.ext h)
  obtain ⟨hpath, hUeq⟩ := CodexW74780.arc_path_facts hp hq hanti hne
  let U := {x | x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1}
  have hU : IsPreconnected U := by
    rw [show U = CodexW79356.path p.1 q.1 '' Ioo (0 : ℝ) 1 from hUeq]
    exact isPreconnected_Ioo.image _ hpath.continuousOn
  let x := CodexW79356.path p.1 q.1 (1 / 3)
  let y := CodexW79356.path p.1 q.1 (2 / 3)
  have hx : x ∈ U := by
    rw [show U = CodexW79356.path p.1 q.1 '' Ioo (0 : ℝ) 1 from hUeq]
    exact ⟨1 / 3, by constructor <;> norm_num, rfl⟩
  have hy : y ∈ U := by
    rw [show U = CodexW79356.path p.1 q.1 '' Ioo (0 : ℝ) 1 from hUeq]
    exact ⟨2 / 3, by constructor <;> norm_num, rfl⟩
  have hxy : x ≠ y := by
    intro h
    have hh := CodexW79356.path_inj hp hq hanti hne h
    norm_num at hh
  obtain ⟨e, he, hcarrier⟩ := CodexW74780.carrier_edge hP hX hpq hU ⟨x, hx⟩
  refine ⟨e, he, hcarrier, ?_⟩
  have hcont : ContinuousOn (hit (surface faces) X) U := CodexW74780.continuous_hit hP hX hpq
  have himage := hU.image (hit (surface faces) X) hcont
  have hdistinct : hit (surface faces) X x ≠ hit (surface faces) X y :=
    fun h => hxy (CodexW74780.hit_inj hP hX hx.1.1 hy.1.1 h)
  have hpos := CodexW74780.measure_pos himage ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hdistinct
  apply hpos.trans_le
  apply MeasureTheory.measure_mono
  rintro Y ⟨d, hd, rfl⟩
  refine ⟨hcarrier d hd.1 hd.2.1 hd.2.2, ?_⟩
  exact Q2Rays.isVisible_of_first_hit (hit_spec hP hX hd.1.1).1 (hit_spec hP hX hd.1.1).2.2
/-- `e` is seen in positive length. -/
def IsGood (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) (X : E3) (e : E3 × E3) : Prop :=
  e ∈ edges ∧ 0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)
/-- `e` carries the arc from `p` to `q`: every direction strictly inside the arc first hits `e`. -/
def Carries (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) (X : E3) (e : E3 × E3) (p q : V3) : Prop :=
  e ∈ edges ∧ ∀ x ∈ sarc p q, x ≠ p → x ≠ q → hit (surface faces) X x ∈ edgeSeg e
open Classical in
/-- The carrier of the arc from `p` to `q` (junk when there is none). -/
noncomputable def car (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) (X : E3) (p q : V3) : E3 × E3 :=
  if h : ∃ e, Carries faces edges X e p q ∧ IsGood faces edges X e then Classical.choose h else (X, X)
/-- Two straight passages through `v` from the same arc point the same way. -/
theorem not_straight_three {α : Type*} {pos : α → V3} {v a b c : α} (hab : IsStraightAt pos v a b)
    (hac : IsStraightAt pos v a c) : ¬ IsStraightAt pos v b c := by
  intro hbc
  obtain ⟨k, hk⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp hab.1).2
  obtain ⟨m, hm⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp hac.1).2
  obtain ⟨j, hj⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp hbc.1).2
  simp only [zsmul_eq_mul] at hk hm hj
  have he : (2 * ((m : ℝ) - k - j) - 1) * Real.pi = 0 := by
    nlinarith [hk, hm, hj]
  have hr : 2 * ((m : ℝ) - k - j) - 1 = 0 :=
    (mul_eq_zero.mp he).resolve_right Real.pi_ne_zero
  have hi : (2 * (m - k - j) - 1 : ℤ) = 0 := by
    exact_mod_cast hr
  omega
namespace CodexW7331
lemma neg_arg (z : ℂ) (hz : z ≠ 0) :
    (-z).arg = z.arg + Real.pi ∨ (-z).arg = z.arg - Real.pi := by
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_of_im_neg hi)
  · have hr : z.re ≠ 0 := by
      intro hr
      apply hz
      exact Complex.ext hr hi
    rcases lt_or_gt_of_ne hr with hr | hr
    · exact Or.inr (Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inr ⟨hi, hr⟩))
    · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inr ⟨hi, hr⟩))
  · exact Or.inr (Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi)
lemma scale_arg_pos (z : ℂ) {r : ℝ} (hr : 0 < r) :
    (r • z).arg = z.arg := by
  simpa only [Complex.real_smul] using Complex.arg_real_mul z hr
lemma scale_arg_neg (z : ℂ) {r : ℝ} (hr : r < 0) :
    (r • z).arg = (-z).arg := by
  have hh := CodexW7331.scale_arg_pos (-z) (neg_pos.mpr hr)
  simpa only [neg_smul, smul_neg, neg_neg] using hh
lemma mod_pi {x : ℝ} (hx : x = Real.pi ∨ x = -Real.pi) :
    toIocMod Real.two_pi_pos 0 x = Real.pi := by
  apply (toIocMod_eq_iff Real.two_pi_pos).mpr
  refine ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_⟩
  rcases hx with hx | hx
  · exact ⟨0, by simp [hx]⟩
  · refine ⟨-1, ?_⟩
    simp only [hx, neg_smul, one_smul]
    ring
lemma scaled_gaps (z : ℂ) (hz : z ≠ 0) {r s : ℝ} (hrs : r * s < 0) :
    toIocMod Real.two_pi_pos 0 ((r • z).arg - (s • z).arg) = Real.pi ∧
    toIocMod Real.two_pi_pos 0 ((s • z).arg - (r • z).arg) = Real.pi := by
  have hh := CodexW7331.neg_arg z hz
  rcases mul_neg_iff.mp hrs with h | h
  · rw [CodexW7331.scale_arg_pos z h.1, CodexW7331.scale_arg_neg z h.2]
    constructor <;> apply CodexW7331.mod_pi <;> rcases hh with hh | hh
    · right; linarith
    · left; linarith
    · left; linarith
    · right; linarith
  · rw [CodexW7331.scale_arg_neg z h.1, CodexW7331.scale_arg_pos z h.2]
    constructor <;> apply CodexW7331.mod_pi <;> rcases hh with hh | hh
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
lemma coord_scale {p t x : V3} (hp : p ∈ S2) (ht : t ∈ S2)
    (hpt : p ⬝ᵥ t = 0) (hx : x ⬝ᵥ (p ⨯₃ t) = 0) :
    (⟨x ⬝ᵥ frame1 p, x ⬝ᵥ (p ⨯₃ frame1 p)⟩ : ℂ) =
      (x ⬝ᵥ t) • (⟨t ⬝ᵥ frame1 p, t ⬝ᵥ (p ⨯₃ frame1 p)⟩ : ℂ) := by
  have he := SphereGeometry.CodexW63033.expand hp ht hpt x
  rw [hx, zero_smul, add_zero] at he
  have hf := (SphereGeometry.CodexW63033.frame_good hp).2
  conv_lhs => rw [he]
  apply Complex.ext <;> simp [add_dotProduct, smul_dotProduct, hf, dot_self_cross]
lemma coord_ne {p t : V3} (hp : p ∈ S2) (ht : t ∈ S2)
    (hpt : p ⬝ᵥ t = 0) :
    (⟨t ⬝ᵥ frame1 p, t ⬝ᵥ (p ⨯₃ frame1 p)⟩ : ℂ) ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  have hf := SphereGeometry.CodexW63033.frame_good hp
  have he := SphereGeometry.CodexW63033.expand hp hf.1 hf.2 t
  have htp : t ⬝ᵥ p = 0 := by rw [dotProduct_comm, hpt]
  simp only [Complex.zero_re, Complex.zero_im] at hr hi
  rw [htp, hr, hi, zero_smul, zero_add] at he
  have ht' : t ⬝ᵥ t = 1 := ht
  simp [he] at ht'
end CodexW7331
/-- Two points of a great circle through `v` on opposite sides of `v` (along the circle) are straight at `v`. -/
theorem straight_of_opposite {α : Type*} {pos : α → V3} {v a b : α} {n : V3} (hn : n ≠ 0) (hv : pos v ∈ S2)
    (hvn : pos v ⬝ᵥ n = 0) (han : pos a ⬝ᵥ n = 0) (hbn : pos b ⬝ᵥ n = 0)
    (hab : (pos a ⬝ᵥ (n ⨯₃ pos v)) * (pos b ⬝ᵥ (n ⨯₃ pos v)) < 0) : IsStraightAt pos v a b := by
  let p := pos v
  let t := nrm (n ⨯₃ p)
  have hp : p ∈ S2 := hv
  have htn : n ⨯₃ p ≠ 0 := by
    intro hh
    change (pos a ⬝ᵥ (n ⨯₃ p)) * (pos b ⬝ᵥ (n ⨯₃ p)) < 0 at hab
    simp [hh] at hab
  have ht : t ∈ S2 := nrm_mem_S2 htn
  have hpt : p ⬝ᵥ t = 0 := by
    simp [t, nrm, dotProduct_smul, dot_cross_self]
  have hpc : p ⨯₃ (n ⨯₃ p) = n := by
    rw [cross_cross_eq_smul_sub_smul', show p ⬝ᵥ p = 1 from hp]
    have hh : p ⬝ᵥ n = 0 := hvn
    rw [dotProduct_comm n p, hh]
    simp
  have hx (x : V3) (hxn : x ⬝ᵥ n = 0) : x ⬝ᵥ (p ⨯₃ t) = 0 := by
    simp [t, nrm, map_smul, hpc, dotProduct_smul, hxn]
  have hpos : 0 < (Real.sqrt ((n ⨯₃ p) ⬝ᵥ (n ⨯₃ p)))⁻¹ := by
    apply inv_pos.mpr
    apply Real.sqrt_pos.mpr
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((n ⨯₃ p) i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp htn))
  have hab' : (pos a ⬝ᵥ t) * (pos b ⬝ᵥ t) < 0 := by
    simp only [t, nrm, dotProduct_smul, smul_eq_mul]
    have hh := mul_neg_of_pos_of_neg (mul_pos hpos hpos) hab
    nlinarith
  have ha := CodexW7331.coord_scale hp ht hpt (hx (pos a) han)
  have hb := CodexW7331.coord_scale hp ht hpt (hx (pos b) hbn)
  have hh := CodexW7331.scaled_gaps _ (CodexW7331.coord_ne hp ht hpt) hab'
  change toIocMod Real.two_pi_pos 0
      (Complex.arg ⟨pos a ⬝ᵥ frame1 p, pos a ⬝ᵥ (p ⨯₃ frame1 p)⟩ -
       Complex.arg ⟨pos b ⬝ᵥ frame1 p, pos b ⬝ᵥ (p ⨯₃ frame1 p)⟩) = Real.pi ∧
    toIocMod Real.two_pi_pos 0
      (Complex.arg ⟨pos b ⬝ᵥ frame1 p, pos b ⬝ᵥ (p ⨯₃ frame1 p)⟩ -
       Complex.arg ⟨pos a ⬝ᵥ frame1 p, pos a ⬝ᵥ (p ⨯₃ frame1 p)⟩) = Real.pi
  rw [ha, hb]
  exact hh
/-- Two different arcs of an arrangement at `v` on one great circle leave `v` on opposite sides. -/
theorem arr_opposite {N : Finset V3} {v w w' : {p // p ∈ arrPts N}}
    (hw : (arrGraph N).Adj v w) (hw' : (arrGraph N).Adj v w') (hne : w ≠ w') {n : V3} (hn : n ≠ 0)
    (hv : v.1 ⬝ᵥ n = 0) (hwn : w.1 ⬝ᵥ n = 0) (hw'n : w'.1 ⬝ᵥ n = 0) :
    (w.1 ⬝ᵥ (n ⨯₃ v.1)) * (w'.1 ⬝ᵥ (n ⨯₃ v.1)) < 0 := by
  have hvu := CodexW52400.unit v.2
  have hwu := CodexW52400.unit w.2
  have hw'u := CodexW52400.unit w'.2
  have hwa := CodexW52400.adj hw
  have hw'a := CodexW52400.adj hw'
  have hvw : v.1 ≠ w.1 := fun h => hw.ne (Subtype.ext h)
  have hvw' : v.1 ≠ w'.1 := fun h => hw'.ne (Subtype.ext h)
  have hcross := CodexW69834.cross_ne hvu hwu hvw hwa.1
  have hcross' := CodexW69834.cross_ne hvu hw'u hvw' hw'a.1
  have ht : w.1 ⬝ᵥ (n ⨯₃ v.1) ≠ 0 := by
    rw [triple_product_permutation, dotProduct_comm]
    exact CodexW69834.basis_dot hcross hn hv hwn
  have ht' : w'.1 ⬝ᵥ (n ⨯₃ v.1) ≠ 0 := by
    rw [triple_product_permutation, dotProduct_comm]
    exact CodexW69834.basis_dot hcross' hn hv hw'n
  by_contra hneg
  have hpos : 0 < (w.1 ⬝ᵥ (n ⨯₃ v.1)) * (w'.1 ⬝ᵥ (n ⨯₃ v.1)) :=
    lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm (mul_ne_zero ht ht'))
  let a := CodexW37217.A v.1 w'.1 w.1
  let b := CodexW37217.A w'.1 v.1 w.1
  have he : w.1 = a • v.1 + b • w'.1 :=
    CodexW52400.plane_rep hvu hw'u hcross' hn hv hw'n hwn
  have hd : w.1 ⬝ᵥ (n ⨯₃ v.1) = b * (w'.1 ⬝ᵥ (n ⨯₃ v.1)) := by
    conv_lhs => rw [he]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dot_cross_self,
      mul_zero, zero_add]
  rw [hd] at hpos
  have hb : 0 < b := by
    apply pos_of_mul_pos_left (b := (w'.1 ⬝ᵥ (n ⨯₃ v.1)) ^ 2)
    · nlinarith only [hpos]
    · exact sq_nonneg _
  rcases le_or_gt 0 a with ha | ha
  · have hm := CodexW52400.cone hwu ha hb.le he
    rcases hw'a.2.2 w.1 w.2 hm with hh | hh
    · exact hvw hh.symm
    · exact hne (Subtype.ext hh)
  · have he' : w'.1 = (-a / b) • v.1 + (1 / b) • w.1 := by
      ext i
      have hh := congrFun he i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
      field_simp
      nlinarith
    have hm := CodexW52400.cone hw'u
      (div_nonneg (by linarith) hb.le) (div_nonneg zero_le_one hb.le) he'
    rcases hwa.2.2 w'.1 w'.2 hm with hh | hh
    · exact hvw' hh.symm
    · exact hne (Subtype.ext hh.symm)
/-- Two different arcs of an arrangement at `v` on one great circle leave `v` in opposite directions. -/
theorem arr_straight {N : Finset V3} {v w w' : {p // p ∈ arrPts N}}
    (hw : (arrGraph N).Adj v w) (hw' : (arrGraph N).Adj v w') (hne : w ≠ w') {n : V3} (hn : n ≠ 0)
    (hv : v.1 ⬝ᵥ n = 0) (hwn : w.1 ⬝ᵥ n = 0) (hw'n : w'.1 ⬝ᵥ n = 0) :
    IsStraightAt (Subtype.val : {p // p ∈ arrPts N} → V3) v w w' :=
  straight_of_opposite hn (SphereGeometry.CodexW52400.unit v.2) hv hwn hw'n
    (arr_opposite hw hw' hne hn hv hwn hw'n)
theorem car_spec {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q) :
    Carries faces edges X (car faces edges X p.1 q.1) p.1 q.1 ∧ IsGood faces edges X (car faces edges X p.1 q.1) := by
  classical
  obtain ⟨e, he, hc, hg⟩ := exists_carrier hP hX hpq
  have h : ∃ e, Carries faces edges X e p.1 q.1 ∧ IsGood faces edges X e :=
    ⟨e, ⟨he, hc⟩, ⟨he, hg⟩⟩
  simp only [car, dif_pos h]
  exact Classical.choose_spec h
/-- An arc of the arrangement has one carrier at most. -/
theorem carries_unique {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}} (hpq : (arrGraph (normals2 X edges)).Adj p q)
    {e e' : E3 × E3} (he : Carries faces edges X e p.1 q.1) (he' : Carries faces edges X e' p.1 q.1) : e = e' := by
  have hp : p.1 ∈ S2 := CodexW52400.unit p.2
  have hq : q.1 ∈ S2 := CodexW52400.unit q.2
  have hanti := (CodexW52400.adj hpq).1
  have hne : p.1 ≠ q.1 := fun h => hpq.ne (Subtype.ext h)
  have hUeq := (CodexW74780.arc_path_facts hp hq hanti hne).2
  let x := CodexW79356.path p.1 q.1 (1 / 2)
  have hx : x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1 := by
    change x ∈ {x | x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1}
    rw [hUeq]
    exact ⟨1 / 2, by constructor <;> norm_num, rfl⟩
  have hh := he.2 x hx.1 hx.2.1 hx.2.2
  have hh' := he'.2 x hx.1 hx.2.1 hx.2.2
  have hd := CodexW74780.hit_edge_data hP hX hpq hx.1 hx.2.1 hx.2.2 he.1 hh
  by_contra h
  have hend := (hP.2.2.2.1 e he.1 e' he'.1 h _ ⟨hh, hh'⟩).1
  exact hend.elim hd.1 hd.2.1
theorem car_symm {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q) :
    car faces edges X p.1 q.1 = car faces edges X q.1 p.1 := by
  have harr : (arrGraph (normals2 X edges)).Adj p q := by
    rcases hpq with ⟨_, h | h⟩
    · exact h.1
    · exact h.1.symm
  have hrev := (car_spec hP hX hpq.symm).1
  apply carries_unique hP hX harr (car_spec hP hX hpq).1
  refine ⟨hrev.1, ?_⟩
  intro x hx hxp hxq
  rw [sarc_comm p.1 q.1] at hx
  exact hrev.2 x hx hxq hxp
/-- A separating arc lies on the great circle of the plane through `X` and its carrier. -/
theorem car_dot {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q) :
    enormal X (car faces edges X p.1 q.1) ≠ 0 ∧ p.1 ⬝ᵥ enormal X (car faces edges X p.1 q.1) = 0 ∧
      q.1 ⬝ᵥ enormal X (car faces edges X p.1 q.1) = 0 := by
  classical
  have hadj := (CodexW89657.sep_adj_iff.mp hpq).1
  have hp : p.1 ∈ S2 := CodexW52400.unit p.2
  have hq : q.1 ∈ S2 := CodexW52400.unit q.2
  have hanti := (CodexW52400.adj hadj).1
  have hne : p.1 ≠ q.1 := fun h => hadj.ne (Subtype.ext h)
  have hUeq := (CodexW74780.arc_path_facts hp hq hanti hne).2
  let x := CodexW79356.path p.1 q.1 (1 / 2)
  have hx : x ∈ sarc p.1 q.1 ∧ x ≠ p.1 ∧ x ≠ q.1 := by
    change x ∈ {z | z ∈ sarc p.1 q.1 ∧ z ≠ p.1 ∧ z ≠ q.1}
    rw [hUeq]
    exact ⟨1 / 2, by constructor <;> norm_num, rfl⟩
  have hc := (car_spec hP hX hpq).1
  have hh := hc.2 x hx.1 hx.2.1 hx.2.2
  have hn := (CodexW74780.hit_edge_data hP hX hadj hx.1 hx.2.1 hx.2.2 hc.1 hh).2.2
  have horth := CodexW74780.seg_orth (hit_spec hP hX hx.1.1).1.ne' hh
  have hall := CodexW74780.plane_on_arc (normals2_ne_zero X edges) hadj
    hx.1 hx.2.1 hx.2.2 (CodexW74780.normal_mem hc.1 hn) horth
  refine ⟨hn, hall p.1 ?_, hall q.1 ?_⟩
  · exact ⟨hp, 0, by norm_num, 1, by norm_num, by simp⟩
  · exact ⟨hq, 1, by norm_num, 1, by norm_num, by simp⟩
/-- Two different separating arcs at a vertex with the same carrier leave it in opposite directions. -/
theorem straight_of_same_car {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {v w w' : SepV (normals2 X edges) (label faces edges X)}
    (hw : (sepG (normals2 X edges) (label faces edges X)).Adj v w)
    (hw' : (sepG (normals2 X edges) (label faces edges X)).Adj v w') (hne : w ≠ w')
    (hc : car faces edges X v.1.1 w.1.1 = car faces edges X v.1.1 w'.1.1) :
    IsStraightAt (sepPos (normals2 X edges) (label faces edges X)) v w w' := by
  change (sepGraph (normals2 X edges) (label faces edges X)).Adj v.1 w.1 at hw
  change (sepGraph (normals2 X edges) (label faces edges X)).Adj v.1 w'.1 at hw'
  have hd := car_dot hP hX hw
  have hd' := car_dot hP hX hw'
  rw [← hc] at hd'
  have ha : (arrGraph (normals2 X edges)).Adj v.1 w.1 := by
    rcases hw with ⟨_, h | h⟩
    · exact h.1
    · exact h.1.symm
  have ha' : (arrGraph (normals2 X edges)).Adj v.1 w'.1 := by
    rcases hw' with ⟨_, h | h⟩
    · exact h.1
    · exact h.1.symm
  have hne' : w.1 ≠ w'.1 := fun h => hne (Subtype.ext h)
  exact arr_straight ha ha' hne' hd.1 hd.2.1 hd.2.2 hd'.2.2
/-- At a vertex, at most two separating arcs have the same carrier. -/
theorem card_same_car_le_two {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    (v : SepV (normals2 X edges) (label faces edges X)) (f : E3 × E3) :
    {w | (sepG (normals2 X edges) (label faces edges X)).Adj v w ∧
      car faces edges X v.1.1 w.1.1 = f}.ncard ≤ 2 := by
  classical
  by_contra h
  have hlt := Nat.lt_of_not_ge h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (Set.toFinite _)).mp hlt
  exact not_straight_three
    (straight_of_same_car hP hX ha.1 hb.1 hab (ha.2.trans hb.2.symm))
    (straight_of_same_car hP hX ha.1 hc.1 hac (ha.2.trans hc.2.symm))
    (straight_of_same_car hP hX hb.1 hc.1 hbc (hb.2.trans hc.2.symm))
theorem isClosed_edgeUnion (edges : Finset (E3 × E3)) : IsClosed (edgeUnion edges) := by
  exact (edges.isCompact_biUnion fun e _ => CodexW74780.compact_edge e).isClosed
theorem edge_ball {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} (hP : IsPolyhedralSurface faces edges)
    {g : E3 × E3} (hg : g ∈ edges) {P : E3} (hPg : P ∈ edgeSeg g) (h1 : P ≠ g.1) (h2 : P ≠ g.2) :
    ∃ ρ > 0, ∀ Z : E3, dist Z P < ρ → Z ∈ edgeUnion edges → Z ∈ edgeSeg g := by
  classical
  let K : Set E3 := ⋃ f ∈ edges.erase g, edgeSeg f
  have hK : IsClosed K :=
    ((edges.erase g).isCompact_biUnion fun f _ => CodexW74780.compact_edge f).isClosed
  have hPK : P ∈ Kᶜ := by
    intro h
    obtain ⟨f, hf, hPf⟩ := mem_iUnion₂.mp h
    have hfg := Finset.mem_erase.mp hf
    exact ((hP.2.2.2.1 g hg f hfg.2 hfg.1.symm P ⟨hPg, hPf⟩).1).elim h1 h2
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl P hPK
  refine ⟨ρ, hρ, ?_⟩
  intro Z hZ hZE
  obtain ⟨f, hf, hZf⟩ := mem_iUnion₂.mp hZE
  by_cases hfg : f = g
  · simpa only [hfg] using hZf
  · exact False.elim (hball (Metric.mem_ball.mpr hZ)
      (mem_iUnion₂.mpr ⟨f, Finset.mem_erase.mpr ⟨hfg, hf⟩, hZf⟩))
theorem face_fill {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} (hP : IsPolyhedralSurface faces edges)
    {F : Set E3} (hF : F ∈ faces) :
    ∃ n : E3, n ≠ 0 ∧ ∃ c : ℝ, (∀ p ∈ F, ⟪n, p⟫ = c) ∧
      ∀ K : Set E3, IsPreconnected K → (∀ q ∈ K, ⟪n, q⟫ = c) → (∀ q ∈ K, q ∉ edgeUnion edges) →
        (K ∩ F).Nonempty → K ⊆ F := by
  classical
  obtain ⟨hFc, n, hn, c, hplane, hlocal⟩ := hP.1 F hF
  refine ⟨n, hn, c, hplane, ?_⟩
  intro K hK hplaneK hoff hmeet
  by_contra hsub
  obtain ⟨q, hqK, hqF⟩ := Set.not_subset.mp hsub
  have hcover : K ⊆ F ∪ closure (K \ F) := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · exact Or.inr (subset_closure ⟨hx, hxF⟩)
  obtain ⟨p, hpK, hpF, hpcl⟩ :=
    (isPreconnected_closed_iff.mp hK) F (closure (K \ F))
      hFc.isClosed isClosed_closure hcover hmeet
      ⟨q, hqK, subset_closure ⟨hqK, hqF⟩⟩
  obtain ⟨ε, hε, hball⟩ := hlocal p hpF (hoff p hpK)
  obtain ⟨y, hy, hyε⟩ := Metric.mem_closure_iff.mp hpcl ε hε
  exact hy.2 (hball y (hplaneK y hy.1) (by simpa [dist_comm] using hyε))
namespace CodexW31265
theorem side_convex (P p u : E3) (hp : 0 ≤ ⟪p - P, u⟫) :
    Convex ℝ (insert p {q : E3 | 0 < ⟪q - P, u⟫}) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  have he : ⟪a • x + b • y - P, u⟫ =
      a * ⟪x - P, u⟫ + b * ⟪y - P, u⟫ := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    nlinarith [congrArg (fun t : ℝ => t * ⟪P, u⟫) hab]
  change x = p ∨ 0 < ⟪x - P, u⟫ at hx
  change y = p ∨ 0 < ⟪y - P, u⟫ at hy
  change a • x + b • y = p ∨ 0 < ⟪a • x + b • y - P, u⟫
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · left
      rw [← add_smul, hab, one_smul]
    · right
      rw [he]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hp) (mul_pos hb hy)
  · rcases hy with rfl | hy
    · right
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb.le hp)
    · right
      rw [he]
      exact add_pos (mul_pos ha hx) (mul_pos hb hy)
theorem orthogonal (n w : E3) (hn : n ≠ 0) (hw : w ≠ 0) (hnw : ⟪n, w⟫ = 0) :
    ∃ u : E3, u ≠ 0 ∧ ⟪n, u⟫ = 0 ∧ ⟪u, w⟫ = 0 := by
  let u : E3 := vec (WithLp.ofLp n ⨯₃ WithLp.ofLp w)
  have hn' : WithLp.ofLp n ≠ 0 := by
    intro h
    apply hn
    simpa using congrArg (WithLp.toLp 2) h
  have hw' : WithLp.ofLp w ≠ 0 := by
    intro h
    apply hw
    simpa using congrArg (WithLp.toLp 2) h
  have hnw' : WithLp.ofLp n ⬝ᵥ WithLp.ofLp w = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hnw
  have hu : u ≠ 0 := by
    intro h
    have hz : WithLp.ofLp n ⨯₃ WithLp.ofLp w = 0 := by
      simpa [u, vec] using congrArg WithLp.ofLp h
    have he := cross_dot_cross (WithLp.ofLp n) (WithLp.ofLp w)
      (WithLp.ofLp n) (WithLp.ofLp w)
    rw [hz, zero_dotProduct, hnw', zero_mul, sub_zero] at he
    exact (ne_of_gt (mul_pos (SphereGeometry.CodexW69834.self_pos hn') (SphereGeometry.CodexW69834.self_pos hw'))) he.symm
  refine ⟨u, hu, ?_, ?_⟩
  · simpa [u, vec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      dot_self_cross (WithLp.ofLp n) (WithLp.ofLp w)
  · rw [real_inner_comm]
    simpa [u, vec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      dot_cross_self (WithLp.ofLp n) (WithLp.ofLp w)
end CodexW31265
theorem face_half_disk {edges : Finset (E3 × E3)} {F : Set E3} {g : E3 × E3} {P n : E3} (hn : n ≠ 0) {c : ℝ}
    (hFn : ∀ p ∈ F, ⟪n, p⟫ = c)
    (hfill : ∀ K : Set E3, IsPreconnected K → (∀ q ∈ K, ⟪n, q⟫ = c) → (∀ q ∈ K, q ∉ edgeUnion edges) →
        (K ∩ F).Nonempty → K ⊆ F)
    (hcl : P ∈ closure (F \ edgeUnion edges)) (hFc : IsClosed F) (hEc : IsClosed (edgeUnion edges))
    {ρ : ℝ} (hρ : 0 < ρ) (hball : ∀ Z : E3, dist Z P < ρ → Z ∈ edgeUnion edges → Z ∈ edgeSeg g)
    {w : E3} (hw : w ≠ 0) (hnw : ⟪n, w⟫ = 0)
    (hline : ∀ Z ∈ edgeSeg g, ⟪n, Z⟫ = c → dist Z P < ρ → ∃ s : ℝ, Z = P + s • w) :
    ∃ u : E3, u ≠ 0 ∧ ⟪n, u⟫ = 0 ∧ ⟪u, w⟫ = 0 ∧
      ∀ q : E3, ⟪n, q⟫ = c → dist q P < ρ → 0 < ⟪q - P, u⟫ → q ∈ F := by
  obtain ⟨p, hp, hpρ⟩ := Metric.mem_closure_iff.mp hcl ρ hρ
  have hpρ' : dist p P < ρ := by simpa [dist_comm] using hpρ
  obtain ⟨v, hv, hnv, hvw⟩ := CodexW31265.orthogonal n w hn hw hnw
  obtain ⟨u, hu, hnu, huw, hpu⟩ :
      ∃ u : E3, u ≠ 0 ∧ ⟪n, u⟫ = 0 ∧ ⟪u, w⟫ = 0 ∧ 0 ≤ ⟪p - P, u⟫ := by
    by_cases h : 0 ≤ ⟪p - P, v⟫
    · exact ⟨v, hv, hnv, hvw, h⟩
    · refine ⟨-v, neg_ne_zero.mpr hv, ?_, ?_, ?_⟩
      · simp [hnv]
      · simp [hvw]
      · simp only [inner_neg_right]
        linarith
  refine ⟨u, hu, hnu, huw, ?_⟩
  let K : Set E3 := {q | ⟪n, q⟫ = c} ∩ Metric.ball P ρ ∩
    insert p {q : E3 | 0 < ⟪q - P, u⟫}
  have hplane : Convex ℝ {q : E3 | ⟪n, q⟫ = c} := by
    intro x hx y hy a b ha hb hab
    change ⟪n, a • x + b • y⟫ = c
    change ⟪n, x⟫ = c at hx
    change ⟪n, y⟫ = c at hy
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
    rw [← add_mul, hab, one_mul]
  have hK : Convex ℝ K :=
    (hplane.inter (convex_ball P ρ)).inter (CodexW31265.side_convex P p u hpu)
  have hKF : K ⊆ F := by
    apply hfill K hK.isPreconnected
    · intro q hq
      exact hq.1.1
    · intro q hq hqE
      rcases hq.2 with hqp | hqu
      · exact hp.2 (hqp ▸ hqE)
      · obtain ⟨s, hs⟩ := hline q (hball q hq.1.2 hqE) hq.1.1 hq.1.2
        have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
        have hz : ⟪q - P, u⟫ = 0 := by
          rw [hs, add_sub_cancel_left, real_inner_smul_left, hwu, mul_zero]
        exact (ne_of_gt hqu) hz
    · exact ⟨p, ⟨⟨hFn p hp.1, hpρ'⟩, Or.inl rfl⟩, hp.1⟩
  intro q hqn hqρ hqu
  exact hKF ⟨⟨hqn, hqρ⟩, Or.inr hqu⟩
theorem half_disk_closure {F : Set E3} (hFc : IsClosed F) {P n u w : E3} {c ρ : ℝ} (hρ : 0 < ρ)
    (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0) (huw : ⟪u, w⟫ = 0) (hnw : ⟪n, w⟫ = 0) (hPn : ⟪n, P⟫ = c)
    (hH : ∀ q : E3, ⟪n, q⟫ = c → dist q P < ρ → 0 < ⟪q - P, u⟫ → q ∈ F) {s : ℝ} (hs : ‖s • w‖ < ρ) :
    P + s • w ∈ F := by
  have hc : ContinuousAt (fun t : ℝ => P + s • w + t • u) 0 := by
    fun_prop
  have hd : ContinuousAt (fun t : ℝ => dist (P + s • w + t • u) P) 0 := by
    fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), dist (P + s • w + t • u) P < ρ :=
    hd.eventually_lt continuousAt_const (by simpa [dist_eq_norm] using hs)
  apply hFc.mem_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hp] with t ht htp
  apply hH (P + s • w + t • u)
  · simp [inner_add_right, inner_smul_right, hPn, hnw, hnu]
  · exact ht
  · have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
    have heq : P + s • w + t • u - P = s • w + t • u := by abel
    rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hwu,
      mul_zero, zero_add]
    exact mul_pos htp (real_inner_self_pos.mpr hu)
namespace CodexW87905
lemma coef_add (A B x y : V3) :
    CodexW74780.coef A B (x + y) = CodexW74780.coef A B x + CodexW74780.coef A B y := by
  simp [CodexW74780.coef, map_add, LinearMap.add_apply, add_dotProduct, add_div]
lemma coef_neg (A B x : V3) :
    CodexW74780.coef A B (-x) = -CodexW74780.coef A B x := by
  simp only [CodexW74780.coef, map_neg, LinearMap.neg_apply, neg_dotProduct, neg_div]
lemma nearby {v d n : V3} (hv : v ∈ S2) (hvn : v ⬝ᵥ n = 0)
    (hdn : d ⬝ᵥ n = 0) (hdv : d ⨯₃ v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ v + t • d ≠ 0 ∧ nrm (v + t • d) ∈ S2 ∧
      nrm (v + t • d) ⬝ᵥ n = 0 ∧ nrm (v + t • d) ≠ v ∧
      dist (nrm (v + t • d)) v < ε := by
  have hv0 := CodexW16071.norm_ne hv
  have hc : ContinuousAt (fun t : ℝ => nrm (v + t • d)) 0 := by
    exact ContinuousAt.comp (f := fun t : ℝ => v + t • d) (x := 0)
      (CodexW27112.cont_nrm (by simpa using hv0)) (by fun_prop)
  have he : ∀ᶠ t : ℝ in 𝓝 0, dist (nrm (v + t • d)) v < ε := by
    have hh : ∀ᶠ t : ℝ in 𝓝 0,
        dist (nrm (v + t • d)) (nrm (v + (0 : ℝ) • d)) < ε :=
      hc (Metric.ball_mem_nhds _ hε)
    simpa only [zero_smul, add_zero, CodexW16071.norm_eq hv, Metric.mem_ball] using hh
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hclose⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hcross : (v + t • d) ⨯₃ v = t • (d ⨯₃ v) := by
    simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self]
  have hw : v + t • d ≠ 0 := by
    intro hh
    rw [hh, map_zero] at hcross
    exact (smul_ne_zero ht.ne' hdv) hcross.symm
  have hs : 0 < (Real.sqrt ((v + t • d) ⬝ᵥ (v + t • d)))⁻¹ := by
    exact inv_pos.mpr (Real.sqrt_pos.mpr (CodexW27112.dot_pos hw))
  refine ⟨t, ht, hw, nrm_mem_S2 hw, ?_, ?_, hclose⟩
  · simp [nrm, smul_dotProduct, add_dotProduct, hvn, hdn]
  · intro hh
    have hh' := congrArg (fun z : V3 => z ⨯₃ v) hh
    simp only [nrm, map_smul, LinearMap.smul_apply, hcross, cross_self, smul_smul] at hh'
    exact (smul_ne_zero (mul_pos hs ht).ne' hdv) hh'
lemma coef_pos {A B v : V3} (hn : A ⨯₃ B ≠ 0) (hv : v ∈ S2)
    (hvn : v ⬝ᵥ (A ⨯₃ B) = 0) {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ x ∈ S2, x ⬝ᵥ (A ⨯₃ B) = 0 → x ≠ v → dist x v < ε →
      0 ≤ CodexW74780.coef A B x) : 0 < CodexW74780.coef A B v := by
  let r := CodexW74780.coef A B v
  let s := CodexW74780.coef B A v
  have hrA : CodexW74780.coef A B A = 1 := by
    simpa using CodexW74780.coef_vals hn 1 0
  have hrB : CodexW74780.coef A B B = 0 := by
    simpa using CodexW74780.coef_vals hn 0 1
  have hrep : v = r • A + s • B := CodexW74780.coef_repr hn hvn
  by_contra h
  have hr : r ≤ 0 := le_of_not_gt h
  by_cases hs : s = 0
  · have hr0 : r ≠ 0 := by
      intro hz
      exact CodexW16071.norm_ne hv (by simpa [hz, hs] using hrep)
    have hdv : (-B) ⨯₃ v ≠ 0 := by
      rw [hrep, hs]
      simp only [zero_smul, add_zero, map_smul, map_neg, LinearMap.neg_apply]
      exact smul_ne_zero hr0 (neg_ne_zero.mpr (by
        rw [← cross_anticomm A B]
        exact neg_ne_zero.mpr hn))
    obtain ⟨t, ht, hw, hu, hun, huv, hdist⟩ :=
      nearby hv hvn (by simp [neg_dotProduct, dot_cross_self]) hdv hε
    have hnon := hh _ hu hun huv hdist
    have hscale : 0 < (Real.sqrt ((v + t • (-B)) ⬝ᵥ (v + t • (-B))))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (CodexW27112.dot_pos hw))
    have heq : CodexW74780.coef A B (nrm (v + t • (-B))) =
        (Real.sqrt ((v + t • (-B)) ⬝ᵥ (v + t • (-B))))⁻¹ * r := by
      simp only [nrm, CodexW74780.coef_smul, coef_add, coef_neg, hrB,
        neg_zero, mul_zero, add_zero]
      rfl
    rw [heq] at hnon
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hscale (lt_of_le_of_ne hr hr0))) hnon
  · have hdv : (-A) ⨯₃ v ≠ 0 := by
      rw [hrep]
      simp only [map_add, map_smul, map_neg, LinearMap.neg_apply, cross_self,
        neg_zero, smul_zero, zero_add]
      exact smul_ne_zero hs (neg_ne_zero.mpr hn)
    obtain ⟨t, ht, hw, hu, hun, huv, hdist⟩ :=
      nearby hv hvn (by simp [neg_dotProduct, dot_self_cross]) hdv hε
    have hnon := hh _ hu hun huv hdist
    have hscale : 0 < (Real.sqrt ((v + t • (-A)) ⬝ᵥ (v + t • (-A))))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (CodexW27112.dot_pos hw))
    have heq : CodexW74780.coef A B (nrm (v + t • (-A))) =
        (Real.sqrt ((v + t • (-A)) ⬝ᵥ (v + t • (-A))))⁻¹ * (r - t) := by
      simp only [nrm, CodexW74780.coef_smul, coef_add, coef_neg, hrA,
        mul_neg, mul_one, sub_eq_add_neg]
      rfl
    rw [heq] at hnon
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hscale (by linarith : r - t < 0))) hnon
end CodexW87905
theorem junction_point {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {g : E3 × E3} (hg : g ∈ edges) (hn : enormal X g ≠ 0) {v : V3} (hv : v ∈ S2) (hvn : v ⬝ᵥ enormal X g = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hcar : ∀ x ∈ S2, x ⬝ᵥ enormal X g = 0 → x ≠ v → dist x v < ε → hit (surface faces) X x ∈ edgeSeg g) :
    ∃ τ : ℝ, 0 < τ ∧ X + τ • vec v ∈ edgeSeg g ∧ X + τ • vec v ≠ g.1 ∧ X + τ • vec v ≠ g.2 ∧
      ∀ η > 0, ∃ δ > 0, ∀ x ∈ S2, x ⬝ᵥ enormal X g = 0 → x ≠ v → dist x v < δ →
        |tHit (surface faces) X x - τ| < η := by
  let A := WithLp.ofLp (g.1 - X)
  let B := WithLp.ofLp (g.2 - X)
  have hn' : B ⨯₃ A ≠ 0 := by
    rw [← cross_anticomm A B]
    exact neg_ne_zero.mpr hn
  have hnon (x : V3) (hx : x ∈ S2) (hxn : x ⬝ᵥ enormal X g = 0)
      (hxv : x ≠ v) (hxd : dist x v < ε) :
      0 ≤ CodexW74780.coef A B x ∧ 0 ≤ CodexW74780.coef B A x := by
    have ht := (hit_spec hP hX hx).1
    obtain ⟨a, b, ha, hb, hab, heq, hlin⟩ := CodexW74780.seg_ray (hcar x hx hxn hxv hxd)
    have hr := congrArg (CodexW74780.coef A B) hlin
    have hs := congrArg (CodexW74780.coef B A) hlin
    rw [CodexW74780.coef_smul, CodexW74780.coef_vals hn] at hr
    rw [CodexW74780.coef_smul, add_comm, CodexW74780.coef_vals hn'] at hs
    constructor <;> nlinarith
  have hr : 0 < CodexW74780.coef A B v :=
    CodexW87905.coef_pos hn hv hvn hε (fun x hx hxn hxv hxd => (hnon x hx hxn hxv hxd).1)
  have hs : 0 < CodexW74780.coef B A v := by
    refine CodexW87905.coef_pos hn' hv ?_ hε ?_
    · rw [← cross_anticomm A B, dotProduct_neg, neg_eq_zero]
      exact hvn
    · intro x hx hxn hxv hxd
      apply (hnon x hx ?_ hxv hxd).2
      change x ⬝ᵥ (A ⨯₃ B) = 0
      simpa only [← cross_anticomm A B, dotProduct_neg, neg_eq_zero] using hxn
  let τ := (CodexW74780.coef A B v + CodexW74780.coef B A v)⁻¹
  have hτ : 0 < τ := inv_pos.mpr (add_pos hr hs)
  have hweights : τ * CodexW74780.coef A B v + τ * CodexW74780.coef B A v = 1 := by
    rw [← mul_add]
    exact inv_mul_cancel₀ (add_pos hr hs).ne'
  have hrep : vec v = CodexW74780.coef A B v • (g.1 - X) +
      CodexW74780.coef B A v • (g.2 - X) := by
    have hh := congrArg (WithLp.toLp 2) (CodexW74780.coef_repr hn hvn)
    simpa only [vec, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_ofLp] using hh
  have hmem : X + τ • vec v ∈ edgeSeg g := by
    refine ⟨τ * CodexW74780.coef A B v, τ * CodexW74780.coef B A v,
      (mul_pos hτ hr).le, (mul_pos hτ hs).le, hweights, ?_⟩
    rw [hrep]
    calc
      _ = (τ * CodexW74780.coef A B v + τ * CodexW74780.coef B A v) • X +
          τ • (CodexW74780.coef A B v • (g.1 - X) + CodexW74780.coef B A v • (g.2 - X)) := by module
      _ = _ := by rw [hweights, one_smul]
  have h1 : X + τ • vec v ≠ g.1 := by
    intro he
    have hh : τ • v = A := by
      have hh := congrArg (fun p : E3 => WithLp.ofLp (p - X)) he
      simpa [vec, A] using hh
    have hh' := congrArg (CodexW74780.coef B A) hh
    have hz : CodexW74780.coef B A A = 0 := by
      simpa using CodexW74780.coef_vals hn' 0 1
    rw [CodexW74780.coef_smul, hz] at hh'
    exact (mul_pos hτ hs).ne' hh'
  have h2 : X + τ • vec v ≠ g.2 := by
    intro he
    have hh : τ • v = B := by
      have hh := congrArg (fun p : E3 => WithLp.ofLp (p - X)) he
      simpa [vec, B] using hh
    have hh' := congrArg (CodexW74780.coef A B) hh
    have hz : CodexW74780.coef A B B = 0 := by
      simpa only [zero_smul, one_smul, zero_add] using CodexW74780.coef_vals (A := A) (B := B) hn 0 1
    rw [CodexW74780.coef_smul, hz] at hh'
    exact (mul_pos hτ hr).ne' hh'
  refine ⟨τ, hτ, hmem, h1, h2, ?_⟩
  obtain ⟨f, hcf, hfv, hf⟩ := CodexW74780.near_edge hτ hmem h1 h2 hn
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hf
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcf η hη
  refine ⟨min ε (min ρ δ), lt_min hε (lt_min hρ hδ), ?_⟩
  intro x hx hxn hxv hdist
  have hxε : dist x v < ε := lt_of_lt_of_le hdist (min_le_left _ _)
  have hxρ : dist x v < ρ := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hxδ : dist x v < δ := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
  have heq : tHit (surface faces) X x = f x :=
    CodexW74780.ray_unique hn (hcar x hx hxn hxv hxε) ((hball hxρ).2 hxn)
  rw [heq, ← hfv]
  simpa only [Real.dist_eq] using hclose hxδ
theorem junction_front {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {n' v : V3} (hv : v ∈ S2) (hvn : v ⬝ᵥ n' = 0) {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ')
    (hlim : ∀ η > 0, ∃ δ > 0, ∀ x ∈ S2, x ⬝ᵥ n' = 0 → x ≠ v → dist x v < δ →
      |tHit (surface faces) X x - τ'| < η) :
    ∃ δ > 0, ∀ Z : E3, WithLp.ofLp (Z - X) ⬝ᵥ n' = 0 → dist Z (X + τ • vec v) < δ →
      WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 → Z ∉ surface faces := by
  let P : E3 := X + τ • vec v
  let y : E3 → V3 := fun Z => WithLp.ofLp (Z - X)
  let r : E3 → ℝ := fun Z => Real.sqrt (y Z ⬝ᵥ y Z)
  have hy : Continuous y := by
    dsimp [y]
    fun_prop
  have hr : Continuous r := (hy.dotProduct hy).sqrt
  have hyP : y P = τ • v := by
    simp [y, P, vec]
  have hvv : v ⬝ᵥ v = 1 := hv
  have hrP : r P = τ := by
    simp [r, hyP, smul_dotProduct, dotProduct_smul, hvv,
      smul_eq_mul, Real.sqrt_mul_self hτ.le]
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hvv
  have hyP0 : y P ≠ 0 := by
    rw [hyP]
    exact smul_ne_zero hτ.ne' hv0
  have hdirP : nrm (y P) = v := by
    change (r P)⁻¹ • y P = v
    rw [hrP, hyP, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  have hdir : ContinuousAt (fun Z => nrm (y Z)) P :=
    (SphereGeometry.CodexW69834.continuous_nrm hyP0).comp hy.continuousAt
  let η : ℝ := (τ' - τ) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨ε, hε, hεlim⟩ := hlim η hη
  have hdnear : ∀ᶠ Z in 𝓝 P, dist (nrm (y Z)) v < ε := by
    apply (hdir.dist continuousAt_const).eventually_lt continuousAt_const
    simpa [hdirP] using hε
  have hrnear : ∀ᶠ Z in 𝓝 P, r Z < τ + η := by
    apply hr.continuousAt.eventually_lt continuousAt_const
    rw [hrP]
    linarith
  obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff.mp (hdnear.and hrnear)
  refine ⟨δ, hδ, ?_⟩
  intro Z hZn hZdist hZcross
  have hyZ0 : y Z ≠ 0 := by
    intro hz
    exact hZcross (by change y Z ⨯₃ v = 0; rw [hz]; simp)
  have hrZ : 0 < r Z :=
    Real.sqrt_pos.mpr (SphereGeometry.CodexW69834.self_pos hyZ0)
  have hrepr : r Z • nrm (y Z) = y Z := by
    change r Z • ((r Z)⁻¹ • y Z) = y Z
    rw [smul_smul, mul_inv_cancel₀ hrZ.ne', one_smul]
  have hdirne : nrm (y Z) ≠ v := by
    intro heq
    apply hZcross
    change y Z ⨯₃ v = 0
    rw [← hrepr, heq]
    simp
  have hdirn : nrm (y Z) ⬝ᵥ n' = 0 := by
    change (r Z)⁻¹ • y Z ⬝ᵥ n' = 0
    rw [smul_dotProduct]
    change (r Z)⁻¹ • (WithLp.ofLp (Z - X) ⬝ᵥ n') = 0
    rw [hZn, smul_zero]
  have hnear := hδnear hZdist
  have htime := hεlim (nrm (y Z)) (nrm_mem_S2 hyZ0) hdirn hdirne hnear.1
  have hbefore : r Z < tHit (surface faces) X (nrm (y Z)) := by
    have ht := (abs_lt.mp htime).1
    have hb := hnear.2
    dsimp [η] at ht hb
    linarith
  have hZeq : X + r Z • vec (nrm (y Z)) = Z := by
    have he := congrArg (WithLp.toLp 2) hrepr
    have he' : r Z • vec (nrm (y Z)) = Z - X := by
      simpa [vec, y] using he
    rw [he']
    abel
  simpa only [hZeq] using
    (hit_spec hP hX (nrm_mem_S2 hyZ0)).2.2 (r Z) hrZ.le hbefore
theorem junction_side {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {g : E3 × E3} (hn : enormal X g ≠ 0) {v : V3} (hv : v ∈ S2) (hvn : v ⬝ᵥ enormal X g = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hcar : ∀ x ∈ S2, x ⬝ᵥ enormal X g = 0 → x ≠ v → dist x v < ε → hit (surface faces) X x ∈ edgeSeg g)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ Z : E3, WithLp.ofLp (Z - X) ⬝ᵥ enormal X g = 0 → dist Z (X + τ • vec v) < δ →
      WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 →
      CodexW74780.coef (WithLp.ofLp (g.1 - X)) (WithLp.ofLp (g.2 - X)) (WithLp.ofLp (Z - X)) +
        CodexW74780.coef (WithLp.ofLp (g.2 - X)) (WithLp.ofLp (g.1 - X)) (WithLp.ofLp (Z - X)) < 1 →
      Z ∉ surface faces := by
  have hv0 : v ≠ 0 := by
    intro hz
    simpa [S2, hz] using hv
  have hbase : WithLp.ofLp (X + τ • vec v - X) = τ • v := by
    simp [vec]
  have hbase0 : WithLp.ofLp (X + τ • vec v - X) ≠ 0 := by
    rw [hbase]
    exact smul_ne_zero hτ.ne' hv0
  have hnorm : nrm (WithLp.ofLp (X + τ • vec v - X)) = v := by
    rw [hbase, CodexW18681.nrm_scale _ hτ, CodexW37217.unit_nrm hv]
  have hc : ContinuousAt (fun Z : E3 => nrm (WithLp.ofLp (Z - X)))
      (X + τ • vec v) := by
    have hc0 : Continuous (fun Z : E3 => WithLp.ofLp (Z - X)) := by fun_prop
    exact ContinuousAt.comp (f := fun Z : E3 => WithLp.ofLp (Z - X))
      (x := X + τ • vec v) (CodexW18681.nrm_cont hbase0) hc0.continuousAt
  have hnear : ∀ᶠ Z : E3 in 𝓝 (X + τ • vec v),
      dist (nrm (WithLp.ofLp (Z - X))) v < ε := by
    have hc' : Filter.Tendsto (fun Z : E3 => nrm (WithLp.ofLp (Z - X)))
        (𝓝 (X + τ • vec v)) (𝓝 v) := by
      simpa only [ContinuousAt, hnorm] using hc
    exact hc' (Metric.ball_mem_nhds v hε)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro Z hplane hdist hcross hcoef
  have hz0 : WithLp.ofLp (Z - X) ≠ 0 := by
    intro hz
    apply hcross
    simp [hz]
  let x := nrm (WithLp.ofLp (Z - X))
  let s := Real.sqrt (WithLp.ofLp (Z - X) ⬝ᵥ WithLp.ofLp (Z - X))
  have hs : 0 < s := Real.sqrt_pos.mpr (CodexW69834.self_pos hz0)
  have hrep : s • x = WithLp.ofLp (Z - X) := by
    change s • (s⁻¹ • WithLp.ofLp (Z - X)) = _
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hxS : x ∈ S2 := nrm_mem_S2 hz0
  have hxplane : x ⬝ᵥ enormal X g = 0 := by
    simp only [x, nrm, smul_dotProduct, hplane, smul_zero]
  have hxv : x ≠ v := by
    intro heq
    apply hcross
    rw [← hrep, heq]
    simp only [map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  have hxnear : dist x v < ε := hδsub hdist
  have hhit := hcar x hxS hxplane hxv hxnear
  have htime := CodexW74780.ray_time hn hhit
  have hspec := hit_spec hP hX hxS
  let k := CodexW74780.coef (WithLp.ofLp (g.1 - X)) (WithLp.ofLp (g.2 - X)) x +
    CodexW74780.coef (WithLp.ofLp (g.2 - X)) (WithLp.ofLp (g.1 - X)) x
  have htk : tHit (surface faces) X x * k = 1 := htime
  have hk : 0 < k := by
    by_contra h
    have hk' : k ≤ 0 := le_of_not_gt h
    have := mul_nonpos_of_nonneg_of_nonpos hspec.1.le hk'
    linarith
  have hsk : s * k < 1 := by
    rw [← hrep, CodexW74780.coef_smul, CodexW74780.coef_smul] at hcoef
    simpa only [k, mul_add] using hcoef
  have hst : s < tHit (surface faces) X x := by
    exact (mul_lt_mul_iff_left₀ hk).mp (hsk.trans_eq htk.symm)
  have hvec : s • vec x = Z - X := by
    have hh := congrArg (WithLp.toLp 2) hrep
    simpa only [vec, WithLp.toLp_smul, WithLp.toLp_ofLp] using hh
  have hZ : Z = X + s • vec x := by
    rw [hvec]
    abel
  rw [hZ]
  exact hspec.2.2 s hs.le hst
namespace CodexW36110
lemma seg_line {g : E3 × E3} {Z : E3} (hZ : Z ∈ edgeSeg g) :
    ∃ t : ℝ, Z = g.1 + t • (g.2 - g.1) := by
  rw [edgeSeg, segment_eq_image'] at hZ
  obtain ⟨t, ht, he⟩ := hZ
  exact ⟨t, he.symm⟩
lemma parallel {a v : V3} (hv : v ⬝ᵥ v = 1) (ha : a ⨯₃ v = 0) :
    a = (a ⬝ᵥ v) • v := by
  have h := cross_cross_eq_smul_sub_smul a v v
  simp only [ha, map_zero, LinearMap.zero_apply, hv, one_smul] at h
  exact (sub_eq_zero.mp h.symm).symm
lemma cross_ne {n d : E3} {v : V3} (hv : v ∈ S2)
    (hnd : ⟪n, d⟫ = 0) (hnv : ⟪n, vec v⟫ ≠ 0) (hd : d ≠ 0) :
    WithLp.ofLp d ⨯₃ v ≠ 0 := by
  intro hz
  have he := parallel hv hz
  have hdv : d = (WithLp.ofLp d ⬝ᵥ v) • vec v := by
    apply WithLp.ofLp_injective
    simpa only [vec, WithLp.ofLp_smul, WithLp.ofLp_toLp] using he
  have hr : WithLp.ofLp d ⬝ᵥ v = 0 := by
    rw [hdv, real_inner_smul_right] at hnd
    exact (mul_eq_zero.mp hnd).resolve_right hnv
  exact hd (by simpa [hr] using hdv)
end CodexW36110
theorem face_through_X {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {F : Set E3} (hF : F ∈ faces) {n : E3} (hn : n ≠ 0) {c : ℝ} (hFn : ∀ p ∈ F, ⟪n, p⟫ = c)
    (hfill : ∀ K : Set E3, IsPreconnected K → (∀ q ∈ K, ⟪n, q⟫ = c) → (∀ q ∈ K, q ∉ edgeUnion edges) →
        (K ∩ F).Nonempty → K ⊆ F)
    {g : E3 × E3} {n' : V3} (hnn : enormal X g ⨯₃ n' ≠ 0)
    {v : V3} (hv : v ∈ S2) (hvn' : v ⬝ᵥ n' = 0) {τ : ℝ} (hτ : 0 < τ)
    (hPg : X + τ • vec v ∈ edgeSeg g)
    (hcl : X + τ • vec v ∈ closure (F \ edgeUnion edges)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ Z : E3, dist Z (X + τ • vec v) < ρ → Z ∈ edgeUnion edges → Z ∈ edgeSeg g)
    (hfront : ∀ Z : E3, WithLp.ofLp (Z - X) ⬝ᵥ n' = 0 → dist Z (X + τ • vec v) < ρ →
      WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 → Z ∉ surface faces) :
    ⟪n, X⟫ = c := by
  classical
  by_contra hXn
  let P : E3 := X + τ • vec v
  let D : E3 := g.2 - g.1
  have hFc : IsClosed F := (hP.1 F hF).1.isClosed
  have hPF : P ∈ F := hFc.closure_subset (closure_mono diff_subset hcl)
  have hPn : ⟪n, P⟫ = c := hFn P hPF
  have hnv : ⟪n, vec v⟫ ≠ 0 := by
    intro hz
    apply hXn
    simpa [P, inner_add_right, real_inner_smul_right, hz] using hPn
  have hDn : WithLp.ofLp D ⬝ᵥ n' ≠ 0 := by
    intro hz
    obtain ⟨a, b, ha, hb, hab, he, hr⟩ := CodexW74780.seg_ray hPg
    have heq : WithLp.ofLp (g.1 - X) ⬝ᵥ n' =
        WithLp.ofLp (g.2 - X) ⬝ᵥ n' := by
      have hD : WithLp.ofLp D = WithLp.ofLp (g.2 - X) - WithLp.ofLp (g.1 - X) := by
        simp only [D, WithLp.ofLp_sub]
        abel
      rw [hD, sub_dotProduct] at hz
      linarith
    have hh := congrArg (fun z : V3 => z ⬝ᵥ n') hr
    simp only [smul_dotProduct, add_dotProduct, smul_eq_mul, hvn', mul_zero] at hh
    have hB : WithLp.ofLp (g.2 - X) ⬝ᵥ n' = 0 := by
      rw [heq] at hh
      nlinarith
    apply hnn
    simp only [enormal, cross_cross_eq_smul_sub_smul, heq, hB, zero_smul, sub_self]
  let k : ℝ := ⟪n, D⟫ / ⟪n, vec v⟫
  let w : E3 := D - k • vec v
  have hnw : ⟪n, w⟫ = 0 := by
    simp only [w, k, inner_sub_right, real_inner_smul_right]
    rw [div_mul_cancel₀ _ hnv, sub_self]
  have hwn : WithLp.ofLp w ⬝ᵥ n' = WithLp.ofLp D ⬝ᵥ n' := by
    simp [w, WithLp.ofLp_sub, WithLp.ofLp_smul, vec, sub_dotProduct, smul_dotProduct, hvn']
  have hw : w ≠ 0 := by
    intro hz
    apply hDn
    simpa [hz] using hwn.symm
  obtain ⟨a, ha⟩ := CodexW36110.seg_line hPg
  have hline : ∀ Z ∈ edgeSeg g, ⟪n, Z⟫ = c → dist Z P < ρ →
      ∃ s : ℝ, Z = P + s • w := by
    intro Z hZ hZn hZP
    obtain ⟨b, hb⟩ := CodexW36110.seg_line hZ
    have hZeq : Z = P + (b - a) • D := by
      dsimp only [P, D] at *
      rw [ha, hb]
      module
    have hz : (b - a) * ⟪n, D⟫ = 0 := by
      rw [hZeq, inner_add_right, real_inner_smul_right, hPn] at hZn
      linarith
    have hk : (b - a) * k = 0 := by
      dsimp only [k]
      rw [← mul_div_assoc, hz, zero_div]
    refine ⟨b - a, ?_⟩
    rw [hZeq]
    simp only [w, smul_sub, smul_smul, hk, zero_smul, sub_zero]
  obtain ⟨u, hu, hnu, huw, hH⟩ :=
    face_half_disk hn hFn hfill hcl hFc (isClosed_edgeUnion edges) hρ hball hw hnw hline
  let r : ℝ := (WithLp.ofLp u ⬝ᵥ n') / (WithLp.ofLp w ⬝ᵥ n')
  let d : E3 := u - r • w
  have hdplane : ⟪n, d⟫ = 0 := by
    simp [d, inner_sub_right, real_inner_smul_right, hnu, hnw]
  have hdplane' : WithLp.ofLp d ⬝ᵥ n' = 0 := by
    simp only [d, WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [show r * (WithLp.ofLp w ⬝ᵥ n') = WithLp.ofLp u ⬝ᵥ n' from
      div_mul_cancel₀ _ (hwn.trans_ne hDn), sub_self]
  have hdu : 0 < ⟪d, u⟫ := by
    have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
    simpa [d, inner_sub_left, real_inner_smul_left, hwu] using real_inner_self_pos.mpr hu
  have hd : d ≠ 0 := by
    intro hz
    simpa [hz] using hdu
  have hdv := CodexW36110.cross_ne hv hdplane hnv hd
  have hc : ContinuousAt (fun t : ℝ => P + t • d) 0 := by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc ρ hρ
  let t : ℝ := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  let Z : E3 := P + t • d
  have hZP : dist Z P < ρ := by simpa [Z] using hclose htδ
  have hZn : ⟪n, Z⟫ = c := by
    simp [Z, inner_add_right, real_inner_smul_right, hPn, hdplane]
  have hZF : Z ∈ F := hH Z hZn hZP (by
    simpa [Z, P, real_inner_smul_left] using mul_pos ht hdu)
  have hZX : WithLp.ofLp (Z - X) = τ • v + t • WithLp.ofLp d := by
    have he : Z - X = τ • vec v + t • d := by dsimp [Z, P]; abel
    simp only [he, WithLp.ofLp_add, WithLp.ofLp_smul, vec, WithLp.ofLp_toLp]
  have hZplane : WithLp.ofLp (Z - X) ⬝ᵥ n' = 0 := by
    simp [hZX, add_dotProduct, smul_dotProduct, hvn', hdplane']
  have hZcross : WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 := by
    rw [hZX]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cross_self, smul_zero, zero_add]
    exact smul_ne_zero ht.ne' hdv
  exact hfront Z hZplane hZP hZcross (mem_iUnion₂.mpr ⟨F, hF, hZF⟩)
namespace CodexW95823
lemma edge_line {g : E3 × E3} {P Z : E3} (hP : P ∈ edgeSeg g)
    (hZ : Z ∈ edgeSeg g) : ∃ t : ℝ, Z = P + t • (g.2 - g.1) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hP
  obtain ⟨d, e, hd, he', hde, hz⟩ := hZ
  refine ⟨e - b, ?_⟩
  rw [← he, ← hz]
  have ha' : a = 1 - b := by linarith
  have hd' : d = 1 - e := by linarith
  rw [ha', hd']
  module
lemma coef_add (A B d e : V3) :
    CodexW74780.coef A B (d + e) = CodexW74780.coef A B d + CodexW74780.coef A B e := by
  simp [CodexW74780.coef, map_add, LinearMap.add_apply, add_dotProduct, add_div]
lemma transverse {A B v : V3} {a b τ : ℝ} (hn : A ⨯₃ B ≠ 0)
    (hab : a + b = 1) (he : τ • v = a • A + b • B) : (B - A) ⨯₃ v ≠ 0 := by
  intro hz
  have hh : (B - A) ⨯₃ (τ • v) = 0 := by
    rw [map_smul, hz, smul_zero]
  rw [he] at hh
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, cross_self, sub_zero, zero_sub, ← cross_anticomm A B] at hh
  have heq : a • -(A ⨯₃ B) + b • -(A ⨯₃ B) = -(A ⨯₃ B) := by
    rw [← add_smul, hab, one_smul]
  rw [heq] at hh
  exact hn (neg_eq_zero.mp hh)
lemma small {ρ : ℝ} (hρ : 0 < ρ) (w : E3) : ∃ t : ℝ, 0 < t ∧ ‖t • w‖ < ρ := by
  have hc : ContinuousAt (fun t : ℝ => ‖t • w‖) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖t • w‖ < ρ :=
    hc.eventually (Iio_mem_nhds (by simpa using hρ))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
end CodexW95823
theorem face_beyond {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {F : Set E3} (hF : F ∈ faces) {n : E3} (hn : n ≠ 0) {c : ℝ} (hFn : ∀ p ∈ F, ⟪n, p⟫ = c)
    (hfill : ∀ K : Set E3, IsPreconnected K → (∀ q ∈ K, ⟪n, q⟫ = c) → (∀ q ∈ K, q ∉ edgeUnion edges) →
        (K ∩ F).Nonempty → K ⊆ F)
    (hnX : ⟪n, X⟫ = c)
    {g : E3 × E3} (hgn : enormal X g ≠ 0) {v : V3} (hv : v ∈ S2) {τ : ℝ} (hτ : 0 < τ)
    (hPg : X + τ • vec v ∈ edgeSeg g)
    (hcl : X + τ • vec v ∈ closure (F \ edgeUnion edges)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ Z : E3, dist Z (X + τ • vec v) < ρ → Z ∈ edgeUnion edges → Z ∈ edgeSeg g)
    (hside : ∀ Z : E3, WithLp.ofLp (Z - X) ⬝ᵥ enormal X g = 0 → dist Z (X + τ • vec v) < ρ →
      WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 →
      CodexW74780.coef (WithLp.ofLp (g.1 - X)) (WithLp.ofLp (g.2 - X)) (WithLp.ofLp (Z - X)) +
        CodexW74780.coef (WithLp.ofLp (g.2 - X)) (WithLp.ofLp (g.1 - X)) (WithLp.ofLp (Z - X)) < 1 →
      Z ∉ surface faces) :
    ∃ ρ₁ > 0, ∀ s : ℝ, 0 < s → s < ρ₁ → X + (τ + s) • vec v ∈ F := by
  have hFc : IsClosed F := (hP.1 F hF).1.isClosed
  have hPF : X + τ • vec v ∈ F :=
    hFc.closure_subset (closure_mono diff_subset hcl)
  have hPn := hFn _ hPF
  have hnv : ⟪n, vec v⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, hnX] at hPn
    have : τ * ⟪n, vec v⟫ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hτ.ne'
  have hvnorm : ‖vec v‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    change Real.sqrt (v ⬝ᵥ v) = 1
    rw [show v ⬝ᵥ v = 1 from hv, Real.sqrt_one]
  have hvne : vec v ≠ 0 := by
    intro hz
    simp [hz] at hvnorm
  let w : E3 := g.2 - g.1
  let A : V3 := WithLp.ofLp (g.1 - X)
  let B : V3 := WithLp.ofLp (g.2 - X)
  have hwv : WithLp.ofLp w = B - A := by
    dsimp [w, A, B]
    module
  obtain ⟨a, b, ha, hb, hab, hseg, hrepr⟩ := CodexW74780.seg_ray hPg
  have hcross : WithLp.ofLp w ⨯₃ v ≠ 0 := by
    rw [hwv]
    exact CodexW95823.transverse hgn hab hrepr
  have hw : w ≠ 0 := by
    intro hz
    apply hcross
    simp [hz]
  have hline : ∀ Z ∈ edgeSeg g, ∃ t : ℝ, Z = (X + τ • vec v) + t • w := by
    intro Z hZ
    exact CodexW95823.edge_line hPg hZ
  have hEc := isClosed_edgeUnion edges
  have hshift (s : ℝ) : X + (τ + s) • vec v = (X + τ • vec v) + s • vec v := by module
  have hdist (s : ℝ) : dist ((X + τ • vec v) + s • vec v) (X + τ • vec v) = |s| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hvnorm, mul_one]
  by_cases hnw : ⟪n, w⟫ = 0
  · obtain ⟨u, hu, hnu, huw, hH⟩ := face_half_disk hn hFn hfill hcl hFc hEc hρ hball hw hnw
      (fun Z hZ _ _ => hline Z hZ)
    have hvu : 0 ≤ ⟪vec v, u⟫ := by
      by_contra hneg
      have hneg' : ⟪vec v, u⟫ < 0 := lt_of_not_ge hneg
      obtain ⟨t, ht, htρ⟩ := CodexW95823.small hρ (w - vec v)
      let Z : E3 := (X + τ • vec v) + t • (w - vec v)
      have hZdist : dist Z (X + τ • vec v) < ρ := by
        simpa only [Z, dist_eq_norm, add_sub_cancel_left] using htρ
      have hZn : ⟪n, Z⟫ = c := by
        simp [Z, inner_add_right, inner_sub_right, real_inner_smul_right, hnX, hnw, hnv]
      have hZu : 0 < ⟪Z - (X + τ • vec v), u⟫ := by
        have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
        simpa only [Z, add_sub_cancel_left, real_inner_smul_left, inner_sub_left, hwu,
          zero_sub, mul_neg] using neg_pos.mpr (mul_neg_of_pos_of_neg ht hneg')
      have hZF : Z ∈ F := hH Z hZn hZdist hZu
      have hZvec : WithLp.ofLp (Z - X) = (τ - t) • v + t • WithLp.ofLp w := by
        simp only [Z, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, vec, WithLp.ofLp_toLp]
        module
      have hvgn : v ⬝ᵥ enormal X g = 0 := CodexW74780.seg_orth hτ.ne' hPg
      have hwgn : WithLp.ofLp w ⬝ᵥ enormal X g = 0 := by
        rw [hwv]
        change (B - A) ⬝ᵥ (A ⨯₃ B) = 0
        simp [sub_dotProduct, dot_self_cross, dot_cross_self]
      have hZgn : WithLp.ofLp (Z - X) ⬝ᵥ enormal X g = 0 := by
        simp [hZvec, add_dotProduct, smul_dotProduct, hvgn, hwgn]
      have hZcross : WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 := by
        simpa only [hZvec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          cross_self, smul_zero, zero_add] using smul_ne_zero ht.ne' hcross
      have hBA : B ⨯₃ A ≠ 0 := by
        rw [← cross_anticomm]
        exact neg_ne_zero.mpr hgn
      have hAW : CodexW74780.coef A B (WithLp.ofLp w) = -1 := by
        rw [hwv]
        have he : B - A = (-1 : ℝ) • A + (1 : ℝ) • B := by module
        rw [he]
        exact CodexW74780.coef_vals hgn (-1) 1
      have hBW : CodexW74780.coef B A (WithLp.ofLp w) = 1 := by
        rw [hwv]
        have he : B - A = (1 : ℝ) • B + (-1 : ℝ) • A := by module
        rw [he]
        exact CodexW74780.coef_vals hBA 1 (-1)
      have htime : τ * (CodexW74780.coef A B v + CodexW74780.coef B A v) = 1 :=
        CodexW74780.ray_time hgn hPg
      have hcp : 0 < CodexW74780.coef A B v + CodexW74780.coef B A v := by
        nlinarith
      have hZcoef : CodexW74780.coef A B (WithLp.ofLp (Z - X)) +
          CodexW74780.coef B A (WithLp.ofLp (Z - X)) < 1 := by
        rw [hZvec, CodexW95823.coef_add, CodexW95823.coef_add]
        simp only [CodexW74780.coef_smul, hAW, hBW]
        nlinarith [mul_pos ht hcp]
      exact hside Z hZgn hZdist hZcross hZcoef
        (mem_iUnion.mpr ⟨F, mem_iUnion.mpr ⟨hF, hZF⟩⟩)
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hsρ
    rw [hshift]
    rcases eq_or_lt_of_le hvu with hzero | hpos
    · exact half_disk_closure hFc hρ hu hnu (by rw [real_inner_comm]; exact hzero.symm)
        hnv hPn hH (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hvnorm] using hsρ)
    · apply hH
      · simp [inner_add_right, real_inner_smul_right, hnX, hnv]
      · simpa [hdist, abs_of_pos hs] using hsρ
      · simpa only [add_sub_cancel_left, real_inner_smul_left] using mul_pos hs hpos
  · have htrace : ∀ Z ∈ edgeSeg g, ⟪n, Z⟫ = c → dist Z (X + τ • vec v) < ρ →
        ∃ s : ℝ, Z = (X + τ • vec v) + s • vec v := by
      intro Z hZ hZn _
      obtain ⟨t, rfl⟩ := hline Z hZ
      have ht : t = 0 := by
        rw [inner_add_right, real_inner_smul_right, hPn] at hZn
        have : t * ⟪n, w⟫ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hnw
      exact ⟨0, by simp [ht]⟩
    obtain ⟨u, hu, hnu, huv, hH⟩ := face_half_disk hn hFn hfill hcl hFc hEc hρ hball hvne hnv htrace
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hsρ
    rw [hshift]
    exact half_disk_closure hFc hρ hu hnu huv hnv hPn hH
      (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hvnorm] using hsρ)
theorem junction_core_lt {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {g g' : E3 × E3} (hg : g ∈ edges) (hn : enormal X g ≠ 0) (hnn : enormal X g ⨯₃ enormal X g' ≠ 0)
    {v : V3} (hv : v ∈ S2) (hvn : v ⬝ᵥ enormal X g = 0) (hvn' : v ⬝ᵥ enormal X g' = 0) {ε : ℝ} (hε : 0 < ε)
    (hcar : ∀ x ∈ S2, x ⬝ᵥ enormal X g = 0 → x ≠ v → dist x v < ε → hit (surface faces) X x ∈ edgeSeg g)
    {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ') (hPg : X + τ • vec v ∈ edgeSeg g) (h1 : X + τ • vec v ≠ g.1)
    (h2 : X + τ • vec v ≠ g.2)
    (hlim' : ∀ η > 0, ∃ δ > 0, ∀ x ∈ S2, x ⬝ᵥ enormal X g' = 0 → x ≠ v → dist x v < δ →
      |tHit (surface faces) X x - τ'| < η) : False := by
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := edge_ball hP hg hPg h1 h2
  obtain ⟨δ₂, hδ₂, hfront₂⟩ := junction_front hP hX hv hvn' hτ hττ' hlim'
  obtain ⟨δ₃, hδ₃, hside₃⟩ := junction_side hP hX hn hv hvn hε hcar hτ
  let ρ := min ρ₁ (min δ₂ δ₃)
  have hρ : 0 < ρ := lt_min hρ₁ (lt_min hδ₂ hδ₃)
  have hρ₁le : ρ ≤ ρ₁ := min_le_left _ _
  have hρ₂le : ρ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₃le : ρ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ Z : E3, dist Z (X + τ • vec v) < ρ →
      Z ∈ edgeUnion edges → Z ∈ edgeSeg g := by
    intro Z hZ hE
    exact hball₁ Z (hZ.trans_le hρ₁le) hE
  have hfront : ∀ Z : E3, WithLp.ofLp (Z - X) ⬝ᵥ enormal X g' = 0 →
      dist Z (X + τ • vec v) < ρ → WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 →
      Z ∉ surface faces := by
    intro Z hZ hdist hcross
    exact hfront₂ Z hZ (hdist.trans_le hρ₂le) hcross
  have hside : ∀ Z : E3, WithLp.ofLp (Z - X) ⬝ᵥ enormal X g = 0 →
      dist Z (X + τ • vec v) < ρ → WithLp.ofLp (Z - X) ⨯₃ v ≠ 0 →
      CodexW74780.coef (WithLp.ofLp (g.1 - X)) (WithLp.ofLp (g.2 - X))
          (WithLp.ofLp (Z - X)) +
        CodexW74780.coef (WithLp.ofLp (g.2 - X)) (WithLp.ofLp (g.1 - X))
          (WithLp.ofLp (Z - X)) < 1 → Z ∉ surface faces := by
    intro Z hZ hdist hcross hcoef
    exact hside₃ Z hZ (hdist.trans_le hρ₃le) hcross hcoef
  have hbeyond : ∀ F ∈ faces, X + τ • vec v ∈ closure (F \ edgeUnion edges) →
      ∃ r > 0, ∀ s : ℝ, 0 < s → s < r → X + (τ + s) • vec v ∈ F := by
    intro F hF hcl
    obtain ⟨n, hnF, c, hFn, hfill⟩ := face_fill hP hF
    have hnX := face_through_X hP hX hF hnF hFn hfill hnn hv hvn' hτ
      hPg hcl hρ hball hfront
    exact face_beyond hP hX hF hnF hFn hfill hnX hn hv hτ hPg hcl hρ hball hside
  obtain ⟨F, hF, G, hG, hFG, hclF, hclG⟩ := hP.2.2.2.2 g hg _ hPg h1 h2
  obtain ⟨rF, hrF, hbF⟩ := hbeyond F hF hclF
  obtain ⟨rG, hrG, hbG⟩ := hbeyond G hG hclG
  have hc : ContinuousAt (fun s : ℝ => X + (τ + s) • vec v) 0 := by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc ρ hρ
  obtain ⟨s, hs, hslt⟩ := exists_between (lt_min hrF (lt_min hrG hδ))
  have hsF : s < rF := hslt.trans_le (min_le_left _ _)
  have hsG : s < rG := hslt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsδ : s < δ := hslt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : dist (X + (τ + s) • vec v) (X + τ • vec v) < ρ := by
    have hsclose : dist s 0 < δ := by simpa [Real.dist_eq, abs_of_pos hs] using hsδ
    simpa only [add_zero] using hclose hsclose
  have hE : X + (τ + s) • vec v ∈ edgeUnion edges :=
    hP.2.2.1 F hF G hG hFG ⟨hbF s hs hsF, hbG s hs hsG⟩
  have heq := CodexW74780.ray_unique hn hPg (hball _ hdist hE)
  linarith
/-- **No crossing junctions.** Two different good edges on different circles cannot both be seen on both sides of one
direction along their circles. -/
theorem junction_core {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {g g' : E3 × E3} (hg : g ∈ edges) (hg' : g' ∈ edges) (hne : g ≠ g')
    (hn : enormal X g ≠ 0) (hn' : enormal X g' ≠ 0) (hnn : enormal X g ⨯₃ enormal X g' ≠ 0)
    {v : V3} (hv : v ∈ S2) (hvn : v ⬝ᵥ enormal X g = 0) (hvn' : v ⬝ᵥ enormal X g' = 0) {ε : ℝ} (hε : 0 < ε)
    (hcar : ∀ x ∈ S2, x ⬝ᵥ enormal X g = 0 → x ≠ v → dist x v < ε → hit (surface faces) X x ∈ edgeSeg g)
    (hcar' : ∀ x ∈ S2, x ⬝ᵥ enormal X g' = 0 → x ≠ v → dist x v < ε → hit (surface faces) X x ∈ edgeSeg g') :
    False := by
  obtain ⟨τ, hτ, hPg, h1, h2, hlim⟩ :=
    junction_point hP hX hg hn hv hvn hε hcar
  obtain ⟨τ', hτ', hPg', h1', h2', hlim'⟩ :=
    junction_point hP hX hg' hn' hv hvn' hε hcar'
  rcases lt_trichotomy τ τ' with hlt | heq | hgt
  · exact junction_core_lt hP hX hg hn hnn hv hvn hvn' hε hcar
      hτ hlt hPg h1 h2 hlim'
  · have hPg'' : X + τ • vec v ∈ edgeSeg g' := by
      simpa only [heq] using hPg'
    have hend := (hP.2.2.2.1 g hg g' hg' hne _ ⟨hPg, hPg''⟩).1
    exact hend.elim h1 h2
  · have hnn' : enormal X g' ⨯₃ enormal X g ≠ 0 := by
      rw [← cross_anticomm]
      exact neg_ne_zero.mpr hnn
    exact junction_core_lt hP hX hg' hn' hnn' hv hvn' hvn hε hcar'
      hτ' hgt hPg' h1' h2' hlim
/-- Near `v`, the two arcs of a circle at `v` cover the circle. -/
theorem arcs_cover_near {N : Finset V3} {v w₁ w₂ : {p // p ∈ arrPts N}}
    (h₁ : (arrGraph N).Adj v w₁) (h₂ : (arrGraph N).Adj v w₂) (hne : w₁ ≠ w₂) {n : V3} (hn : n ≠ 0)
    (hv : v.1 ⬝ᵥ n = 0) (hw₁ : w₁.1 ⬝ᵥ n = 0) (hw₂ : w₂.1 ⬝ᵥ n = 0) :
    ∃ ε > 0, ∀ x ∈ S2, x ⬝ᵥ n = 0 → x ≠ v.1 → dist x v.1 < ε →
      (x ∈ sarc v.1 w₁.1 ∧ x ≠ w₁.1) ∨ (x ∈ sarc v.1 w₂.1 ∧ x ≠ w₂.1) := by
  have hvu := CodexW52400.unit v.2
  have hwu₁ := CodexW52400.unit w₁.2
  have hwu₂ := CodexW52400.unit w₂.2
  have hvw₁ : v.1 ≠ w₁.1 := fun h => h₁.ne (Subtype.ext h)
  have hvw₂ : v.1 ≠ w₂.1 := fun h => h₂.ne (Subtype.ext h)
  have hc₁ := CodexW69834.cross_ne hvu hwu₁ hvw₁ (CodexW52400.adj h₁).1
  have hc₂ := CodexW69834.cross_ne hvu hwu₂ hvw₂ (CodexW52400.adj h₂).1
  have hr₁ : CodexW37217.A v.1 w₁.1 v.1 = 1 := by
    simpa using ((CodexW37217.coords hvu hwu₁ hc₁).2 1 0 0).1
  have hr₂ : CodexW37217.A v.1 w₂.1 v.1 = 1 := by
    simpa using ((CodexW37217.coords hvu hwu₂ hc₂).2 1 0 0).1
  have hcont₁ : Continuous (CodexW37217.A v.1 w₁.1) := by
    unfold CodexW37217.A
    fun_prop
  have hcont₂ : Continuous (CodexW37217.A v.1 w₂.1) := by
    unfold CodexW37217.A
    fun_prop
  have hp₁ : ∀ᶠ x in 𝓝 v.1, 0 < CodexW37217.A v.1 w₁.1 x :=
    hcont₁.continuousAt (Ioi_mem_nhds (by rw [hr₁]; norm_num))
  have hp₂ : ∀ᶠ x in 𝓝 v.1, 0 < CodexW37217.A v.1 w₂.1 x :=
    hcont₂.continuousAt (Ioi_mem_nhds (by rw [hr₂]; norm_num))
  have hne₁ : ∀ᶠ x in 𝓝 v.1, x ≠ w₁.1 := isOpen_ne.mem_nhds hvw₁
  have hne₂ : ∀ᶠ x in 𝓝 v.1, x ≠ w₂.1 := isOpen_ne.mem_nhds hvw₂
  obtain ⟨ε, hε, hnear⟩ :=
    Metric.eventually_nhds_iff.mp (hp₁.and (hp₂.and (hne₁.and hne₂)))
  refine ⟨ε, hε, ?_⟩
  intro x hx hxn hxv hdist
  obtain ⟨hrx₁, hrx₂, hxw₁, hxw₂⟩ := hnear hdist
  have he₁ := CodexW52400.plane_rep hvu hwu₁ hc₁ hn hv hw₁ hxn
  have he₂ := CodexW52400.plane_rep hvu hwu₂ hc₂ hn hv hw₂ hxn
  have hd₁ : x ⬝ᵥ (n ⨯₃ v.1) =
      CodexW37217.A w₁.1 v.1 x * (w₁.1 ⬝ᵥ (n ⨯₃ v.1)) := by
    conv_lhs => rw [he₁]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dot_cross_self,
      mul_zero, zero_add]
  have hd₂ : x ⬝ᵥ (n ⨯₃ v.1) =
      CodexW37217.A w₂.1 v.1 x * (w₂.1 ⬝ᵥ (n ⨯₃ v.1)) := by
    conv_lhs => rw [he₂]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dot_cross_self,
      mul_zero, zero_add]
  have hopp := arr_opposite h₁ h₂ hne hn hv hw₁ hw₂
  by_cases hs₁ : 0 ≤ CodexW37217.A w₁.1 v.1 x
  · exact Or.inl ⟨CodexW52400.cone hx hrx₁.le hs₁ he₁, hxw₁⟩
  · have hs₁' : CodexW37217.A w₁.1 v.1 x < 0 := lt_of_not_ge hs₁
    have hs₂ : 0 ≤ CodexW37217.A w₂.1 v.1 x := by
      by_contra hs₂
      have hs₂' : CodexW37217.A w₂.1 v.1 x < 0 := lt_of_not_ge hs₂
      rcases lt_trichotomy (w₁.1 ⬝ᵥ (n ⨯₃ v.1)) 0 with ht₁ | ht₁ | ht₁
      · have ht₂ : 0 < w₂.1 ⬝ᵥ (n ⨯₃ v.1) := by nlinarith
        have hp := mul_pos_of_neg_of_neg hs₁' ht₁
        have hm := mul_neg_of_neg_of_pos hs₂' ht₂
        linarith
      · rw [ht₁, zero_mul] at hopp
        exact (lt_irrefl 0) hopp
      · have ht₂ : w₂.1 ⬝ᵥ (n ⨯₃ v.1) < 0 := by nlinarith
        have hm := mul_neg_of_neg_of_pos hs₁' ht₁
        have hp := mul_pos_of_neg_of_neg hs₂' ht₂
        linarith
    exact Or.inr ⟨CodexW52400.cone hx hrx₂.le hs₂ he₂, hxw₂⟩
/-- **Junctions are unique** (two-faces condition): if two carriers each have two separating arcs at a vertex, they
are equal. Geometric content: the nearer of two edges passing straight through one direction has a face that hides one
side of the other. -/
theorem junction_unique {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {v w₁ w₂ u₁ u₂ : SepV (normals2 X edges) (label faces edges X)}
    (h₁ : (sepG (normals2 X edges) (label faces edges X)).Adj v w₁)
    (h₂ : (sepG (normals2 X edges) (label faces edges X)).Adj v w₂) (hw : w₁ ≠ w₂)
    (hcw : car faces edges X v.1.1 w₁.1.1 = car faces edges X v.1.1 w₂.1.1)
    (k₁ : (sepG (normals2 X edges) (label faces edges X)).Adj v u₁)
    (k₂ : (sepG (normals2 X edges) (label faces edges X)).Adj v u₂) (hu : u₁ ≠ u₂)
    (hcu : car faces edges X v.1.1 u₁.1.1 = car faces edges X v.1.1 u₂.1.1) :
    car faces edges X v.1.1 w₁.1.1 = car faces edges X v.1.1 u₁.1.1 := by
  classical
  change (sepGraph (normals2 X edges) (label faces edges X)).Adj v.1 w₁.1 at h₁
  change (sepGraph (normals2 X edges) (label faces edges X)).Adj v.1 w₂.1 at h₂
  change (sepGraph (normals2 X edges) (label faces edges X)).Adj v.1 u₁.1 at k₁
  change (sepGraph (normals2 X edges) (label faces edges X)).Adj v.1 u₂.1 at k₂
  have ha₁ := (CodexW89657.sep_adj_iff.mp h₁).1
  have ha₂ := (CodexW89657.sep_adj_iff.mp h₂).1
  have ka₁ := (CodexW89657.sep_adj_iff.mp k₁).1
  have ka₂ := (CodexW89657.sep_adj_iff.mp k₂).1
  have hd₁ := car_dot hP hX h₁
  have hd₂ := car_dot hP hX h₂
  have kd₁ := car_dot hP hX k₁
  have kd₂ := car_dot hP hX k₂
  rw [← hcw] at hd₂
  rw [← hcu] at kd₂
  have hw' : w₁.1 ≠ w₂.1 := fun h => hw (Subtype.ext h)
  have hu' : u₁.1 ≠ u₂.1 := fun h => hu (Subtype.ext h)
  by_contra hne
  by_cases hcross : enormal X (car faces edges X v.1.1 w₁.1.1) ⨯₃
      enormal X (car faces edges X v.1.1 u₁.1.1) = 0
  · have horth : u₁.1.1 ⬝ᵥ enormal X (car faces edges X v.1.1 w₁.1.1) = 0 :=
      CodexW52400.same_plane hd₁.1 hcross kd₁.2.2 kd₁.1
    have hwu₁ : w₁.1 ≠ u₁.1 := by
      intro h
      apply hne
      exact congrArg (fun q => car faces edges X v.1.1 q.1) h
    have hwu₂ : w₂.1 ≠ u₁.1 := by
      intro h
      apply hne
      exact hcw.trans (congrArg (fun q => car faces edges X v.1.1 q.1) h)
    exact not_straight_three
      (arr_straight ha₁ ha₂ hw' hd₁.1 hd₁.2.1 hd₁.2.2 hd₂.2.2)
      (arr_straight ha₁ ka₁ hwu₁ hd₁.1 hd₁.2.1 hd₁.2.2 horth)
      (arr_straight ha₂ ka₁ hwu₂ hd₁.1 hd₁.2.1 hd₂.2.2 horth)
  · obtain ⟨ε, hε, hcover⟩ :=
      arcs_cover_near ha₁ ha₂ hw' hd₁.1 hd₁.2.1 hd₁.2.2 hd₂.2.2
    obtain ⟨δ, hδ, kcover⟩ :=
      arcs_cover_near ka₁ ka₂ hu' kd₁.1 kd₁.2.1 kd₁.2.2 kd₂.2.2
    have hc₁ := (car_spec hP hX h₁).1
    have hc₂ := (car_spec hP hX h₂).1
    have kc₁ := (car_spec hP hX k₁).1
    have kc₂ := (car_spec hP hX k₂).1
    rw [← hcw] at hc₂
    rw [← hcu] at kc₂
    apply junction_core hP hX hc₁.1 kc₁.1 hne hd₁.1 kd₁.1 hcross
      (CodexW52400.unit v.1.2) hd₁.2.1 kd₁.2.1 (lt_min hε hδ)
    · intro x hx hxn hxv hdist
      rcases hcover x hx hxn hxv (lt_of_lt_of_le hdist (min_le_left _ _)) with h | h
      · exact hc₁.2 x h.1 hxv h.2
      · exact hc₂.2 x h.1 hxv h.2
    · intro x hx hxn hxv hdist
      rcases kcover x hx hxn hxv (lt_of_lt_of_le hdist (min_le_right _ _)) with h | h
      · exact kc₁.2 x h.1 hxv h.2
      · exact kc₂.2 x h.1 hxv h.2
/-- The separating arcs at `v` whose carrier has no other separating arc at `v`. -/
def freeAt (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) (X : E3)
    (v : SepV (normals2 X edges) (label faces edges X)) : Set (SepV (normals2 X edges) (label faces edges X)) :=
  {w | (sepG (normals2 X edges) (label faces edges X)).Adj v w ∧
    ∀ w', (sepG (normals2 X edges) (label faces edges X)).Adj v w' → w' ≠ w →
      car faces edges X v.1.1 w'.1.1 ≠ car faces edges X v.1.1 w.1.1}
/-- The free ends of `f`: arcs `v → w` carried by `f` that are free at `v`. -/
def freeEnds (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) (X : E3) (f : E3 × E3) :
    Set (SepV (normals2 X edges) (label faces edges X) × SepV (normals2 X edges) (label faces edges X)) :=
  {vw | vw.2 ∈ freeAt faces edges X vw.1 ∧ car faces edges X vw.1.1.1 vw.2.1.1 = f}
/-- At each vertex, all but at most `2 * passes` separating arcs are free. -/
theorem free_at_vertex {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    (v : SepV (normals2 X edges) (label faces edges X)) :
    {w | (sepG (normals2 X edges) (label faces edges X)).Adj v w}.ncard ≤
      (freeAt faces edges X v).ncard +
        2 * passes (sepG (normals2 X edges) (label faces edges X)) (sepPos (normals2 X edges) (label faces edges X)) v := by
  classical
  let G := sepG (normals2 X edges) (label faces edges X)
  let A : Set (SepV (normals2 X edges) (label faces edges X)) := {w | G.Adj v w}
  let F := freeAt faces edges X v
  let c : SepV (normals2 X edges) (label faces edges X) → E3 × E3 :=
    fun w => car faces edges X v.1.1 w.1.1
  have partner (w : SepV (normals2 X edges) (label faces edges X))
      (hw : w ∈ A) (hn : w ∉ F) :
      ∃ w', G.Adj v w' ∧ w' ≠ w ∧ c w' = c w := by
    have hn' : ¬ ∀ w', G.Adj v w' → w' ≠ w → c w' ≠ c w := by
      intro h
      exact hn ⟨hw, h⟩
    push_neg at hn'
    exact hn'
  change A.ncard ≤ F.ncard + 2 * passes G
    (sepPos (normals2 X edges) (label faces edges X)) v
  by_cases hsub : A ⊆ F
  · exact (Set.ncard_le_ncard hsub).trans (Nat.le_add_right _ _)
  · obtain ⟨w, hw, hn⟩ := Set.not_subset.mp hsub
    obtain ⟨w', hw', hne, heq⟩ := partner w hw hn
    have hp : passes G (sepPos (normals2 X edges) (label faces edges X)) v = 1 := by
      apply if_pos
      exact ⟨w', w, hw', hw, hne, straight_of_same_car hP hX hw' hw hne heq⟩
    let C : Set (SepV (normals2 X edges) (label faces edges X)) :=
      {u | G.Adj v u ∧ c u = c w}
    have hC : C.ncard ≤ 2 := card_same_car_le_two hP hX v (c w)
    have hcover : A ⊆ F ∪ C := by
      intro u hu
      by_cases huf : u ∈ F
      · exact Or.inl huf
      · obtain ⟨u', hu', hune, hueq⟩ := partner u hu huf
        right
        refine ⟨hu, ?_⟩
        exact junction_unique hP hX hu hu' hune.symm hueq.symm hw hw' hne.symm heq.symm
    have hcount := (Set.ncard_le_ncard hcover).trans (Set.ncard_union_le F C)
    rw [hp]
    omega
/-- Counting free arcs by carrier or by vertex. -/
theorem sum_freeEnds {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X) :
    ∑ f ∈ edges, (freeEnds faces edges X f).ncard = ∑ v, (freeAt faces edges X v).ncard := by
  classical
  let V := SepV (normals2 X edges) (label faces edges X)
  let D : Finset (V × V) := Finset.univ.filter fun vw => vw.2 ∈ freeAt faces edges X vw.1
  let c : V × V → E3 × E3 := fun vw => car faces edges X vw.1.1.1 vw.2.1.1
  have hc : (D : Set (V × V)).MapsTo c (edges : Set (E3 × E3)) := by
    intro vw hvw
    have hw : vw.2 ∈ freeAt faces edges X vw.1 := (Finset.mem_filter.mp hvw).2
    exact (car_spec hP hX hw.1).2.1
  have hf (f : E3 × E3) :
      (freeEnds faces edges X f).ncard = (D.filter fun vw => c vw = f).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext vw
    rw [Set.mem_toFinset]
    simp [D, c, freeEnds]
  have hv (v : V) :
      (freeAt faces edges X v).ncard =
        ∑ w : V, if w ∈ freeAt faces edges X v then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card']
    have he : (freeAt faces edges X v).toFinset =
        Finset.univ.filter fun w => w ∈ freeAt faces edges X v := by
      ext w
      simp
    rw [he, Finset.card_filter]
  calc
    ∑ f ∈ edges, (freeEnds faces edges X f).ncard = D.card := by
      simp_rw [hf]
      exact (Finset.card_eq_sum_card_fiberwise hc).symm
    _ = ∑ v, (freeAt faces edges X v).ncard := by
      simp_rw [hv]
      simp only [D, Finset.card_filter, Fintype.sum_prod_type]
      rfl
/-- **Free ends.** `12 ≤ Σ_f #freeEnds f`, from the six-pieces bound. -/
theorem twelve_le_freeEnds {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X) :
    12 ≤ ∑ f ∈ edges, (freeEnds faces edges X f).ncard := by
  classical
  let G := sepG (normals2 X edges) (label faces edges X)
  let pos := sepPos (normals2 X edges) (label faces edges X)
  have hsix : 6 + ∑ v, passes G pos v ≤ G.edgeFinset.card :=
    visibility_six_pieces2 hP hX
  have hvertex : ∀ v, G.degree v ≤
      (freeAt faces edges X v).ncard + 2 * passes G pos v := by
    intro v
    have hn : {w | G.Adj v w}.ncard = G.degree v := by
      rw [← Set.fintypeCard_eq_ncard]
      exact G.card_neighborSet_eq_degree v
    rw [← hn]
    exact free_at_vertex hP hX v
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hvertex v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    G.sum_degrees_eq_twice_card_edges] at hsum
  rw [sum_freeEnds hP hX]
  omega
/-- If no edge has more than two free ends, six edges are seen in positive length. -/
theorem six_of_freeEnds_le_two {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    (h : ∀ f ∈ edges, (freeEnds faces edges X f).ncard ≤ 2) :
    6 ≤ {e | e ∈ edges ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)}.ncard := by
  classical
  let T := edges.filter (fun f => (freeEnds faces edges X f).Nonempty)
  have hsum : ∑ f ∈ T, (freeEnds faces edges X f).ncard =
      ∑ f ∈ edges, (freeEnds faces edges X f).ncard := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f hf hnot
    have hempty : freeEnds faces edges X f = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hne
      exact hnot (Finset.mem_filter.mpr ⟨hf, hne⟩)
    rw [hempty]
    simp
  have hbound : ∑ f ∈ T, (freeEnds faces edges X f).ncard ≤ 2 * T.card := by
    calc
      ∑ f ∈ T, (freeEnds faces edges X f).ncard ≤ ∑ _f ∈ T, 2 := by
        apply Finset.sum_le_sum
        intro f hf
        exact h f (Finset.mem_filter.mp hf).1
      _ = 2 * T.card := by simp [Nat.mul_comm]
  have htwelve := twelve_le_freeEnds hP hX
  rw [← hsum] at htwelve
  have hsix : 6 ≤ T.card := by omega
  have hsub : (T : Set (E3 × E3)) ⊆ {e | e ∈ edges ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)} := by
    intro f hf
    obtain ⟨hfE, vw, hvw⟩ := Finset.mem_filter.mp hf
    have hadj : (sepGraph (normals2 X edges) (label faces edges X)).Adj vw.1.1 vw.2.1 :=
      hvw.1.1
    have hgood := (car_spec hP hX hadj).2
    rw [hvw.2] at hgood
    exact hgood
  have hfinite : {e | e ∈ edges ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)}.Finite :=
    edges.finite_toSet.subset (fun _ he => he.1)
  have hcard := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset] at hcard
  exact hsix.trans hcard
/-- `q` is a Q-point of the circle with normal `n`: a separating arc at `q` leaves the circle. -/
def IsQ (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) (X : E3) (n q : V3) : Prop :=
  q ⬝ᵥ n = 0 ∧ ∃ p w : {p // p ∈ arrPts (normals2 X edges)}, p.1 = q ∧
    (sepGraph (normals2 X edges) (label faces edges X)).Adj p w ∧ w.1 ⬝ᵥ n ≠ 0
/-- The direction `x` points at the edge `e`. -/
def InProj (X : E3) (e : E3 × E3) (x : V3) : Prop := ∃ τ : ℝ, 0 < τ ∧ X + τ • vec x ∈ edgeSeg e
/-- The position along `f` of the point that `x` points at (`0` at `f.1`, `1` at `f.2`). -/
noncomputable def fpar (X : E3) (f : E3 × E3) (x : V3) : ℝ :=
  CodexW74780.coef (WithLp.ofLp (f.2 - X)) (WithLp.ofLp (f.1 - X)) x /
    (CodexW74780.coef (WithLp.ofLp (f.1 - X)) (WithLp.ofLp (f.2 - X)) x +
      CodexW74780.coef (WithLp.ofLp (f.2 - X)) (WithLp.ofLp (f.1 - X)) x)
namespace CodexW89255
lemma dot_pos {A B : V3} (hn : A ⨯₃ B ≠ 0) :
    0 < A ⬝ᵥ (nrm A + nrm B) := by
  have hA : A ≠ 0 := by intro h; apply hn; simp [h]
  have hB : B ≠ 0 := by intro h; apply hn; simp [h]
  have hsa := CodexW76254.scale_pos hA
  have hsb := CodexW76254.scale_pos hB
  have hc : nrm A ⨯₃ nrm B ≠ 0 := by
    dsimp only [nrm]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_ne_zero hsb.ne' (smul_ne_zero hsa.ne' hn)
  have hs : nrm A + nrm B ≠ 0 := by
    intro h
    apply hc
    have hh := congrArg (fun z : V3 => nrm A ⨯₃ z) h
    simpa only [map_add, cross_self, zero_add, map_zero] using hh
  have ha : nrm A ⬝ᵥ nrm A = 1 := nrm_mem_S2 hA
  have hb : nrm B ⬝ᵥ nrm B = 1 := nrm_mem_S2 hB
  have hh := CodexW69834.self_pos hs
  simp only [add_dotProduct, dotProduct_add, ha, hb,
    dotProduct_comm (nrm B) (nrm A)] at hh
  have hp : 0 < nrm A ⬝ᵥ (nrm A + nrm B) := by
    rw [dotProduct_add, ha]
    linarith
  change 0 < ((Real.sqrt (A ⬝ᵥ A))⁻¹ • A) ⬝ᵥ (nrm A + nrm B) at hp
  rw [smul_dotProduct, smul_eq_mul] at hp
  exact (mul_pos_iff_of_pos_left hsa).mp hp
end CodexW89255
theorem inProj_dot {X : E3} {f : E3 × E3} (hn : enormal X f ≠ 0) {x : V3} (hx : x ∈ S2) (hp : InProj X f x) :
    x ⬝ᵥ enormal X f = 0 ∧
      0 < x ⬝ᵥ (nrm (WithLp.ofLp (f.1 - X)) + nrm (WithLp.ofLp (f.2 - X))) := by
  obtain ⟨τ, hτ, hh⟩ := hp
  refine ⟨CodexW74780.seg_orth hτ.ne' hh, ?_⟩
  let A := WithLp.ofLp (f.1 - X)
  let B := WithLp.ofLp (f.2 - X)
  have hn' : A ⨯₃ B ≠ 0 := hn
  have hA := CodexW89255.dot_pos hn'
  have hB : 0 < B ⬝ᵥ (nrm A + nrm B) := by
    have hc : B ⨯₃ A ≠ 0 := by
      rw [← cross_anticomm A B]
      exact neg_ne_zero.mpr hn'
    simpa only [add_comm] using CodexW89255.dot_pos hc
  obtain ⟨u, v, hu, hv, huv, _, hlin⟩ := CodexW74780.seg_ray hh
  have he := congrArg (fun z : V3 => z ⬝ᵥ (nrm A + nrm B)) hlin
  change (τ • x) ⬝ᵥ (nrm A + nrm B) =
    (u • A + v • B) ⬝ᵥ (nrm A + nrm B) at he
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at he
  have hp : 0 < u * (A ⬝ᵥ (nrm A + nrm B)) +
      v * (B ⬝ᵥ (nrm A + nrm B)) := by
    by_cases hz : u = 0
    · have hv' : v = 1 := by linarith
      simpa only [hz, hv', zero_mul, one_mul, zero_add] using hB
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu (Ne.symm hz)) hA)
        (mul_nonneg hv hB.le)
  change 0 < x ⬝ᵥ (nrm A + nrm B)
  exact (mul_pos_iff_of_pos_left hτ).mp (he.symm ▸ hp)
theorem fpar_spec {X : E3} {f : E3 × E3} (hn : enormal X f ≠ 0) {x : V3} (hp : InProj X f x) :
    0 ≤ fpar X f x ∧ fpar X f x ≤ 1 ∧
      ∃ τ : ℝ, 0 < τ ∧ X + τ • vec x = f.1 + fpar X f x • (f.2 - f.1) := by
  obtain ⟨τ, hτ, hh⟩ := hp
  obtain ⟨a, b, ha, hb, hab, heq, hlin⟩ := CodexW74780.seg_ray hh
  let A := WithLp.ofLp (f.1 - X)
  let B := WithLp.ofLp (f.2 - X)
  have hn' : B ⨯₃ A ≠ 0 := by
    rw [← cross_anticomm]
    exact neg_ne_zero.mpr hn
  have hs := congrArg (CodexW74780.coef B A) hlin
  rw [CodexW74780.coef_smul, add_comm, CodexW74780.coef_vals hn'] at hs
  have ht := CodexW74780.ray_time hn hh
  change τ * (CodexW74780.coef A B x + CodexW74780.coef B A x) = 1 at ht
  have hd : CodexW74780.coef A B x + CodexW74780.coef B A x ≠ 0 := by
    intro h
    rw [h, mul_zero] at ht
    exact zero_ne_one ht
  have hf : fpar X f x = b := by
    change CodexW74780.coef B A x /
      (CodexW74780.coef A B x + CodexW74780.coef B A x) = b
    apply (div_eq_iff hd).2
    apply mul_left_cancel₀ hτ.ne'
    rw [hs, mul_left_comm τ b, ht, mul_one]
  rw [hf]
  refine ⟨hb, by linarith, τ, hτ, ?_⟩
  calc
    X + τ • vec x = a • f.1 + b • f.2 := heq.symm
    _ = f.1 + b • (f.2 - f.1) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      module
theorem fpar_inj {X : E3} {f : E3 × E3} (hn : enormal X f ≠ 0) {x y : V3} (hx : x ∈ S2) (hy : y ∈ S2)
    (hpx : InProj X f x) (hpy : InProj X f y) (h : fpar X f x = fpar X f y) : x = y := by
  obtain ⟨t, ht, htx⟩ := (fpar_spec hn hpx).2.2
  obtain ⟨u, hu, huy⟩ := (fpar_spec hn hpy).2.2
  have he : t • vec x = u • vec y := by
    apply add_left_cancel (a := X)
    rw [htx, huy, h]
  have he' : t • x = u • y := by
    simpa only [vec, WithLp.ofLp_smul, WithLp.ofLp_toLp] using
      congrArg WithLp.ofLp he
  have hs := congrArg (fun z : V3 => z ⬝ᵥ z) he'
  change x ⬝ᵥ x = 1 at hx
  change y ⬝ᵥ y = 1 at hy
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hy, mul_one] at hs
  have htu : t = u := by
    rcases mul_self_eq_mul_self_iff.mp hs with heq | heq
    · exact heq
    · linarith
  rw [← htu] at he'
  funext i
  have hi : t * x i = t * y i := congrFun he' i
  exact mul_left_cancel₀ (ne_of_gt ht) hi
theorem fpar_sarc {X : E3} {f : E3 × E3} (hn : enormal X f ≠ 0) {p q u : V3} (hp : p ∈ S2) (hq : q ∈ S2)
    (hu : u ∈ S2) (hpp : InProj X f p) (hpq : InProj X f q) (hpu : InProj X f u)
    (h₁ : fpar X f p < fpar X f u) (h₂ : fpar X f u < fpar X f q) : u ∈ sarc p q := by
  obtain ⟨_, _, tp, htp, hep⟩ := fpar_spec hn hpp
  obtain ⟨_, _, tq, htq, heq⟩ := fpar_spec hn hpq
  obtain ⟨_, _, tu, htu, heu⟩ := fpar_spec hn hpu
  let a := (fpar X f q - fpar X f u) * tp
  let b := (fpar X f u - fpar X f p) * tq
  let c := (fpar X f q - fpar X f p) * tu
  have ha : 0 < a := mul_pos (sub_pos.mpr h₂) htp
  have hb : 0 < b := mul_pos (sub_pos.mpr h₁) htq
  have hc : 0 < c := mul_pos (sub_pos.mpr (h₁.trans h₂)) htu
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨hu, b / (a + b), ⟨le_of_lt (div_pos hb hab), ?_⟩,
    (a + b) / c, div_pos hab hc, ?_⟩
  · exact (div_le_one hab).2 (by linarith)
  · ext i
    have ep := congrArg (fun z : E3 => WithLp.ofLp z i) hep
    have eq := congrArg (fun z : E3 => WithLp.ofLp z i) heq
    have eu := congrArg (fun z : E3 => WithLp.ofLp z i) heu
    change WithLp.ofLp X i + tp * p i =
      WithLp.ofLp f.1 i + fpar X f p * (WithLp.ofLp f.2 i - WithLp.ofLp f.1 i) at ep
    change WithLp.ofLp X i + tq * q i =
      WithLp.ofLp f.1 i + fpar X f q * (WithLp.ofLp f.2 i - WithLp.ofLp f.1 i) at eq
    change WithLp.ofLp X i + tu * u i =
      WithLp.ofLp f.1 i + fpar X f u * (WithLp.ofLp f.2 i - WithLp.ofLp f.1 i) at eu
    have hlin : c * u i = a * p i + b * q i := by
      dsimp [a, b, c]
      linear_combination (fpar X f q - fpar X f p) * eu -
        (fpar X f q - fpar X f u) * ep - (fpar X f u - fpar X f p) * eq
    change u i = (a + b) / c * ((1 - b / (a + b)) * p i + b / (a + b) * q i)
    calc
      u i = (a * p i + b * q i) / c :=
        (eq_div_iff (ne_of_gt hc)).2 (by nlinarith [hlin])
      _ = (a + b) / c * ((1 - b / (a + b)) * p i + b / (a + b) * q i) := by
        field_simp
        <;> ring
namespace CodexW505
lemma not_between {X : E3} {f : E3 × E3} (hn : enormal X f ≠ 0)
    {N : Finset V3} {p q r : {p // p ∈ arrPts N}}
    (hpq : (arrGraph N).Adj p q)
    (hpp : InProj X f p.1) (hpq' : InProj X f q.1) (hpr : InProj X f r.1) :
    ¬ (fpar X f p.1 < fpar X f r.1 ∧ fpar X f r.1 < fpar X f q.1) := by
  rintro ⟨h₁, h₂⟩
  have hr := fpar_sarc hn (CodexW52400.unit p.2) (CodexW52400.unit q.2)
    (CodexW52400.unit r.2) hpp hpq' hpr h₁ h₂
  rcases (CodexW52400.adj hpq).2.2 r.1 r.2 hr with h | h
  · have he := congrArg (fpar X f) h
    linarith
  · have he := congrArg (fpar X f) h
    linarith
end CodexW505
theorem fpar_opposite {X : E3} {f : E3 × E3} (hn : enormal X f ≠ 0) {N : Finset V3}
    {v w w' : {p // p ∈ arrPts N}} (hw : (arrGraph N).Adj v w) (hw' : (arrGraph N).Adj v w') (hne : w ≠ w')
    (hv : InProj X f v.1) (hpw : InProj X f w.1) (hpw' : InProj X f w'.1) :
    (fpar X f w.1 - fpar X f v.1) * (fpar X f w'.1 - fpar X f v.1) < 0 := by
  have hvw : fpar X f v.1 ≠ fpar X f w.1 := by
    intro h
    exact hw.ne (Subtype.ext (fpar_inj hn (CodexW52400.unit v.2)
      (CodexW52400.unit w.2) hv hpw h))
  have hvw' : fpar X f v.1 ≠ fpar X f w'.1 := by
    intro h
    exact hw'.ne (Subtype.ext (fpar_inj hn (CodexW52400.unit v.2)
      (CodexW52400.unit w'.2) hv hpw' h))
  have hww' : fpar X f w.1 ≠ fpar X f w'.1 := by
    intro h
    exact hne (Subtype.ext (fpar_inj hn (CodexW52400.unit w.2)
      (CodexW52400.unit w'.2) hpw hpw' h))
  have h₁ := CodexW505.not_between hn hw hv hpw hpw'
  have h₂ := CodexW505.not_between hn hw.symm hpw hv hpw'
  have h₃ := CodexW505.not_between hn hw' hv hpw' hpw
  have h₄ := CodexW505.not_between hn hw'.symm hpw' hv hpw
  have hord :
      (fpar X f w.1 < fpar X f v.1 ∧ fpar X f v.1 < fpar X f w'.1) ∨
      (fpar X f w'.1 < fpar X f v.1 ∧ fpar X f v.1 < fpar X f w.1) := by
    grind only
  rcases hord with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr ha)
namespace CodexW68769
lemma ends {X : E3} {e : E3 × E3} (hX : X ∉ edgeSeg e)
    {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0) (hne : a ≠ b)
    (h : ∀ x ∈ sarc a b, x ≠ a → x ≠ b → InProj X e x) :
    InProj X e a ∧ InProj X e b := by
  let f : E3 → V3 := fun z => nrm (WithLp.ofLp (z - X))
  have hn (z : E3) (hz : z ∈ edgeSeg e) : WithLp.ofLp (z - X) ≠ 0 := by
    intro he
    have he' : z = X := sub_eq_zero.mp ((WithLp.ofLp_eq_zero 2).mp he)
    exact hX (he' ▸ hz)
  have hc : ContinuousOn f (edgeSeg e) := by
    intro z hz
    exact (ContinuousAt.comp (f := fun w : E3 => WithLp.ofLp (w - X)) (x := z)
      (CodexW69834.continuous_nrm (hn z hz)) (by fun_prop)).continuousWithinAt
  have hclosed : IsClosed (f '' edgeSeg e) :=
    ((CodexW74780.compact_edge e).image_of_continuousOn hc).isClosed
  obtain ⟨hpath, heq⟩ := CodexW74780.arc_path_facts ha hb hab hne
  have hi : CodexW79356.path a b '' Ioo (0 : ℝ) 1 ⊆ f '' edgeSeg e := by
    intro x hx
    have hx' : x ∈ sarc a b ∧ x ≠ a ∧ x ≠ b := by
      rw [← heq] at hx
      exact hx
    obtain ⟨t, ht, htE⟩ := h x hx'.1 hx'.2.1 hx'.2.2
    refine ⟨X + t • vec x, htE, ?_⟩
    change nrm (WithLp.ofLp (X + t • vec x - X)) = x
    simpa [vec, CodexW18681.nrm_scale x ht, CodexW37217.unit_nrm hx'.1.1]
  have hfull : CodexW79356.path a b '' Icc (0 : ℝ) 1 ⊆ f '' edgeSeg e := by
    rw [← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    exact (image_closure_subset_closure_image hpath).trans
      ((closure_mono hi).trans hclosed.closure_subset)
  have hback : ∀ x ∈ f '' edgeSeg e, InProj X e x := by
    rintro x ⟨z, hz, rfl⟩
    let r : ℝ := Real.sqrt (WithLp.ofLp (z - X) ⬝ᵥ WithLp.ofLp (z - X))
    have hr : 0 < r := Real.sqrt_pos.mpr (CodexW69834.self_pos (hn z hz))
    refine ⟨r, hr, ?_⟩
    have he : r • nrm (WithLp.ofLp (z - X)) = WithLp.ofLp (z - X) := by
      change r • (r⁻¹ • WithLp.ofLp (z - X)) = _
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have he' : r • vec (f z) = z - X := by
      simpa [vec, f] using congrArg (WithLp.toLp 2) he
    simpa only [he', add_sub_cancel] using hz
  constructor
  · apply hback a
    apply hfull
    exact ⟨0, by norm_num, by simp [CodexW79356.path, CodexW37217.unit_nrm ha]⟩
  · apply hback b
    apply hfull
    exact ⟨1, by norm_num, by simp [CodexW79356.path, CodexW37217.unit_nrm hb]⟩
end CodexW68769
/-- The ends of a separating arc point at its carrier. -/
theorem car_inProj {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {p q : {p // p ∈ arrPts (normals2 X edges)}}
    (hpq : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q) :
    InProj X (car faces edges X p.1 q.1) p.1 ∧ InProj X (car faces edges X p.1 q.1) q.1 := by
  have hc := (car_spec hP hX hpq).1
  have hadj := (CodexW89657.sep_adj_iff.mp hpq).1
  apply CodexW68769.ends (fun hx => hX.1 ((hP.2.1 _ hc.1).2 hx))
    (CodexW52400.unit p.2) (CodexW52400.unit q.2) (CodexW52400.adj hadj).1
    (fun he => hadj.ne (Subtype.ext he))
  intro x hx hxp hxq
  exact ⟨tHit (surface faces) X x, (hit_spec hP hX hx.1).1, hc.2 x hx hxp hxq⟩
namespace CodexW38100
lemma proj_inj {X : E3} {e : E3 × E3} {n x y : V3}
    (hc : enormal X e ⨯₃ n ≠ 0) (hn : enormal X e ≠ 0)
    (hx : x ∈ S2) (hy : y ∈ S2) (hxn : x ⬝ᵥ n = 0) (hyn : y ⬝ᵥ n = 0)
    (hpx : InProj X e x) (hpy : InProj X e y) : x = y := by
  have hd := inProj_dot hn hx hpx
  have hd' := inProj_dot hn hy hpy
  have hxc : x ⨯₃ nrm (enormal X e ⨯₃ n) = 0 := by
    simp [nrm, cross_cross_eq_smul_sub_smul', hxn, dotProduct_comm (enormal X e) x, hd.1]
  have hyc : y ⨯₃ nrm (enormal X e ⨯₃ n) = 0 := by
    simp [nrm, cross_cross_eq_smul_sub_smul', hyn, dotProduct_comm (enormal X e) y, hd'.1]
  have he : x = y ∨ x = -y := by
    rcases CodexW52400.parallel hx (nrm_mem_S2 hc) hxc with h | h <;>
      rcases CodexW52400.parallel hy (nrm_mem_S2 hc) hyc with h' | h' <;>
      simp [h, h']
  rcases he with he | he
  · exact he
  · have hp := hd.2
    rw [he, neg_dotProduct] at hp
    linarith [hd'.2]
end CodexW38100
/-- **Counting.** Good edges in the plane of a circle and Q-points of the circle give different good edges. -/
theorem count_good {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {n : V3} (hn : n ≠ 0) {T : Finset (E3 × E3)} {S : Finset V3}
    (hT : ∀ e ∈ T, IsGood faces edges X e ∧ enormal X e ⨯₃ n = 0)
    (hS : ∀ q ∈ S, IsQ faces edges X n q) :
    T.card + S.card ≤ {e | e ∈ edges ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)}.ncard := by
  classical
  have hchoice : ∀ q : {q // q ∈ S},
      ∃ p w : {p // p ∈ arrPts (normals2 X edges)}, p.1 = q.1 ∧
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p w ∧ w.1 ⬝ᵥ n ≠ 0 :=
    fun q => (hS q.1 q.2).2
  choose p w he hadj hleave using hchoice
  let g : {q // q ∈ S} → E3 × E3 := fun q => car faces edges X (p q).1 (w q).1
  have hg : ∀ q, IsGood faces edges X (g q) := fun q => (car_spec hP hX (hadj q)).2
  have hd : ∀ q, enormal X (g q) ≠ 0 ∧ q.1 ⬝ᵥ enormal X (g q) = 0 ∧
      (w q).1 ⬝ᵥ enormal X (g q) = 0 := by
    intro q
    simpa only [g, he q] using car_dot hP hX (hadj q)
  have hp : ∀ q, InProj X (g q) q.1 := by
    intro q
    simpa only [g, he q] using (car_inProj hP hX (hadj q)).1
  have hu : ∀ q : {q // q ∈ S}, q.1 ∈ S2 := by
    intro q
    rw [← he q]
    exact CodexW52400.unit (p q).2
  have hc : ∀ q, enormal X (g q) ⨯₃ n ≠ 0 := by
    intro q hz
    apply hleave q
    have hz' : n ⨯₃ enormal X (g q) = 0 := by
      rw [← cross_anticomm (enormal X (g q)) n, hz, neg_zero]
    exact CodexW52400.same_plane hn hz' (hd q).2.2 (hd q).1
  have hinj : Function.Injective g := by
    intro q r hqr
    apply Subtype.ext
    apply CodexW38100.proj_inj (hc q) (hd q).1 (hu q) (hu r)
      (hS q.1 q.2).1 (hS r.1 r.2).1 (hp q)
    rw [hqr]
    exact hp r
  have hdis : Disjoint T (Finset.univ.image g) := by
    apply Finset.disjoint_left.mpr
    intro e heT heI
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp heI
    exact hc q (hT (g q) heT).2
  have hsub : (↑(T ∪ Finset.univ.image g) : Set (E3 × E3)) ⊆
      {e | e ∈ edges ∧
        0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)} := by
    intro e heU
    rcases Finset.mem_union.mp heU with heT | heI
    · exact (hT e heT).1
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp heI
      exact hg q
  have hfinite : {e | e ∈ edges ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)}.Finite :=
    edges.finite_toSet.subset (fun _ heE => heE.1)
  have hcard := Set.ncard_le_ncard hsub hfinite
  simpa only [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] using hcard
namespace CodexW94632
lemma component_cap {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N)
    {β : Type*} {L : V3 → β} (hL : LocConstOff N L)
    (hcap : ∀ b : β, ∃ c : V3, ∃ δ > 0,
      ∀ x ∈ S2, x ∉ circUnion N → L x = b → δ ≤ x ⬝ᵥ c) (x₀ : V3) :
    ∃ c : V3, ∃ δ > 0,
      closure (connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀) ⊆
        {x | δ ≤ x ⬝ᵥ c} := by
  classical
  obtain ⟨U, hU, hUR⟩ := isOpen_face (isSphereDrawing_sep hN L) x₀
  rw [← hUR]
  by_cases hne : (U ∩ S2).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := closure_nonempty_iff.mp
      ⟨x, CodexW63390.face_dense hN hU hx⟩
    obtain ⟨c, δ, hδ, hc⟩ := hcap (L y)
    have hclosed : IsClosed {z : V3 | δ ≤ z ⬝ᵥ c} :=
      isClosed_le continuous_const (by fun_prop)
    refine ⟨c, δ, hδ, closure_minimal ?_ hclosed⟩
    have hsub : (U ∩ S2) \ circUnion N ⊆ {z | δ ≤ z ⬝ᵥ c} := by
      intro z hz
      apply hc z hz.1.2 hz.2
      exact label_const_face hN hcov hL x₀ (hUR ▸ hz.1) (hUR ▸ hy.1) hz.2 hy.2
    intro z hz
    exact closure_minimal hsub hclosed (CodexW63390.face_dense hN hU hz)
  · refine ⟨0, 1, zero_lt_one, ?_⟩
    simp only [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]
lemma strip_component {n m : V3} (hn : n ≠ 0) (hm : m ≠ 0)
    (hmn : m ⬝ᵥ n = 0) {D K : Set V3} (hK : IsClosed K)
    (hmiss : ∀ x ∈ S2, x ⬝ᵥ n = 0 → 0 ≤ x ⬝ᵥ m → x ∉ K)
    (hD : ∀ x ∈ D, x ⬝ᵥ n = 0 ∨ x ∈ K) :
    ∃ x₀ a, a ∈ S2 ∧
      a ∈ closure (connectedComponentIn (S2 \ D) x₀) ∧
      -a ∈ closure (connectedComponentIn (S2 \ D) x₀) := by
  let a := n ⨯₃ m
  have hnn := CodexW69834.self_pos hn
  have hmm := CodexW69834.self_pos hm
  have hnm : n ⬝ᵥ m = 0 := by rw [dotProduct_comm]; exact hmn
  have ha : a ≠ 0 := by
    intro he
    have hh := cross_dot_cross n m n m
    change a ⬝ᵥ a = _ at hh
    rw [he, zero_dotProduct, hmn, hnm] at hh
    nlinarith
  have haa := CodexW69834.self_pos ha
  have han : a ⬝ᵥ n = 0 := by dsimp [a]; rw [dotProduct_comm]; exact dot_self_cross _ _
  have ham : a ⬝ᵥ m = 0 := by dsimp [a]; rw [dotProduct_comm]; exact dot_cross_self _ _
  have hna : n ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact han
  have hma : m ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact ham
  let p : ℝ × ℝ → V3 := fun z => z.2 • a + (1 - |z.2|) • m + z.1 • n
  have hpne (z : ℝ × ℝ) : p z ≠ 0 := by
    intro he
    have hh := congrArg (fun x : V3 => x ⬝ᵥ a) he
    simp only [p, add_dotProduct, smul_dotProduct, smul_eq_mul, hma, hna, mul_zero,
      add_zero, zero_dotProduct] at hh
    have hz : z.2 = 0 := (mul_eq_zero.mp hh).resolve_right haa.ne'
    have hh' := congrArg (fun x : V3 => x ⬝ᵥ m) he
    simp [p, hz, add_dotProduct, smul_dotProduct, hnm] at hh'
    exact hm hh'
  let f : ℝ × ℝ → V3 := fun z => nrm (p z)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (CodexW69834.continuous_nrm (hpne z)).comp (by dsimp [p]; fun_prop)
  have hfzero (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : f (0,t) ∉ K := by
    apply hmiss _ (nrm_mem_S2 (hpne (0,t)))
    · simp [f, p, nrm, smul_dotProduct, add_dotProduct, han, hmn]
    · have ht' : 0 ≤ 1 - |t| := by
        have : |t| ≤ 1 := abs_le.mpr ht
        linarith
      dsimp [f, p, nrm]
      simp only [zero_smul, add_zero, smul_dotProduct, add_dotProduct, smul_eq_mul, ham,
        mul_zero, zero_add]
      positivity
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1, f (s,t) ∉ K := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact hf.continuousAt.eventually (hK.isOpen_compl.mem_nhds (hfzero t ht))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hev
  let R : Set (ℝ × ℝ) := Ioo (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1
  have hpre : IsPreconnected (f '' R) :=
    (isPreconnected_Ioo.prod isPreconnected_Icc).image f hf.continuousOn
  have hsub : f '' R ⊆ S2 \ D := by
    rintro x ⟨⟨s,t⟩, ⟨hs,ht⟩, rfl⟩
    refine ⟨nrm_mem_S2 (hpne (s,t)), ?_⟩
    intro hx
    rcases hD _ hx with hz | hk
    · have hz' := CodexW69834.nrm_dot_zero (hpne (s,t)) hz
      have : s * (n ⬝ᵥ n) = 0 := by
        simpa [p, add_dotProduct, smul_dotProduct, han, hmn] using hz'
      exact (mul_pos hs.1 hnn).ne' this
    · apply he (by simpa [Real.dist_eq, abs_of_pos hs.1] using hs.2) t ht hk
  have hmid : f (ε/2,0) ∈ f '' R := by
    refine ⟨(ε/2,0), ⟨⟨by positivity, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  have hcsub := hpre.subset_connectedComponentIn hmid hsub
  have hend (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      f (0,t) ∈ closure (connectedComponentIn (S2 \ D) (f (ε/2,0))) := by
    have hc : Continuous (fun s : ℝ => f (s,t)) := hf.comp (by fun_prop)
    apply mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    exact hcsub ⟨(s,t), ⟨hs,ht⟩, rfl⟩
  refine ⟨f (ε/2,0), nrm a, nrm_mem_S2 ha, ?_, ?_⟩
  · simpa [f, p] using hend 1 ⟨by norm_num, le_rfl⟩
  · simpa [f, p, nrm, neg_dotProduct, dotProduct_neg] using
      hend (-1) ⟨le_rfl, by norm_num⟩
end CodexW94632
/-- **Every closed half of a circle holds a Q-point.** -/
theorem exists_Q_half {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {n : V3} (hnN : n ∈ normals2 X edges) {m : V3} (hm : m ≠ 0) (hmn : m ⬝ᵥ n = 0) :
    ∃ q, IsQ faces edges X n q ∧ 0 ≤ q ⬝ᵥ m := by
  classical
  by_contra hq
  have hno (q : V3) (hq' : IsQ faces edges X n q) : ¬ 0 ≤ q ⬝ᵥ m := by
    intro h
    exact hq ⟨q, hq', h⟩
  let N := normals2 X edges
  let L := label faces edges X
  let G := sepG N L
  let pos := sepPos N L
  have hN : ∀ k ∈ N, k ≠ 0 := normals2_ne_zero X edges
  have hn : n ≠ 0 := hN n hnN
  have hd : IsSphereDrawing G pos := isSphereDrawing_sep hN L
  let K : Set V3 := ⋃ (u : SepV N L) (v : SepV N L) (_ : G.Adj u v)
    (_ : pos u ⬝ᵥ n ≠ 0 ∨ pos v ⬝ᵥ n ≠ 0), sarc (pos u) (pos v)
  have hK : IsClosed K := by
    apply isClosed_iUnion_of_finite
    intro u
    apply isClosed_iUnion_of_finite
    intro v
    apply isClosed_iUnion_of_finite
    intro huv
    apply isClosed_iUnion_of_finite
    intro hh
    apply isClosed_sarc
    intro t ht
    have he : (1-t) • pos u + t • pos v = pos u + t • (pos v - pos u) := by module
    rw [he]
    exact CodexW69834.chord_ne (hd.unit u) (hd.unit v) (hd.anti huv) t
  have hmiss : ∀ x ∈ S2, x ⬝ᵥ n = 0 → 0 ≤ x ⬝ᵥ m → x ∉ K := by
    intro x hx hxn hxm hxK
    obtain ⟨u, hxK⟩ := mem_iUnion.mp hxK
    obtain ⟨v, hxK⟩ := mem_iUnion.mp hxK
    obtain ⟨huv, hxK⟩ := mem_iUnion.mp hxK
    obtain ⟨hout, hxarc⟩ := mem_iUnion.mp hxK
    have huv' : (sepGraph N L).Adj u.1 v.1 := huv
    have harr := (CodexW89657.sep_adj_iff.mp huv').1
    have he : x = pos u ∨ x = pos v := by
      by_contra hh
      push Not at hh
      have hall := CodexW74780.plane_on_arc hN harr hxarc hh.1 hh.2 hnN hxn
      have hu : pos u ∈ sarc (pos u) (pos v) := by
        exact ⟨hd.unit u, 0, ⟨le_rfl, zero_le_one⟩, 1, zero_lt_one, by simp⟩
      have hv : pos v ∈ sarc (pos u) (pos v) := by
        exact ⟨hd.unit v, 1, ⟨zero_le_one, le_rfl⟩, 1, zero_lt_one, by simp⟩
      exact hout.elim (fun h => h (hall _ hu)) (fun h => h (hall _ hv))
    rcases he with rfl | rfl
    · have hvn : pos v ⬝ᵥ n ≠ 0 := hout.resolve_left (not_not.mpr hxn)
      exact hno (pos u) ⟨hxn, u.1, v.1, rfl, huv', hvn⟩ hxm
    · have hun : pos u ⬝ᵥ n ≠ 0 := hout.resolve_right (not_not.mpr hxn)
      exact hno (pos v) ⟨hxn, v.1, u.1, rfl, huv'.symm, hun⟩ hxm
  have hD : ∀ x ∈ drawSet G pos, x ⬝ᵥ n = 0 ∨ x ∈ K := by
    intro x hx
    by_cases hxn : x ⬝ᵥ n = 0
    · exact Or.inl hxn
    right
    rcases hx with ⟨u, rfl⟩ | hx
    · obtain ⟨v, huv⟩ := u.2
      let v' : SepV N L := ⟨v, u.1, huv.symm⟩
      apply mem_iUnion.mpr ⟨u, ?_⟩
      apply mem_iUnion.mpr ⟨v', ?_⟩
      apply mem_iUnion.mpr ⟨huv, ?_⟩
      apply mem_iUnion.mpr ⟨Or.inl hxn, ?_⟩
      exact ⟨hd.unit u, 0, ⟨le_rfl, zero_le_one⟩, 1, zero_lt_one, by simp⟩
    · obtain ⟨u, hx⟩ := mem_iUnion.mp hx
      obtain ⟨v, hx⟩ := mem_iUnion.mp hx
      obtain ⟨huv, hx⟩ := mem_iUnion.mp hx
      have hout : pos u ⬝ᵥ n ≠ 0 ∨ pos v ⬝ᵥ n ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hxn (CodexW52400.arc_plane hh.1 hh.2 hx)
      exact mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨v,
        mem_iUnion.mpr ⟨huv, mem_iUnion.mpr ⟨hout, hx⟩⟩⟩⟩
  obtain ⟨x₀, a, ha, hapos, haneg⟩ := CodexW94632.strip_component hn hm hmn hK hmiss hD
  have hL : LocConstOff N L :=
    locConstOff_mono (fun k hk => Finset.mem_union_left _ hk) (locConst_label hP hX)
  obtain ⟨c, δ, hδ, hc⟩ := CodexW94632.component_cap hN (covers_normals2 X edges)
    hL (label_cap2 hP hX) x₀
  have hp := hc hapos
  have hn' := hc haneg
  change δ ≤ a ⬝ᵥ c at hp
  change δ ≤ (-a) ⬝ᵥ c at hn'
  rw [neg_dotProduct] at hn'
  linarith
/-- An end of a stretch of separating arcs along a circle is a Q-point (no vertex has degree one). -/
theorem stretch_end_Q {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {n : V3} (hn : n ≠ 0) {v w w' : {p // p ∈ arrPts (normals2 X edges)}}
    (hvn : v.1 ⬝ᵥ n = 0) (hwn : w.1 ⬝ᵥ n = 0) (hw'n : w'.1 ⬝ᵥ n = 0)
    (hvw : (sepGraph (normals2 X edges) (label faces edges X)).Adj v w)
    (hvw' : (arrGraph (normals2 X edges)).Adj v w') (hne : w' ≠ w)
    (hnot : ¬ (sepGraph (normals2 X edges) (label faces edges X)).Adj v w') :
    IsQ faces edges X n v.1 := by
  classical
  let N := normals2 X edges
  let L := label faces edges X
  let V : SepV N L := ⟨v, w, hvw⟩
  let W : SepV N L := ⟨w, v, hvw.symm⟩
  have hL : LocConstOff N L :=
    locConstOff_mono (fun k hk => Finset.mem_union_left _ hk) (locConst_label hP hX)
  have hdeg := sep_degree_ne_one (normals2_ne_zero X edges) (covers_normals2 X edges) hL V
  have hex : ∃ z : {p // p ∈ arrPts N}, (sepGraph N L).Adj v z ∧ z ≠ w := by
    by_contra hh
    push Not at hh
    apply hdeg
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨W, hvw, ?_⟩
    intro z hz
    apply Subtype.ext
    exact hh z.1 hz
  obtain ⟨z, hz, hzw⟩ := hex
  by_cases hzn : z.1 ⬝ᵥ n = 0
  · have hzw' : z ≠ w' := by
      intro he
      apply hnot
      simpa only [he] using hz
    have hwarr := (CodexW89657.sep_adj_iff.mp hvw).1
    have hzarr := (CodexW89657.sep_adj_iff.mp hz).1
    have h₁ := arr_opposite hwarr hvw' hne.symm hn hvn hwn hw'n
    have h₂ := arr_opposite hwarr hzarr hzw.symm hn hvn hwn hzn
    have h₃ := arr_opposite hvw' hzarr hzw'.symm hn hvn hw'n hzn
    have hp := mul_pos_of_neg_of_neg h₁ h₂
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg (w.1 ⬝ᵥ (n ⨯₃ v.1))) h₃.le
    exfalso
    nlinarith only [hp, hm]
  · exact ⟨hvn, v, z, rfl, hz, hzn⟩
/-- Every point of a circle of the arrangement has a second arc along the circle. -/
theorem other_arc {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {n : V3} (hnN : n ∈ N)
    {v w : {p // p ∈ arrPts N}} (hvn : v.1 ⬝ᵥ n = 0) (hwn : w.1 ⬝ᵥ n = 0) (hvw : (arrGraph N).Adj v w) :
    ∃ w' : {p // p ∈ arrPts N}, (arrGraph N).Adj v w' ∧ w'.1 ⬝ᵥ n = 0 ∧ w' ≠ w := by
  classical
  let a := v.1
  let b := -w.1
  have ha : a ∈ S2 := CodexW52400.unit v.2
  have hb : b ∈ S2 := by
    simpa [b, S2] using CodexW52400.unit w.2
  have hab : a + b ≠ 0 := by
    intro h
    apply hvw.ne
    apply Subtype.ext
    exact sub_eq_zero.mp (by simpa [a, b, sub_eq_add_neg] using h)
  have hne : a ≠ b := by
    intro h
    apply (CodexW52400.adj hvw).1
    change a + w.1 = 0
    simp [h, b]
  let f := CodexW79356.path a b
  have hf0 : f 0 = a := by
    simp [f, CodexW79356.path, CodexW37217.unit_nrm ha]
  have hf1 : f 1 = b := by
    simp [f, CodexW79356.path, CodexW37217.unit_nrm hb]
  have hinj : Function.Injective f := CodexW79356.path_inj ha hb hab hne
  have hfin := Set.Finite.preimage hinj.injOn (arrPts N).finite_toSet
  let T := hfin.toFinset
  have hT : ∀ t, t ∈ T ↔ f t ∈ arrPts N := fun t => hfin.mem_toFinset
  have h1 : (1 : ℝ) ∈ T := by
    apply (hT 1).mpr
    rw [hf1]
    exact CodexW79356.neg_mem w.2
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (T.filter (0 < ·)) id
    ⟨1, Finset.mem_filter.mpr ⟨h1, zero_lt_one⟩⟩
  obtain ⟨huT, hu0⟩ := Finset.mem_filter.mp hu
  let q : {p // p ∈ arrPts N} := ⟨f u, (hT u).mp huT⟩
  have hdot (t : ℝ) : 0 < f t ⬝ᵥ (a + b) := CodexW79356.path_dot ha hb hab t
  have hfn (t : ℝ) : f t ⬝ᵥ n = 0 := by
    simp [f, CodexW79356.path, nrm, smul_dotProduct, add_dotProduct,
      a, b, hvn, hwn]
  refine ⟨q, ?_, hfn u, ?_⟩
  · refine ⟨?_, Or.inl ⟨?_, ⟨n, hnN, hvn, hfn u⟩, ?_⟩⟩
    · intro h
      have he : f 0 = f u := hf0.trans (congrArg Subtype.val h)
      exact hu0.ne (hinj he)
    · intro h
      have hz := congrArg (fun z : V3 => z ⬝ᵥ (a + b)) h
      have hzero := hdot 0
      have hpos := hdot u
      rw [hf0] at hzero
      change (a + f u) ⬝ᵥ (a + b) = 0 ⬝ᵥ (a + b) at hz
      rw [add_dotProduct, zero_dotProduct] at hz
      linarith
    · intro r hr hrarc
      have hrarc' : r ∈ sarc (f 0) (f u) := by
        simpa only [hf0] using hrarc
      obtain ⟨t, ht, htr⟩ := (CodexW79356.between ha hb hab hu0).mp hrarc'
      change f t = r at htr
      by_cases ht0 : t = 0
      · exact Or.inl (by simpa [ht0, hf0] using htr.symm)
      · have htT : t ∈ T := (hT t).mpr (by rw [htr]; exact hr)
        have hut : u ≤ t := hmin t
          (Finset.mem_filter.mpr ⟨htT, lt_of_le_of_ne ht.1 (Ne.symm ht0)⟩)
        have htu : t = u := le_antisymm ht.2 hut
        exact Or.inr (by simpa [q, htu] using htr.symm)
  · intro h
    have hp := hdot u
    have hn := hdot 1
    rw [hf1] at hn
    have he : f u = w.1 := congrArg Subtype.val h
    rw [he] at hp
    change 0 < (-w.1) ⬝ᵥ (a + b) at hn
    rw [neg_dotProduct] at hn
    linarith
/-- Along a separating arc, the first hits converge at an end to a point of the carrier. -/
theorem arc_limit {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {v w : {p // p ∈ arrPts (normals2 X edges)}}
    (hvw : (sepGraph (normals2 X edges) (label faces edges X)).Adj v w) :
    ∃ τ : ℝ, 0 < τ ∧ X + τ • vec v.1 ∈ edgeSeg (car faces edges X v.1 w.1) ∧
      ∀ η > 0, ∃ δ > 0, ∀ x ∈ sarc v.1 w.1, x ≠ v.1 → x ≠ w.1 → dist x v.1 < δ →
        |tHit (surface faces) X x - τ| < η := by
  let e := car faces edges X v.1 w.1
  let A := WithLp.ofLp (e.1 - X)
  let B := WithLp.ofLp (e.2 - X)
  let k : V3 → ℝ := fun x => CodexW74780.coef A B x + CodexW74780.coef B A x
  have hn : enormal X e ≠ 0 := (car_dot hP hX hvw).1
  obtain ⟨τ, hτ, hmem⟩ := (car_inProj hP hX hvw).1
  have ht : τ * k v.1 = 1 := CodexW74780.ray_time hn hmem
  have hk : k v.1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ht
    norm_num at ht
  have hval : (k v.1)⁻¹ = τ := by
    apply (mul_right_cancel₀ hk)
    rw [inv_mul_cancel₀ hk, ht]
  have hc : ContinuousAt (fun x => (k x)⁻¹) v.1 :=
    ((CodexW74780.coef_cont A B).add (CodexW74780.coef_cont B A)).continuousAt.inv₀ hk
  refine ⟨τ, hτ, hmem, ?_⟩
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨δ, hδ, ?_⟩
  intro x hx hxv hxw hdist
  have hhit := (car_spec hP hX hvw).1.2 x hx hxv hxw
  have htx : tHit (surface faces) X x * k x = 1 := CodexW74780.ray_time hn hhit
  have hkx : k x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at htx
    norm_num at htx
  have heq : tHit (surface faces) X x = (k x)⁻¹ := by
    apply (mul_right_cancel₀ hkx)
    rw [htx, inv_mul_cancel₀ hkx]
  rw [heq, ← hval]
  simpa only [Real.dist_eq] using hclose hdist
/-- Beside a point of a circle that is not a Q-point, the label is constant on each side. -/
theorem side_const {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {n : V3} (hnN : n ∈ normals2 X edges) {v : {p // p ∈ arrPts (normals2 X edges)}} (hvn : v.1 ⬝ᵥ n = 0)
    (hQ : ¬ IsQ faces edges X n v.1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ ε > 0, ∃ F : Set E3, ∀ y ∈ S2, y ∉ circUnion (normals2 X edges) → dist y v.1 < ε →
      0 < σ * (y ⬝ᵥ n) → label faces edges X y = F := by
  classical
  let N := normals2 X edges
  let L := label faces edges X
  have hN : ∀ m ∈ N, m ≠ 0 := normals2_ne_zero X edges
  have hd := isSphereDrawing_arr hN
  have hvS : v.1 ∈ S2 := hd.unit v
  have hv0 : v.1 ≠ 0 := CodexW16071.norm_ne hvS
  have hfix : nrm v.1 = v.1 := CodexW16071.norm_eq hvS
  have hneigh (w : {p // p ∈ arrPts N})
      (hw : (sepGraph N L).Adj v w) : w.1 ⬝ᵥ n = 0 := by
    by_contra hh
    exact hQ ⟨hvn, v, w, rfl, hw, hh⟩
  have hvnear : ∀ᶠ z in 𝓝 v.1, ∀ w : {p // p ∈ arrPts N}, z = w.1 → w = v := by
    rw [Filter.eventually_all]
    intro w
    by_cases hw : w = v
    · exact Filter.Eventually.of_forall (fun _ _ => hw)
    · filter_upwards [eventually_ne_nhds (hd.inj.ne (Ne.symm hw))] with z hz he
      exact (hz he).elim
  have henear : ∀ᶠ z in 𝓝 v.1, ∀ a b : {p // p ∈ arrPts N},
      (sepGraph N L).Adj a b → a ≠ v → b ≠ v → z ∉ sarc a.1 b.1 := by
    simp only [Filter.eventually_all]
    intro a b hab hav hbv
    have hab' := (CodexW89657.sep_adj_iff.mp hab).1
    have hc : IsClosed (sarc a.1 b.1) :=
      isClosed_sarc (fun t _ => CodexW76254.chord_ne (hd.unit a) (hd.unit b) (hd.anti hab') t)
    apply hc.isOpen_compl.mem_nhds
    intro hm
    rcases hd.vert hab' hm with ha | hb
    · exact hav ha.symm
    · exact hbv hb.symm
  have hnear : ∀ᶠ z in 𝓝 v.1,
      z ∈ drawSet (sepG N L) (sepPos N L) → z ⬝ᵥ n = 0 := by
    filter_upwards [hvnear, henear] with z hzv hze hz
    rcases hz with hz | hz
    · obtain ⟨w, rfl⟩ := hz
      have hw := hzv w.1 rfl
      change w.1.1 ⬝ᵥ n = 0
      rw [hw]
      exact hvn
    · obtain ⟨a, b, hab, hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨hab, hz⟩ := mem_iUnion.mp ⟨hab, hz⟩
      have hab' : (sepGraph N L).Adj a.1 b.1 := hab
      change z ∈ sarc a.1.1 b.1.1 at hz
      by_cases ha : a.1 = v
      · have hb : b.1.1 ⬝ᵥ n = 0 := hneigh b.1 (ha ▸ hab')
        exact CodexW52400.arc_plane (by simpa [ha] using hvn) hb hz
      · by_cases hb : b.1 = v
        · have ha' : a.1.1 ⬝ᵥ n = 0 := hneigh a.1 (hb ▸ hab'.symm)
          exact CodexW52400.arc_plane ha' (by simpa [hb] using hvn) hz
        · exact (hze a.1 b.1 hab' ha hb hz).elim
  have hnormnear : ∀ᶠ z in 𝓝 v.1,
      nrm z ∈ drawSet (sepG N L) (sepPos N L) → nrm z ⬝ᵥ n = 0 := by
    exact (CodexW69834.continuous_nrm hv0).eventually
      (show ∀ᶠ z in 𝓝 (nrm v.1),
        z ∈ drawSet (sepG N L) (sepPos N L) → z ⬝ᵥ n = 0 from by
          simpa only [hfix] using hnear)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hnormnear
  let D : Set V3 := Metric.ball v.1 ε ∩ {z | 0 < σ * (z ⬝ᵥ n)}
  have hDzero (z : V3) (hz : z ∈ D) : z ≠ 0 := by
    intro he
    have hh := hz.2
    simp [he] at hh
  have hlin : IsLinearMap ℝ (fun z : V3 => σ * (z ⬝ᵥ n)) := by
    constructor
    · intro a b
      simp only [add_dotProduct]
      ring
    · intro c a
      simp only [smul_dotProduct, smul_eq_mul]
      ring
  have hD : Convex ℝ D := (convex_ball v.1 ε).inter (convex_halfSpace_gt hlin 0)
  have hc : ContinuousOn nrm D := by
    intro z hz
    exact (CodexW69834.continuous_nrm (hDzero z hz)).continuousWithinAt
  have hpre : IsPreconnected (nrm '' D) := hD.isPreconnected.image nrm hc
  have hsub : nrm '' D ⊆ S2 \ drawSet (sepG N L) (sepPos N L) := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨nrm_mem_S2 (hDzero y hy), ?_⟩
    intro hh
    have hz := hb hy.1 hh
    have hypos : 0 < σ * (nrm y ⬝ᵥ n) := by
      have hs := CodexW76254.scale_pos (hDzero y hy)
      have hp := mul_pos hs hy.2
      simpa only [nrm, smul_dotProduct, smul_eq_mul, mul_left_comm σ] using hp
    rw [hz, mul_zero] at hypos
    exact (lt_irrefl 0) hypos
  have hmem (y : V3) (hy : y ∈ S2) (hdy : dist y v.1 < ε)
      (hsy : 0 < σ * (y ⬝ᵥ n)) : y ∈ nrm '' D :=
    ⟨y, ⟨hdy, hsy⟩, CodexW16071.norm_eq hy⟩
  by_cases hex : ∃ x ∈ nrm '' D, x ∉ circUnion N
  · obtain ⟨x, hx, hxU⟩ := hex
    refine ⟨ε, hε, L x, ?_⟩
    intro y hy hyU hdy hsy
    have hyD := hmem y hy hdy hsy
    have hcc := hpre.subset_connectedComponentIn hx hsub
    have hL : LocConstOff N L :=
      locConstOff_mono (Finset.subset_union_left) (locConst_label hP hX)
    exact label_const_face hN (covers_normals2 X edges) hL x (hcc hyD) (hcc hx) hyU hxU
  · refine ⟨ε, hε, ∅, ?_⟩
    intro y hy hyU hdy hsy
    exact (hex ⟨y, hmem y hy hdy hsy, hyU⟩).elim
/-- A face at a lit inner point `P` of an edge `e` either lies in a plane missing `X`, or contains the far half of the
plane of `X` and `e` near `P`. -/
theorem face_at_lit {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {e : E3 × E3} (he : e ∈ edges) (hen : enormal X e ≠ 0) {x : V3} (hx : x ∈ S2)
    (hxe : hit (surface faces) X x ∈ edgeSeg e) (h1 : hit (surface faces) X x ≠ e.1)
    (h2 : hit (surface faces) X x ≠ e.2) {F : Set E3} (hF : F ∈ faces)
    (hcl : hit (surface faces) X x ∈ closure (F \ edgeUnion edges)) :
    (∃ nF : E3, nF ≠ 0 ∧ ∃ cF : ℝ, (∀ p ∈ F, ⟪nF, p⟫ = cF) ∧ ⟪nF, X⟫ ≠ cF) ∨
      ∃ ρ > 0, ∀ q : E3, WithLp.ofLp (q - X) ⬝ᵥ enormal X e = 0 → dist q (hit (surface faces) X x) < ρ →
        1 < CodexW74780.coef (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (q - X)) +
          CodexW74780.coef (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (q - X)) → q ∈ F := by
  classical
  obtain ⟨n, hn, c, hFn, hfill⟩ := face_fill hP hF
  by_cases hnX : ⟪n, X⟫ = c
  · right
    let P := hit (surface faces) X x
    let τ := tHit (surface faces) X x
    have hPeq : P = X + τ • vec x := rfl
    have hspec := hit_spec hP hX hx
    have hτ : 0 < τ := hspec.1
    have hFc : IsClosed F := (hP.1 F hF).1.isClosed
    have hPF : P ∈ F := hFc.closure_subset (closure_mono diff_subset hcl)
    have hPn : ⟪n, P⟫ = c := hFn P hPF
    have hnx : ⟪n, vec x⟫ = 0 := by
      rw [hPeq, inner_add_right, real_inner_smul_right, hnX] at hPn
      have : τ * ⟪n, vec x⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hτ.ne'
    have hxnorm : ‖vec x‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]
      change Real.sqrt (x ⬝ᵥ x) = 1
      rw [show x ⬝ᵥ x = 1 from hx, Real.sqrt_one]
    have hxne : vec x ≠ 0 := by
      intro hz
      simp [hz] at hxnorm
    obtain ⟨ρ, hρ, hball⟩ := edge_ball hP he hxe h1 h2
    obtain ⟨s, hs, hslt⟩ := exists_between (lt_min hρ hτ)
    have hsρ : s < ρ := hslt.trans_le (min_le_left _ _)
    have hsτ : s < τ := hslt.trans_le (min_le_right _ _)
    have hsnorm : ‖(-s) • vec x‖ < ρ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hxnorm] using hsρ
    have hback : P + (-s) • vec x ∉ F := by
      intro hmem
      have heq : P + (-s) • vec x = X + (τ - s) • vec x := by
        rw [hPeq]
        module
      have hsurf : X + (τ - s) • vec x ∈ surface faces :=
        mem_iUnion₂.mpr ⟨F, hF, heq ▸ hmem⟩
      exact hspec.2.2 (τ - s) (by linarith) (by change τ - s < τ; linarith) hsurf
    let w : E3 := e.2 - e.1
    have hw : w ≠ 0 := sub_ne_zero.mpr (hP.2.1 e he).1.symm
    have hline : ∀ Z ∈ edgeSeg e, ∃ t : ℝ, Z = P + t • w := by
      intro Z hZ
      exact CodexW95823.edge_line hxe hZ
    have hEc := isClosed_edgeUnion edges
    have hnw : ⟪n, w⟫ = 0 := by
      by_contra hnw
      have htrace : ∀ Z ∈ edgeSeg e, ⟪n, Z⟫ = c → dist Z P < ρ →
          ∃ t : ℝ, Z = P + t • vec x := by
        intro Z hZ hZn _
        obtain ⟨t, rfl⟩ := hline Z hZ
        have ht : t = 0 := by
          rw [inner_add_right, real_inner_smul_right, hPn] at hZn
          have : t * ⟪n, w⟫ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hnw
        exact ⟨0, by simp [ht]⟩
      obtain ⟨u, hu, hnu, hux, hH⟩ :=
        face_half_disk hn hFn hfill hcl hFc hEc hρ hball hxne hnx htrace
      exact hback (half_disk_closure hFc hρ hu hnu hux hnx hPn hH hsnorm)
    obtain ⟨u, hu, hnu, huw, hH⟩ :=
      face_half_disk hn hFn hfill hcl hFc hEc hρ hball hw hnw
        (fun Z hZ _ _ => hline Z hZ)
    have hxu : 0 < ⟪vec x, u⟫ := by
      by_contra hnot
      have hle : ⟪vec x, u⟫ ≤ 0 := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hneg | hzero
      · apply hback
        apply hH
        · simp [inner_add_right, real_inner_smul_right, hPn, hnx]
        · simpa only [dist_eq_norm, show hit (surface faces) X x = P from rfl,
            add_sub_cancel_left] using hsnorm
        · rw [add_sub_cancel_left, real_inner_smul_left]
          exact mul_pos_of_neg_of_neg (neg_neg_of_pos hs) hneg
      · apply hback
        exact half_disk_closure hFc hρ hu hnu (by rw [real_inner_comm]; exact hzero)
          hnx hPn hH hsnorm
    have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
    have hend : ∀ Z ∈ edgeSeg e,
        ⟪n, Z - X⟫ = 0 ∧ ⟪Z - X, u⟫ = τ * ⟪vec x, u⟫ := by
      intro Z hZ
      obtain ⟨t, ht⟩ := hline Z hZ
      have heq : Z - X = τ • vec x + t • w := by
        rw [ht, hPeq]
        module
      rw [heq]
      constructor
      · simp [inner_add_right, real_inner_smul_right, hnx, hnw]
      · simp [inner_add_left, real_inner_smul_left, hwu]
    have ha := hend e.1 (left_mem_segment ℝ e.1 e.2)
    have hb := hend e.2 (right_mem_segment ℝ e.1 e.2)
    refine ⟨ρ, hρ, ?_⟩
    intro q hqn hqρ hcoef
    let a := CodexW74780.coef (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (e.2 - X))
      (WithLp.ofLp (q - X))
    let b := CodexW74780.coef (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (e.1 - X))
      (WithLp.ofLp (q - X))
    have hrepr : q - X = a • (e.1 - X) + b • (e.2 - X) := by
      have hh := congrArg (WithLp.toLp 2) (CodexW74780.coef_repr hen hqn)
      simpa only [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_ofLp] using hh
    have hqn' : ⟪n, q⟫ = c := by
      have hh : ⟪n, q - X⟫ = 0 := by
        rw [hrepr, inner_add_right, real_inner_smul_right, real_inner_smul_right, ha.1, hb.1]
        ring
      rw [inner_sub_right, hnX] at hh
      linarith
    apply hH q hqn' hqρ
    have heq : q - P = (q - X) - τ • vec x := by rw [hPeq]; module
    rw [heq, inner_sub_left, hrepr, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, ha.2, hb.2]
    have hpos : 0 < (a + b - 1) * (τ * ⟪vec x, u⟫) :=
      mul_pos (by change 1 < a + b at hcoef; linarith) (mul_pos hτ hxu)
    nlinarith
  · exact Or.inl ⟨n, hn, c, hFn, hnX⟩
namespace CodexW60277
lemma seg_plane {X Z : E3} {e : E3 × E3} (hZ : Z ∈ edgeSeg e) :
    WithLp.ofLp (Z - X) ⬝ᵥ enormal X e = 0 := by
  apply CodexW74780.seg_orth (t := (1 : ℝ)) one_ne_zero
  simpa [vec] using hZ
lemma seg_coef {X Z : E3} {e : E3 × E3} (hen : enormal X e ≠ 0)
    (hZ : Z ∈ edgeSeg e) :
    CodexW74780.coef (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (Z - X)) +
      CodexW74780.coef (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (Z - X)) = 1 := by
  have h := CodexW74780.ray_time (d := WithLp.ofLp (Z - X)) (t := (1 : ℝ)) hen
    (by simpa [vec] using hZ)
  simpa only [one_mul] using h
lemma fill {F E : Set E3} {n : E3} {c : ℝ} (hFc : IsClosed F)
    (hlocal : ∀ p ∈ F, p ∉ E → ∃ ε > 0, ∀ q : E3, ⟪n, q⟫ = c → dist q p < ε → q ∈ F)
    {K : Set E3} (hK : IsPreconnected K) (hplane : ∀ q ∈ K, ⟪n, q⟫ = c)
    (hoff : ∀ q ∈ K, q ∉ E) (hmeet : (K ∩ F).Nonempty) : K ⊆ F := by
  by_contra hsub
  obtain ⟨q, hqK, hqF⟩ := Set.not_subset.mp hsub
  have hcover : K ⊆ F ∪ closure (K \ F) := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · exact Or.inr (subset_closure ⟨hx, hxF⟩)
  obtain ⟨p, hpK, hpF, hpcl⟩ :=
    (isPreconnected_closed_iff.mp hK) F (closure (K \ F))
      hFc isClosed_closure hcover hmeet
      ⟨q, hqK, subset_closure ⟨hqK, hqF⟩⟩
  obtain ⟨ε, hε, hball⟩ := hlocal p hpF (hoff p hpK)
  obtain ⟨y, hy, hyε⟩ := Metric.mem_closure_iff.mp hpcl ε hε
  exact hy.2 (hball y (hplane y hy.1) (by simpa [dist_comm] using hyε))
lemma dot_inner (X q : E3) (σ : ℝ) (N : V3) :
    ⟪q - X, σ • vec N⟫ = σ * (WithLp.ofLp (q - X) ⬝ᵥ N) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, vec, dotProduct_comm, mul_sub]
end CodexW60277
/-- At a lit inner point `P` of an edge, some face in a plane missing `X` holds the part of its plane near `P` on one
side of the plane of `X` and the edge. -/
theorem edge_face_side {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {e : E3 × E3} (he : e ∈ edges) (hen : enormal X e ≠ 0) {x : V3} (hx : x ∈ S2)
    (hxe : hit (surface faces) X x ∈ edgeSeg e) (h1 : hit (surface faces) X x ≠ e.1)
    (h2 : hit (surface faces) X x ≠ e.2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ G ∈ faces, hit (surface faces) X x ∈ G ∧ ∃ nG : E3, nG ≠ 0 ∧ ∃ cG : ℝ,
      (∀ p ∈ G, ⟪nG, p⟫ = cG) ∧ ⟪nG, X⟫ ≠ cG ∧
      ∃ ρ > 0, ∀ q : E3, ⟪nG, q⟫ = cG → dist q (hit (surface faces) X x) < ρ →
        0 < σ * (WithLp.ofLp (q - X) ⬝ᵥ enormal X e) → q ∈ G := by
  classical
  let P := hit (surface faces) X x
  obtain ⟨ρ, hρ, hball⟩ := edge_ball hP he hxe h1 h2
  have hmiss : ∃ G ∈ faces, P ∈ closure (G \ edgeUnion edges) ∧
      ∃ m : E3, m ≠ 0 ∧ ∃ d : ℝ, (∀ p ∈ G, ⟪m, p⟫ = d) ∧ ⟪m, X⟫ ≠ d := by
    obtain ⟨F, hF, G, hG, hFG, hPF, hPG⟩ := hP.2.2.2.2 e he _ hxe h1 h2
    rcases face_at_lit hP hX he hen hx hxe h1 h2 hF hPF with hFmiss | hFfar
    · exact ⟨F, hF, hPF, hFmiss⟩
    rcases face_at_lit hP hX he hen hx hxe h1 h2 hG hPG with hGmiss | hGfar
    · exact ⟨G, hG, hPG, hGmiss⟩
    obtain ⟨ρF, hρF, hfarF⟩ := hFfar
    obtain ⟨ρG, hρG, hfarG⟩ := hGfar
    obtain ⟨t, ht, hsmall⟩ := CodexW95823.small
      (lt_min hρ (lt_min hρF hρG)) (P - X)
    let Z : E3 := P + t • (P - X)
    have hdist : dist Z P < min ρ (min ρF ρG) := by
      simpa only [Z, dist_eq_norm, add_sub_cancel_left] using hsmall
    have hvec : WithLp.ofLp (Z - X) = (1 + t) • WithLp.ofLp (P - X) := by
      have hz : Z - X = (1 + t) • (P - X) := by dsimp [Z]; module
      rw [hz, WithLp.ofLp_smul]
    have hZplane : WithLp.ofLp (Z - X) ⬝ᵥ enormal X e = 0 := by
      rw [hvec, smul_dotProduct, CodexW60277.seg_plane hxe, smul_zero]
    have hcoef :
        CodexW74780.coef (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (Z - X)) +
          CodexW74780.coef (WithLp.ofLp (e.2 - X)) (WithLp.ofLp (e.1 - X)) (WithLp.ofLp (Z - X)) = 1 + t := by
      rw [hvec, CodexW74780.coef_smul, CodexW74780.coef_smul, ← mul_add,
        CodexW60277.seg_coef hen hxe, mul_one]
    have hZF : Z ∈ F := hfarF Z hZplane
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))) (by rw [hcoef]; linarith)
    have hZG : Z ∈ G := hfarG Z hZplane
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))) (by rw [hcoef]; linarith)
    have hZe : Z ∈ edgeSeg e := hball Z (lt_of_lt_of_le hdist (min_le_left _ _))
      (hP.2.2.1 F hF G hG hFG ⟨hZF, hZG⟩)
    have hz := CodexW60277.seg_coef hen hZe
    rw [hcoef] at hz
    linarith
  obtain ⟨G, hG, hcl, m, hm, d, hGm, hXm⟩ := hmiss
  obtain ⟨hGc, n, hn, c, hGn, hlocal⟩ := hP.1 G hG
  have hPG : P ∈ G := hGc.isClosed.closure_subset (closure_mono diff_subset hcl)
  obtain ⟨p, hp, hpρ⟩ := Metric.mem_closure_iff.mp hcl ρ hρ
  have hpρ' : dist p P < ρ := by simpa only [dist_comm] using hpρ
  have hXn : ⟪n, X⟫ ≠ c := by
    intro hnX
    obtain ⟨ε, hε, hloc⟩ := hlocal p hp.1 hp.2
    obtain ⟨t, ht, hsmall⟩ := CodexW95823.small hε (X - p)
    have hz : p + t • (X - p) ∈ G := hloc _ (by
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hnX, hGn p hp.1]
      ring) (by simpa only [dist_eq_norm, add_sub_cancel_left] using hsmall)
    have hh := hGm _ hz
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, hGm p hp.1] at hh
    have heq : t * (⟪m, X⟫ - d) = 0 := by linarith
    exact hXm (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left ht.ne'))
  obtain ⟨σ, hσ, hpσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 ≤ σ * (WithLp.ofLp (p - X) ⬝ᵥ enormal X e) := by
    by_cases h : 0 ≤ WithLp.ofLp (p - X) ⬝ᵥ enormal X e
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simp only [neg_one_mul]; linarith⟩
  refine ⟨σ, hσ, G, hG, hPG, n, hn, c, hGn, hXn, ρ, hρ, ?_⟩
  let u : E3 := σ • vec (enormal X e)
  let K : Set E3 := {q | ⟪n, q⟫ = c} ∩ Metric.ball P ρ ∩
    insert p {q : E3 | 0 < ⟪q - X, u⟫}
  have hplane : Convex ℝ {q : E3 | ⟪n, q⟫ = c} := by
    intro a ha b hb r s hr hs hrs
    change ⟪n, r • a + s • b⟫ = c
    change ⟪n, a⟫ = c at ha
    change ⟪n, b⟫ = c at hb
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha, hb,
      ← add_mul, hrs, one_mul]
  have hK : Convex ℝ K := (hplane.inter (convex_ball P ρ)).inter
    (CodexW31265.side_convex X p u (by rw [CodexW60277.dot_inner]; exact hpσ))
  have hKG : K ⊆ G := by
    apply CodexW60277.fill hGc.isClosed hlocal hK.isPreconnected
    · intro q hq
      exact hq.1.1
    · intro q hq hqE
      rcases hq.2 with hqp | hqu
      · exact hp.2 (hqp ▸ hqE)
      · have hqe := hball q hq.1.2 hqE
        have hz := CodexW60277.seg_plane (X := X) hqe
        change 0 < ⟪q - X, σ • vec (enormal X e)⟫ at hqu
        rw [CodexW60277.dot_inner, hz, mul_zero] at hqu
        exact (lt_irrefl 0) hqu
    · exact ⟨p, ⟨⟨hGn p hp.1, hpρ'⟩, Or.inl rfl⟩, hp.1⟩
  intro q hqn hqρ hqσ
  apply hKG
  exact ⟨⟨hqn, hqρ⟩, Or.inr (by
    change 0 < ⟪q - X, σ • vec (enormal X e)⟫
    rw [CodexW60277.dot_inner]
    exact hqσ)⟩
/-- On the side of such a face, the first hits of nearby directions converge to `P`. -/
theorem side_hit_conv {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {n x : V3} (hx : x ∈ S2) {σ : ℝ} {G : Set E3} (hG : G ∈ faces) (hPG : hit (surface faces) X x ∈ G)
    {nG : E3} {cG : ℝ} (hGn : ∀ p ∈ G, ⟪nG, p⟫ = cG) (hXG : ⟪nG, X⟫ ≠ cG) {ρ : ℝ} (hρ : 0 < ρ)
    (hhalf : ∀ q : E3, ⟪nG, q⟫ = cG → dist q (hit (surface faces) X x) < ρ →
      0 < σ * (WithLp.ofLp (q - X) ⬝ᵥ n) → q ∈ G) :
    ∀ η > 0, ∃ δ > 0, ∀ y ∈ S2, dist y x < δ → 0 < σ * (y ⬝ᵥ n) →
      dist (hit (surface faces) X y) (hit (surface faces) X x) < η := by
  classical
  let t := tHit (surface faces) X x
  let P := hit (surface faces) X x
  have hs := hit_spec hP hX hx
  have ht : 0 < t := hs.1
  have hplane : ⟪nG, X⟫ + t * ⟪nG, vec x⟫ = cG := by
    simpa only [hit, inner_add_right, real_inner_smul_right] using hGn _ hPG
  have hden : ⟪nG, vec x⟫ ≠ 0 := by
    intro hz
    exact hXG (by simpa [hz] using hplane)
  let T : V3 → ℝ := fun y => (cG - ⟪nG, X⟫) / ⟪nG, vec y⟫
  let Q : V3 → E3 := fun y => X + T y • vec y
  have hTx : T x = t := (div_eq_iff hden).2 (by linarith)
  have hQx : Q x = P := by simp only [Q, hTx]; rfl
  have hcv : Continuous vec := PiLp.continuous_toLp 2 _
  have hcd : ContinuousAt (fun y => ⟪nG, vec y⟫) x :=
    continuousAt_const.inner hcv.continuousAt
  have hcT : ContinuousAt T x := continuousAt_const.div hcd hden
  have hcQ : ContinuousAt Q x := continuousAt_const.add (hcT.smul hcv.continuousAt)
  have hQt : Tendsto Q (𝓝 x) (𝓝 P) := by simpa only [hQx] using hcQ.tendsto
  have hclose : ∀ᶠ y in 𝓝 x, dist (Q y) P < ρ := hQt (Metric.ball_mem_nhds P hρ)
  have hpos : ∀ᶠ y in 𝓝 x, 0 < T y := hcT (Ioi_mem_nhds (by rwa [hTx]))
  have hne : ∀ᶠ y in 𝓝 x, ⟪nG, vec y⟫ ≠ 0 := hcd.eventually_ne hden
  intro η hη
  have hc : Continuous (fun z : V3 × ℝ => X + z.2 • vec z.1) :=
    continuous_const.add (continuous_snd.smul (hcv.comp continuous_fst))
  obtain ⟨ε, hε, hεclose⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := (x, t))) η hη
  have hav : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) (t - ε / 2),
      X + s • vec y ∉ surface faces := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs'
    exact (hc.continuousAt (x := (x, s))).preimage_mem_nhds
      ((isCompact_surface hP).isClosed.isOpen_compl.mem_nhds
        (hs.2.2 s hs'.1 (by change s < t; linarith [hs'.2])))
  have hupp : ∀ᶠ y in 𝓝 x, T y < t + ε / 2 :=
    hcT (Iio_mem_nhds (by rw [hTx]; linarith))
  have hynear : ∀ᶠ y in 𝓝 x, dist y x < ε := Metric.ball_mem_nhds x hε
  have hall : ∀ᶠ y in 𝓝 x, y ∈ S2 → 0 < σ * (y ⬝ᵥ n) →
      dist (hit (surface faces) X y) P < η := by
    filter_upwards [hclose, hpos, hne, hav, hupp, hynear] with y hq hp hn ha hu hy
    intro hyS hside
    have hQG : Q y ∈ G := hhalf _ (by
      dsimp [Q, T]
      rw [inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ hn]
      ring) hq (by
        have heq : σ * (WithLp.ofLp (Q y - X) ⬝ᵥ n) = T y * (σ * (y ⬝ᵥ n)) := by
          simp only [Q, add_sub_cancel_left, WithLp.ofLp_smul, vec,
            WithLp.ofLp_toLp, smul_dotProduct, smul_eq_mul]
          ring
        rw [heq]
        exact mul_pos hp hside)
    have hQsurf : Q y ∈ surface faces := mem_iUnion₂.mpr ⟨G, hG, hQG⟩
    have hsy := hit_spec hP hX hyS
    have hle : tHit (surface faces) X y ≤ T y := by
      by_contra h
      exact hsy.2.2 (T y) hp.le (lt_of_not_ge h) hQsurf
    have hlo : t - ε / 2 < tHit (surface faces) X y := by
      by_contra h
      exact ha _ ⟨hsy.1.le, le_of_not_gt h⟩ hsy.2.1
    apply hεclose (x := (y, tHit (surface faces) X y))
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hy, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨δ, hδ, fun y hy hd hside => hδsub hd hy hside⟩
namespace CodexW13745
lemma side_dense {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0)
    {x m : V3} (hx : x ∈ S2) (hm : m ≠ 0) (hxm : x ⬝ᵥ m = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S2, y ∉ circUnion N ∧ dist y x < ε ∧ 0 < y ⬝ᵥ m := by
  have hx0 := CodexW16071.norm_ne hx
  have hc : ContinuousAt (fun t : ℝ => nrm (x + t • m)) 0 :=
    (CodexW69834.continuous_nrm (by simpa using hx0)).comp (by fun_prop)
  have he : ∀ᶠ t : ℝ in 𝓝 0, dist (nrm (x + t • m)) x < ε :=
    (hc.dist continuousAt_const).eventually_lt continuousAt_const
      (by simpa [CodexW16071.norm_eq hx] using hε)
  obtain ⟨t, htε, ht⟩ :=
    ((he.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  have hdot : 0 < (x + t • m) ⬝ᵥ m := by
    simpa [add_dotProduct, smul_dotProduct, hxm] using
      mul_pos ht (CodexW69834.self_pos hm)
  have hz0 : x + t • m ≠ 0 := by
    intro hz
    simpa [hz] using hdot
  have hside : 0 < nrm (x + t • m) ⬝ᵥ m := by
    simp only [nrm, smul_dotProduct, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (CodexW69834.self_pos hz0))) hdot
  let U : Set V3 := {y | dist y x < ε ∧ 0 < y ⬝ᵥ m}
  have hU : IsOpen U := by
    exact (isOpen_lt (by fun_prop : Continuous (fun y : V3 => dist y x))
      continuous_const).inter (isOpen_lt continuous_const
        (by fun_prop : Continuous (fun y : V3 => y ⬝ᵥ m)))
  have hzU : nrm (x + t • m) ∈ U := ⟨htε, hside⟩
  have hcl := CodexW63390.face_dense hN hU ⟨hzU, nrm_mem_S2 hz0⟩
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hcl U hU hzU
  exact ⟨y, hy.1.2, hy.2, hyU.1, hyU.2⟩
end CodexW13745
/-- Beside the end `v` of a separating arc that is not a Q-point, the label on one side is a face through the limit
point of the arc's first hits. -/
theorem side_face_point {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {v w : {p // p ∈ arrPts (normals2 X edges)}}
    (hvw : (sepGraph (normals2 X edges) (label faces edges X)).Adj v w)
    {n : V3} (hnN : n ∈ normals2 X edges) (hvn : v.1 ⬝ᵥ n = 0) (hwn : w.1 ⬝ᵥ n = 0)
    (hQ : ¬ IsQ faces edges X n v.1) {τ : ℝ} (hτ : 0 < τ)
    (hlim : ∀ η > 0, ∃ δ > 0, ∀ x ∈ sarc v.1 w.1, x ≠ v.1 → x ≠ w.1 → dist x v.1 < δ →
        |tHit (surface faces) X x - τ| < η) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ F ∈ faces, X + τ • vec v.1 ∈ F ∧ ∃ ε > 0,
      ∀ y ∈ S2, y ∉ circUnion (normals2 X edges) → dist y v.1 < ε → 0 < σ * (y ⬝ᵥ n) →
        label faces edges X y = F := by
  classical
  have hN := normals2_ne_zero X edges
  have hn := hN n hnN
  have hvS := CodexW52400.unit v.2
  have hwS := CodexW52400.unit w.2
  have harr := (CodexW89657.sep_adj_iff.mp hvw).1
  have hanti := (CodexW52400.adj harr).1
  have hne : v.1 ≠ w.1 := fun h => harr.ne (Subtype.ext h)
  obtain ⟨εp, hεp, Fp, hlp⟩ := side_const hP hX hnN hvn hQ (σ := 1) (Or.inl rfl)
  obtain ⟨εm, hεm, Fm, hlm⟩ := side_const hP hX hnN hvn hQ (σ := -1) (Or.inr rfl)
  have hoff {y : V3} (hy : y ∉ circUnion (normals2 X edges)) :
      y ∉ circUnion (normals X edges) := by
    intro hh
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp hh
    exact hy (mem_iUnion₂.mpr ⟨m, Finset.mem_union_left (endNormals X edges) hm, hym⟩)
  have hFp : Fp ∈ faces := by
    obtain ⟨y, hy, hyoff, hyd, hys⟩ := CodexW13745.side_dense hN hvS hn hvn hεp
    rw [← hlp y hy hyoff hyd (by simpa using hys)]
    exact (label_spec hP hX hy (hoff hyoff)).1
  have hFm : Fm ∈ faces := by
    obtain ⟨y, hy, hyoff, hyd, hys⟩ := CodexW13745.side_dense hN hvS
      (neg_ne_zero.mpr hn) (by simp [hvn]) hεm
    rw [← hlm y hy hyoff hyd (by simpa using hys)]
    exact (label_spec hP hX hy (hoff hyoff)).1
  have hclosed : IsClosed (Fp ∪ Fm) :=
    (hP.1 Fp hFp).1.isClosed.union (hP.1 Fm hFm).1.isClosed
  let ε := min εp εm
  have hε : 0 < ε := lt_min hεp hεm
  have hlunion {y : V3} (hy : y ∈ S2) (hyo : y ∉ circUnion (normals2 X edges))
      (hyd : dist y v.1 < ε) : hit (surface faces) X y ∈ Fp ∪ Fm := by
    have hyn : y ⬝ᵥ n ≠ 0 := fun h => hyo (mem_iUnion₂.mpr ⟨n, hnN, hy, h⟩)
    have hh := (label_spec hP hX hy (hoff hyo)).2.1
    rcases lt_or_gt_of_ne hyn with hs | hs
    · right
      rwa [hlm y hy hyo (lt_of_lt_of_le hyd (min_le_right _ _)) (by linarith)] at hh
    · left
      rwa [hlp y hy hyo (lt_of_lt_of_le hyd (min_le_left _ _)) (by simpa using hs)] at hh
  have hc := (car_spec hP hX hvw).1
  have hd := car_dot hP hX hvw
  have hinside {x : V3} (hx : x ∈ sarc v.1 w.1) (hxv : x ≠ v.1) (hxw : x ≠ w.1)
      (hxd : dist x v.1 < ε / 2) : hit (surface faces) X x ∈ Fp ∪ Fm := by
    have hxe := hc.2 x hx hxv hxw
    have hend := CodexW74780.hit_edge_data hP hX harr hx hxv hxw hc.1 hxe
    obtain ⟨σ, hσ, G, hG, hxG, m, hm, c, hmc, hXc, ρ, hρ, hhalf⟩ :=
      edge_face_side hP hX hc.1 hd.1 hx.1 hxe hend.1 hend.2.1
    apply hclosed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro η hη
    obtain ⟨δ, hδ, hconv⟩ := side_hit_conv hP hX hx.1 hG hxG hmc hXc hρ hhalf η hη
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hxm : x ⬝ᵥ (σ • enormal X (car faces edges X v.1 w.1)) = 0 := by
      rw [dotProduct_smul, CodexW74780.seg_orth (hit_spec hP hX hx.1).1.ne' hxe, smul_zero]
    obtain ⟨y, hy, hyo, hyd, hys⟩ := CodexW13745.side_dense hN hx.1
      (smul_ne_zero hσ0 hd.1) hxm (lt_min hδ (half_pos hε))
    have hdy : dist y v.1 < ε := by
      calc
        dist y v.1 ≤ dist y x + dist x v.1 := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_lt_of_le hyd (min_le_right _ _)) hxd
        _ = ε := by ring
    refine ⟨hit (surface faces) X y, hlunion hy hyo hdy, ?_⟩
    simpa only [dist_comm] using
      hconv y hy (lt_of_lt_of_le hyd (min_le_left _ _)) (by simpa [dotProduct_smul] using hys)
  obtain ⟨hpath, hpathset⟩ := CodexW74780.arc_path_facts hvS hwS hanti hne
  let p := CodexW79356.path v.1 w.1
  have hp0 : p 0 = v.1 := by simp [p, CodexW79356.path, CodexW16071.norm_eq hvS]
  have hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 v.1) := by
    rw [← hp0]
    exact hpath.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpi : ∀ᶠ t : ℝ in 𝓝[>] 0, p t ∈ sarc v.1 w.1 ∧ p t ≠ v.1 ∧ p t ≠ w.1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    change p t ∈ {x | x ∈ sarc v.1 w.1 ∧ x ≠ v.1 ∧ x ≠ w.1}
    rw [hpathset]
    exact ⟨t, ht, rfl⟩
  have ht : Tendsto (fun t => tHit (surface faces) X (p t)) (𝓝[>] (0 : ℝ)) (𝓝 τ) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨δ, hδ, hδlim⟩ := hlim η hη
    filter_upwards [hpi, hp (Metric.ball_mem_nhds _ hδ)] with t hti htd
    simpa [Real.dist_eq] using hδlim (p t) hti.1 hti.2.1 hti.2.2 htd
  have hcv : Continuous vec := PiLp.continuous_toLp 2 _
  have hh : Tendsto (fun t => hit (surface faces) X (p t)) (𝓝[>] (0 : ℝ))
      (𝓝 (X + τ • vec v.1)) := tendsto_const_nhds.add (ht.smul (hcv.continuousAt.tendsto.comp hp))
  have hmem : X + τ • vec v.1 ∈ Fp ∪ Fm := by
    apply hclosed.mem_of_tendsto hh
    filter_upwards [hpi, hp (Metric.ball_mem_nhds _ (half_pos hε))] with t hti htd
    exact hinside hti.1 hti.2.1 hti.2.2 htd
  rcases hmem with hpF | hpF
  · exact ⟨1, Or.inl rfl, Fp, hFp, hpF, εp, hεp, hlp⟩
  · exact ⟨-1, Or.inr rfl, Fm, hFm, hpF, εm, hεm, hlm⟩
namespace CodexW28387
lemma side_near {N : Finset V3} (hN : ∀ m ∈ N, m ≠ 0)
    {n x : V3} (hn : n ≠ 0) (hx : x ∈ S2) (hxn : x ⬝ᵥ n = 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ S2, y ∉ circUnion N ∧ dist y x < r ∧ 0 < σ * (y ⬝ᵥ n) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hx0 := CodexW16071.norm_ne hx
  have hc : ContinuousAt (fun t : ℝ => nrm (x + t • (σ • n))) 0 := by
    exact (CodexW69834.continuous_nrm (by simpa using hx0)).comp (by fun_prop)
  have he : ∀ᶠ t : ℝ in 𝓝 0, dist (nrm (x + t • (σ • n))) x < r := by
    have hh : ∀ᶠ t : ℝ in 𝓝 0,
        dist (nrm (x + t • (σ • n))) (nrm (x + (0 : ℝ) • (σ • n))) < r :=
      hc (Metric.ball_mem_nhds _ hr)
    simpa only [zero_smul, add_zero, CodexW16071.norm_eq hx] using hh
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htr⟩ := (ht.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hpos : 0 < σ * ((x + t • (σ • n)) ⬝ᵥ n) := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hxn, zero_add]
    have heq : σ * (t * (σ * (n ⬝ᵥ n))) = t * (n ⬝ᵥ n) := by
      calc
        _ = t * (σ * σ) * (n ⬝ᵥ n) := by ring
        _ = _ := by rw [hσσ, mul_one]
    rw [heq]
    exact mul_pos ht (CodexW69834.self_pos hn)
  have hz : x + t • (σ • n) ≠ 0 := by
    intro hz
    simpa [hz] using hpos
  have hp : 0 < σ * (nrm (x + t • (σ • n)) ⬝ᵥ n) := by
    have hh := mul_pos (CodexW76254.scale_pos hz) hpos
    simpa only [nrm, smul_dotProduct, smul_eq_mul, mul_left_comm σ] using hh
  let U : Set V3 := Metric.ball x r ∩ {z | 0 < σ * (z ⬝ᵥ n)}
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hpU : nrm (x + t • (σ • n)) ∈ U ∩ S2 :=
    ⟨⟨htr, hp⟩, nrm_mem_S2 hz⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp
    ⟨_, CodexW63390.face_dense hN hU hpU⟩
  exact ⟨y, hy.1.2, hy.2, hy.1.1.1, hy.1.1.2⟩
end CodexW28387
/-- A face through a point in front of the first hits along an arc cannot be the label beside the arc. -/
theorem relay_core {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {v w : {p // p ∈ arrPts (normals2 X edges)}} (hvw : (arrGraph (normals2 X edges)).Adj v w)
    {n : V3} (hn : n ≠ 0) (hvn : v.1 ⬝ᵥ n = 0) (hwn : w.1 ⬝ᵥ n = 0) {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ')
    (hlim : ∀ η > 0, ∃ δ > 0, ∀ x ∈ sarc v.1 w.1, x ≠ v.1 → x ≠ w.1 → dist x v.1 < δ →
        |tHit (surface faces) X x - τ'| < η)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {F : Set E3} (hF : F ∈ faces) (hPF : X + τ • vec v.1 ∈ F) {ε : ℝ} (hε : 0 < ε)
    (hlab : ∀ y ∈ S2, y ∉ circUnion (normals2 X edges) → dist y v.1 < ε → 0 < σ * (y ⬝ᵥ n) →
        label faces edges X y = F) : False := by
  classical
  have hN := normals2_ne_zero X edges
  have hv : v.1 ∈ S2 := CodexW52400.unit v.property
  have hw : w.1 ∈ S2 := CodexW52400.unit w.property
  have hoff {y : V3} (hy : y ∉ circUnion (normals2 X edges)) :
      y ∉ circUnion (normals X edges) := by
    intro hh
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp hh
    exact hy (mem_iUnion₂.mpr ⟨m, Finset.mem_union_left _ hm, hym⟩)
  obtain ⟨hFc, m, hm, c, hplane, hfill⟩ := hP.1 F hF
  have hXplane : ⟪m, X⟫ ≠ c := by
    intro heq
    have hm' : WithLp.ofLp m ≠ 0 := by
      intro hh
      exact hm (by simpa using congrArg (WithLp.toLp 2) hh)
    have hNi : ∀ k ∈ insert (WithLp.ofLp m) (normals2 X edges), k ≠ 0 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hm'
      · exact hN k hk
    obtain ⟨y, hy, hyU, hyr, hys⟩ := CodexW28387.side_near hNi hn hv hvn hσ hε
    have hyU' : y ∉ circUnion (normals2 X edges) := by
      intro hh
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hh
      exact hyU (mem_iUnion₂.mpr ⟨k, Finset.mem_insert_of_mem hk, hyk⟩)
    have hlabel := hlab y hy hyU' hyr hys
    have hyF : hit (surface faces) X y ∈ F := by
      rw [← hlabel]
      exact (label_spec hP hX hy (hoff hyU')).2.1
    have hpy := hplane _ hyF
    rw [hit, inner_add_right, real_inner_smul_right, heq] at hpy
    have hmy : ⟪m, vec y⟫ = 0 := by
      have hz : tHit (surface faces) X y * ⟪m, vec y⟫ = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_left (hit_spec hP hX hy).1.ne'
    have hydot : y ⬝ᵥ WithLp.ofLp m = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, vec, dotProduct_comm] using hmy
    exact hyU (mem_iUnion₂.mpr ⟨WithLp.ofLp m, Finset.mem_insert_self _ _, hy, hydot⟩)
  have hpv := hplane _ hPF
  rw [inner_add_right, real_inner_smul_right] at hpv
  have hden : ⟪m, vec v.1⟫ ≠ 0 := by
    intro hh
    apply hXplane
    rw [hh, mul_zero, add_zero] at hpv
    exact hpv
  let t : V3 → ℝ := fun z => (c - ⟪m, X⟫) / ⟪m, vec z⟫
  let p : V3 → E3 := fun z => X + t z • vec z
  have htv : t v.1 = τ := (div_eq_iff hden).mpr (by linarith)
  have hcv : Continuous vec := PiLp.continuous_toLp 2 _
  have hcd : Continuous (fun z => ⟪m, vec z⟫) := continuous_const.inner hcv
  have hct {z : V3} (hz : ⟪m, vec z⟫ ≠ 0) : ContinuousAt t z :=
    continuousAt_const.div hcd.continuousAt hz
  have hcp {z : V3} (hz : ⟪m, vec z⟫ ≠ 0) : ContinuousAt p z :=
    continuousAt_const.add ((hct hz).smul hcv.continuousAt)
  have hpF {z : V3} (hz : z ∈ S2) (hzn : z ⬝ᵥ n = 0)
      (hzr : dist z v.1 < ε) (hzd : ⟪m, vec z⟫ ≠ 0) : p z ∈ F := by
    apply hFc.isClosed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro r hr
    have hnear : ∀ᶠ y in 𝓝 z, dist (p y) (p z) < r ∧ ⟪m, vec y⟫ ≠ 0 := by
      have hh : ∀ᶠ y in 𝓝 z, dist (p y) (p z) < r :=
        (hcp hzd) (Metric.ball_mem_nhds _ hr)
      exact hh.and (hcd.continuousAt.eventually_ne hzd)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnear
    obtain ⟨y, hy, hyU, hyd, hys⟩ :=
      CodexW28387.side_near hN hn hz hzn hσ (lt_min hδ (sub_pos.mpr hzr))
    have hydδ : dist y z < δ := hyd.trans_le (min_le_left _ _)
    have hyv : dist y v.1 < ε := by
      have hh := hyd.trans_le (min_le_right δ (ε - dist z v.1))
      have htri := dist_triangle y z v.1
      linarith
    have hlabel := hlab y hy hyU hyv hys
    have hyF : hit (surface faces) X y ∈ F := by
      rw [← hlabel]
      exact (label_spec hP hX hy (hoff hyU)).2.1
    have htEq : t y = tHit (surface faces) X y := by
      apply (div_eq_iff (hδsub hydδ).2).mpr
      have hh := hplane _ hyF
      rw [hit, inner_add_right, real_inner_smul_right] at hh
      linarith
    refine ⟨p y, ?_, ?_⟩
    · simpa only [p, htEq, hit] using hyF
    · exact (dist_comm _ _).trans_lt (hδsub hydδ).1
  let η : ℝ := (τ' - τ) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δ, hδ, hδlim⟩ := hlim η hη
  have hnear : ∀ᶠ z in 𝓝 v.1,
      0 < t z ∧ t z < τ + η ∧ ⟪m, vec z⟫ ≠ 0 ∧ dist z v.1 < min ε δ := by
    have hpos : ∀ᶠ z in 𝓝 v.1, 0 < t z :=
      (hct hden) (Ioi_mem_nhds (by rwa [htv]))
    have hupp : ∀ᶠ z in 𝓝 v.1, t z < τ + η :=
      (hct hden) (Iio_mem_nhds (by rw [htv]; linarith))
    filter_upwards [hpos, hupp, hcd.continuousAt.eventually_ne hden,
      Metric.ball_mem_nhds v.1 (lt_min hε hδ)] with z hz0 hz1 hzd hzr
    exact ⟨hz0, hz1, hzd, hzr⟩
  have hab := (CodexW52400.adj hvw).1
  have hne : v.1 ≠ w.1 := fun hh => hvw.ne (Subtype.ext hh)
  obtain ⟨hcpath, hpath⟩ := CodexW74780.arc_path_facts hv hw hab hne
  have hpzero : CodexW79356.path v.1 w.1 0 = v.1 := by
    simp [CodexW79356.path, CodexW16071.norm_eq hv]
  have he : ∀ᶠ s : ℝ in 𝓝 0,
      0 < t (CodexW79356.path v.1 w.1 s) ∧
      t (CodexW79356.path v.1 w.1 s) < τ + η ∧
      ⟪m, vec (CodexW79356.path v.1 w.1 s)⟫ ≠ 0 ∧
      dist (CodexW79356.path v.1 w.1 s) v.1 < min ε δ := by
    have hc0 : Tendsto (CodexW79356.path v.1 w.1) (𝓝 0) (𝓝 v.1) := by
      simpa only [hpzero] using (hcpath.continuousAt (x := 0)).tendsto
    exact hc0.eventually hnear
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨s, hs, hsnear⟩ := (hs.and (he.filter_mono nhdsWithin_le_nhds)).exists
  let z := CodexW79356.path v.1 w.1 s
  have hz : z ∈ sarc v.1 w.1 ∧ z ≠ v.1 ∧ z ≠ w.1 := by
    change z ∈ {x | x ∈ sarc v.1 w.1 ∧ x ≠ v.1 ∧ x ≠ w.1}
    rw [hpath]
    exact ⟨s, hs, rfl⟩
  have hzr : dist z v.1 < ε := hsnear.2.2.2.trans_le (min_le_left _ _)
  have hzl : dist z v.1 < δ := hsnear.2.2.2.trans_le (min_le_right _ _)
  have hclose := abs_lt.mp (hδlim z hz.1 hz.2.1 hz.2.2 hzl)
  have hpz := hpF hz.1.1 (CodexW52400.arc_plane hvn hwn hz.1) hzr hsnear.2.2.1
  apply (hit_spec hP hX hz.1.1).2.2 (t z) hsnear.1.le
  · dsimp [η] at hsnear hclose
    linarith [hclose.1]
  · exact mem_iUnion₂.mpr ⟨F, hF, hpz⟩
/-- **Relays.** Where two separating arcs along a circle meet and their carriers have no common point in that
direction, a separating arc leaves the circle. -/
theorem relay_Q {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {v w₁ w₂ : {p // p ∈ arrPts (normals2 X edges)}}
    (h₁ : (sepGraph (normals2 X edges) (label faces edges X)).Adj v w₁)
    (h₂ : (sepGraph (normals2 X edges) (label faces edges X)).Adj v w₂)
    {n : V3} (hnN : n ∈ normals2 X edges) (hvn : v.1 ⬝ᵥ n = 0) (hw₁ : w₁.1 ⬝ᵥ n = 0) (hw₂ : w₂.1 ⬝ᵥ n = 0)
    (hsep : ∀ τ : ℝ, X + τ • vec v.1 ∈ edgeSeg (car faces edges X v.1 w₁.1) →
      X + τ • vec v.1 ∉ edgeSeg (car faces edges X v.1 w₂.1)) :
    IsQ faces edges X n v.1 := by
  classical
  by_contra hQ
  obtain ⟨τ₁, ht₁, hp₁, hl₁⟩ := arc_limit hP hX h₁
  obtain ⟨τ₂, ht₂, hp₂, hl₂⟩ := arc_limit hP hX h₂
  have hne : τ₁ ≠ τ₂ := by
    intro heq
    exact hsep τ₁ hp₁ (heq ▸ hp₂)
  have harr : ∀ {a b : {p // p ∈ arrPts (normals2 X edges)}},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj a b →
      (arrGraph (normals2 X edges)).Adj a b := by
    intro a b h
    rcases h with ⟨_, h | h⟩
    · exact h.1
    · exact h.1.symm
  obtain ⟨σ₁, hs₁, F₁, hF₁, hPF₁, ε₁, he₁, hb₁⟩ :=
    side_face_point hP hX h₁ hnN hvn hw₁ hQ ht₁ hl₁
  obtain ⟨σ₂, hs₂, F₂, hF₂, hPF₂, ε₂, he₂, hb₂⟩ :=
    side_face_point hP hX h₂ hnN hvn hw₂ hQ ht₂ hl₂
  have hn := normals2_ne_zero X edges n hnN
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact relay_core hP hX (harr h₂) hn hvn hw₂ ht₁ hlt hl₂ hs₁ hF₁ hPF₁ he₁ hb₁
  · exact relay_core hP hX (harr h₁) hn hvn hw₁ ht₂ hlt hl₁ hs₂ hF₂ hPF₂ he₂ hb₂
namespace CodexW19844
lemma cross_zero {a b n m : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hab : a ⨯₃ b ≠ 0) (han : a ⬝ᵥ n = 0) (hbn : b ⬝ᵥ n = 0)
    (ham : a ⬝ᵥ m = 0) (hbm : b ⬝ᵥ m = 0) : n ⨯₃ m = 0 := by
  have rep (z : V3) (haz : a ⬝ᵥ z = 0) (hbz : b ⬝ᵥ z = 0) :
      z = CodexW37217.C a b z • (a ⨯₃ b) := by
    simpa [CodexW37217.A, dotProduct_comm z a, dotProduct_comm z b, haz, hbz]
      using (CodexW37217.coords ha hb hab).1 z
  rw [rep n han hbn, rep m ham hbm]
  simp only [map_smul, LinearMap.smul_apply, cross_self, smul_zero]
end CodexW19844
/-- **Free ends.** A free end of `f` is a Q-point of `f`'s circle, or a common point of `f` and another good edge in
`f`'s plane. -/
theorem free_end_Q {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {f : E3 × E3} {s w : {p // p ∈ arrPts (normals2 X edges)}}
    (hsw : (sepGraph (normals2 X edges) (label faces edges X)).Adj s w) (hcf : car faces edges X s.1 w.1 = f)
    (hfree : ∀ w' : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj s w' → w' ≠ w → car faces edges X s.1 w'.1 ≠ f) :
    IsQ faces edges X (enormal X f) s.1 ∨
      ∃ h ∈ edges, h ≠ f ∧ IsGood faces edges X h ∧ enormal X h ⨯₃ enormal X f = 0 ∧
        ∃ τ : ℝ, 0 < τ ∧ X + τ • vec s.1 ∈ edgeSeg f ∧ X + τ • vec s.1 ∈ edgeSeg h := by
  classical
  have hd := car_dot hP hX hsw
  have hc := car_spec hP hX hsw
  rw [hcf] at hd hc
  have hnN := CodexW74780.normal_mem hc.1.1 hd.1
  have harr := (CodexW89657.sep_adj_iff.mp hsw).1
  obtain ⟨w', ha, hw'n, hne⟩ := other_arc (normals2_ne_zero X edges)
    (covers_normals2 X edges) hnN hd.2.1 hd.2.2 harr
  by_cases hw' : (sepGraph (normals2 X edges) (label faces edges X)).Adj s w'
  · have hc' := car_spec hP hX hw'
    have hd' := car_dot hP hX hw'
    by_cases hsep : ∀ τ : ℝ, X + τ • vec s.1 ∈ edgeSeg (car faces edges X s.1 w.1) →
        X + τ • vec s.1 ∉ edgeSeg (car faces edges X s.1 w'.1)
    · exact Or.inl (relay_Q hP hX hsw hw' hnN hd.2.1 hd.2.2 hw'n hsep)
    · push Not at hsep
      obtain ⟨τ, hτf, hτh⟩ := hsep
      rw [hcf] at hτf
      refine Or.inr ⟨car faces edges X s.1 w'.1, hc'.1.1, hfree w' hw' hne,
        hc'.2, ?_, τ, ?_, hτf, hτh⟩
      · exact CodexW19844.cross_zero (CodexW52400.unit s.2) (CodexW52400.unit w'.2)
          (CodexW69834.cross_ne (CodexW52400.unit s.2) (CodexW52400.unit w'.2)
            (fun he => ha.ne (Subtype.ext he)) (CodexW52400.adj ha).1)
          hd'.2.1 hd'.2.2 hd.2.1 hw'n
      · have hp := (car_inProj hP hX hsw).1
        rw [hcf] at hp
        obtain ⟨t, ht, htf⟩ := hp
        exact (CodexW74780.ray_unique hd.1 hτf htf) ▸ ht
  · exact Or.inl (stretch_end_Q hP hX hd.1 hd.2.1 hd.2.2 hw'n hsw ha hne hw')
/-- At an extreme vertex of `f`'s arcs there is only one arc of `f`. -/
theorem extreme_free {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {f : E3 × E3} {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {s w : {p // p ∈ arrPts (normals2 X edges)}}
    (hsw : (sepGraph (normals2 X edges) (label faces edges X)).Adj s w) (hcf : car faces edges X s.1 w.1 = f)
    (hext : ∀ p q : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj p q → car faces edges X p.1 q.1 = f →
        κ * fpar X f s.1 ≤ κ * fpar X f p.1) :
    ∀ w' : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj s w' → w' ≠ w → car faces edges X s.1 w'.1 ≠ f := by
  intro w' hsw' hne hcf'
  have hn : enormal X f ≠ 0 := by
    simpa only [hcf] using (car_dot hP hX hsw).1
  have hp := car_inProj hP hX hsw
  have hp' := car_inProj hP hX hsw'
  rw [hcf] at hp
  rw [hcf'] at hp'
  have hopp := fpar_opposite hn
    (CodexW89657.sep_adj_iff.mp hsw).1
    (CodexW89657.sep_adj_iff.mp hsw').1 hne.symm hp.1 hp.2 hp'.2
  have hw := hext w s hsw.symm ((car_symm hP hX hsw).symm.trans hcf)
  have hw' := hext w' s hsw'.symm ((car_symm hP hX hsw').symm.trans hcf')
  have hprod : 0 ≤ (fpar X f w.1 - fpar X f s.1) *
      (fpar X f w'.1 - fpar X f s.1) := by
    rcases hκ with rfl | rfl
    · simp only [one_mul] at hw hw'
      exact mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hw')
    · simp only [neg_one_mul] at hw hw'
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  exact (not_lt_of_ge hprod) hopp
/-- Another edge cannot meet `f` at an inner point. -/
theorem no_shared_inner {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {f h : E3 × E3} (hf : f ∈ edges) (hh : h ∈ edges) (hne : h ≠ f) (hn : enormal X f ≠ 0) {u : V3}
    (hu : u ∈ S2) (hpu : InProj X f u) (h0 : 0 < fpar X f u) (h1 : fpar X f u < 1) {τ : ℝ}
    (hτf : X + τ • vec u ∈ edgeSeg f) (hτh : X + τ • vec u ∈ edgeSeg h) : False := by
  obtain ⟨_, _, t, ht, heq⟩ := fpar_spec hn hpu
  have hi : X + t • vec u ∈ openSegment ℝ f.1 f.2 := by
    rw [openSegment_eq_image']
    exact ⟨fpar X f u, ⟨h0, h1⟩, heq.symm⟩
  have he : X + t • vec u ∈ edgeSeg f :=
    openSegment_subset_segment ℝ f.1 f.2 hi
  have htime := CodexW74780.ray_unique hn hτf he
  have hend := (hP.2.2.2.1 f hf h hh hne.symm _ ⟨hτf, hτh⟩).1
  rw [htime] at hend
  apply (hP.2.1 f hf).1
  rcases hend with hend | hend
  · rw [hend] at hi
    exact left_mem_openSegment_iff.mp hi
  · rw [hend] at hi
    exact right_mem_openSegment_iff.mp hi
/-- Two different edges have at most one common point. -/
theorem shared_two {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {f h : E3 × E3} (hf : f ∈ edges) (hh : h ∈ edges) (hne : h ≠ f)
    {P₁ P₂ : E3} (h₁f : P₁ ∈ edgeSeg f) (h₁h : P₁ ∈ edgeSeg h) (h₂f : P₂ ∈ edgeSeg f) (h₂h : P₂ ∈ edgeSeg h)
    (hP₁₂ : P₁ ≠ P₂) : False := by
  have he := hP.2.2.2.1 f hf h hh hne.symm
  have ha := (he P₁ ⟨h₁f, h₁h⟩).1
  have hb := (he P₂ ⟨h₂f, h₂h⟩).1
  have hm := (he (midpoint ℝ P₁ P₂)
    ⟨(convex_segment (𝕜 := ℝ) f.1 f.2).midpoint_mem h₁f h₂f,
      (convex_segment (𝕜 := ℝ) h.1 h.2).midpoint_mem h₁h h₂h⟩).1
  have hl : midpoint ℝ P₁ P₂ ≠ P₁ :=
    fun e => hP₁₂ ((midpoint_eq_left_iff ℝ).mp e)
  have hr : midpoint ℝ P₁ P₂ ≠ P₂ :=
    fun e => hP₁₂ ((midpoint_eq_right_iff ℝ).mp e)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hm with hm | hm <;> simp_all
namespace CodexW5354
lemma middle {α : Type*} {s : Set α} {g : α → ℝ}
    (hg : Set.InjOn g s) (h : 3 ≤ s.ncard) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, g a < g b ∧ g b < g c := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).mp (by omega : 2 < s.ncard)
  have hab' : g a ≠ g b := fun he => hab (hg ha hb he)
  have hac' : g a ≠ g c := fun he => hac (hg ha hc he)
  have hbc' : g b ≠ g c := fun he => hbc (hg hb hc he)
  rcases lt_or_gt_of_ne hab' with hab' | hba'
  · rcases lt_or_gt_of_ne hbc' with hbc' | hcb'
    · exact ⟨a, ha, b, hb, c, hc, hab', hbc'⟩
    · rcases lt_or_gt_of_ne hac' with hac' | hca'
      · exact ⟨a, ha, c, hc, b, hb, hac', hcb'⟩
      · exact ⟨c, hc, a, ha, b, hb, hca', hab'⟩
  · rcases lt_or_gt_of_ne hac' with hac' | hca'
    · exact ⟨b, hb, a, ha, c, hc, hba', hac'⟩
    · rcases lt_or_gt_of_ne hbc' with hbc' | hcb'
      · exact ⟨b, hb, c, hc, a, ha, hbc', hca'⟩
      · exact ⟨c, hc, b, hb, a, ha, hcb', hba'⟩
end CodexW5354
/-- Three free ends give a free end strictly between two vertices of `f`'s arcs. -/
theorem inner_free_end {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {f : E3 × E3} (h : 3 ≤ (freeEnds faces edges X f).ncard) :
    ∃ u w : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj u w ∧ car faces edges X u.1 w.1 = f ∧
      (∀ w' : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj u w' → w' ≠ w → car faces edges X u.1 w'.1 ≠ f) ∧
      (∃ p q : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f ∧
          fpar X f p.1 < fpar X f u.1) ∧
      (∃ p q : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f ∧
          fpar X f u.1 < fpar X f p.1) := by
  classical
  let g := fun vw : SepV (normals2 X edges) (label faces edges X) ×
      SepV (normals2 X edges) (label faces edges X) => fpar X f vw.1.1.1
  have hg : Set.InjOn g (freeEnds faces edges X f) := by
    intro a ha b hb he
    have hn := (car_dot hP hX ha.1.1).1
    rw [ha.2] at hn
    have hpa := (car_inProj hP hX ha.1.1).1
    have hpb := (car_inProj hP hX hb.1.1).1
    rw [ha.2] at hpa
    rw [hb.2] at hpb
    have hv : a.1 = b.1 := Subtype.ext (Subtype.ext (fpar_inj hn
      (CodexW52400.unit a.1.1.2) (CodexW52400.unit b.1.1.2) hpa hpb he))
    have hw : a.2 = b.2 := by
      by_contra hw
      have hd := ha.1.2 b.2 (by simpa only [hv] using hb.1.1) (Ne.symm hw)
      apply hd
      calc
        car faces edges X a.1.1.1 b.2.1.1 = f := by simpa only [hv] using hb.2
        _ = car faces edges X a.1.1.1 a.2.1.1 := ha.2.symm
    exact Prod.ext hv hw
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := CodexW5354.middle hg h
  refine ⟨b.1.1, b.2.1, hb.1.1, hb.2, ?_,
    ⟨a.1.1, a.2.1, ha.1.1, ha.2, hab⟩,
    ⟨c.1.1, c.2.1, hc.1.1, hc.2, hbc⟩⟩
  intro w' hw' hne hcar
  let z : SepV (normals2 X edges) (label faces edges X) := ⟨w', b.1.1, hw'.symm⟩
  have hz : z ≠ b.2 := fun he => hne (congrArg Subtype.val he)
  exact hb.1.2 z hw' hz (hcar.trans hb.2.symm)
namespace CodexW93719
lemma gap {α : Type*} [Fintype α] (R : α → α → Prop) (g : α → ℝ)
    (hsymm : ∀ {p q}, R p q → R q p)
    (hne : ∀ {p q}, R p q → p ≠ q)
    (hinj : ∀ {p q}, (∃ z, R p z) → (∃ z, R q z) → g p = g q → p = q)
    (hbetween : ∀ {p q r}, R p q → (∃ z, R r z) → g p < g r → g r < g q → False)
    (hopp : ∀ {v y z}, R v y → R v z → y ≠ z → (g y - g v) * (g z - g v) < 0)
    {u w : α} (huw : R u w) (hfree : ∀ z, R u z → z = w)
    (hdown : g w < g u) (hhi : ∃ p q, R p q ∧ g u < g p) :
    ∃ v y, R v y ∧ (∀ z, R v z → z = y) ∧ g u < g v ∧ g v < g y := by
  classical
  let T := Finset.univ.filter (fun p => (∃ q, R p q) ∧ g u < g p)
  have hT : T.Nonempty := by
    obtain ⟨p, q, hpq, hup⟩ := hhi
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨q, hpq⟩, hup⟩⟩⟩
  obtain ⟨v, hv, hmin⟩ := T.exists_min_image g hT
  obtain ⟨⟨y, hvy⟩, huv⟩ := (Finset.mem_filter.mp hv).2
  have hforward : ∀ z, R v z → g v < g z := by
    intro z hvz
    have hdiff : g v ≠ g z := fun he =>
      hne hvz (hinj ⟨z, hvz⟩ ⟨v, hsymm hvz⟩ he)
    by_contra hn
    have hzv : g z < g v := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hdiff)
    rcases lt_trichotomy (g z) (g u) with hzu | hzu | huz
    · exact hbetween (hsymm hvz) ⟨w, huw⟩ hzu huv
    · have hzu' : z = u := hinj ⟨v, hsymm hvz⟩ ⟨w, huw⟩ hzu
      subst z
      have hvw := hfree v (hsymm hvz)
      rw [hvw] at huv
      exact (lt_asymm huv hdown)
    · have hz : z ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨⟨v, hsymm hvz⟩, huz⟩⟩
      exact (not_lt_of_ge (hmin z hz)) hzv
  refine ⟨v, y, hvy, ?_, huv, hforward y hvy⟩
  intro z hvz
  by_contra hzy
  have hneg := hopp hvy hvz (Ne.symm hzy)
  have hpos := mul_pos (sub_pos.mpr (hforward y hvy)) (sub_pos.mpr (hforward z hvz))
  linarith
end CodexW93719
/-- The other end of the gap next to an inner free end is another inner free end. -/
theorem next_free_end {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {f : E3 × E3} {u w : {p // p ∈ arrPts (normals2 X edges)}}
    (huw : (sepGraph (normals2 X edges) (label faces edges X)).Adj u w) (hcf : car faces edges X u.1 w.1 = f)
    (hfree : ∀ w' : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj u w' → w' ≠ w → car faces edges X u.1 w'.1 ≠ f)
    (hlo : ∃ p q : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f ∧
        fpar X f p.1 < fpar X f u.1)
    (hhi : ∃ p q : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f ∧
        fpar X f u.1 < fpar X f p.1) :
    ∃ u' w' : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj u' w' ∧ car faces edges X u'.1 w'.1 = f ∧
      (∀ w'' : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj u' w'' → w'' ≠ w' →
          car faces edges X u'.1 w''.1 ≠ f) ∧
      fpar X f u'.1 ≠ fpar X f u.1 ∧
      (∃ p q : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f ∧
          fpar X f p.1 < fpar X f u'.1) ∧
      (∃ p q : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f ∧
          fpar X f u'.1 < fpar X f p.1) := by
  classical
  let V := {p // p ∈ arrPts (normals2 X edges)}
  let R : V → V → Prop := fun p q =>
    (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f
  let t : V → ℝ := fun p => fpar X f p.1
  have hR : R u w := ⟨huw, hcf⟩
  have hs : ∀ {p q}, R p q → R q p := by
    intro p q hpq
    exact ⟨hpq.1.symm, (car_symm hP hX hpq.1).symm.trans hpq.2⟩
  have hn : enormal X f ≠ 0 := by
    simpa only [hcf] using (car_dot hP hX huw).1
  have hp : ∀ p, (∃ q, R p q) → InProj X f p.1 := by
    rintro p ⟨q, hpq⟩
    simpa only [hpq.2] using (car_inProj hP hX hpq.1).1
  have hi : ∀ {p q}, (∃ z, R p z) → (∃ z, R q z) → t p = t q → p = q := by
    intro p q hp' hq' he
    exact Subtype.ext (fpar_inj hn (CodexW52400.unit p.2) (CodexW52400.unit q.2)
      (hp p hp') (hp q hq') he)
  have hb : ∀ {p q r}, R p q → (∃ z, R r z) → t p < t r → t r < t q → False := by
    intro p q r hpq hr hpr hrq
    have harc := fpar_sarc hn (CodexW52400.unit p.2) (CodexW52400.unit q.2)
      (CodexW52400.unit r.2) (hp p ⟨q, hpq⟩) (hp q ⟨p, hs hpq⟩) (hp r hr) hpr hrq
    have he := (CodexW52400.adj (CodexW89657.sep_adj_iff.mp hpq.1).1).2.2 r.1 r.2 harc
    rcases he with he | he
    · have he' : r = p := Subtype.ext he
      subst r
      exact lt_irrefl _ hpr
    · have he' : r = q := Subtype.ext he
      subst r
      exact lt_irrefl _ hrq
  have ho : ∀ {v y z}, R v y → R v z → y ≠ z → (t y - t v) * (t z - t v) < 0 := by
    intro v y z hvy hvz hyz
    exact fpar_opposite hn (CodexW89657.sep_adj_iff.mp hvy.1).1
      (CodexW89657.sep_adj_iff.mp hvz.1).1 hyz
      (hp v ⟨y, hvy⟩) (hp y ⟨v, hs hvy⟩) (hp z ⟨v, hs hvz⟩)
  have ht : t w ≠ t u := fun he => huw.ne (hi ⟨u, hs hR⟩ ⟨w, hR⟩ he).symm
  obtain ⟨κ, hk, hd, hh⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ κ * t w < κ * t u ∧
      ∃ p q, R p q ∧ κ * t u < κ * t p := by
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · obtain ⟨p, q, hpq, hcar, hup⟩ := hhi
      exact ⟨1, Or.inl rfl, by simpa using hlt, p, q, ⟨hpq, hcar⟩, by simpa [t] using hup⟩
    · obtain ⟨p, q, hpq, hcar, hpu⟩ := hlo
      refine ⟨-1, Or.inr rfl, by linarith, p, q, ⟨hpq, hcar⟩, ?_⟩
      change -1 * fpar X f u.1 < -1 * fpar X f p.1
      linarith
  let a : V → ℝ := fun p => κ * t p
  have hai : ∀ {p q}, (∃ z, R p z) → (∃ z, R q z) → a p = a q → p = q := by
    intro p q hp' hq' he
    apply hi hp' hq'
    rcases hk with hk | hk <;> simp only [a, hk, one_mul, neg_one_mul] at he <;> linarith
  have hab : ∀ {p q r}, R p q → (∃ z, R r z) → a p < a r → a r < a q → False := by
    intro p q r hpq hr hpr hrq
    rcases hk with hk | hk
    · simp only [a, hk, one_mul] at hpr hrq
      exact hb hpq hr hpr hrq
    · simp only [a, hk, neg_one_mul] at hpr hrq
      exact hb (hs hpq) hr (by linarith) (by linarith)
  have hao : ∀ {v y z}, R v y → R v z → y ≠ z → (a y - a v) * (a z - a v) < 0 := by
    intro v y z hvy hvz hyz
    have hh := ho hvy hvz hyz
    rcases hk with hk | hk <;> simp only [a, hk, one_mul, neg_one_mul] <;> nlinarith [hh]
  obtain ⟨v, y, hvy, hvfree, huv, hyy⟩ := CodexW93719.gap R a hs
    (fun h => h.1.ne) hai hab hao hR
    (fun z hz => by
      by_contra hzw
      exact hfree z hz.1 hzw hz.2) hd hh
  refine ⟨v, y, hvy.1, hvy.2, ?_, ?_, ?_⟩
  · intro z hvz hzy hcar
    exact hzy (hvfree z ⟨hvz, hcar⟩)
  · intro he
    have hae : a v = a u := congrArg (fun x : ℝ => κ * x) he
    exact (ne_of_gt huv) hae
  · rcases hk with hk | hk
    · simp only [a, hk, one_mul] at huv hyy
      exact ⟨⟨u, w, huw, hcf, huv⟩, ⟨y, v, (hs hvy).1, (hs hvy).2, hyy⟩⟩
    · simp only [a, hk, neg_one_mul] at huv hyy
      exact ⟨⟨y, v, (hs hvy).1, (hs hvy).2, by change t y < t v; linarith⟩,
        ⟨u, w, huw, hcf, by change t v < t u; linarith⟩⟩
/-- An extreme vertex of `f`'s arcs in the direction `κ`. -/
theorem extreme_vertex {faces : Finset (Set E3)} {edges : Finset (E3 × E3)} {X : E3} {f : E3 × E3} (κ : ℝ)
    (hex : ∃ p q : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧ car faces edges X p.1 q.1 = f) :
    ∃ s w : {p // p ∈ arrPts (normals2 X edges)},
      (sepGraph (normals2 X edges) (label faces edges X)).Adj s w ∧ car faces edges X s.1 w.1 = f ∧
      ∀ p q : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p q → car faces edges X p.1 q.1 = f →
          κ * fpar X f s.1 ≤ κ * fpar X f p.1 := by
  classical
  let A := {p // p ∈ arrPts (normals2 X edges)}
  let S : Finset (A × A) := Finset.univ.filter fun z =>
    (sepGraph (normals2 X edges) (label faces edges X)).Adj z.1 z.2 ∧
      car faces edges X z.1.1 z.2.1 = f
  have hS : S.Nonempty := by
    obtain ⟨p, q, hpq, hcar⟩ := hex
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hcar⟩⟩
  obtain ⟨z, hz, hmin⟩ :=
    Finset.exists_min_image S (fun z => κ * fpar X f z.1.1) hS
  obtain ⟨hadj, hcar⟩ := (Finset.mem_filter.mp hz).2
  refine ⟨z.1, z.2, hadj, hcar, ?_⟩
  intro p q hpq hcf
  exact hmin (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hcf⟩)
namespace CodexW78688
lemma ray_ne {X : E3} {s t : V3} (hs : s ∈ S2) (ht : t ∈ S2) (hne : s ≠ t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : X + a • vec s ≠ X + b • vec t := by
  intro he
  have he' : a • s = b • t := by
    simpa [vec] using congrArg WithLp.ofLp (add_left_cancel he)
  have hh := congrArg (fun z : V3 => z ⬝ᵥ z) he'
  have hs' : s ⬝ᵥ s = 1 := hs
  have ht' : t ⬝ᵥ t = 1 := ht
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hs', ht', mul_one] at hh
  have hab : a = b := by nlinarith
  rw [hab] at he'
  exact hne (smul_right_injective _ hb.ne' he')
end CodexW78688
/-- **Lemma 6** (TUV, repaired). An edge with three or more free ends is seen in two or more separate pieces along its
circle; then six edges are seen in positive length. -/
theorem six_of_three_le_freeEnds {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X)
    {f : E3 × E3} (hf : f ∈ edges) (h : 3 ≤ (freeEnds faces edges X f).ncard) :
    6 ≤ {e | e ∈ edges ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)}.ncard := by
  classical
  obtain ⟨u, wu, huw, hcu, hfu, hlu, hhu⟩ := inner_free_end hP hX h
  obtain ⟨v, wv, hvw, hcv, hfv, hvu, hlv, hhv⟩ :=
    next_free_end hP hX huw hcu hfu hlu hhu
  obtain ⟨s, ws, hsw, hcs, hs⟩ := extreme_vertex (1 : ℝ) ⟨u, wu, huw, hcu⟩
  obtain ⟨t, wt, htw, hct, ht⟩ := extreme_vertex (-1 : ℝ) ⟨u, wu, huw, hcu⟩
  have hn : enormal X f ≠ 0 := by simpa only [hcu] using (car_dot hP hX huw).1
  have hg : IsGood faces edges X f := by simpa only [hcu] using (car_spec hP hX huw).2
  have hp (p q : {p // p ∈ arrPts (normals2 X edges)})
      (ha : (sepGraph (normals2 X edges) (label faces edges X)).Adj p q)
      (hc : car faces edges X p.1 q.1 = f) : InProj X f p.1 := by
    simpa only [hc] using (car_inProj hP hX ha).1
  have huS := SphereGeometry.CodexW52400.unit u.2
  have hvS := SphereGeometry.CodexW52400.unit v.2
  have hsS := SphereGeometry.CodexW52400.unit s.2
  have htS := SphereGeometry.CodexW52400.unit t.2
  have hpu := hp u wu huw hcu
  have hpv := hp v wv hvw hcv
  have hps := hp s ws hsw hcs
  have hpt := hp t wt htw hct
  have hbounds (z : V3)
      (hlo : ∃ p q : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧
          car faces edges X p.1 q.1 = f ∧ fpar X f p.1 < fpar X f z)
      (hhi : ∃ p q : {p // p ∈ arrPts (normals2 X edges)},
        (sepGraph (normals2 X edges) (label faces edges X)).Adj p q ∧
          car faces edges X p.1 q.1 = f ∧ fpar X f z < fpar X f p.1) :
      fpar X f s.1 < fpar X f z ∧ fpar X f z < fpar X f t.1 ∧
        0 < fpar X f z ∧ fpar X f z < 1 := by
    obtain ⟨p, q, ha, hc, hlo⟩ := hlo
    obtain ⟨p', q', ha', hc', hhi⟩ := hhi
    have hs' := hs p q ha hc
    have ht' := ht p' q' ha' hc'
    have hb := (fpar_spec hn (hp p q ha hc)).1
    have hb' := (fpar_spec hn (hp p' q' ha' hc')).2.1
    simp only [one_mul, neg_one_mul] at hs' ht'
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨hsu, hut, hu0, hu1⟩ := hbounds u.1 hlu hhu
  obtain ⟨hsv, hvt, hv0, hv1⟩ := hbounds v.1 hlv hhv
  have hQu : IsQ faces edges X (enormal X f) u.1 := by
    rcases free_end_Q hP hX huw hcu hfu with hQ | ⟨e, he, hef, _, _, a, _, haf, hae⟩
    · exact hQ
    · exact (no_shared_inner hP hX hf he hef hn huS hpu hu0 hu1 haf hae).elim
  have hQv : IsQ faces edges X (enormal X f) v.1 := by
    rcases free_end_Q hP hX hvw hcv hfv with hQ | ⟨e, he, hef, _, _, a, _, haf, hae⟩
    · exact hQ
    · exact (no_shared_inner hP hX hf he hef hn hvS hpv hv0 hv1 haf hae).elim
  have hfs := extreme_free hP hX (Or.inl rfl) hsw hcs hs
  have hft := extreme_free hP hX (Or.inr rfl) htw hct ht
  let d := nrm (WithLp.ofLp (f.1 - X)) + nrm (WithLp.ofLp (f.2 - X))
  have hds : 0 < s.1 ⬝ᵥ d := (inProj_dot hn hsS hps).2
  have hdt : 0 < t.1 ⬝ᵥ d := (inProj_dot hn htS hpt).2
  have hdu : 0 < u.1 ⬝ᵥ d := (inProj_dot hn huS hpu).2
  have hdv : 0 < v.1 ⬝ᵥ d := (inProj_dot hn hvS hpv).2
  have hd : -d ≠ 0 := by
    intro he
    have he' : d = 0 := neg_eq_zero.mp he
    simp only [he', dotProduct_zero] at hds
    exact (lt_irrefl _ hds)
  have hdn : (-d) ⬝ᵥ enormal X f = 0 := by
    simp only [d, nrm, enormal, neg_dotProduct, add_dotProduct, smul_dotProduct,
      dot_self_cross, dot_cross_self, smul_eq_mul, mul_zero, add_zero, neg_zero]
  obtain ⟨q, hQq, hqd⟩ := exists_Q_half hP hX (CodexW74780.normal_mem hf hn) hd hdn
  have hqd' : q ⬝ᵥ d ≤ 0 := by simpa only [dotProduct_neg, neg_nonneg] using hqd
  have hqs : q ≠ s.1 := by intro he; rw [he] at hqd'; linarith
  have hqt : q ≠ t.1 := by intro he; rw [he] at hqd'; linarith
  have hqu : q ≠ u.1 := by intro he; rw [he] at hqd'; linarith
  have hqv : q ≠ v.1 := by intro he; rw [he] at hqd'; linarith
  have hsu' : s.1 ≠ u.1 := fun he => hsu.ne (congrArg (fpar X f) he)
  have hsv' : s.1 ≠ v.1 := fun he => hsv.ne (congrArg (fpar X f) he)
  have hut' : u.1 ≠ t.1 := fun he => hut.ne (congrArg (fpar X f) he)
  have hvt' : v.1 ≠ t.1 := fun he => hvt.ne (congrArg (fpar X f) he)
  have hst' : s.1 ≠ t.1 := fun he => (hsu.trans hut).ne (congrArg (fpar X f) he)
  have huv' : u.1 ≠ v.1 := fun he => hvu (congrArg (fpar X f) he.symm)
  have hgf : IsGood faces edges X f ∧ enormal X f ⨯₃ enormal X f = 0 := ⟨hg, cross_self _⟩
  have hcount (T : Finset (E3 × E3)) (S : Finset V3)
      (hT : ∀ e ∈ T, IsGood faces edges X e ∧ enormal X e ⨯₃ enormal X f = 0)
      (hS : ∀ z ∈ S, IsQ faces edges X (enormal X f) z)
      (hc : 6 ≤ T.card + S.card) :
      6 ≤ {e | e ∈ edges ∧
        0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)}.ncard :=
    hc.trans (count_good hP hX hn hT hS)
  rcases free_end_Q hP hX hsw hcs hfs with hQs | ⟨es, hes, hnes, hgs, hns, a, ha, haf, hae⟩
  · rcases free_end_Q hP hX htw hct hft with hQt | ⟨et, het, hnet, hgt, hnt, b, hb, hbf, hbe⟩
    · apply hcount {f} {s.1, t.1, u.1, v.1, q}
      · simpa only [Finset.mem_singleton, forall_eq] using hgf
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      · simp [Finset.card_insert_of_notMem, hsu', hsv', hut', hvt', hst', huv',
          hqs.symm, hqt.symm, hqu.symm, hqv.symm, hut'.symm, hvt'.symm]
    · apply hcount {f, et} {s.1, u.1, v.1, q}
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hgf
        · exact ⟨hgt, hnt⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · simp [Finset.card_insert_of_notMem, hnet.symm, hsu', hsv', huv', hqs.symm, hqu.symm, hqv.symm]
  · rcases free_end_Q hP hX htw hct hft with hQt | ⟨et, het, hnet, hgt, hnt, b, hb, hbf, hbe⟩
    · apply hcount {f, es} {t.1, u.1, v.1, q}
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hgf
        · exact ⟨hgs, hns⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · simp [Finset.card_insert_of_notMem, hnes.symm, hut'.symm, hvt'.symm, huv', hqt.symm, hqu.symm, hqv.symm]
    · have hest : es ≠ et := by
        intro he
        rw [← he] at hbe
        exact shared_two hP hf hes hnes haf hae hbf hbe
          (CodexW78688.ray_ne hsS htS hst' ha hb)
      apply hcount {f, es, et} {u.1, v.1, q}
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hgf
        · exact ⟨hgs, hns⟩
        · exact ⟨hgt, hnt⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · simp [Finset.card_insert_of_notMem, hnes.symm, hnet.symm, hest, huv', hqu.symm, hqv.symm]
/-- **Q2.** Six edges are seen in positive length. -/
theorem six_good_edges {faces : Finset (Set E3)} {edges : Finset (E3 × E3)}
    (hP : IsPolyhedralSurface faces edges) {X : E3} (hX : IsInteriorPoint (surface faces) X) :
    6 ≤ {e | e ∈ edges ∧
      0 < MeasureTheory.Measure.hausdorffMeasure 1 (litPart (surface faces) (edgeSeg e) X)}.ncard := by
  by_cases h : ∃ f ∈ edges, 3 ≤ (freeEnds faces edges X f).ncard
  · obtain ⟨f, hf, h3⟩ := h
    exact six_of_three_le_freeEnds hP hX hf h3
  · push_neg at h
    exact six_of_freeEnds_le_two hP hX fun f hf => Nat.le_of_lt_succ (h f hf)
end Q2
end
-- end of amalgamated lean-lib code

namespace Rays

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

/-! ## Rays in a normed space -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First hit: if the ray from `X ∉ S` in direction `d` meets the closed set `S` at a parameter
`t₀ ≥ 0`, it has a first hit `t > 0`. -/
theorem exists_first_hit {S : Set E} (hS : IsClosed S) {X d : E} (hX : X ∉ S) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hhit : X + t₀ • d ∈ S) :
    ∃ t : ℝ, 0 < t ∧ X + t • d ∈ S ∧ ∀ s : ℝ, 0 ≤ s → s < t → X + s • d ∉ S := by
  have hc : Continuous (fun t : ℝ => X + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hT : IsCompact (Icc 0 t₀ ∩ (fun t : ℝ => X + t • d) ⁻¹' S) :=
    isCompact_Icc.inter_right (hS.preimage hc)
  obtain ⟨t, ⟨⟨ht0, htt₀⟩, htS⟩, hleast⟩ := hT.exists_isLeast ⟨t₀, ⟨⟨ht₀, le_rfl⟩, hhit⟩⟩
  have htS' : X + t • d ∈ S := htS
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero] at htS'
      exact hX htS'
  refine ⟨t, htpos, htS', fun s hs hst hsS => ?_⟩
  have : t ≤ s := hleast ⟨⟨hs, hst.le.trans htt₀⟩, hsS⟩
  linarith

/-- A ray from a point whose complementary component is bounded meets the set. -/
theorem ray_meets_of_isBounded {S : Set E} {X d : E} (hd : d ≠ 0) (hX : X ∉ S)
    (hB : Bornology.IsBounded (connectedComponentIn Sᶜ X)) :
    ∃ t : ℝ, 0 ≤ t ∧ X + t • d ∈ S := by
  by_contra hcon
  have hcon' : ∀ t : ℝ, 0 ≤ t → X + t • d ∉ S := fun t ht h => hcon ⟨t, ht, h⟩
  have hc : Continuous (fun t : ℝ => X + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hRpre : IsPreconnected ((fun t : ℝ => X + t • d) '' Ici 0) :=
    isPreconnected_Ici.image _ hc.continuousOn
  have hXR : X ∈ (fun t : ℝ => X + t • d) '' Ici 0 := ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
  have hRS : (fun t : ℝ => X + t • d) '' Ici 0 ⊆ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hcon' t ht
  have hsub := hRpre.subset_connectedComponentIn hXR hRS
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hB.subset hsub)
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have ht0 : 0 ≤ (|C| + ‖X‖ + 1) / ‖d‖ := by positivity
  have h1 := hC (X + ((|C| + ‖X‖ + 1) / ‖d‖) • d) ⟨_, ht0, rfl⟩
  have h2 : ‖((|C| + ‖X‖ + 1) / ‖d‖) • d‖ ≤ ‖X + ((|C| + ‖X‖ + 1) / ‖d‖) • d‖ + ‖X‖ := by
    calc ‖((|C| + ‖X‖ + 1) / ‖d‖) • d‖
        = ‖(X + ((|C| + ‖X‖ + 1) / ‖d‖) • d) - X‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖X + ((|C| + ‖X‖ + 1) / ‖d‖) • d‖ + ‖X‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hdn.ne'] at h2
  have := le_abs_self C
  linarith

/-- The first hit of a ray is visible from its origin (Mathlib's `IsVisible`). -/
theorem isVisible_of_first_hit {S : Set E} {X d : E} {t : ℝ} (ht : 0 < t)
    (hfirst : ∀ s : ℝ, 0 ≤ s → s < t → X + s • d ∉ S) :
    IsVisible ℝ S X (X + t • d) := by
  intro z hz hbtw
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hbtw.mem_image_Ioo
  have hline : AffineMap.lineMap X (X + t • d) l = X + (l * t) • d := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
      add_comm]
  rw [hline] at hz
  exact hfirst (l * t) (by positivity) (mul_lt_of_lt_one_left ht hl1) hz

end Normed

/-! ## Directions towards a compact planar piece -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directions from `X` to a compact planar set `F ⊆ {⟪n, ·⟫ = c}`: if `X` is off the plane they
lie in a closed cap `δ ‖d‖ ≤ ⟪m, d⟫` with `δ > 0`; if `X` is on the plane they are orthogonal to
`n`. -/
theorem face_dirs {F : Set E} (hF : IsCompact F) {n : E} {c : ℝ}
    (hplane : ∀ p ∈ F, ⟪n, p⟫ = c) (X : E) :
    (∃ m : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∀ d : E, X + t • d ∈ F → δ * ‖d‖ ≤ ⟪m, d⟫) ∨
    (∀ t : ℝ, 0 < t → ∀ d : E, X + t • d ∈ F → ⟪n, d⟫ = 0) := by
  have key : ∀ t : ℝ, ∀ d : E, X + t • d ∈ F → t * ⟪n, d⟫ = c - ⟪n, X⟫ := by
    intro t d h
    have := hplane _ h
    rw [inner_add_right, real_inner_smul_right] at this
    linarith
  by_cases hX : ⟪n, X⟫ = c
  · right
    intro t ht d h
    have h' := key t d h
    rw [hX, sub_self] at h'
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' ht.ne'
    · exact h''
  · left
    have ha0 : c - ⟪n, X⟫ ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF.isBounded
    have hR : ∀ p ∈ F, ‖p - X‖ ≤ |C| + ‖X‖ + 1 := by
      intro p hp
      have h1 := hC p hp
      have h2 := norm_sub_le p X
      have h3 := le_abs_self C
      linarith
    have hRpos : 0 < |C| + ‖X‖ + 1 := by positivity
    have hapos : 0 < (c - ⟪n, X⟫) ^ 2 := by positivity
    refine ⟨(c - ⟪n, X⟫) • n, (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1), by positivity, ?_⟩
    intro t ht d h
    have hk := key t d h
    have htd : t * ‖d‖ ≤ |C| + ‖X‖ + 1 := by
      have := hR _ h
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at this
    rw [real_inner_smul_left]
    have hδR : (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (|C| + ‖X‖ + 1) = (c - ⟪n, X⟫) ^ 2 :=
      div_mul_cancel₀ _ hRpos.ne'
    have hδ : 0 ≤ (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) := by positivity
    have e1 : (c - ⟪n, X⟫) * ⟪n, d⟫ * t = (c - ⟪n, X⟫) ^ 2 := by
      rw [mul_assoc, mul_comm ⟪n, d⟫ t, hk]
      ring
    have e2 : (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * ‖d‖ * t ≤ (c - ⟪n, X⟫) ^ 2 := by
      calc (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * ‖d‖ * t
          = (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (t * ‖d‖) := by ring
        _ ≤ (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (|C| + ‖X‖ + 1) :=
          mul_le_mul_of_nonneg_left htd hδ
        _ = (c - ⟪n, X⟫) ^ 2 := hδR
    exact le_of_mul_le_mul_right (e2.trans e1.ge) ht

/-- Finitely many strict cap conditions `⟪m i, d⟫ < δ i * ‖d‖` define an open set. -/
theorem isOpen_caps {ι : Type*} (G : Finset ι) (m : ι → E) (δ : ι → ℝ) :
    IsOpen {d : E | ∀ i ∈ G, ⟪m i, d⟫ < δ i * ‖d‖} := by
  have hset : {d : E | ∀ i ∈ G, ⟪m i, d⟫ < δ i * ‖d‖} =
      ⋂ i ∈ G, {d : E | ⟪m i, d⟫ < δ i * ‖d‖} := by
    ext d
    simp only [mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_lt (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)

end Inner

/-! ## Three half-spaces in `ℝ³` -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace HelpC

theorem exists_orth {ι : Type*} (G : Finset ι) (hG : G.card ≤ 2) (m : ι → E3) :
    ∃ d : E3, d ≠ 0 ∧ ∀ i ∈ G, ⟪m i, d⟫ = 0 := by
  let f : E3 →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun d i => ⟪m i, d⟫
      map_add' := fun x y => by
        funext i
        simp only [inner_add_right, Pi.add_apply]
      map_smul' := fun r x => by
        funext i
        simp only [real_inner_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hlt : Module.finrank ℝ (G → ℝ) < Module.finrank ℝ E3 := by
    rw [Module.finrank_pi, finrank_euclideanSpace_fin, Fintype.card_coe]
    omega
  obtain ⟨d, hd, hd0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  refine ⟨d, hd0, fun i hi => ?_⟩
  have hfd : f d = 0 := LinearMap.mem_ker.mp hd
  exact congrFun hfd ⟨i, hi⟩

end HelpC

/-- At most three open half-spaces `⟪m i, d⟫ > 0` never contain all nonzero directions of `ℝ³`. -/
theorem exists_ne_zero_inner_nonpos {ι : Type*} (G : Finset ι) (hG : G.card ≤ 3) (m : ι → E3) :
    ∃ d : E3, d ≠ 0 ∧ ∀ i ∈ G, ⟪m i, d⟫ ≤ 0 := by
  classical
  rcases G.eq_empty_or_nonempty with hG0 | ⟨j, hj⟩
  · obtain ⟨d, hd0, -⟩ := HelpC.exists_orth G (by rw [hG0]; simp) m
    exact ⟨d, hd0, fun i hi => by rw [hG0] at hi; simp at hi⟩
  · have hcard : (G.erase j).card ≤ 2 := by
      rw [Finset.card_erase_of_mem hj]
      omega
    obtain ⟨d, hd0, hd⟩ := HelpC.exists_orth (G.erase j) hcard m
    rcases le_or_gt ⟪m j, d⟫ 0 with hjd | hjd
    · refine ⟨d, hd0, fun i hi => ?_⟩
      by_cases hij : i = j
      · rw [hij]
        exact hjd
      · exact (hd i (Finset.mem_erase.mpr ⟨hij, hi⟩)).le
    · refine ⟨-d, neg_ne_zero.mpr hd0, fun i hi => ?_⟩
      rw [inner_neg_right]
      by_cases hij : i = j
      · rw [hij]
        linarith
      · rw [hd i (Finset.mem_erase.mpr ⟨hij, hi⟩), neg_zero]

/-! ## A pinhole camera -/

/-- The pinhole camera at `X` looking along the third axis:
`Y ↦ ((Y - X) 0 / (Y - X) 2, (Y - X) 1 / (Y - X) 2)`. -/
noncomputable def persp (X Y : E3) : Fin 2 → ℝ :=
  ![(Y - X) 0 / (Y - X) 2, (Y - X) 1 / (Y - X) 2]

/-- The ray direction through the screen point `x`, scaled by `σ`: `σ • (x 0, x 1, 1)`. -/
noncomputable def camDir (σ : ℝ) (x : Fin 2 → ℝ) : E3 := σ • !₂[x 0, x 1, 1]

theorem camDir_two (σ : ℝ) (x : Fin 2 → ℝ) : camDir σ x 2 = σ := by
  simp [camDir]

theorem persp_camDir (X : E3) {σ t : ℝ} (hσ : σ ≠ 0) (ht : t ≠ 0) (x : Fin 2 → ℝ) :
    persp X (X + t • camDir σ x) = x := by
  funext i
  fin_cases i
  · simp [persp, camDir]
    field_simp
  · simp [persp, camDir]
    field_simp

theorem norm_camDir_le (σ : ℝ) (x : Fin 2 → ℝ) :
    ‖camDir σ x‖ ≤ |σ| * (|x 0| + |x 1| + 1) := by
  unfold camDir
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp [Fin.sum_univ_three]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1), abs_mul_abs_self (x 0)]

theorem inner_camDir (m : E3) (σ : ℝ) (x : Fin 2 → ℝ) :
    ⟪m, camDir σ x⟫ = σ * (m 0 * x 0 + m 1 * x 1 + m 2) := by
  unfold camDir
  rw [inner_smul_right]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A nonempty open set of directions contains the camera directions over a small box. -/
theorem exists_camDir_box {U : Set E3} (hU : IsOpen U) {d₀ : E3} (hd₀ : d₀ ∈ U) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∃ x₀ : Fin 2 → ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Fin 2 → ℝ, (∀ i, |x i - x₀ i| < ε) → camDir σ x ∈ U := by
  -- a point of `U` off the plane `v 2 = 0`
  obtain ⟨d₁, hd₁U, hd₁2⟩ : ∃ d₁ : E3, d₁ ∈ U ∧ d₁ 2 ≠ 0 := by
    by_cases h0 : d₀ 2 = 0
    · have hcont : Continuous fun t : ℝ => d₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        fun_prop
      have hpre : IsOpen ((fun t : ℝ => d₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⁻¹' U) :=
        hU.preimage hcont
      have h0mem : (0 : ℝ) ∈ (fun t : ℝ => d₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⁻¹' U := by
        simpa using hd₀
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0mem
      have hmem : η / 2 ∈ ball (0 : ℝ) η := by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith
      refine ⟨d₀ + (η / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), hball hmem, ?_⟩
      simp [h0]
      exact hη.ne'
    · exact ⟨d₀, hd₀, h0⟩
  set σ : ℝ := d₁ 2 with hσ
  set x₀ : Fin 2 → ℝ := ![d₁ 0 / σ, d₁ 1 / σ] with hx₀
  have hcam : camDir σ x₀ = d₁ := by
    ext i
    fin_cases i
    · simp [camDir, hx₀]
      field_simp
    · simp [camDir, hx₀]
      field_simp
    · simp [camDir, hσ]
  have hcont : Continuous (camDir σ) := by
    unfold camDir
    fun_prop
  have hpre : IsOpen (camDir σ ⁻¹' U) := hU.preimage hcont
  have hx₀mem : x₀ ∈ camDir σ ⁻¹' U := by
    rw [Set.mem_preimage, hcam]
    exact hd₁U
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre x₀ hx₀mem
  refine ⟨σ, hd₁2, x₀, ε, hε, fun x hx => ?_⟩
  have hxb : x ∈ ball x₀ ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    exact hx i
  exact hball hxb

namespace HelpE

/-- A quotient estimate: `|p/q - p'/q'| ≤ (1/c + R/c²) D` when the denominators are at least `c`,
`|p'| ≤ R`, and numerators and denominators differ by at most `D`. -/
theorem div_sub_div_le {p q p' q' c R D : ℝ} (hc : 0 < c) (hq : c ≤ |q|) (hq' : c ≤ |q'|)
    (hp' : |p'| ≤ R) (hpp : |p - p'| ≤ D) (hqq : |q - q'| ≤ D) :
    |p / q - p' / q'| ≤ (1 / c + R / c ^ 2) * D := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, abs_zero] at hq
    linarith
  have hq0' : q' ≠ 0 := by
    intro h
    rw [h, abs_zero] at hq'
    linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans hpp
  have hR : 0 ≤ R := (abs_nonneg _).trans hp'
  have hqpos : 0 < |q| := lt_of_lt_of_le hc hq
  have hqpos' : 0 < |q'| := lt_of_lt_of_le hc hq'
  have heq : p / q - p' / q' = (p - p') / q + p' * (q' - q) / (q * q') := by
    field_simp
    ring
  have hqq' : |q' - q| ≤ D := by rw [abs_sub_comm]; exact hqq
  rw [heq]
  calc |(p - p') / q + p' * (q' - q) / (q * q')|
      ≤ |(p - p') / q| + |p' * (q' - q) / (q * q')| := abs_add_le _ _
    _ = |p - p'| / |q| + |p'| * |q' - q| / (|q| * |q'|) := by
        rw [abs_div, abs_div, abs_mul, abs_mul]
    _ ≤ D / c + R * D / (c * c) := by
        gcongr
    _ = (1 / c + R / c ^ 2) * D := by
        field_simp

end HelpE

/-- The camera is Lipschitz on points at depth at least `c > 0` and distance at most `R`. -/
theorem persp_lipschitzOn (X : E3) {c R : ℝ} (hc : 0 < c) :
    ∃ K : NNReal, LipschitzOnWith K (persp X) {Y | c ≤ |(Y - X) 2| ∧ ‖Y - X‖ ≤ R} := by
  refine ⟨⟨1 / c + max R 0 / c ^ 2, by positivity⟩, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro Y hY Y' hY'
  obtain ⟨hY2, hYR⟩ := hY
  obtain ⟨hY2', hYR'⟩ := hY'
  have hD : ∀ j : Fin 3, |(Y - X) j - (Y' - X) j| ≤ dist Y Y' := by
    intro j
    have h1 : (Y - X) j - (Y' - X) j = (Y - Y') j := by
      simp only [PiLp.sub_apply]
      ring
    rw [h1, dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (Y - Y') j
  have hB : ∀ j : Fin 3, |(Y' - X) j| ≤ max R 0 := by
    intro j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (Y' - X) j).trans (hYR'.trans (le_max_left _ _))
  have hK : (0 : ℝ) ≤ (1 / c + max R 0 / c ^ 2) * dist Y Y' := by positivity
  change dist (persp X Y) (persp X Y') ≤ (1 / c + max R 0 / c ^ 2) * dist Y Y'
  rw [dist_pi_le_iff hK]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact HelpE.div_sub_div_le hc hY2 hY2' (hB 0) (hD 0) (hD 2)
  · exact HelpE.div_sub_div_le hc hY2 hY2' (hB 1) (hD 1) (hD 2)

/-! ## Null sets on the screen -/

/-- A Lipschitz image in the screen of an `μH[2]`-null set of `ℝ³` is Lebesgue-null. -/
theorem volume_image_eq_zero {A : Set E3} (hA : μH[2] A = 0) {f : E3 → (Fin 2 → ℝ)} {K : NNReal}
    (hf : LipschitzOnWith K f A) : volume (f '' A) = 0 := by
  have h1 := hf.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [hA, mul_zero] at h1
  have h2 := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2)
  rw [Fintype.card_fin, Nat.cast_ofNat] at h2
  rw [← h2]
  exact nonpos_iff_eq_zero.mp h1

/-- Lines in the screen are null. -/
theorem volume_line_eq_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {x : Fin 2 → ℝ | a * x 0 + b * x 1 = c} = 0 := by
  let s : AffineSubspace ℝ (Fin 2 → ℝ) :=
    { carrier := {x | a * x 0 + b * x 1 = c}
      smul_vsub_vadd_mem' := by
        intro k p1 p2 p3 h1 h2 h3
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul] at *
        linear_combination k * h1 - k * h2 + h3 }
  have hs : s ≠ ⊤ := by
    intro htop
    rcases hab with ha | hb
    · have hmem : (![(c + 1) / a, 0] : Fin 2 → ℝ) ∈ s := by rw [htop]; exact AffineSubspace.mem_top _ _ _
      change a * ((c + 1) / a) + b * 0 = c at hmem
      field_simp at hmem
      linarith
    · have hmem : (![0, (c + 1) / b] : Fin 2 → ℝ) ∈ s := by rw [htop]; exact AffineSubspace.mem_top _ _ _
      change a * 0 + b * ((c + 1) / b) = c at hmem
      field_simp at hmem
      linarith
  exact MeasureTheory.Measure.addHaar_affineSubspace volume s hs

/-- Open boxes in the screen have positive measure. -/
theorem volume_box_pos (x₀ : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < volume {x : Fin 2 → ℝ | ∀ i, |x i - x₀ i| < ε} := by
  have hopen : IsOpen {x : Fin 2 → ℝ | ∀ i, |x i - x₀ i| < ε} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  exact hopen.measure_pos volume ⟨x₀, by simp [hε]⟩

/-! ## Four lit faces -/

/-- A light at a point `X` off a surface made of finitely many compact planar pieces, whose
complementary component is bounded, lights a part of positive area of at least four pieces. -/
theorem four_lit_faces (faces : Finset (Set E3))
    (hcpt : ∀ F ∈ faces, IsCompact F)
    (hplanar : ∀ F ∈ faces, ∃ n : E3, n ≠ 0 ∧ ∃ c : ℝ, ∀ p ∈ F, ⟪n, p⟫ = c)
    (X : E3) (hX : X ∉ ⋃ F ∈ faces, F)
    (hB : Bornology.IsBounded (connectedComponentIn (⋃ F ∈ faces, F)ᶜ X)) :
    4 ≤ Set.ncard {F | F ∈ faces ∧ 0 < μH[2] {Y ∈ F | IsVisible ℝ (⋃ F ∈ faces, F) X Y}} := by
  classical
  set S : Set E3 := ⋃ F ∈ faces, F with hS
  have hSc : IsCompact S := faces.isCompact_biUnion hcpt
  set G : Finset (Set E3) :=
    faces.filter (fun F => 0 < μH[2] {Y ∈ F | IsVisible ℝ S X Y}) with hG
  have hcard : Set.ncard {F | F ∈ faces ∧ 0 < μH[2] {Y ∈ F | IsVisible ℝ S X Y}} = G.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext F
    simp [hG]
  rw [hcard]
  by_contra hlt
  have hG3 : G.card ≤ 3 := by omega
  -- every direction has a visible first hit on some face
  have hcover : ∀ d : E3, d ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∃ F ∈ faces,
      X + t • d ∈ F ∧ IsVisible ℝ S X (X + t • d) := by
    intro d hd
    obtain ⟨t₀, ht₀, hhit⟩ := ray_meets_of_isBounded hd hX hB
    obtain ⟨t, ht, htS, hfirst⟩ := exists_first_hit hSc.isClosed hX ht₀ hhit
    obtain ⟨F, hF, hYF⟩ := Set.mem_iUnion₂.mp htS
    exact ⟨t, ht, F, hF, hYF, isVisible_of_first_hit ht hfirst⟩
  -- the surface stays at distance between `r > 0` and `R` from `X`
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℝ, 0 < r ∧ ∀ Y ∈ S, r ≤ ‖Y - X‖ := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · refine ⟨1, one_pos, fun Y hY => ?_⟩
      rw [hSe] at hY
      exact absurd hY (Set.notMem_empty Y)
    · refine ⟨Metric.infDist X S, (hSc.isClosed.notMem_iff_infDist_pos hSne).mp hX,
        fun Y hY => ?_⟩
      calc Metric.infDist X S ≤ dist X Y := Metric.infDist_le_dist_of_mem hY
        _ = ‖Y - X‖ := by rw [dist_comm, dist_eq_norm]
  obtain ⟨R, hRS⟩ : ∃ R : ℝ, ∀ Y ∈ S, ‖Y - X‖ ≤ R := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSc.isBounded
    exact ⟨C + ‖X‖, fun Y hY => (norm_sub_le Y X).trans (by linarith [hC Y hY])⟩
  -- cap or flat data for every face
  obtain ⟨m, δ, hmδ⟩ : ∃ (m : Set E3 → E3) (δ : Set E3 → ℝ), ∀ F ∈ faces,
      (0 < δ F ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → δ F * ‖d‖ ≤ ⟪m F, d⟫) ∨
      (m F ≠ 0 ∧ δ F = 0 ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → ⟪m F, d⟫ = 0) := by
    have key : ∀ F : Set E3, ∃ (mm : E3) (dd : ℝ), F ∈ faces →
        ((0 < dd ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → dd * ‖d‖ ≤ ⟪mm, d⟫) ∨
        (mm ≠ 0 ∧ dd = 0 ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → ⟪mm, d⟫ = 0)) := by
      intro F
      by_cases hF : F ∈ faces
      · obtain ⟨n, hn, c, hnc⟩ := hplanar F hF
        rcases face_dirs (hcpt F hF) hnc X with ⟨mm, dd, hdd, hcap⟩ | hflat
        · exact ⟨mm, dd, fun _ => Or.inl ⟨hdd, hcap⟩⟩
        · exact ⟨n, 0, fun _ => Or.inr ⟨hn, rfl, hflat⟩⟩
      · exact ⟨0, 0, fun h => absurd h hF⟩
    choose mm dd hmm using key
    exact ⟨mm, dd, hmm⟩
  set Gc : Finset (Set E3) := G.filter (fun F => 0 < δ F) with hGc
  have hGc3 : Gc.card ≤ 3 := le_trans (Finset.card_filter_le _ _) hG3
  obtain ⟨d₀, hd₀, hd₀m⟩ := exists_ne_zero_inner_nonpos Gc hGc3 m
  set U : Set E3 := {d : E3 | ∀ F ∈ Gc, ⟪m F, d⟫ < δ F * ‖d‖} with hU
  have hUo : IsOpen U := isOpen_caps Gc m δ
  have hd₀U : d₀ ∈ U := by
    intro F hF
    have hδ : 0 < δ F := (Finset.mem_filter.mp hF).2
    calc ⟪m F, d₀⟫ ≤ 0 := hd₀m F hF
      _ < δ F * ‖d₀‖ := mul_pos hδ (norm_pos_iff.mpr hd₀)
  obtain ⟨σ, hσ, x₀, ε, hε, hbox⟩ := exists_camDir_box hUo hd₀U
  set M : ℝ := |σ| * (|x₀ 0| + |x₀ 1| + 2 * ε + 1) with hM
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (abs_pos.mpr hσ) (by positivity)
  set c : ℝ := r * |σ| / M with hc
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos hr (abs_pos.mpr hσ)) hMpos
  obtain ⟨K, hK⟩ := persp_lipschitzOn X (R := R) hcpos
  set Reg : Set E3 := {Y | c ≤ |(Y - X) 2| ∧ ‖Y - X‖ ≤ R} with hReg
  set B : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, |x i - x₀ i| < ε} with hBdef
  -- the box is covered by lines (flat faces of `G`) and camera images of unlit faces
  have hsub : B ⊆ (⋃ F ∈ G.filter (fun F => ¬ 0 < δ F), {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0}) ∪
      ⋃ F ∈ faces.filter (fun F => F ∉ G),
        persp X '' ({Y ∈ F | IsVisible ℝ S X Y} ∩ Reg) := by
    intro x hx
    have hxB : ∀ i, |x i - x₀ i| < ε := hx
    obtain ⟨d, hd⟩ : ∃ d : E3, d = camDir σ x := ⟨_, rfl⟩
    have hd2 : d 2 = σ := by
      rw [hd]
      exact camDir_two σ x
    have hd0 : d ≠ 0 := by
      intro h
      have h2 := hd2
      rw [h, PiLp.zero_apply] at h2
      exact hσ h2.symm
    have hdU : ∀ F ∈ Gc, ⟪m F, d⟫ < δ F * ‖d‖ := by
      have h1 := hbox x hxB
      rw [← hd] at h1
      exact h1
    obtain ⟨t, ht, F, hF, hYF, hvis⟩ := hcover d hd0
    by_cases hFG : F ∈ G
    · by_cases hδF : 0 < δ F
      · exfalso
        have hFGc : F ∈ Gc := Finset.mem_filter.mpr ⟨hFG, hδF⟩
        rcases hmδ F hF with ⟨_, hcap⟩ | ⟨_, hδ0, _⟩
        · exact absurd (hcap t ht d hYF) (not_le.mpr (hdU F hFGc))
        · rw [hδ0] at hδF
          exact lt_irrefl 0 hδF
      · refine Set.mem_union_left _
          (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hFG, hδF⟩, ?_⟩)
        rcases hmδ F hF with ⟨hδpos, _⟩ | ⟨_, _, hflat⟩
        · exact absurd hδpos hδF
        · show ⟪m F, camDir σ x⟫ = 0
          rw [← hd]
          exact hflat t ht d hYF
    · refine Set.mem_union_right _
        (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hFG⟩, ?_⟩)
      have hYS : X + t • d ∈ S := Set.mem_iUnion₂.mpr ⟨F, hF, hYF⟩
      have hsubX : X + t • d - X = t • d := add_sub_cancel_left X (t • d)
      have hx0 : |x 0| ≤ |x₀ 0| + ε := by
        have h1 := hxB 0
        have h2 := abs_sub_abs_le_abs_sub (x 0) (x₀ 0)
        linarith
      have hx1 : |x 1| ≤ |x₀ 1| + ε := by
        have h1 := hxB 1
        have h2 := abs_sub_abs_le_abs_sub (x 1) (x₀ 1)
        linarith
      have hnormd : ‖d‖ ≤ M := by
        rw [hd]
        calc ‖camDir σ x‖ ≤ |σ| * (|x 0| + |x 1| + 1) := norm_camDir_le σ x
          _ ≤ |σ| * (|x₀ 0| + |x₀ 1| + 2 * ε + 1) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg σ)
            linarith
      have hrt : r ≤ t * M := by
        have h1 := hrS _ hYS
        rw [hsubX, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h1
        calc r ≤ t * ‖d‖ := h1
          _ ≤ t * M := mul_le_mul_of_nonneg_left hnormd ht.le
      have htM : r / M ≤ t := by
        rw [div_le_iff₀ hMpos]
        exact hrt
      refine ⟨X + t • d, ⟨⟨hYF, hvis⟩, ?_, ?_⟩, ?_⟩
      · rw [hsubX, PiLp.smul_apply, smul_eq_mul, hd2, abs_mul, abs_of_pos ht]
        calc c = r / M * |σ| := by rw [hc]; ring
          _ ≤ t * |σ| := mul_le_mul_of_nonneg_right htM (abs_nonneg σ)
      · exact hRS _ hYS
      · rw [hd]
        exact persp_camDir X hσ ht.ne' x
  have hnull1 : ∀ F ∈ G.filter (fun F => ¬ 0 < δ F),
      volume {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0} = 0 := by
    intro F hF
    have hFG := Finset.mem_filter.mp hF
    have hFfaces : F ∈ faces := (Finset.mem_filter.mp hFG.1).1
    have hmF : m F ≠ 0 := by
      rcases hmδ F hFfaces with ⟨hδpos, _⟩ | ⟨hm0, _, _⟩
      · exact absurd hδpos hFG.2
      · exact hm0
    have hset : {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0} =
        {x : Fin 2 → ℝ | m F 0 * x 0 + m F 1 * x 1 = - m F 2} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, inner_camDir]
      constructor
      · intro h
        have h1 := (mul_eq_zero.mp h).resolve_left hσ
        linarith
      · intro h
        rw [show m F 0 * x 0 + m F 1 * x 1 + m F 2 = 0 by linarith, mul_zero]
    by_cases h01 : m F 0 ≠ 0 ∨ m F 1 ≠ 0
    · rw [hset]
      exact volume_line_eq_zero h01
    · push Not at h01
      have h2 : m F 2 ≠ 0 := by
        intro h2
        apply hmF
        ext i
        fin_cases i
        · simpa using h01.1
        · simpa using h01.2
        · simpa using h2
      have hempty : {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0} = ∅ := by
        ext x
        rw [Set.mem_ofPred_eq, inner_camDir, h01.1, h01.2]
        simp only [zero_mul, zero_add, Set.mem_empty_iff_false, iff_false]
        exact mul_ne_zero hσ h2
      rw [hempty, measure_empty]
  have hnull2 : ∀ F ∈ faces.filter (fun F => F ∉ G),
      volume (persp X '' ({Y ∈ F | IsVisible ℝ S X Y} ∩ Reg)) = 0 := by
    intro F hF
    have hF' := Finset.mem_filter.mp hF
    have hlit : μH[2] {Y ∈ F | IsVisible ℝ S X Y} = 0 := by
      have hnot : ¬ (0 < μH[2] {Y ∈ F | IsVisible ℝ S X Y}) := by
        intro hpos
        exact hF'.2 (Finset.mem_filter.mpr ⟨hF'.1, hpos⟩)
      exact nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hA : μH[2] ({Y ∈ F | IsVisible ℝ S X Y} ∩ Reg) = 0 :=
      measure_mono_null Set.inter_subset_left hlit
    exact volume_image_eq_zero hA (hK.mono Set.inter_subset_right)
  have hBpos : 0 < volume B := volume_box_pos x₀ hε
  have hBnull : volume B = 0 := by
    apply measure_mono_null hsub
    apply measure_union_null
    · exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hnull1
    · exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hnull2
  exact absurd hBnull hBpos.ne'

end Rays

open Rays in
theorem OMA.solution : type_of% @OMA.S_mo_171439.main := by
  refine ⟨?_, ?_⟩
  · intro faces hfaces _hsphere X hX
    exact four_lit_faces faces (fun F hF => (hfaces F hF).1) (fun F hF => (hfaces F hF).2) X
      hX.1 hX.2
  · intro faces edges hP _hsphere X hX
    exact Q2.six_good_edges hP hX
