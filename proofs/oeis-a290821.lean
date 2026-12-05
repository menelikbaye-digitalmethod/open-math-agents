import OMAStatements.S_oeis_a290821

namespace OMA.P_oeis_a290821

open scoped BigOperators
open Set
open OMA.S_oeis_a290821

private noncomputable def e0 (p : Point) : ℝ := (2 / Real.sqrt 3) * p 1
private noncomputable def e1 (p : Point) : ℝ := p 0 - (1 / Real.sqrt 3) * p 1
private noncomputable def e2 (p : Point) : ℝ := -p 0 - (1 / Real.sqrt 3) * p 1

private lemma e_sum (p : Point) : e0 p + e1 p + e2 p = 0 := by
  unfold e0 e1 e2
  ring

private noncomputable def pt (x y : ℝ) : Point :=
  ![y + x / 2, (Real.sqrt 3 / 2) * x]

private lemma sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := by
  exact Real.sq_sqrt (by norm_num)

private lemma e0_pt (x y : ℝ) : e0 (pt x y) = x := by
  unfold e0 pt
  have h : Real.sqrt 3 ≠ 0 := sqrt3_ne
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp

private lemma e1_pt (x y : ℝ) : e1 (pt x y) = y := by
  unfold e1 pt
  have h : Real.sqrt 3 ≠ 0 := sqrt3_ne
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

private lemma e2_pt (x y : ℝ) : e2 (pt x y) = -(x + y) := by
  have h := e_sum (pt x y)
  rw [e0_pt, e1_pt] at h
  linarith

private lemma pt_e (p : Point) : pt (e0 p) (e1 p) = p := by
  ext i
  have h : Real.sqrt 3 ≠ 0 := sqrt3_ne
  fin_cases i
  · unfold pt e0 e1
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    field_simp
    ring
  · unfold pt e0 e1
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp

private lemma dist_sq_pt (x1 y1 x2 y2 : ℝ) :
    (∑ k : Fin 2, (pt x1 y1 k - pt x2 y2 k) ^ 2) =
      (y1 - y2) ^ 2 + (x1 - x2) * (y1 - y2) + (x1 - x2) ^ 2 := by
  rw [Fin.sum_univ_two]
  unfold pt
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  nlinarith

private noncomputable def upTri (c0 c1 : ℝ) (s : ℕ) : Vertices :=
  ![pt c0 c1, pt (c0 + s) c1, pt c0 (c1 + s)]

private lemma upTri_isEquilateral (c0 c1 : ℝ) {s : ℕ} (hs : 0 < s) :
    IsEquilateral s (upTri c0 c1 s) := by
  refine ⟨hs, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  all_goals
    unfold upTri
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [dist_sq_pt]
    ring

private lemma convex_e0_ge (c : ℝ) : Convex ℝ {p : Point | c ≤ e0 p} := by
  intro x hx y hy a b ha hb hab
  change c ≤ e0 (a • x + b • y)
  change c ≤ e0 x at hx
  change c ≤ e0 y at hy
  have hlin : e0 (a • x + b • y) = a * e0 x + b * e0 y := by
    unfold e0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c + b * c = c := by linear_combination c * hab
  linarith

private lemma convex_e1_ge (c : ℝ) : Convex ℝ {p : Point | c ≤ e1 p} := by
  intro x hx y hy a b ha hb hab
  change c ≤ e1 (a • x + b • y)
  change c ≤ e1 x at hx
  change c ≤ e1 y at hy
  have hlin : e1 (a • x + b • y) = a * e1 x + b * e1 y := by
    unfold e1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c + b * c = c := by linear_combination c * hab
  linarith

private lemma convex_e2_ge (c : ℝ) : Convex ℝ {p : Point | c ≤ e2 p} := by
  intro x hx y hy a b ha hb hab
  change c ≤ e2 (a • x + b • y)
  change c ≤ e2 x at hx
  change c ≤ e2 y at hy
  have hlin : e2 (a • x + b • y) = a * e2 x + b * e2 y := by
    unfold e2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c + b * c = c := by linear_combination c * hab
  linarith

private lemma mem_triangle_upTri {c0 c1 c2 : ℝ} {s : ℕ} (hs : 0 < s)
    (hsum : c0 + c1 + c2 = -(s : ℝ)) (p : Point) :
    p ∈ triangle (upTri c0 c1 s) ↔ c0 ≤ e0 p ∧ c1 ≤ e1 p ∧ c2 ≤ e2 p := by
  constructor
  · intro hp
    have hconv : Convex ℝ {q : Point | c0 ≤ e0 q ∧ c1 ≤ e1 q ∧ c2 ≤ e2 q} := by
      have h12 := (convex_e1_ge c1).inter (convex_e2_ge c2)
      exact (convex_e0_ge c0).inter h12
    have hsub : range (upTri c0 c1 s) ⊆ {q : Point | c0 ≤ e0 q ∧ c1 ≤ e1 q ∧ c2 ≤ e2 q} := by
      rintro q ⟨i, rfl⟩
      fin_cases i
      · unfold upTri
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mem_ofPred_eq,
          e0_pt, e1_pt, e2_pt]
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        refine ⟨le_rfl, le_rfl, by linarith⟩
      · unfold upTri
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          mem_ofPred_eq, e0_pt, e1_pt, e2_pt]
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        refine ⟨by linarith, le_rfl, by linarith⟩
      · unfold upTri
        simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          mem_ofPred_eq, e0_pt, e1_pt, e2_pt]
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        refine ⟨le_rfl, by linarith, by linarith⟩
    exact convexHull_min hsub hconv hp
  · rintro ⟨h0, h1, h2⟩
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    let w : Fin 3 → ℝ := ![(e2 p - c2) / s, (e0 p - c0) / s, (e1 p - c1) / s]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · exact div_nonneg (by linarith) hspos.le
      · exact div_nonneg (by linarith) hspos.le
      · exact div_nonneg (by linarith) hspos.le
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [w]
      have hes := e_sum p
      have hne : (s : ℝ) ≠ 0 := hspos.ne'
      field_simp
      linarith
    have hcm : Finset.univ.centerMass w (upTri c0 c1 s) = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fin.sum_univ_three]
      rw [← pt_e p]
      ext k
      have hes := e_sum p
      have hne : (s : ℝ) ≠ 0 := hspos.ne'
      fin_cases k
      · simp [w, upTri, pt]
        field_simp
        linear_combination (2 * c1 + c0) * hes - (2 * c1 + c0) * hsum
      · simp [w, upTri, pt]
        field_simp
        linear_combination c0 * hes - c0 * hsum
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull _ hw_nonneg (by linarith)
      (fun i _ => mem_range_self i)

private lemma interior_upTri_e0_gt {c0 c1 c2 : ℝ} {s : ℕ} (hs : 0 < s)
    (hsum : c0 + c1 + c2 = -(s : ℝ)) {p : Point}
    (hp : p ∈ interior (triangle (upTri c0 c1 s))) : c0 < e0 p := by
  have hmem : p ∈ triangle (upTri c0 c1 s) := interior_subset hp
  have hge : c0 ≤ e0 p := ((mem_triangle_upTri hs hsum p).mp hmem).1
  by_contra hlt
  have heq : e0 p = c0 := le_antisymm (not_lt.mp hlt) hge
  have hnhds : triangle (upTri c0 c1 s) ∈ nhds p := mem_interior_iff_mem_nhds.mp hp
  have hcont : Continuous (fun t : ℝ => p + ![0, -t]) := by
    refine continuous_const.add ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_neg
  have h0 : p + ![(0 : ℝ), -(0 : ℝ)] = p := by
    ext i; fin_cases i <;> simp
  have ht : (fun t : ℝ => p + ![0, -t]) ⁻¹' triangle (upTri c0 c1 s) ∈ nhds (0 : ℝ) := by
    have := hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hnhds)
    exact this
  rcases Metric.mem_nhds_iff.mp ht with ⟨ε, hε, hball⟩
  have hmem' : p + ![0, -(ε / 2)] ∈ triangle (upTri c0 c1 s) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hge' : c0 ≤ e0 (p + ![0, -(ε / 2)]) := ((mem_triangle_upTri hs hsum _).mp hmem').1
  have hval : e0 (p + ![0, -(ε / 2)]) = e0 p - (2 / Real.sqrt 3) * (ε / 2) := by
    unfold e0
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hpos : 0 < (2 / Real.sqrt 3) * (ε / 2) := by positivity
  linarith

private noncomputable def rot60Lin : Point →ₗ[ℝ] Point where
  toFun p := ![p 0 / 2 - (Real.sqrt 3 / 2) * p 1, (Real.sqrt 3 / 2) * p 0 + p 1 / 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp <;> ring

private noncomputable def rot60InvLin : Point →ₗ[ℝ] Point where
  toFun p := ![p 0 / 2 + (Real.sqrt 3 / 2) * p 1, -(Real.sqrt 3 / 2) * p 0 + p 1 / 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp <;> ring

private lemma rot60_left_inv (p : Point) : rot60InvLin (rot60Lin p) = p := by
  ext i
  fin_cases i <;> (dsimp [rot60Lin, rot60InvLin]; ring_nf; rw [sq_sqrt3]; ring)

private lemma rot60_right_inv (p : Point) : rot60Lin (rot60InvLin p) = p := by
  ext i
  fin_cases i <;> (dsimp [rot60Lin, rot60InvLin]; ring_nf; rw [sq_sqrt3]; ring)

private noncomputable def rot60Equiv : Point ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap rot60Lin rot60InvLin
      (LinearMap.ext rot60_right_inv) (LinearMap.ext rot60_left_inv))

private lemma e0_rot60 (p : Point) : e0 (rot60Equiv p) = -e2 p := by
  change e0 (rot60Lin p) = -e2 p
  unfold e0 e2 rot60Lin
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h : Real.sqrt 3 ≠ 0 := sqrt3_ne
  field_simp
  ring

private lemma e1_rot60 (p : Point) : e1 (rot60Equiv p) = -e0 p := by
  change e1 (rot60Lin p) = -e0 p
  unfold e1 e0 rot60Lin
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h : Real.sqrt 3 ≠ 0 := sqrt3_ne
  field_simp
  ring_nf
  rw [sq_sqrt3]
  ring

private lemma e2_rot60 (p : Point) : e2 (rot60Equiv p) = -e1 p := by
  have h1 := e_sum (rot60Equiv p)
  have h2 := e_sum p
  rw [e0_rot60, e1_rot60] at h1
  linarith

private lemma rot60_dist_sq (p q : Point) :
    (∑ k : Fin 2, (rot60Equiv p k - rot60Equiv q k) ^ 2) =
      ∑ k : Fin 2, (p k - q k) ^ 2 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change (rot60Lin p 0 - rot60Lin q 0) ^ 2 + (rot60Lin p 1 - rot60Lin q 1) ^ 2 =
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
  dsimp [rot60Lin]
  ring_nf
  rw [sq_sqrt3]
  ring

private lemma isEquilateral_rot60 {s : ℕ} {v : Vertices} (hv : IsEquilateral s v) :
    IsEquilateral s (fun i => rot60Equiv (v i)) := by
  refine ⟨hv.1, fun i j hij => ?_⟩
  rw [rot60_dist_sq]
  exact hv.2 i j hij

private lemma triangle_rot60 (v : Vertices) :
    triangle (fun i => rot60Equiv (v i)) = rot60Equiv '' triangle v := by
  unfold triangle
  change convexHull ℝ (range (rot60Equiv ∘ v)) = rot60Equiv '' convexHull ℝ (range v)
  rw [range_comp]
  exact (rot60Equiv.toLinearMap.toAffineMap.image_convexHull (range v)).symm

private lemma interior_triangle_rot60 (v : Vertices) :
    interior (triangle (fun i => rot60Equiv (v i))) = rot60Equiv '' interior (triangle v) := by
  rw [triangle_rot60]
  exact rot60Equiv.toHomeomorph.image_interior (triangle v) |>.symm

private structure Box where
  l0 : ℤ
  r0 : ℤ
  l1 : ℤ
  r1 : ℤ
  l2 : ℤ
  r2 : ℤ

private def BoxSet (B : Box) : Set Point :=
  {p | (B.l0 : ℝ) ≤ e0 p ∧ e0 p ≤ (B.r0 : ℝ) ∧
       (B.l1 : ℝ) ≤ e1 p ∧ e1 p ≤ (B.r1 : ℝ) ∧
       (B.l2 : ℝ) ≤ e2 p ∧ e2 p ≤ (B.r2 : ℝ)}

private def rot60Box (B : Box) : Box :=
  ⟨-B.r2, -B.l2, -B.r0, -B.l0, -B.r1, -B.l1⟩

private lemma image_rot60_BoxSet (B : Box) :
    rot60Equiv '' BoxSet B = BoxSet (rot60Box B) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with ⟨h0l, h0r, h1l, h1r, h2l, h2r⟩
    dsimp [BoxSet, rot60Box]
    rw [e0_rot60, e1_rot60, e2_rot60]
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro hq
    refine ⟨rot60Equiv.symm q, ?_, rot60Equiv.apply_symm_apply q⟩
    dsimp [BoxSet, rot60Box] at hq ⊢
    have he0 : e0 q = -e2 (rot60Equiv.symm q) := by
      have := e0_rot60 (rot60Equiv.symm q)
      rwa [rot60Equiv.apply_symm_apply] at this
    have he1 : e1 q = -e0 (rot60Equiv.symm q) := by
      have := e1_rot60 (rot60Equiv.symm q)
      rwa [rot60Equiv.apply_symm_apply] at this
    have he2 : e2 q = -e1 (rot60Equiv.symm q) := by
      have := e2_rot60 (rot60Equiv.symm q)
      rwa [rot60Equiv.apply_symm_apply] at this
    rcases hq with ⟨h0l, h0r, h1l, h1r, h2l, h2r⟩
    push_cast at h0l h0r h1l h1r h2l h2r
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def BoxTiled (m : ℕ) (B : Box) : Prop :=
  ∃ (tiles : Fin m → Vertices) (sizes : Fin m → ℕ),
    (∀ i, IsEquilateral (sizes i) (tiles i)) ∧
    (∃ i, sizes i = 1) ∧
    (⋃ i, triangle (tiles i)) = BoxSet B ∧
    ∀ i j, i ≠ j → Disjoint (interior (triangle (tiles i))) (interior (triangle (tiles j)))

private lemma BoxTiled.rot60 {m : ℕ} {B : Box} (h : BoxTiled m B) :
    BoxTiled m (rot60Box B) := by
  rcases h with ⟨tiles, sizes, heq, h1, hunion, hdisj⟩
  refine ⟨fun i => fun k => rot60Equiv (tiles i k), sizes,
    fun i => isEquilateral_rot60 (heq i), h1, ?_, ?_⟩
  · calc
      (⋃ i, triangle (fun k => rot60Equiv (tiles i k)))
          = ⋃ i, rot60Equiv '' triangle (tiles i) := iUnion_congr fun i => triangle_rot60 (tiles i)
      _ = rot60Equiv '' ⋃ i, triangle (tiles i) := (image_iUnion).symm
      _ = rot60Equiv '' BoxSet B := by rw [hunion]
      _ = BoxSet (rot60Box B) := image_rot60_BoxSet B
  · intro i j hij
    rw [interior_triangle_rot60, interior_triangle_rot60]
    exact (hdisj i j hij).image rot60Equiv.injective.injOn (subset_univ _) (subset_univ _)

private lemma BoxTiled.expand_r0 {m : ℕ} {B : Box} (h : BoxTiled m B)
    (s : ℕ) (hs : 0 < s) (hsum : (s : ℤ) = -(B.r0 + B.l1 + B.l2))
    (hl0 : B.l0 ≤ B.r0) (h1 : B.l1 + s ≤ B.r1) (h2 : B.l2 + s ≤ B.r2) :
    BoxTiled (m + 1) { B with r0 := B.r0 + s } := by
  rcases h with ⟨tiles, sizes, heq, ⟨i0, hi0⟩, hunion, hdisj⟩
  let newV : Vertices := upTri (B.r0 : ℝ) (B.l1 : ℝ) s
  have hsumR : (B.r0 : ℝ) + (B.l1 : ℝ) + (B.l2 : ℝ) = -(s : ℝ) := by
    have : (B.r0 + B.l1 + B.l2 : ℤ) = -(s : ℤ) := by omega
    exact_mod_cast this
  refine ⟨Fin.snoc tiles newV, Fin.snoc sizes s, ?_, ⟨Fin.castSucc i0, by simp [hi0]⟩, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using upTri_isEquilateral (B.r0 : ℝ) (B.l1 : ℝ) hs
    · intro j
      simpa [Fin.snoc_castSucc] using heq j
  · ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hp⟩
      refine Fin.lastCases ?_ ?_ i hp
      · intro hp'
        rw [Fin.snoc_last] at hp'
        rcases (mem_triangle_upTri hs hsumR p).mp hp' with ⟨ha, hb, hc⟩
        have hes := e_sum p
        have hl0R : (B.l0 : ℝ) ≤ B.r0 := by exact_mod_cast hl0
        have h1R : (B.l1 : ℝ) + s ≤ B.r1 := by exact_mod_cast h1
        have h2R : (B.l2 : ℝ) + s ≤ B.r2 := by exact_mod_cast h2
        dsimp [BoxSet]
        push_cast
        exact ⟨by linarith, by linarith, hb, by linarith, hc, by linarith⟩
      · intro j hp'
        rw [Fin.snoc_castSucc] at hp'
        have hpB : p ∈ BoxSet B := by
          rw [← hunion]
          exact mem_iUnion.mpr ⟨j, hp'⟩
        rcases hpB with ⟨h0l, h0r, h1l, h1r, h2l, h2r⟩
        have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        dsimp [BoxSet]
        push_cast
        exact ⟨h0l, by linarith, h1l, h1r, h2l, h2r⟩
    · intro hp
      rcases hp with ⟨h0l, h0r, h1l, h1r, h2l, h2r⟩
      by_cases hle : e0 p ≤ (B.r0 : ℝ)
      · have hpB : p ∈ BoxSet B := ⟨h0l, hle, h1l, h1r, h2l, h2r⟩
        rw [← hunion] at hpB
        rcases mem_iUnion.mp hpB with ⟨j, hj⟩
        exact ⟨Fin.castSucc j, by simpa [Fin.snoc_castSucc] using hj⟩
      · have hge : (B.r0 : ℝ) ≤ e0 p := le_of_not_ge hle
        refine ⟨Fin.last m, ?_⟩
        rw [Fin.snoc_last]
        exact (mem_triangle_upTri hs hsumR p).mpr ⟨hge, h1l, h2l⟩
  · intro i j hij
    have hold : ∀ a : Fin m, ∀ p ∈ interior (triangle (tiles a)), e0 p ≤ (B.r0 : ℝ) := by
      intro a p hp
      have hpB : p ∈ BoxSet B := by
        rw [← hunion]
        exact mem_iUnion.mpr ⟨a, interior_subset hp⟩
      exact hpB.2.1
    revert hij
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro b _
        rw [Fin.snoc_last, Fin.snoc_castSucc, disjoint_left]
        intro p hp1 hp2
        have hgt := interior_upTri_e0_gt hs hsumR hp1
        have hle := hold b p hp2
        linarith
    · intro a
      refine Fin.lastCases ?_ ?_ j
      · intro _
        rw [Fin.snoc_last, Fin.snoc_castSucc, disjoint_left]
        intro p hp1 hp2
        have hle := hold a p hp1
        have hgt := interior_upTri_e0_gt hs hsumR hp2
        linarith
      · intro b hij
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        apply hdisj
        intro hab
        exact hij (congrArg Fin.castSucc hab)

private def spiralBox : ℕ → Box
  | 0 => ⟨0, 1, 0, 1, -1, 0⟩
  | t + 1 =>
      let B := rot60Box (spiralBox t)
      let s := -(B.r0 + B.l1 + B.l2)
      { B with r0 := B.r0 + s }

private lemma padovan_pos : ∀ n, 5 ≤ n → 0 < padovan n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    if h : n < 8 then
      interval_cases n <;> decide
    else
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [padovan]
      have := ih k (by omega) (by omega)
      omega

private lemma padovan_mono : ∀ n, 7 ≤ n → padovan n ≤ padovan (n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    if h : n < 10 then
      interval_cases n <;> decide
    else
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      simp only [padovan]
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := ih k (by omega) (by omega)
      omega

lemma padovan_strictMono : ∀ n, 9 ≤ n → padovan n < padovan (n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    if h : n < 12 then
      interval_cases n <;> decide
    else
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      simp only [padovan]
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := ih k (by omega) (by omega)
      omega

private lemma padovan_le_of_le {a b : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) :
    padovan a ≤ padovan b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact le_trans ih (padovan_mono m (le_trans ha hm))

private lemma spiralBox_inv : ∀ t, 3 ≤ t →
    let B := spiralBox t
    B.r0 + B.l1 + B.l2 = 0 ∧
    -(B.r1 + B.l2 + B.l0) = (padovan (t + 2) : ℤ) ∧
    -(B.r2 + B.l0 + B.l1) = (padovan (t + 4) : ℤ) ∧
    B.l0 + B.r1 + B.r2 = (padovan (t + 3) : ℤ) ∧
    B.r0 + B.l1 + B.r2 = (padovan (t + 5) : ℤ) ∧
    B.r0 + B.r1 + B.l2 = (padovan (t + 6) : ℤ) ∧
    -(B.l0 + B.l1 + B.l2) = (padovan (t + 7) : ℤ) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    decide
  | succ t ht ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hp8 : padovan (t + 8) = padovan (t + 6) + padovan (t + 5) := by
      show padovan ((t + 5) + 3) = padovan ((t + 5) + 1) + padovan (t + 5)
      rw [padovan]
    dsimp [spiralBox, rot60Box]
    have ht2 : t + 1 + 2 = t + 3 := by omega
    have ht3 : t + 1 + 3 = t + 4 := by omega
    have ht4 : t + 1 + 4 = t + 5 := by omega
    have ht5 : t + 1 + 5 = t + 6 := by omega
    have ht6 : t + 1 + 6 = t + 7 := by omega
    have ht7 : t + 1 + 7 = t + 8 := by omega
    rw [ht2, ht3, ht4, ht5, ht6, ht7]
    omega

private lemma spiralBox_tiled : ∀ t, BoxTiled (t + 1) (spiralBox t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun _ => upTri 0 0 1, fun _ => 1,
      fun _ => upTri_isEquilateral 0 0 Nat.one_pos, ⟨0, rfl⟩, ?_, ?_⟩
    · ext p
      simp only [mem_iUnion, exists_const]
      rw [mem_triangle_upTri (c2 := -1) Nat.one_pos (by norm_num)]
      have hes := e_sum p
      dsimp [BoxSet, spiralBox]
      push_cast
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨h0, by linarith, h1, by linarith, h2, by linarith⟩
      · rintro ⟨h0, _, h1, _, h2, _⟩
        exact ⟨h0, h1, h2⟩
    · intro i j hij
      exact absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij
  | succ t ih =>
    have hrot : BoxTiled (t + 1) (rot60Box (spiralBox t)) := ih.rot60
    by_cases ht : 3 ≤ t
    · rcases spiralBox_inv t ht with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hpos : 0 < padovan (t + 6) := padovan_pos (t + 6) (by omega)
      have hstep := hrot.expand_r0 (padovan (t + 6)) hpos
        (by dsimp [rot60Box]; omega)
        (by dsimp [rot60Box]; omega)
        (by dsimp [rot60Box]; omega)
        (by dsimp [rot60Box]; omega)
      have hbox : { rot60Box (spiralBox t) with r0 := (rot60Box (spiralBox t)).r0 + (padovan (t + 6) : ℤ) } =
          spiralBox (t + 1) := by
        dsimp [spiralBox, rot60Box]
        congr 1
        omega
      rw [hbox] at hstep
      exact hstep
    · interval_cases t
      · exact hrot.expand_r0 1 (by omega) (by decide) (by decide) (by decide) (by decide)
      · exact hrot.expand_r0 1 (by omega) (by decide) (by decide) (by decide) (by decide)
      · exact hrot.expand_r0 2 (by omega) (by decide) (by decide) (by decide) (by decide)

private lemma BoxTiled.expand_r1 {m : ℕ} {B : Box} (h : BoxTiled m B)
    (s : ℕ) (hs : 0 < s) (hsum : (s : ℤ) = -(B.r1 + B.l2 + B.l0))
    (hl1 : B.l1 ≤ B.r1) (h2 : B.l2 + s ≤ B.r2) (h0 : B.l0 + s ≤ B.r0) :
    BoxTiled (m + 1) { B with r1 := B.r1 + s } := by
  have h1 := h.rot60.rot60
  have h2' := h1.expand_r0 s hs
    (by dsimp [rot60Box]; omega)
    (by dsimp [rot60Box]; omega)
    (by dsimp [rot60Box]; omega)
    (by dsimp [rot60Box]; omega)
  have h3 := h2'.rot60.rot60.rot60.rot60
  have hbox : rot60Box (rot60Box (rot60Box (rot60Box { rot60Box (rot60Box B) with
      r0 := (rot60Box (rot60Box B)).r0 + (s : ℤ) }))) =
      { B with r1 := B.r1 + s } := by
    cases B
    dsimp [rot60Box]
    simp
  rw [hbox] at h3
  exact h3

private lemma BoxTiled.expand_r2 {m : ℕ} {B : Box} (h : BoxTiled m B)
    (s : ℕ) (hs : 0 < s) (hsum : (s : ℤ) = -(B.r2 + B.l0 + B.l1))
    (hl2 : B.l2 ≤ B.r2) (h0 : B.l0 + s ≤ B.r0) (h1 : B.l1 + s ≤ B.r1) :
    BoxTiled (m + 1) { B with r2 := B.r2 + s } := by
  have h1' := h.rot60.rot60.rot60.rot60
  have h2' := h1'.expand_r0 s hs
    (by dsimp [rot60Box]; omega)
    (by dsimp [rot60Box]; omega)
    (by dsimp [rot60Box]; omega)
    (by dsimp [rot60Box]; omega)
  have h3 := h2'.rot60.rot60
  have hbox : rot60Box (rot60Box { rot60Box (rot60Box (rot60Box (rot60Box B))) with
      r0 := (rot60Box (rot60Box (rot60Box (rot60Box B)))).r0 + (s : ℤ) }) =
      { B with r2 := B.r2 + s } := by
    cases B
    dsimp [rot60Box]
    simp
  rw [hbox] at h3
  exact h3

lemma close_spiral (t : ℕ) (ht : 5 ≤ t) :
    HasPrimitiveDissection (t + 3) (padovan (t + 7)) := by
  rcases spiralBox_inv t (by omega) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hg1 : 0 < padovan (t + 2) := padovan_pos (t + 2) (by omega)
  have hg2 : 0 < padovan (t + 4) := padovan_pos (t + 4) (by omega)
  have hL : 0 < padovan (t + 7) := padovan_pos (t + 7) (by omega)
  have hm25 : padovan (t + 2) ≤ padovan (t + 5) := padovan_le_of_le (by omega) (by omega)
  have hm27 : padovan (t + 2) ≤ padovan (t + 7) := padovan_le_of_le (by omega) (by omega)
  have hm47 : padovan (t + 4) ≤ padovan (t + 7) := padovan_le_of_le (by omega) (by omega)
  have ht0 := spiralBox_tiled t
  have ht1 := ht0.expand_r1 (padovan (t + 2)) hg1 (by omega) (by omega) (by omega) (by omega)
  have ht2 := ht1.expand_r2 (padovan (t + 4)) hg2 (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega)
  rcases ht2 with ⟨tiles, sizes, heq, ⟨i0, hi0⟩, hunion, hdisj⟩
  let B := spiralBox t
  let bigV : Vertices := upTri (B.l0 : ℝ) (B.l1 : ℝ) (padovan (t + 7))
  have hsumR : (B.l0 : ℝ) + (B.l1 : ℝ) + (B.l2 : ℝ) = -(padovan (t + 7) : ℝ) := by
    have : (B.l0 + B.l1 + B.l2 : ℤ) = -(padovan (t + 7) : ℤ) := by dsimp only [B]; omega
    exact_mod_cast this
  have hboxEq : BoxSet { { B with r1 := B.r1 + (padovan (t + 2) : ℤ) } with
      r2 := B.r2 + (padovan (t + 4) : ℤ) } = triangle bigV := by
    ext p
    rw [mem_triangle_upTri hL hsumR p]
    have hes := e_sum p
    have hr0 : (B.r0 : ℝ) = -((B.l1 : ℝ) + (B.l2 : ℝ)) := by
      have : (B.r0 : ℤ) = -(B.l1 + B.l2) := by dsimp only [B]; omega
      exact_mod_cast this
    have hr1 : (B.r1 : ℝ) + (padovan (t + 2) : ℝ) = -((B.l2 : ℝ) + (B.l0 : ℝ)) := by
      have : B.r1 + (padovan (t + 2) : ℤ) = -(B.l2 + B.l0) := by dsimp only [B]; omega
      exact_mod_cast this
    have hr2 : (B.r2 : ℝ) + (padovan (t + 4) : ℝ) = -((B.l0 : ℝ) + (B.l1 : ℝ)) := by
      have : B.r2 + (padovan (t + 4) : ℤ) = -(B.l0 + B.l1) := by dsimp only [B]; omega
      exact_mod_cast this
    dsimp [BoxSet]
    push_cast
    constructor
    · rintro ⟨a0, _, a1, _, a2, _⟩
      exact ⟨a0, a1, a2⟩
    · rintro ⟨a0, a1, a2⟩
      exact ⟨a0, by linarith, a1, by linarith, a2, by linarith⟩
  have hgcd : Finset.univ.gcd sizes = 1 := by
    have hdvd : Finset.univ.gcd sizes ∣ sizes i0 := Finset.gcd_dvd (Finset.mem_univ i0)
    rw [hi0] at hdvd
    exact Nat.dvd_one.mp hdvd
  refine ⟨t + 3, bigV, tiles, sizes, by omega, le_rfl,
    upTri_isEquilateral (B.l0 : ℝ) (B.l1 : ℝ) hL, heq, hgcd, ?_, hdisj⟩
  rw [hunion, hboxEq]

end OMA.P_oeis_a290821

theorem OMA.solution : type_of% @OMA.S_oeis_a290821.main := by
  intro k hk
  refine ⟨OMA.S_oeis_a290821.padovan (k + 4),
    OMA.P_oeis_a290821.padovan_strictMono (k + 3) (by omega), ?_⟩
  have h := OMA.P_oeis_a290821.close_spiral (k - 3) (by omega)
  have h1 : k - 3 + 3 = k := by omega
  have h2 : k - 3 + 7 = k + 4 := by omega
  rw [h1, h2] at h
  exact h
