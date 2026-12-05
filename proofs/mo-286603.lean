import OMAStatements.S_mo_286603

/-
Crux. On Total = AddCircle (1 : ℝ) × (AddCircle 1 ⊕ AddCircle 1), let x be
the winding cochain of the first fiber component (zero on the second), and
let y be the sum of the base winding cochain and the winding cochain of the
second fiber component (zero on the first). Let U and V be the singular
triangles in the first component obtained by reducing the affine triangles
((0,0),(0,1),(1,1)) and ((0,0),(1,0),(1,1)) modulo the integer lattice.
For every c : Cochains Total 1, coboundary 1 c U - coboundary 1 c V = 0,
and cup x y U - cup x y V = 1.
-/

open OMA.S_mo_286603
open scoped Simplicial
open SimplexCategory

namespace TorusCup

private abbrev T := AddCircle (1 : ℝ)
private abbrev Fiber := T ⊕ T
private abbrev Total := T × Fiber
private abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private noncomputable def circleQ : C(ℝ, T) :=
  ⟨((↑) : ℝ → T), AddCircle.continuous_mk' _⟩

private theorem circleQ_surj : Function.Surjective circleQ :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective

private theorem circleQ_covering : IsCoveringMap circleQ :=
  AddCircle.isCoveringMap_coe (1 : ℝ)

private noncomputable def rationalize : ℝ →ₗ[ℚ] ℚ :=
  (Algebra.linearMap ℚ ℝ).leftInverse

private theorem rationalize_rat (r : ℚ) : rationalize (r : ℝ) = r := by
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective) r

private theorem lift_exists {n : ℕ} (σ : Simplex T n) :
    ∃ L : C(Δ n, ℝ), circleQ.comp L = σ := by
  let v : Δ n := stdSimplex.vertex 0
  let := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨v, v.property⟩
  let := (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨r, hr⟩ := circleQ_surj (σ v)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := circleQ_covering.existsUnique_continuousMap_lifts σ v r hr
  exact ⟨L, ContinuousMap.ext (congrFun hL)⟩

private noncomputable def winding (σ : Simplex T 1) : ℚ :=
  rationalize ((lift_exists σ).choose (stdSimplex.vertex 1) -
    (lift_exists σ).choose (stdSimplex.vertex 0))

private theorem lift_difference {n : ℕ} (f g : C(Δ n, ℝ))
    (h : circleQ.comp f = circleQ.comp g) (s t : Δ n) :
    f t - f s = g t - g s := by
  let d := f s - g s
  have hd : (d : T) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact DFunLike.congr_fun h s
  have he : (circleQ : ℝ → T) ∘ f = (circleQ : ℝ → T) ∘ fun u ↦ g u + d := by
    funext u
    calc
      circleQ (f u) = circleQ (g u) := DFunLike.congr_fun h u
      _ = circleQ (g u + d) := by
        change (g u : T) = ((g u + d : ℝ) : T)
        rw [AddCircle.coe_add, hd, add_zero]
  have hg : Continuous (fun u ↦ g u + d) := g.continuous.add continuous_const
  have hh := circleQ_covering.eq_of_comp_eq f.continuous hg he s (by dsimp [d]; ring)
  have ht := congrFun hh t
  dsimp [d] at ht
  linarith

private theorem winding_lift (L : C(Δ 1, ℝ)) :
    winding (circleQ.comp L) = rationalize (L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0)) := by
  unfold winding
  rw [lift_difference _ L (lift_exists (circleQ.comp L)).choose_spec]

private def faceIndex {n : ℕ} (i : Fin (n + 2)) : Fin (n + 1) → Fin (n + 2) :=
  (SimplexCategory.δ i).toOrderHom

private noncomputable def face {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : Simplex X (n + 1)) (i : Fin (n + 2)) : Simplex X n :=
  σ.comp (simplexMap (faceIndex i))

private theorem winding_cocycle (σ : Simplex T 2) :
    winding (face σ 0) - winding (face σ 1) + winding (face σ 2) = 0 := by
  obtain ⟨L, rfl⟩ := lift_exists σ
  have h (i : Fin 3) : winding (face (circleQ.comp L) i) =
      rationalize (L (stdSimplex.vertex (faceIndex i 1)) - L (stdSimplex.vertex (faceIndex i 0))) := by
    change winding (circleQ.comp (L.comp (simplexMap (faceIndex i)))) = _
    rw [winding_lift]
    simp [simplexMap]
  rw [h, h, h]
  have ha : faceIndex (0 : Fin 3) 1 = 2 := by decide
  have hb : faceIndex (0 : Fin 3) 0 = 1 := by decide
  have hc : faceIndex (1 : Fin 3) 1 = 2 := by decide
  have hd : faceIndex (1 : Fin 3) 0 = 0 := by decide
  have he : faceIndex (2 : Fin 3) 1 = 1 := by decide
  have hf : faceIndex (2 : Fin 3) 0 = 0 := by decide
  rw [ha, hb, hc, hd, he, hf]
  simp only [map_sub]
  ring

private noncomputable def windingOf {X : Type} [TopologicalSpace X] (f : C(X, T)) :
    Cochains X 1 := fun σ ↦ winding (f.comp σ)

private theorem coboundary_one {X : Type} [TopologicalSpace X] (c : Cochains X 1)
    (σ : Simplex X 2) :
    coboundary 1 c σ = c (face σ 0) - c (face σ 1) + c (face σ 2) := by
  change (∑ i : Fin 3, (-1 : ℚ) ^ i.val * c (face σ i)) = _
  norm_num [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

private theorem windingOf_cocycle {X : Type} [TopologicalSpace X] (f : C(X, T)) :
    coboundary 1 (windingOf f) = 0 := by
  funext σ
  rw [coboundary_one]
  exact winding_cocycle (f.comp σ)

private noncomputable def affine {n : ℕ} (v : Fin (n + 1) → ℝ) : C(Δ n, ℝ) where
  toFun s := ∑ i, s i * v i
  continuous_toFun := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private theorem affine_vertex {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    affine v (stdSimplex.vertex i) = v i := by
  change (∑ j, (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j * v j) = v i
  simp [Pi.single_apply]

private theorem affine_comp {m n : ℕ} (v : Fin (n + 1) → ℝ) (f : Fin (m + 1) → Fin (n + 1)) :
    (affine v).comp (simplexMap f) = affine (v ∘ f) := by
  ext s
  change (∑ i, (stdSimplex.map f s) i * v i) = ∑ j, s j * v (f j)
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [eq_comm]

private theorem affine_shift {n : ℕ} (v : Fin (n + 1) → ℝ) (d : ℝ) (s : Δ n) :
    affine (fun i ↦ v i + d) s = affine v s + d := by
  change (∑ i, s i * (v i + d)) = (∑ i, s i * v i) + d
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    stdSimplex.sum_eq_one s, one_mul]

private theorem circle_affine_shift {n : ℕ} (v : Fin (n + 1) → ℝ) (d : ℤ) :
    circleQ.comp (affine (fun i ↦ v i + d)) = circleQ.comp (affine v) := by
  ext s
  change ((affine (fun i ↦ v i + d) s : ℝ) : T) = (affine v s : T)
  have hd : ((d : ℝ) : T) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨d, by simp⟩
  rw [affine_shift, AddCircle.coe_add, hd, add_zero]

private theorem winding_affine (a b : ℚ) :
    winding (circleQ.comp (affine (![↑a, ↑b] : Fin 2 → ℝ))) = b - a := by
  rw [winding_lift, affine_vertex, affine_vertex]
  change rationalize ((b : ℝ) - (a : ℝ)) = b - a
  rw [← Rat.cast_sub, rationalize_rat]

private theorem winding_const (t : T) : winding (.const (Δ 1) t) = 0 := by
  obtain ⟨r, hr⟩ := circleQ_surj t
  rw [← hr]
  change winding (circleQ.comp (.const _ r)) = 0
  rw [winding_lift]
  simp

private def inclusion (b : Bool) : C(T, Fiber) := by
  cases b
  · exact ⟨Sum.inl, continuous_inl⟩
  · exact ⟨Sum.inr, continuous_inr⟩

private noncomputable def coordinate (b : Bool) : C(Fiber, T) := by
  cases b
  · exact ⟨Sum.elim id (fun _ ↦ 0), continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩⟩
  · exact ⟨Sum.elim (fun _ ↦ 0) id, continuous_sum_dom.mpr ⟨continuous_const, continuous_id⟩⟩

private def projection : C(Total, T) := ContinuousMap.fst

private noncomputable def fiberProjection (b : Bool) : C(Total, T) :=
  (coordinate b).comp ContinuousMap.snd

private noncomputable def x : Cochains Total 1 := windingOf (fiberProjection false)

private noncomputable def y : Cochains Total 1 :=
  windingOf projection + windingOf (fiberProjection true)

private noncomputable def torusSimplex {n : ℕ} (b : Bool)
    (v w : Fin (n + 1) → ℝ) : Simplex Total n :=
  (circleQ.comp (affine v)).prodMk ((inclusion b).comp (circleQ.comp (affine w)))

private theorem torus_comp {m n : ℕ} (b : Bool) (v w : Fin (n + 1) → ℝ)
    (f : Fin (m + 1) → Fin (n + 1)) :
    (torusSimplex b v w).comp (simplexMap f) = torusSimplex b (v ∘ f) (w ∘ f) := by
  simp only [torusSimplex, ← affine_comp]
  rfl

private theorem vec_two {α : Type} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

private theorem face_torus (b : Bool) (v w : Fin 3 → ℝ) (i : Fin 3) :
    face (torusSimplex b v w) i =
      torusSimplex b ![v (faceIndex i 0), v (faceIndex i 1)]
        ![w (faceIndex i 0), w (faceIndex i 1)] := by
  rw [face, torus_comp, vec_two (v ∘ faceIndex i), vec_two (w ∘ faceIndex i)]
  rfl

private noncomputable def U : Simplex Total 2 := torusSimplex false ![0, 0, 1] ![0, 1, 1]
private noncomputable def V : Simplex Total 2 := torusSimplex false ![0, 1, 1] ![0, 0, 1]

private noncomputable def fiberLoop (b : Bool) : Simplex Total 1 :=
  torusSimplex b ![0, 0] ![0, 1]

private noncomputable def baseLoop : Simplex Total 1 :=
  torusSimplex false ![0, 1] ![0, 0]

private theorem circle_affine_ones :
    circleQ.comp (affine (![1, 1] : Fin 2 → ℝ)) =
      circleQ.comp (affine (![0, 0] : Fin 2 → ℝ)) := by
  have h : (![1, 1] : Fin 2 → ℝ) = fun i ↦ (![0, 0] : Fin 2 → ℝ) i + (1 : ℤ) := by
    funext i
    fin_cases i <;> norm_num
  rw [h, circle_affine_shift]

private theorem U_face_zero : face U 0 = baseLoop := by
  rw [U, face_torus]
  change torusSimplex false ![0, 1] ![1, 1] = torusSimplex false ![0, 1] ![0, 0]
  rw [torusSimplex, torusSimplex, circle_affine_ones]

private theorem U_face_two : face U 2 = fiberLoop false := by
  rw [U, face_torus]
  rfl

private theorem V_face_zero : face V 0 = fiberLoop false := by
  rw [V, face_torus]
  change torusSimplex false ![1, 1] ![0, 1] = torusSimplex false ![0, 0] ![0, 1]
  rw [torusSimplex, torusSimplex, circle_affine_ones]

private theorem V_face_two : face V 2 = baseLoop := by
  rw [V, face_torus]
  rfl

private theorem middle_faces : face U 1 = face V 1 := by
  rw [U, V, face_torus, face_torus]
  rfl

private theorem coboundary_pairing (c : Cochains Total 1) :
    coboundary 1 c U - coboundary 1 c V = 0 := by
  rw [coboundary_one, coboundary_one, U_face_zero, U_face_two,
    V_face_zero, V_face_two, middle_faces]
  ring

private theorem winding_base (b : Bool) (v w : Fin 2 → ℝ) :
    windingOf projection (torusSimplex (n := 1) b v w) =
      winding (circleQ.comp (affine v)) := rfl

private theorem winding_fiber_same (b : Bool) (v w : Fin 2 → ℝ) :
    windingOf (fiberProjection b) (torusSimplex (n := 1) b v w) =
      winding (circleQ.comp (affine w)) := by
  cases b <;> rfl

private theorem winding_fiber_other (b : Bool) (v w : Fin 2 → ℝ) :
    windingOf (fiberProjection (!b)) (torusSimplex (n := 1) b v w) = 0 := by
  cases b <;> exact winding_const 0

private theorem eval_fiberLoop_left : x (fiberLoop false) = 1 ∧ y (fiberLoop false) = 0 := by
  constructor
  · change windingOf (fiberProjection false) (torusSimplex _ _ _) = _
    rw [winding_fiber_same]
    simpa using winding_affine 0 1
  · change windingOf projection (torusSimplex false ![0, 0] ![0, 1]) +
      windingOf (fiberProjection (!false)) (torusSimplex false ![0, 0] ![0, 1]) = 0
    rw [winding_base, winding_fiber_other, add_zero]
    simpa using winding_affine 0 0

private theorem eval_fiberLoop_right : x (fiberLoop true) = 0 ∧ y (fiberLoop true) = 1 := by
  constructor
  · exact winding_fiber_other true _ _
  · change windingOf projection (torusSimplex true ![0, 0] ![0, 1]) +
      windingOf (fiberProjection true) (torusSimplex true ![0, 0] ![0, 1]) = 1
    rw [winding_base, winding_fiber_same]
    have h₀ : winding (circleQ.comp (affine (![0, 0] : Fin 2 → ℝ))) = 0 := by
      simpa using winding_affine 0 0
    have h₁ : winding (circleQ.comp (affine (![0, 1] : Fin 2 → ℝ))) = 1 := by
      simpa using winding_affine 0 1
    rw [h₀, h₁, zero_add]

private theorem eval_baseLoop : x baseLoop = 0 ∧ y baseLoop = 1 := by
  constructor
  · change windingOf (fiberProjection false) (torusSimplex _ _ _) = _
    rw [winding_fiber_same]
    simpa using winding_affine 0 0
  · change windingOf projection (torusSimplex false ![0, 1] ![0, 0]) +
      windingOf (fiberProjection (!false)) (torusSimplex false ![0, 1] ![0, 0]) = 1
    rw [winding_base, winding_fiber_other, add_zero]
    simpa using winding_affine 0 1

private theorem cup_one {X : Type} [TopologicalSpace X] (a b : Cochains X 1)
    (σ : Simplex X 2) : cup a b σ = a (face σ 2) * b (face σ 0) := by
  have hfront : (fun i : Fin 2 ↦ (⟨i.val, by omega⟩ : Fin 3)) = faceIndex 2 := by
    funext i
    fin_cases i <;> decide
  have hback : (fun i : Fin 2 ↦ (⟨1 + i.val, by omega⟩ : Fin 3)) = faceIndex 0 := by
    funext i
    fin_cases i <;> decide
  simp only [cup, face, hfront, hback]

private theorem cup_pairing : cup x y U - cup x y V = 1 := by
  rw [cup_one, cup_one, U_face_zero, U_face_two, V_face_zero, V_face_two,
    eval_fiberLoop_left.1, eval_fiberLoop_left.2, eval_baseLoop.1, eval_baseLoop.2]
  norm_num

private theorem cup_nonboundary : cup x y ∉ coboundaries Total 2 := by
  rintro ⟨c, hc⟩
  have h := coboundary_pairing c
  rw [hc, cup_pairing] at h
  norm_num at h

private theorem fiberLoop_closed (b : Bool) :
    fiberLoop b (stdSimplex.vertex 0) = fiberLoop b (stdSimplex.vertex 1) := by
  change (circleQ (affine ![0, 0] (stdSimplex.vertex 0)),
    inclusion b (circleQ (affine ![0, 1] (stdSimplex.vertex 0)))) =
    (circleQ (affine ![0, 0] (stdSimplex.vertex 1)),
    inclusion b (circleQ (affine ![0, 1] (stdSimplex.vertex 1))))
  simp only [affine_vertex, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Prod.ext rfl (congrArg (inclusion b) (AddCircle.coe_period (1 : ℝ)).symm)

private theorem fiberLoop_skeleton (b : Bool) : OverLowerSkeleton projection 1 (fiberLoop b) := by
  refine ⟨0, by omega, .const _ 0, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, ?_⟩
  apply ContinuousMap.ext
  intro s
  change ((affine (![0, 0] : Fin 2 → ℝ) s : ℝ) : T) = 0
  have h : affine (![0, 0] : Fin 2 → ℝ) s = 0 := by
    change ∑ i : Fin 2, s i * (![0, 0] : Fin 2 → ℝ) i = 0
    simp [Fin.sum_univ_two]
  rw [h, AddCircle.coe_zero]

private theorem coboundary_zero_loop {X : Type} [TopologicalSpace X]
    (c : Cochains X 0) (σ : Simplex X 1)
    (h : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1)) :
    coboundary 0 c σ = 0 := by
  have hface : face σ 0 = face σ 1 := by
    apply ContinuousMap.ext
    intro s
    have hs : s = stdSimplex.vertex 0 := Subsingleton.elim _ _
    rw [hs]
    change σ (stdSimplex.map (faceIndex 0) (stdSimplex.vertex 0)) =
      σ (stdSimplex.map (faceIndex 1) (stdSimplex.vertex 0))
    simp only [stdSimplex.map_vertex]
    exact h.symm
  change (∑ i : Fin 2, (-1 : ℚ) ^ i.val * c (face σ i)) = 0
  norm_num [Fin.sum_univ_two, hface]

private noncomputable def evalCohom (b : Bool) :
    (Cochains Total 1 ⧸ coboundaries Total 1) →ₗ[ℚ] ℚ :=
  (coboundaries Total 1).liftQ (LinearMap.proj (fiberLoop b)) (by
    rintro _ ⟨c, rfl⟩
    exact coboundary_zero_loop c (fiberLoop b) (fiberLoop_closed b))

private theorem evalCohom_mk (b : Bool) (c : Cochains Total 1) :
    evalCohom b ((coboundaries Total 1).mkQ c) = c (fiberLoop b) := rfl

private noncomputable def evalGraded (b : Bool) : EInfinity projection 0 1 →ₗ[ℚ] ℚ :=
  (nextStep projection 1 0).liftQ
    ((evalCohom b).comp (serreStep projection 1 0).subtype) (by
    intro z hz
    change z.val ∈ serreStep projection 1 1 at hz
    rcases hz with ⟨c, hc, heq⟩
    change evalCohom b z.val = 0
    rw [← heq, evalCohom_mk]
    exact ((Submodule.mem_iInf _).mp hc.2) ⟨fiberLoop b, fiberLoop_skeleton b⟩)

private noncomputable def cocycleClass (c : Cochains Total 1)
    (hc : coboundary 1 c = 0) : serreStep projection 1 0 :=
  ⟨(coboundaries Total 1).mkQ c, by
    refine ⟨c, ⟨hc, (Submodule.mem_iInf _).mpr ?_⟩, rfl⟩
    intro σ
    obtain ⟨k, hk, _⟩ := σ.property
    omega⟩

private theorem cocycle_x : coboundary 1 x = 0 := windingOf_cocycle _

private theorem cocycle_y : coboundary 1 y = 0 := by
  simp [y, windingOf_cocycle]

private noncomputable def xClass := cocycleClass x cocycle_x
private noncomputable def yClass := cocycleClass y cocycle_y

private theorem evalGraded_mk (b : Bool) (c : Cochains Total 1)
    (hc : coboundary 1 c = 0) :
    evalGraded b ((nextStep projection 1 0).mkQ (cocycleClass c hc)) =
      c (fiberLoop b) := rfl

private theorem quotientSection {W : Type} [AddCommGroup W] [Module ℚ W]
    (N : Submodule ℚ W) :
    ∃ g : W ⧸ N →ₗ[ℚ] W, ∀ z, N.mkQ (g z) = z := by
  obtain ⟨g, hg⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  exact ⟨g, fun z ↦ DFunLike.congr_fun hg z⟩

private theorem sectionWithTwo {W : Type} [AddCommGroup W] [Module ℚ W]
    (N : Submodule ℚ W) (u v : W) (ev : W ⧸ N →ₗ[ℚ] ℚ × ℚ)
    (hu : ev (N.mkQ u) = (1, 0)) (hv : ev (N.mkQ v) = (0, 1)) :
    ∃ g : W ⧸ N →ₗ[ℚ] W, (∀ z, N.mkQ (g z) = z) ∧
      g (N.mkQ u) = u ∧ g (N.mkQ v) = v := by
  obtain ⟨g, hg⟩ := quotientSection N
  let l : (ℚ × ℚ) →ₗ[ℚ] W :=
    (LinearMap.fst ℚ ℚ ℚ).smulRight u + (LinearMap.snd ℚ ℚ ℚ).smulRight v
  have hl₀ : l (1, 0) = u := by simp [l]
  have hl₁ : l (0, 1) = v := by simp [l]
  refine ⟨g + (l - g.comp (N.mkQ.comp l)).comp ev, ?_, ?_, ?_⟩
  · intro z
    change N.mkQ (g z + (l (ev z) - g (N.mkQ (l (ev z))))) = z
    rw [map_add, map_sub, hg, hg, sub_self, add_zero]
  · change g (N.mkQ u) + (l (ev (N.mkQ u)) - g (N.mkQ (l (ev (N.mkQ u))))) = u
    rw [hu, hl₀]
    abel
  · change g (N.mkQ v) + (l (ev (N.mkQ v)) - g (N.mkQ (l (ev (N.mkQ v))))) = v
    rw [hv, hl₁]
    abel

private theorem splittingWithLifts :
    ∃ s : SerreSplitting projection,
      s.lift 0 1 ((nextStep projection 1 0).mkQ xClass) = xClass ∧
      s.lift 0 1 ((nextStep projection 1 0).mkQ yClass) = yClass := by
  let ev := (evalGraded false).prod (evalGraded true)
  have hx : ev ((nextStep projection 1 0).mkQ xClass) = (1, 0) := by
    apply Prod.ext
    · exact eval_fiberLoop_left.1
    · exact eval_fiberLoop_right.1
  have hy : ev ((nextStep projection 1 0).mkQ yClass) = (0, 1) := by
    apply Prod.ext
    · exact eval_fiberLoop_left.2
    · exact eval_fiberLoop_right.2
  obtain ⟨g, hg, hgx, hgy⟩ := sectionWithTwo (nextStep projection 1 0) xClass yClass ev hx hy
  classical
  let ordinary (p q : ℕ) := (quotientSection (nextStep projection (p + q) p)).choose
  let lift (p q : ℕ) : EInfinity projection p q →ₗ[ℚ] serreStep projection (p + q) p :=
    if hp : p = 0 then
      if hq : q = 1 then (by subst p; subst q; exact g) else ordinary p q
    else ordinary p q
  have ho (p q : ℕ) (z : EInfinity projection p q) :
      (nextStep projection (p + q) p).mkQ (ordinary p q z) = z :=
    (quotientSection (nextStep projection (p + q) p)).choose_spec z
  have hr (p q : ℕ) (z : EInfinity projection p q) :
      (nextStep projection (p + q) p).mkQ (lift p q z) = z := by
    by_cases hp : p = 0
    · subst p
      by_cases hq : q = 1
      · subst q
        simpa [lift] using hg z
      · simpa [lift, hq] using ho 0 q z
    · simpa [lift, hp] using ho p q z
  exact ⟨⟨lift, hr⟩, by simpa [lift] using hgx, by simpa [lift] using hgy⟩

private theorem flat_prod {B F : Type} [TopologicalSpace B] [TopologicalSpace F] :
    IsFlatBundle F (ContinuousMap.fst : C(B × F, B)) := by
  let e : Bundle.Trivialization F (Prod.fst : B × F → B) :=
    { toOpenPartialHomeomorph := OpenPartialHomeomorph.refl _
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := by simp
      proj_toFun := fun _ _ ↦ rfl }
  refine ⟨fun _ ↦ e, fun _ ↦ Set.mem_univ _, fun _ _ ↦ ?_⟩
  change IsLocallyConstant (fun _ : (Set.univ ∩ Set.univ : Set B) ↦ (id : F → F))
  exact IsLocallyConstant.const _

private theorem manifolds :
    IsClosedManifold Total 2 ∧ IsClosedManifold Fiber 1 ∧ IsClosedManifold T 1 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let _ : ChartedSpace ℝ T := circleQ_covering.isLocalHomeomorph.chartedSpace circleQ_surj
  let e₁ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (PiLp.homeomorph 2 _).trans (Homeomorph.piUnique fun _ : Fin 1 ↦ ℝ)
  let e₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ ModelProd ℝ ℝ :=
    (PiLp.homeomorph 2 _).trans Homeomorph.finTwoArrow
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ℝ := e₁.chartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ModelProd ℝ ℝ) := e₂.chartedSpace
  exact ⟨⟨inferInstance, inferInstance, inferInstance,
      ⟨ChartedSpace.comp _ (ModelProd ℝ ℝ) _⟩⟩,
    ⟨inferInstance, inferInstance, inferInstance, ⟨ChartedSpace.comp _ ℝ _⟩⟩,
    ⟨inferInstance, inferInstance, inferInstance, ⟨ChartedSpace.comp _ ℝ _⟩⟩⟩

end TorusCup

open TorusCup

theorem OMA.solution : type_of% @OMA.S_mo_286603.main := by
  obtain ⟨hE, hF, hB⟩ := manifolds
  obtain ⟨s, hsx, hsy⟩ := splittingWithLifts
  refine ⟨Total, Fiber, T, inferInstance, inferInstance, inferInstance, 2, 1, 1,
    hE, hF, hB, projection, flat_prod, s, 0, 1, 0, 1, by omega, by omega, by omega,
    (nextStep projection 1 0).mkQ xClass, (nextStep projection 1 0).mkQ yClass,
    x, y, cocycle_x, cocycle_y, ?_, ?_, cup_nonboundary⟩
  · rw [hsx]
    rfl
  · rw [hsy]
    rfl
