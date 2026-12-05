import OMAStatements.S_mo_309912

/-!
# mo-309912: orthogonal projections of a regular simplex exposing the same vertices and edges

Yes. Take the regular 9-simplex with vertex `i` at angle `θᵢ = 2πi/10`, written in an orthonormal
Fourier basis of the sum-zero hyperplane of `ℝ¹⁰`: its coordinates are `cos kθᵢ / √5, sin kθᵢ / √5`
for `k = 1, …, 4` and `(-1)^i / √10`. Let `V` be spanned by the first four coordinates (Fourier
modes 1 and 2) and `W` by the next four (modes 3 and 4); they are orthogonal.

The projection onto `V` is the trigonometric moment curve at ten points, and the projection onto
`W` is the same curve reparametrized by `3θ` (3 is a unit mod 10, and `6θᵢ ≡ -4θᵢ`). Both are
neighborly cyclic 4-polytopes, so both expose every vertex and every edge, hence the same edges.

Each face is cut out by an explicit functional `⟪u, ·⟫` with `u` in the subspace (so the
projection does not change its values): vertex `a` by `cos (θ - θₐ)`, edge `{a, b}` by
`-(1 - cos (θ - θₐ)) (1 - cos (θ - θ_b))` up to a constant, which is maximal exactly at `a` and `b`.
-/

namespace Sol309912

open Real Set

noncomputable section

/-- The angle of vertex `i`. -/
def θ (i : Fin 10) : ℝ := π * (i : ℝ) / 5

/-- Coordinates of vertex `i` of the regular 9-simplex in an orthonormal Fourier basis of the
sum-zero hyperplane of `ℝ¹⁰`. -/
def coord (i : Fin 10) : Fin 9 → ℝ :=
  ![cos (θ i) / √5, sin (θ i) / √5, cos (2 * θ i) / √5, sin (2 * θ i) / √5,
    cos (3 * θ i) / √5, sin (3 * θ i) / √5, cos (4 * θ i) / √5, sin (4 * θ i) / √5,
    (-1) ^ (i : ℕ) / √10]

/-- The vertices. -/
def v (i : Fin 10) : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 (coord i)

/-- Unit coordinate vectors. -/
abbrev e (k : Fin 9) : EuclideanSpace ℝ (Fin 9) := EuclideanSpace.single k 1

/-- `V` is spanned by the first four coordinates (Fourier modes 1 and 2),
`W` by the next four (modes 3 and 4). -/
def V : Submodule ℝ (EuclideanSpace ℝ (Fin 9)) := Submodule.span ℝ {e 0, e 1, e 2, e 3}
def W : Submodule ℝ (EuclideanSpace ℝ (Fin 9)) := Submodule.span ℝ {e 4, e 5, e 6, e 7}

/-! ### Linear algebra -/

lemma V_ortho_W : V ⟂ W := by
  unfold V W
  rw [Submodule.isOrtho_span]
  intro x hx y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [e, EuclideanSpace.inner_single_left]

lemma pair_li (k l : Fin 9) (hkl : k ≠ l) : LinearIndependent ℝ ![e k, e l] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 9) => x k) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 9) => x l) h
  simp [e, hkl, Ne.symm hkl] at h0 h1
  exact ⟨h0, h1⟩

lemma two_le_finrank_of (K : Submodule ℝ (EuclideanSpace ℝ (Fin 9))) (k l : Fin 9) (hkl : k ≠ l)
    (hk : e k ∈ K) (hl : e l ∈ K) : 2 ≤ Module.finrank ℝ K := by
  have hle : Submodule.span ℝ (Set.range ![e k, e l]) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    fin_cases m
    · exact hk
    · exact hl
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (pair_li k l hkl)] at h
  simpa using h

lemma two_le_finrank_V : 2 ≤ Module.finrank ℝ V :=
  two_le_finrank_of V 0 1 (by decide) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))

lemma two_le_finrank_W : 2 ≤ Module.finrank ℝ W :=
  two_le_finrank_of W 4 5 (by decide) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))

/-- The inner product of a vector with the vertex `v i`. -/
lemma inner_e_v (k : Fin 9) (i : Fin 10) : inner ℝ (e k) (v i) = coord i k := by
  simp [e, v, EuclideanSpace.inner_single_left]

/-! ### The regular simplex -/

lemma sq_diff_trig (A B : ℝ) :
    (cos A - cos B) ^ 2 + (sin A - sin B) ^ 2 = 2 - 2 * cos (A - B) := by
  rw [cos_sub]
  linear_combination cos_sq_add_sin_sq A + cos_sq_add_sin_sq B

lemma telescope_cos (y : ℝ) :
    2 * sin y * (cos (2 * y) + cos (4 * y) + cos (6 * y) + cos (8 * y)) =
      sin (9 * y) - sin y := by
  have e1 : sin (2 * y + y) - sin (2 * y - y) = 2 * sin y * cos (2 * y) := by
    rw [sin_add, sin_sub]; ring
  have e2 : sin (4 * y + y) - sin (4 * y - y) = 2 * sin y * cos (4 * y) := by
    rw [sin_add, sin_sub]; ring
  have e3 : sin (6 * y + y) - sin (6 * y - y) = 2 * sin y * cos (6 * y) := by
    rw [sin_add, sin_sub]; ring
  have e4 : sin (8 * y + y) - sin (8 * y - y) = 2 * sin y * cos (8 * y) := by
    rw [sin_add, sin_sub]; ring
  have r1 : 2 * y - y = y := by ring
  have r2 : 4 * y - y = 2 * y + y := by ring
  have r3 : 6 * y - y = 4 * y + y := by ring
  have r4 : 8 * y - y = 6 * y + y := by ring
  have r5 : 8 * y + y = 9 * y := by ring
  rw [r1] at e1
  rw [r2] at e2
  rw [r3] at e3
  rw [r4, r5] at e4
  linear_combination -(e1 + e2 + e3 + e4)

lemma sum_cos_sub (i j : Fin 10) (hij : i ≠ j) :
    cos (θ i - θ j) + cos (2 * θ i - 2 * θ j) + cos (3 * θ i - 3 * θ j) +
        cos (4 * θ i - 4 * θ j) = -(1 + (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ)) / 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = (θ i - θ j) / 2 := ⟨_, rfl⟩
  have c1 : cos (θ i - θ j) = cos (2 * y) := by rw [hy]; congr 1; ring
  have c2 : cos (2 * θ i - 2 * θ j) = cos (4 * y) := by rw [hy]; congr 1; ring
  have c3 : cos (3 * θ i - 3 * θ j) = cos (6 * y) := by rw [hy]; congr 1; ring
  have c4 : cos (4 * θ i - 4 * θ j) = cos (8 * y) := by rw [hy]; congr 1; ring
  have h9 : sin (9 * y) = -((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ)) * sin y := by
    rw [show 9 * y = ((i : ℕ) : ℝ) * π - ((j : ℕ) : ℝ) * π - y by rw [hy]; unfold θ; ring]
    rw [sin_sub, sin_sub, cos_sub, sin_nat_mul_pi, sin_nat_mul_pi, cos_nat_mul_pi,
      cos_nat_mul_pi]
    ring
  have hsy : sin y ≠ 0 := by
    intro h0
    rw [sin_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    rw [hy] at hn
    unfold θ at hn
    have h1 : ((10 : ℝ) * n - (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) * π = 0 := by
      linear_combination 10 * hn
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 : (10 * n : ℤ) = ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
        have h4 : (10 : ℝ) * n = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by linarith
        exact_mod_cast h4
      have hi := i.isLt
      have hj := j.isLt
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      omega
    · exact Real.pi_ne_zero h2
  have key : sin y * (2 * (cos (2 * y) + cos (4 * y) + cos (6 * y) + cos (8 * y)) +
      (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) + 1) = 0 := by
    linear_combination telescope_cos y + h9
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hsy
  · rw [c1, c2, c3, c4]
    linear_combination h / 2

lemma dist_v (i j : Fin 10) (hij : i ≠ j) : dist (v i) (v j) = √2 := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h10 : (√10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hS := sum_cos_sub i j hij
  have k1 := sq_diff_trig (θ i) (θ j)
  have k2 := sq_diff_trig (2 * θ i) (2 * θ j)
  have k3 := sq_diff_trig (3 * θ i) (3 * θ j)
  have k4 := sq_diff_trig (4 * θ i) (4 * θ j)
  have hp : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hq : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp [v, coord, Real.dist_eq, sq_abs, Fin.sum_univ_succ, div_sub_div_same, div_pow, h5, h10]
  linear_combination (1 / 5) * (k1 + k2 + k3 + k4) - (2 / 5) * hS + (1 / 10) * hp + (1 / 10) * hq

/-! ### Faces cut out by a functional -/

/-- A point of the hull of `w` where a linear functional reaches its maximum `M` over the
vertices lies in the hull of the vertices where that maximum is attained. -/
lemma mem_convexHull_of_le_max {ι E : Type*} [AddCommGroup E] [Module ℝ E] (w : ι → E)
    (g : E →ₗ[ℝ] ℝ) (F : Set ι) (M : ℝ) (hin : ∀ i ∈ F, g (w i) = M)
    (hout : ∀ i ∉ F, g (w i) < M) (x : E) (hx : x ∈ convexHull ℝ (range w)) (hM : M ≤ g x) :
    x ∈ convexHull ℝ (w '' F) := by
  have hrange : range w = w '' F ∪ w '' Fᶜ := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
  have hFeq : convexHull ℝ (w '' F) ⊆ {y | g y = M} := by
    apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact hin i hi
    · exact convex_hyperplane g.isLinear M
  have hFc : convexHull ℝ (w '' Fᶜ) ⊆ {y | g y < M} := by
    apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact hout i hi
    · exact convex_halfSpace_lt g.isLinear M
  rw [hrange] at hx
  rcases (w '' F).eq_empty_or_nonempty with h1 | h1
  · rw [h1, empty_union] at hx
    exact absurd hM (not_le.mpr (hFc hx))
  rcases (w '' Fᶜ).eq_empty_or_nonempty with h2 | h2
  · rwa [h2, union_empty] at hx
  rw [convexHull_union h1 h2, mem_convexJoin] at hx
  obtain ⟨p, hp, q, hq, a, b, ha, hb, hab, rfl⟩ := hx
  have hgp : g p = M := hFeq hp
  have hgq : g q < M := hFc hq
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hgp] at hM
  have hb0 : b = 0 := by
    by_contra hne
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
    rw [show a = 1 - b by linarith] at hM
    nlinarith [mul_pos hbpos (sub_pos.mpr hgq)]
  have ha1 : a = 1 := by linarith
  rw [ha1, hb0, one_smul, zero_smul, add_zero]
  exact hp

/-- If `⟪u, v i⟫ = M` on `F` and `< M` off `F`, with `u ∈ K`, then the face spanned by `F` is
exposed in the projection onto `K`. -/
lemma exposedIn_of_functional {n : ℕ} (w : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) [K.HasOrthogonalProjection]
    (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ K) (F : Set (Fin (n + 1))) (hF : F.Nonempty)
    (M : ℝ) (hin : ∀ i ∈ F, inner ℝ u (w i) = M) (hout : ∀ i ∉ F, inner ℝ u (w i) < M) :
    OMA.S_mo_309912.ExposedIn w K.starProjection F := by
  set g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ u with hg
  have hgx : ∀ x, g x = inner ℝ u x := fun x => by rw [hg, innerSL_apply_apply]
  have hgπ : ∀ x, g (K.starProjection x) = g x := by
    intro x
    rw [hgx, hgx, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hu]
  have hin' : ∀ i ∈ F, g.toLinearMap (w i) = M := fun i hi => (hgx _).trans (hin i hi)
  have hout' : ∀ i ∉ F, g.toLinearMap (w i) < M := fun i hi => (hgx _).trans_lt (hout i hi)
  have key : ∀ x ∈ convexHull ℝ (range w), M ≤ g x → x ∈ convexHull ℝ (w '' F) :=
    fun x hx hM => mem_convexHull_of_le_max w g.toLinearMap F M hin' hout' x hx hM
  have hle : convexHull ℝ (range w) ⊆ {y | g y ≤ M} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ F
      · exact (hin' i hi).le
      · exact (hout' i hi).le
    · exact convex_halfSpace_le g.toLinearMap.isLinear M
  have heq : convexHull ℝ (w '' F) ⊆ {y | g y = M} := by
    apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact hin' i hi
    · exact convex_hyperplane g.toLinearMap.isLinear M
  have hsub : convexHull ℝ (w '' F) ⊆ convexHull ℝ (range w) :=
    convexHull_mono (image_subset_range w F)
  obtain ⟨i₀, hi₀⟩ := hF
  have hx₀ : w i₀ ∈ convexHull ℝ (w '' F) := subset_convexHull ℝ _ (mem_image_of_mem w hi₀)
  refine ⟨fun _ => ⟨g, ?_⟩, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hsub hx, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [hgπ, hgπ, heq hx]
      exact hle hz
    · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
      refine ⟨x, key x hx ?_, rfl⟩
      have h1 := hmax (K.starProjection (w i₀)) ⟨w i₀, hsub hx₀, rfl⟩
      rw [hgπ, hgπ, heq hx₀] at h1
      exact h1
  · ext s
    constructor
    · rintro ⟨hs, x, hx, hπ⟩
      apply key s hs
      have h1 : g (K.starProjection x) = g (K.starProjection s) := by rw [hπ]
      rw [hgπ, hgπ, heq hx] at h1
      exact h1.le
    · intro hs
      exact ⟨hsub hs, s, hs, rfl⟩

/-! ### Trigonometry at the tenth roots of unity -/

lemma cos_sub_lt_one (i a : Fin 10) (h : i ≠ a) : cos (θ i - θ a) < 1 := by
  refine lt_of_le_of_ne (cos_le_one _) ?_
  intro h1
  rw [Real.cos_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  simp only [θ] at hn
  have h2 : (10 * (n : ℝ) - ((i : ℕ) : ℝ) + ((a : ℕ) : ℝ)) * π = 0 := by linear_combination 5 * hn
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 : (10 * n - ((i : ℕ) : ℤ) + ((a : ℕ) : ℤ) : ℤ) = 0 := by exact_mod_cast h3
    have hi := i.isLt
    have ha := a.isLt
    exact h (Fin.ext (by omega))
  · exact Real.pi_ne_zero h3

lemma cos_three_sub_lt_one (i a : Fin 10) (h : i ≠ a) : cos (3 * θ i - 3 * θ a) < 1 := by
  refine lt_of_le_of_ne (cos_le_one _) ?_
  intro h1
  rw [Real.cos_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  simp only [θ] at hn
  have h2 : (10 * (n : ℝ) - 3 * ((i : ℕ) : ℝ) + 3 * ((a : ℕ) : ℝ)) * π = 0 := by
    linear_combination 5 * hn
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 : (10 * n - 3 * ((i : ℕ) : ℤ) + 3 * ((a : ℕ) : ℤ) : ℤ) = 0 := by exact_mod_cast h3
    have hi := i.isLt
    have ha := a.isLt
    exact h (Fin.ext (by omega))
  · exact Real.pi_ne_zero h3

/-- `6 θᵢ ≡ -4 θᵢ` modulo `2π`. -/
lemma cos_six_sub (i : Fin 10) (c : ℝ) : cos (6 * θ i - c) = cos (4 * θ i + c) := by
  have h : 6 * θ i - c = ((i : ℕ) : ℝ) * (2 * π) - (4 * θ i + c) := by simp only [θ]; ring
  rw [h, Real.cos_nat_mul_two_pi_sub]

/-! ### The exposing functionals -/

/-- Vertex `a` in `V`. -/
def uVv (a : Fin 10) : EuclideanSpace ℝ (Fin 9) := cos (θ a) • e 0 + sin (θ a) • e 1

/-- Vertex `a` in `W`. -/
def uWv (a : Fin 10) : EuclideanSpace ℝ (Fin 9) := cos (3 * θ a) • e 4 + sin (3 * θ a) • e 5

/-- Edge `{a, b}` in `V`: `⟪u, v i⟫ √5 = 1 + cos (θ b - θ a) / 2 - (1 - cos (θ i - θ a)) (1 - cos (θ i - θ b))`. -/
def uVe (a b : Fin 10) : EuclideanSpace ℝ (Fin 9) :=
  (cos (θ a) + cos (θ b)) • e 0 + (sin (θ a) + sin (θ b)) • e 1 +
    (-(cos (θ a + θ b) / 2)) • e 2 + (-(sin (θ a + θ b) / 2)) • e 3

/-- Edge `{a, b}` in `W`, using `cos (6 θᵢ - c) = cos (4 θᵢ + c)`. -/
def uWe (a b : Fin 10) : EuclideanSpace ℝ (Fin 9) :=
  (cos (3 * θ a) + cos (3 * θ b)) • e 4 + (sin (3 * θ a) + sin (3 * θ b)) • e 5 +
    (-(cos (3 * θ a + 3 * θ b) / 2)) • e 6 + (sin (3 * θ a + 3 * θ b) / 2) • e 7

lemma e_mem_V (k : Fin 9) (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) : e k ∈ V := by
  apply Submodule.subset_span
  rcases hk with rfl | rfl | rfl | rfl <;> simp

lemma e_mem_W (k : Fin 9) (hk : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) : e k ∈ W := by
  apply Submodule.subset_span
  rcases hk with rfl | rfl | rfl | rfl <;> simp

lemma uVv_mem (a : Fin 10) : uVv a ∈ V :=
  V.add_mem (V.smul_mem _ (e_mem_V 0 (by simp))) (V.smul_mem _ (e_mem_V 1 (by simp)))
lemma uWv_mem (a : Fin 10) : uWv a ∈ W :=
  W.add_mem (W.smul_mem _ (e_mem_W 4 (by simp))) (W.smul_mem _ (e_mem_W 5 (by simp)))
lemma uVe_mem (a b : Fin 10) : uVe a b ∈ V :=
  V.add_mem (V.add_mem (V.add_mem (V.smul_mem _ (e_mem_V 0 (by simp)))
    (V.smul_mem _ (e_mem_V 1 (by simp)))) (V.smul_mem _ (e_mem_V 2 (by simp))))
    (V.smul_mem _ (e_mem_V 3 (by simp)))
lemma uWe_mem (a b : Fin 10) : uWe a b ∈ W :=
  W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ (e_mem_W 4 (by simp)))
    (W.smul_mem _ (e_mem_W 5 (by simp)))) (W.smul_mem _ (e_mem_W 6 (by simp))))
    (W.smul_mem _ (e_mem_W 7 (by simp)))

/-- Product to sum, in the form used for the edge functionals. -/
lemma cos_sub_mul_cos_sub (x p q : ℝ) :
    cos (x - p) * cos (x - q) = (cos (2 * x - (p + q)) + cos (q - p)) / 2 := by
  have h1 : cos (2 * x - (p + q)) = cos (x - p) * cos (x - q) - sin (x - p) * sin (x - q) := by
    rw [show 2 * x - (p + q) = (x - p) + (x - q) by ring, cos_add]
  have h2 : cos (q - p) = cos (x - p) * cos (x - q) + sin (x - p) * sin (x - q) := by
    rw [show q - p = (x - p) - (x - q) by ring, cos_sub]
  rw [h1, h2]
  ring

lemma inner_uVv (a i : Fin 10) : inner ℝ (uVv a) (v i) = cos (θ i - θ a) / √5 := by
  simp only [uVv, inner_add_left, real_inner_smul_left, inner_e_v]
  simp [coord, cos_sub]
  ring
lemma inner_uWv (a i : Fin 10) : inner ℝ (uWv a) (v i) = cos (3 * θ i - 3 * θ a) / √5 := by
  simp only [uWv, inner_add_left, real_inner_smul_left, inner_e_v]
  simp [coord, cos_sub]
  ring

lemma inner_uVe (a b i : Fin 10) : inner ℝ (uVe a b) (v i) =
    (1 + cos (θ b - θ a) / 2 - (1 - cos (θ i - θ a)) * (1 - cos (θ i - θ b))) / √5 := by
  have hp : (1 - cos (θ i - θ a)) * (1 - cos (θ i - θ b)) =
      1 - cos (θ i - θ a) - cos (θ i - θ b) +
        (cos (2 * θ i - (θ a + θ b)) + cos (θ b - θ a)) / 2 := by
    rw [← cos_sub_mul_cos_sub]; ring
  rw [hp]
  simp only [uVe, inner_add_left, real_inner_smul_left, inner_e_v]
  simp [coord, cos_sub]
  ring

lemma inner_uWe (a b i : Fin 10) : inner ℝ (uWe a b) (v i) =
    (1 + cos (3 * θ b - 3 * θ a) / 2 -
      (1 - cos (3 * θ i - 3 * θ a)) * (1 - cos (3 * θ i - 3 * θ b))) / √5 := by
  have hp : (1 - cos (3 * θ i - 3 * θ a)) * (1 - cos (3 * θ i - 3 * θ b)) =
      1 - cos (3 * θ i - 3 * θ a) - cos (3 * θ i - 3 * θ b) +
        (cos (4 * θ i + (3 * θ a + 3 * θ b)) + cos (3 * θ b - 3 * θ a)) / 2 := by
    rw [← cos_six_sub, show 6 * θ i = 2 * (3 * θ i) by ring, ← cos_sub_mul_cos_sub]; ring
  rw [hp]
  simp only [uWe, inner_add_left, real_inner_smul_left, inner_e_v]
  simp [coord, cos_sub, cos_add]
  ring

end

end Sol309912

namespace Sol309912

open Real Set

lemma vertex_V (a : Fin 10) : OMA.S_mo_309912.ExposedIn v V.starProjection {a} := by
  refine exposedIn_of_functional v V (uVv a) (uVv_mem a) {a} ⟨a, rfl⟩ (1 / √5) ?_ ?_
  · intro i hi
    rw [Set.mem_singleton_iff] at hi
    subst hi
    rw [inner_uVv, sub_self, cos_zero]
  · intro i hi
    rw [inner_uVv]
    exact div_lt_div_of_pos_right (cos_sub_lt_one i a hi) (by positivity)

lemma vertex_W (a : Fin 10) : OMA.S_mo_309912.ExposedIn v W.starProjection {a} := by
  refine exposedIn_of_functional v W (uWv a) (uWv_mem a) {a} ⟨a, rfl⟩ (1 / √5) ?_ ?_
  · intro i hi
    rw [Set.mem_singleton_iff] at hi
    subst hi
    rw [inner_uWv, sub_self, cos_zero]
  · intro i hi
    rw [inner_uWv]
    exact div_lt_div_of_pos_right (cos_three_sub_lt_one i a hi) (by positivity)

lemma edge_V (a b : Fin 10) : OMA.S_mo_309912.ExposedIn v V.starProjection {a, b} := by
  refine exposedIn_of_functional v V (uVe a b) (uVe_mem a b) {a, b} ⟨a, by simp⟩
    ((1 + cos (θ b - θ a) / 2) / √5) ?_ ?_
  · intro i hi
    rw [inner_uVe]
    rcases hi with rfl | hi
    · rw [sub_self, cos_zero]; ring
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      rw [sub_self (θ i), cos_zero]; ring
  · intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
    rw [inner_uVe]
    have h1 := cos_sub_lt_one i a hi.1
    have h2 := cos_sub_lt_one i b hi.2
    have hp : 0 < (1 - cos (θ i - θ a)) * (1 - cos (θ i - θ b)) :=
      mul_pos (by linarith) (by linarith)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

lemma edge_W (a b : Fin 10) : OMA.S_mo_309912.ExposedIn v W.starProjection {a, b} := by
  refine exposedIn_of_functional v W (uWe a b) (uWe_mem a b) {a, b} ⟨a, by simp⟩
    ((1 + cos (3 * θ b - 3 * θ a) / 2) / √5) ?_ ?_
  · intro i hi
    rw [inner_uWe]
    rcases hi with rfl | hi
    · rw [sub_self, cos_zero]; ring
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      rw [sub_self (3 * θ i), cos_zero]; ring
  · intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
    rw [inner_uWe]
    have h1 := cos_three_sub_lt_one i a hi.1
    have h2 := cos_three_sub_lt_one i b hi.2
    have hp : 0 < (1 - cos (3 * θ i - 3 * θ a)) * (1 - cos (3 * θ i - 3 * θ b)) :=
      mul_pos (by linarith) (by linarith)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

end Sol309912

open Sol309912 in
theorem OMA.solution : type_of% @OMA.S_mo_309912.main :=
  ⟨9, by norm_num, v, √2, by positivity, dist_v, V, W, V_ortho_W, two_le_finrank_V,
    two_le_finrank_W, vertex_V, vertex_W, fun i j _ => ⟨fun _ => edge_W i j, fun _ => edge_V i j⟩⟩
