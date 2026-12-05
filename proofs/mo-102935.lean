import OMAStatements.S_mo_102935

/-!
The centered metric polytope on 116 points contains cut vectors that attain its diameter
whenever the corresponding vertex subsets have symmetric difference of size 58. A modular
incidence argument bounds each family of 57-element subsets avoiding those diameter pairs.
-/

open Set Module
open scoped BigOperators Topology symmDiff

namespace OMA.Mo102935

noncomputable section

section Halfspaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} [Finite J]

private def halfspaces (f : J → E →L[ℝ] ℝ) (b : ℝ) : Set E :=
  {x | ∀ i, f i x ≤ b}

omit [Finite J] in
private theorem halfspaces_closed (f : J → E →L[ℝ] ℝ) (b : ℝ) :
    IsClosed (halfspaces f b) := by
  convert isClosed_iInter (fun i => isClosed_le (f i).continuous (continuous_const (y := b)))
  ext x
  simp [halfspaces]

omit [Finite J] in
private theorem halfspaces_convex (f : J → E →L[ℝ] ℝ) (b : ℝ) :
    Convex ℝ (halfspaces f b) := by
  intro x hx y hy a c ha hc hac i
  simp only [map_add, map_smul, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hx i) ha
  have h₂ := mul_le_mul_of_nonneg_left (hy i) hc
  nlinarith only [h₁, h₂, congrArg (fun t => t * b) hac]

private theorem halfspaces_span (f : J → E →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b) :
    affineSpan ℝ (halfspaces f b) = ⊤ := by
  let U : Set E := ⋂ i, {x | f i x < b}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt (f i).continuous continuous_const
  have hz : (0 : E) ∈ U := by simp [U, hb]
  have hU : U ⊆ halfspaces f b := fun _ hx i => (Set.mem_iInter.mp hx i).le
  exact top_unique ((ho.affineSpan_eq_top ⟨0, hz⟩) ▸ affineSpan_mono ℝ hU)

/-- A segment extends past a feasible endpoint when its active inequalities are constant. -/
private theorem extend_segment (f : J → E →L[ℝ] ℝ) {b : ℝ} {x y : E}
    (hx : x ∈ halfspaces f b) (h : ∀ i, f i x = b → f i y = b) :
    ∃ z ∈ halfspaces f b, x ∈ openSegment ℝ y z := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • (x - y) ∈ halfspaces f b := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases hi : f i x = b
    · exact Filter.Eventually.of_forall fun t => by
        simp [map_sub, hi, h i hi]
    · have hcont : Continuous fun t : ℝ => f i (x + t • (x - y)) :=
        (f i).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hop := isOpen_lt hcont (continuous_const (y := b))
      have hzero : (0 : ℝ) ∈ {t : ℝ | f i (x + t • (x - y)) < b} := by
        simpa using lt_of_le_of_ne (hx i) hi
      have hevent : ∀ᶠ t : ℝ in 𝓝 0, f i (x + t • (x - y)) < b := hop.mem_nhds hzero
      exact hevent.mono fun _ ht => ht.le
  obtain ⟨e, hepos, hball⟩ := Metric.mem_nhds_iff.mp he
  let t := e / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hz : x + t • (x - y) ∈ halfspaces f b := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith)
  have ht₁ : 0 < 1 + t := by linarith
  let a := t / (1 + t)
  let c := 1 / (1 + t)
  have hac : a + c = 1 := by dsimp [a, c]; field_simp; ring
  have hct : c * t = a := by dsimp [a, c]; ring
  refine ⟨_, hz, a, c, div_pos ht ht₁, div_pos zero_lt_one ht₁, hac, ?_⟩
  calc
    a • y + c • (x + t • (x - y)) = (a + c) • x := by
      rw [smul_add, smul_smul, hct, smul_sub, add_smul]
      abel
    _ = x := by simp [hac]

/-- The active inequalities distinguish the extreme points of a compact polyhedron. -/
private theorem halfspaces_finite_hull (f : J → E →L[ℝ] ℝ) {b : ℝ}
    (hc : IsCompact (halfspaces f b)) :
    ∃ V : Finset E, convexHull ℝ (V : Set E) = halfspaces f b := by
  let P := halfspaces f b
  let active (x : P.extremePoints ℝ) : Set J := {i | f i x = b}
  have hi : Function.Injective active := by
    intro x y heq
    have ha (i : J) (hi : f i x = b) : f i y = b := by
      change i ∈ active y
      rw [← heq]
      exact hi
    obtain ⟨z, hz, hs⟩ := extend_segment f x.property.1 ha
    exact Subtype.ext (x.property.2 y.property.1 hz hs).symm
  have : Finite (P.extremePoints ℝ) := Finite.of_injective active hi
  have hf : (P.extremePoints ℝ).Finite := Set.toFinite _
  refine ⟨hf.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, ← closure_convexHull_extremePoints hc (halfspaces_convex f b),
    (hf.isClosed_convexHull ℝ).closure_eq]

private theorem exposed_saturates (f : J → E →L[ℝ] ℝ) {b : ℝ} {F : Set E}
    (hn : F.Nonempty) (hx : IsExposed ℝ (halfspaces f b) F)
    (hp : F ≠ halfspaces f b) : ∃ i, ∀ x ∈ F, f i x = b := by
  classical
  let P := halfspaces f b
  have hF : Convex ℝ F := hx.convex (halfspaces_convex f b)
  by_contra! h
  have hstrict (i : J) : ∃ x ∈ F, f i x < b := by
    obtain ⟨x, hxF, hne⟩ := h i
    exact ⟨x, hxF, lt_of_le_of_ne (hx.subset hxF i) hne⟩
  have havg (s : Finset J) : ∃ x ∈ F, ∀ i ∈ s, f i x < b := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨x, hxF⟩ := hn; exact ⟨x, hxF, by simp⟩
    | insert i s _ ih =>
      obtain ⟨x, hxF, ha⟩ := ih
      obtain ⟨y, hyF, hb'⟩ := hstrict i
      refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
        hF hxF hyF (by norm_num) (by norm_num) (by norm_num), ?_⟩
      intro j hj
      simp only [map_add, map_smul, smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith only [hx.subset hxF j, hb']
      · linarith only [ha j hj, hx.subset hyF j]
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨x, hxF, hs⟩ := havg Finset.univ
  apply hp
  refine hx.subset.antisymm fun y hy => ?_
  obtain ⟨z, hz, hseg⟩ := extend_segment f (hx.subset hxF)
    (fun i hi => ((hs i (Finset.mem_univ _)).ne hi).elim)
  exact hx.isExtreme.left_mem_of_mem_openSegment hy hz hxF hseg

private theorem affineSpan_le_level (f : E →L[ℝ] ℝ) {F : Set E} {x₀ : E}
    (hf : ∀ x ∈ F, f x = f x₀) :
    affineSpan ℝ F ≤ AffineSubspace.mk' x₀ f.toLinearMap.ker := by
  apply affineSpan_le.mpr
  intro x hx
  simpa [AffineSubspace.mem_mk', vsub_eq_sub, map_sub, LinearMap.mem_ker, sub_eq_zero]
    using hf x hx

private theorem value_on_affineSpan (f : E →L[ℝ] ℝ) {F : Set E} {x₀ x : E}
    (hf : ∀ y ∈ F, f y = f x₀) (hx : x ∈ affineSpan ℝ F) : f x = f x₀ := by
  have h := (affineSpan_le_level f hf) hx
  simpa [AffineSubspace.mem_mk', vsub_eq_sub, map_sub, LinearMap.mem_ker, sub_eq_zero]
    using h

end Halfspaces

/-- Every facet is the equality set of a defining inequality. -/
private theorem num_facets_le {d : ℕ} (hd : 0 < d) {J : Type*} [Fintype J]
    (f : J → S_mo_102935.Space d →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b) :
    (S_mo_102935.facets (halfspaces f b)).ncard ≤ Fintype.card J := by
  classical
  let P := halfspaces f b
  let face (i : J) : Set (S_mo_102935.Space d) := {x ∈ P | f i x = b}
  have hf : S_mo_102935.facets P ⊆ Set.range face := by
    intro F hF
    obtain ⟨hFn, hFe, hFd⟩ := hF
    have hne : F ≠ P := by
      rintro rfl
      rw [halfspaces_span f hb, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace, Fintype.card_fin] at hFd
      omega
    obtain ⟨i, hi⟩ := exposed_saturates f hFn hFe hne
    obtain ⟨x₀, hx₀⟩ := hFn
    have hnonzero : (f i).toLinearMap ≠ 0 := by
      intro hzero
      have hh := DFunLike.congr_fun hzero x₀
      change f i x₀ = 0 at hh
      linarith only [hh, hi x₀ hx₀, hb]
    have hlevel : affineSpan ℝ F ≤ AffineSubspace.mk' x₀ (f i).toLinearMap.ker :=
      affineSpan_le_level (f i) (fun x hx => (hi x hx).trans (hi x₀ hx₀).symm)
    have hspan : affineSpan ℝ F = AffineSubspace.mk' x₀ (f i).toLinearMap.ker := by
      refine AffineSubspace.ext_of_direction_eq
        (Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hlevel) ?_)
        ⟨x₀, subset_affineSpan ℝ F hx₀, AffineSubspace.self_mem_mk' _ _⟩
      rw [AffineSubspace.direction_mk', hFd]
      have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hnonzero
      rw [finrank_euclideanSpace, Fintype.card_fin] at hker
      omega
    refine ⟨i, Eq.symm (Subset.antisymm ?_ (fun x hx => ?_))⟩
    · exact fun x hx => ⟨hFe.subset hx, hi x hx⟩
    · obtain ⟨l, hl⟩ := hFe ⟨x₀, hx₀⟩
      have hx₀' := hl ▸ hx₀
      have heq (y : S_mo_102935.Space d) (hy : y ∈ F) : l y = l x₀ := by
        have hy' := hl ▸ hy
        exact (hy'.2 _ hx₀'.1).antisymm (hx₀'.2 _ hy'.1) |>.symm
      have hxs : x ∈ affineSpan ℝ F := by
        rw [hspan]
        simpa [AffineSubspace.mem_mk', vsub_eq_sub, map_sub, LinearMap.mem_ker, sub_eq_zero,
          hi x₀ hx₀] using hx.2
      rw [hl]
      exact ⟨hx.1, fun y hy => (hx₀'.2 y hy).trans_eq (value_on_affineSpan l heq hxs).symm⟩
  calc
    _ ≤ (Set.range face).ncard := Set.ncard_le_ncard hf (Set.finite_range face)
    _ ≤ Fintype.card J := by
      rw [← Set.image_univ]
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using (Set.ncard_image_le (f := face) (s := Set.univ))

private theorem weighted_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c ≤ 2) :
    2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have pair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      2 * (x ^ 2 * y ^ 2) ≤ (x * y) * (x ^ 2 + y ^ 2) := by
    nlinarith only [mul_nonneg (mul_nonneg hx hy) (sq_nonneg (x - y))]
  have angle (x y z : ℝ) (hx : 0 ≤ x) (hs : x + y + z ≤ 2) :
      x * (y + z) ≤ 1 := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hs), sq_nonneg (x - 1)]
  have h₁ := mul_le_mul_of_nonneg_left (angle a b c ha h) (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left (angle b c a hb (by linarith)) (sq_nonneg b)
  have h₃ := mul_le_mul_of_nonneg_left (angle c a b hc (by linarith)) (sq_nonneg c)
  nlinarith only [pair a b ha hb, pair b c hb hc, pair c a hc ha, h₁, h₂, h₃]

/-- Summing the weighted triangle inequality and applying Cauchy–Schwarz bounds the
sum of squared edge weights. -/
private theorem weighted_square_bound {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (hnonneg : ∀ i j, 0 ≤ w i j) (hsymm : ∀ i j, w i j = w j i)
    (htriangle : ∀ i j k, w i j + w j k + w k i ≤ 2) :
    (∑ i, ∑ j, w i j ^ 2) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
  let a (i j : ι) := w i j ^ 2
  let s (i : ι) := ∑ j, a i j
  let T (g : ι → ι → ι → ℝ) := ∑ i, ∑ j, ∑ k, g i j k
  have rot (g : ι → ι → ι → ℝ) : T (fun i j k => g j k i) = T g := by
    dsimp only [T]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have add (g h : ι → ι → ι → ℝ) :
      T (fun i j k => g i j k + h i j k) = T g + T h := by
    simp only [T, Finset.sum_add_distrib]
  have scale (g : ι → ι → ι → ℝ) : T (fun i j k => 2 * g i j k) = 2 * T g := by
    simp only [T, Finset.mul_sum]
  let g (i j k : ι) := a i j * a j k
  let h (i j _ : ι) := a i j
  have hg : T g = ∑ j, s j ^ 2 := by
    dsimp only [T, g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_two]
    simp only [s, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show a i j = a j i by simp only [a, hsymm i j], mul_comm]
  have hh : T h = (Fintype.card ι : ℝ) * ∑ i, s i := by
    simp only [T, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, s, Finset.mul_sum]
  have hsum : T (fun i j k => 2 * (g i j k + g j k i + g k i j))
      ≤ T (fun i j k => h i j k + h j k i + h k i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ =>
        weighted_triangle (hnonneg i j) (hnonneg j k) (hnonneg k i) (htriangle i j k)
  rw [scale, add, add, add, add, rot g, rot h,
    rot (fun i j k => g j k i), rot g, rot (fun i j k => h j k i), rot h, hg, hh] at hsum
  have hcs : (∑ i, s i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, s i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) s
  have hbound : 2 * (∑ i, s i ^ 2) ≤ (Fintype.card ι : ℝ) * ∑ i, s i := by
    linarith only [hsum]
  have hprod := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (_ : ℝ))
  have hs : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  change (∑ i, s i) ≤ _
  rcases hs.eq_or_lt with he | hp
  · rw [← he]
    positivity
  · exact (le_of_mul_le_mul_left (by nlinarith only [hprod, hcs]) hp :
      (∑ i, s i) ≤ (Fintype.card ι : ℝ) ^ 2 / 2)

private theorem abs_sum_le_two (a b c : ℝ)
    (h₁ : |a + b + c| ≤ 2) (h₂ : |a - b - c| ≤ 2)
    (h₃ : |b - c - a| ≤ 2) (h₄ : |c - a - b| ≤ 2) :
    |a| + |b| + |c| ≤ 2 := by
  rw [abs_le] at h₁ h₂ h₃ h₄
  rcases abs_choice a with ha | ha <;>
    rcases abs_choice b with hb | hb <;>
    rcases abs_choice c with hc | hc <;> rw [ha, hb, hc] <;> linarith

private abbrev Node := Fin 116
private abbrev MatrixSpace := EuclideanSpace ℝ (Node × Node)

private def symmetricMatrices : Submodule ℝ MatrixSpace where
  carrier := {x | (∀ i j, x (i, j) = x (j, i)) ∧ ∀ i, x (i, i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx₀⟩ ⟨hy, hy₀⟩
    exact ⟨fun i j => by simp [hx i j, hy i j], fun i => by simp [hx₀ i, hy₀ i]⟩
  smul_mem' := by
    rintro a x ⟨hx, hx₀⟩
    exact ⟨fun i j => by simp [hx i j], fun i => by simp [hx₀ i]⟩

private abbrev dimension := Module.finrank ℝ symmetricMatrices
private abbrev E := S_mo_102935.Space dimension

private noncomputable def coordinates : symmetricMatrices ≃ₗᵢ[ℝ] E :=
  (stdOrthonormalBasis ℝ _).repr

private noncomputable def entry (i j : Node) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj (i, j)).comp
    (symmetricMatrices.subtypeL.comp coordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem entry_symm (x : E) (i j : Node) : entry i j x = entry j i x :=
  (coordinates.symm x).property.1 i j

private theorem entry_diag (x : E) (i : Node) : entry i i x = 0 :=
  (coordinates.symm x).property.2 i

private theorem dist_sq_entries (x y : E) :
    dist x y ^ 2 = ∑ i, ∑ j, (entry i j x - entry i j y) ^ 2 := by
  rw [← coordinates.symm.isometry.dist_eq, Subtype.dist_eq,
    EuclideanSpace.dist_sq_eq, Fintype.sum_prod_type]
  simp only [Real.dist_eq, sq_abs]
  rfl

private abbrev Constraint := (Bool × (Node × Node)) ⊕ (Bool × (Node × Node × Node))

private noncomputable def functional : Constraint → E →L[ℝ] ℝ
  | .inl (s, i, j) => if s then entry i j else -entry i j
  | .inr (s, i, j, k) =>
    if i ≠ j ∧ j ≠ k ∧ k ≠ i then
      if s then entry i j + entry j k + entry k i else entry i j - entry j k - entry k i
    else 0

private noncomputable def P : Set E := halfspaces functional (1 / 2)

private theorem entry_bounds {x : E} (hx : x ∈ P) (i j : Node) :
    -(1 / 2 : ℝ) ≤ entry i j x ∧ entry i j x ≤ 1 / 2 := by
  have h₁ := hx (.inl (true, i, j))
  have h₂ := hx (.inl (false, i, j))
  exact ⟨by linarith only [show -(entry i j x) ≤ 1 / 2 from h₂], h₁⟩

private theorem triple_bounds {x : E} (hx : x ∈ P) {i j k : Node}
    (h : i ≠ j ∧ j ≠ k ∧ k ≠ i) :
    entry i j x + entry j k x + entry k i x ≤ 1 / 2 ∧
    entry i j x - entry j k x - entry k i x ≤ 1 / 2 := by
  have hp := hx (.inr (true, i, j, k))
  have hm := hx (.inr (false, i, j, k))
  change functional (.inr (true, i, j, k)) x ≤ 1 / 2 at hp
  change functional (.inr (false, i, j, k)) x ≤ 1 / 2 at hm
  rw [functional, if_pos h] at hp hm
  exact ⟨hp, hm⟩

private theorem abs_entry_diff {x y : E} (hx : x ∈ P) (hy : y ∈ P) (i j : Node) :
    |entry i j x - entry i j y| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith only [(entry_bounds hx i j).1, (entry_bounds hy i j).2],
    by linarith only [(entry_bounds hx i j).2, (entry_bounds hy i j).1]⟩

private theorem triangle_entry_diff {x y : E} (hx : x ∈ P) (hy : y ∈ P) (i j k : Node) :
    |entry i j x - entry i j y| + |entry j k x - entry j k y| +
      |entry k i x - entry k i y| ≤ 2 := by
  by_cases hij : i = j
  · subst j
    rw [entry_diag, entry_diag, sub_self, abs_zero, zero_add, entry_symm x k i, entry_symm y k i]
    linarith only [abs_entry_diff hx hy i k]
  by_cases hjk : j = k
  · subst k
    rw [entry_diag, entry_diag, sub_self, abs_zero, add_zero, entry_symm x j i, entry_symm y j i]
    linarith only [abs_entry_diff hx hy i j]
  by_cases hki : k = i
  · subst k
    rw [entry_diag, entry_diag, sub_self, abs_zero, add_zero, entry_symm x j i, entry_symm y j i]
    linarith only [abs_entry_diff hx hy i j]
  have hxij := entry_bounds hx i j
  have hxjk := entry_bounds hx j k
  have hxki := entry_bounds hx k i
  have hyij := entry_bounds hy i j
  have hyjk := entry_bounds hy j k
  have hyki := entry_bounds hy k i
  have hx₀ := triple_bounds hx ⟨hij, hjk, hki⟩
  have hx₁ := (triple_bounds hx ⟨hjk, hki, hij⟩).2
  have hx₂ := (triple_bounds hx ⟨hki, hij, hjk⟩).2
  have hy₀ := triple_bounds hy ⟨hij, hjk, hki⟩
  have hy₁ := (triple_bounds hy ⟨hjk, hki, hij⟩).2
  have hy₂ := (triple_bounds hy ⟨hki, hij, hjk⟩).2
  apply abs_sum_le_two <;> rw [abs_le] <;> constructor <;> linarith

private theorem dist_sq_le {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ^ 2 ≤ 6728 := by
  have h := weighted_square_bound (fun i j => |entry i j x - entry i j y|)
    (fun _ _ => abs_nonneg _)
    (fun i j => by rw [entry_symm x i j, entry_symm y i j])
    (triangle_entry_diff hx hy)
  rw [dist_sq_entries]
  norm_num [sq_abs] at h
  exact h

private theorem zero_mem_P : (0 : E) ∈ P := by
  intro i
  simp

private theorem P_compact : IsCompact P := by
  apply Metric.isCompact_of_isClosed_isBounded (halfspaces_closed functional _)
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨100, fun x hx => ?_⟩
  apply Metric.mem_closedBall.mpr
  have h := dist_sq_le hx zero_mem_P
  nlinarith only [h, dist_nonneg (x := x) (y := 0)]

private theorem card_formula {A : Type*} [Fintype A] :
    Fintype.card ((Bool × (A × A)) ⊕ (Bool × (A × A × A))) =
      2 * (Fintype.card A * Fintype.card A) +
        2 * (Fintype.card A * (Fintype.card A * Fintype.card A)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]

private theorem constraint_count : Fintype.card Constraint ≤ 3148704 := by
  rw [card_formula (A := Node), Fintype.card_fin]

private noncomputable def cutValue (A : Finset Node) (i j : Node) : ℝ :=
  if i = j then 0 else if (i ∈ A ↔ j ∈ A) then -(1 / 2) else 1 / 2

private noncomputable def cutMatrix (A : Finset Node) : symmetricMatrices := by
  refine ⟨WithLp.toLp 2 (fun p => cutValue A p.1 p.2), ?_, ?_⟩
  · intro i j
    change cutValue A i j = cutValue A j i
    by_cases h : i = j
    · subst j
      rfl
    · simp [cutValue, h, Ne.symm h, iff_comm]
  · intro i
    simp [cutValue]

private noncomputable def cut (A : Finset Node) : E := coordinates (cutMatrix A)

private theorem entry_cut (A : Finset Node) (i j : Node) :
    entry i j (cut A) = cutValue A i j := by
  change (↑(coordinates.symm (coordinates (cutMatrix A))) : MatrixSpace) (i, j) = _
  rw [coordinates.symm_apply_apply]
  rfl

private theorem dimension_pos : 0 < dimension := by
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨cutMatrix ∅, ?_⟩
  intro h
  have he : (0 : Node) ≠ 1 := by decide
  have hh : cutValue ∅ 0 1 = 0 :=
    congrArg (fun x : symmetricMatrices => x.val (0, 1)) h
  norm_num [cutValue, he] at hh

private theorem cut_mem (A : Finset Node) : cut A ∈ P := by
  intro p
  rcases p with ⟨b, i, j⟩ | ⟨b, i, j, k⟩
  · cases b
    · change -(entry i j (cut A)) ≤ 1 / 2
      rw [entry_cut]
      unfold cutValue
      split_ifs <;> norm_num
    · change entry i j (cut A) ≤ 1 / 2
      rw [entry_cut]
      unfold cutValue
      split_ifs <;> norm_num
  · change functional (.inr (b, i, j, k)) (cut A) ≤ 1 / 2
    by_cases h : i ≠ j ∧ j ≠ k ∧ k ≠ i
    · rw [functional, if_pos h]
      obtain ⟨hij, hjk, hki⟩ := h
      cases b
      · change entry i j (cut A) - entry j k (cut A) - entry k i (cut A) ≤ 1 / 2
        simp only [entry_cut, cutValue, if_neg hij, if_neg hjk, if_neg hki]
        by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;>
          norm_num [hi, hj, hk]
      · change entry i j (cut A) + entry j k (cut A) + entry k i (cut A) ≤ 1 / 2
        simp only [entry_cut, cutValue, if_neg hij, if_neg hjk, if_neg hki]
        by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;>
          norm_num [hi, hj, hk]
    · rw [functional, if_neg h, zero_apply]
      norm_num

private theorem cut_entry_diff (A B : Finset Node) (i j : Node) :
    (entry i j (cut A) - entry i j (cut B)) ^ 2 =
      if (i ∈ A ∆ B ↔ j ∈ A ∆ B) then 0 else 1 := by
  by_cases h : i = j
  · subst j
    simp [entry_diag]
  simp only [entry_cut, cutValue, if_neg h, Finset.mem_symmDiff]
  by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;>
    by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B <;> norm_num [hiA, hjA, hiB, hjB]

private theorem balanced_cut_distance (A B : Finset Node) (hA : A.card = 57) (hB : B.card = 57)
    (hAB : (A ∩ B).card = 28) : dist (cut A) (cut B) ^ 2 = 6728 := by
  let C := A ∆ B
  have hC : C.card = 58 := by
    change (A ∆ B).card = 58
    have hd : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
    have hl := Finset.card_sdiff_add_card_inter A B
    have hr := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hr
    omega
  have hCc : (Cᶜ).card = 58 := by simp [Finset.card_compl, hC]
  have sum_mem (D : Finset Node) :
      (∑ j : Node, if j ∈ D then (1 : ℝ) else 0) = D.card := by
    rw [Finset.sum_boole]
    have he : (Finset.univ.filter (· ∈ D)) = D := by ext j; simp
    rw [he]
  rw [dist_sq_entries]
  simp_rw [cut_entry_diff]
  calc
    _ = ∑ _ : Node, (58 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j : Node, if (i ∈ C ↔ j ∈ C) then (0 : ℝ) else 1) = 58
      by_cases hi : i ∈ C
      · have he (j : Node) : (if (i ∈ C ↔ j ∈ C) then (0 : ℝ) else 1) =
            if j ∈ Cᶜ then 1 else 0 := by
          by_cases hj : j ∈ C <;> simp [hi, hj]
        simp_rw [he]
        rw [sum_mem, hCc]
        norm_num
      · have he (j : Node) : (if (i ∈ C ↔ j ∈ C) then (0 : ℝ) else 1) =
            if j ∈ C then 1 else 0 := by
          by_cases hj : j ∈ C <;> simp [hi, hj]
        simp_rw [he]
        rw [sum_mem, hC]
        norm_num
    _ = _ := by norm_num

private theorem ediam_le_balanced_cut (A B : Finset Node) (hA : A.card = 57) (hB : B.card = 57)
    (hAB : (A ∩ B).card = 28) : Metric.ediam P ≤ edist (cut A) (cut B) := by
  apply Metric.ediam_le
  intro x hx y hy
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ dist_nonneg
  exact (dist_sq_le hx hy).trans_eq (balanced_cut_distance A B hA hB hAB).symm

private def layer (r : ℕ) : Finset (Finset Node) := Finset.univ.powersetCard r

private theorem layer_card (r : ℕ) : (layer r).card = Nat.choose 116 r := by
  simp [layer, Finset.card_powersetCard]

private theorem layer_mem {r : ℕ} {A : Finset Node} : A ∈ layer r ↔ A.card = r :=
  Finset.mem_powersetCard_univ

private local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private def incidence (A : Finset Node) (S : ↥(layer 28)) : ZMod 29 :=
  if S.val ⊆ A then 1 else 0

private theorem incidence_inner (A B : Finset Node) :
    (∑ S : ↥(layer 28), incidence A S * incidence B S) =
      ((A ∩ B).card.choose 28 : ZMod 29) := by
  classical
  have hmul (S : ↥(layer 28)) : incidence A S * incidence B S =
      if S.val ⊆ A ∩ B then 1 else 0 := by
    by_cases h₁ : S.val ⊆ A <;> by_cases h₂ : S.val ⊆ B <;>
      simp [incidence, Finset.subset_inter_iff, h₁, h₂]
  simp_rw [hmul]
  rw [Finset.sum_coe_sort (layer 28) (fun S : Finset Node =>
    if S ⊆ A ∩ B then (1 : ZMod 29) else 0), Finset.sum_boole]
  have eq_filter : (layer 28).filter (· ⊆ A ∩ B) = (A ∩ B).powersetCard 28 := by
    ext S
    simp [layer_mem, Finset.mem_powersetCard, and_comm]
  rw [eq_filter, Finset.card_powersetCard]

private theorem choose_cast_zero {n : ℕ} (hn : n < 57) (hn' : n ≠ 28) :
    (n.choose 28 : ZMod 29) = 0 := by
  have hlt : n % 29 < 28 := by omega
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := 28) (p := 29)
  have hc : Nat.choose (n % 29) 28 = 0 := Nat.choose_eq_zero_of_lt hlt
  apply (ZMod.natCast_eq_natCast_iff _ 0 29).2
  simpa [hc] using h

private theorem choose_cast_diagonal : (Nat.choose 57 28 : ZMod 29) = 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ 1 29).2
  simpa using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 57) (k := 28) (p := 29))

/-- The incidence vectors of a family avoiding intersection size 28 are independent over
the field of order 29. -/
private theorem avoiding_card {ι : Type*} [Fintype ι] (A : ι → Finset Node)
    (hA : ∀ i, (A i).card = 57) (hinj : Function.Injective A)
    (havoid : ∀ i j, i ≠ j → ((A i ∩ A j).card ≠ 28)) :
    Fintype.card ι ≤ Nat.choose 116 28 := by
  classical
  have hGram (i j : ι) : (∑ S : ↥(layer 28), incidence (A i) S * incidence (A j) S) =
      if i = j then 1 else 0 := by
    rw [incidence_inner]
    split_ifs with h
    · subst j
      simpa only [Finset.inter_self, hA i] using choose_cast_diagonal
    · have hle : (A i ∩ A j).card ≤ 57 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (hA i)
      have hlt : (A i ∩ A j).card < 57 := lt_of_le_of_ne hle fun hcard => by
        have h₁ : A i ∩ A j = A i :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left ((hA i).trans hcard.symm).le
        have h₂ : A i ∩ A j = A j :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((hA j).trans hcard.symm).le
        exact h (hinj (h₁.symm.trans h₂))
      exact choose_cast_zero hlt (havoid i j h)
  have hlin : LinearIndependent (ZMod 29) (fun i => incidence (A i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hex (S : ↥(layer 28)) :
        (∑ j, g j * incidence (A j) S) = 0 := by
      simpa [Finset.sum_apply] using congrFun hg S
    have hsum : (∑ j, g j * (∑ S : ↥(layer 28),
        incidence (A j) S * incidence (A i) S)) = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hex, zero_mul, Finset.sum_const_zero]
    simp only [hGram, mul_ite, mul_one, mul_zero] at hsum
    simpa using hsum
  simpa only [Module.finrank_pi, Fintype.card_coe, layer_card] using
    hlin.fintype_card_le_finrank

private theorem coloring_requires_many {m : ℕ} (color : ↥(layer 57) → Fin m)
    (havoid : ∀ A B, color A = color B → ((A.val ∩ B.val).card ≠ 28)) :
    Nat.choose 116 57 ≤ Nat.choose 116 28 * m := by
  classical
  have hcount (i : Fin m) : Fintype.card {A // color A = i} ≤ Nat.choose 116 28 := by
    apply avoiding_card (fun A : {A // color A = i} => A.val.val)
    · exact fun A => layer_mem.mp A.val.property
    · exact fun _ _ h => Subtype.ext (Subtype.ext h)
    · exact fun A B _ => havoid A.val B.val (A.property.trans B.property.symm)
  calc
    Nat.choose 116 57 = Fintype.card (↥(layer 57)) := by simp [layer_card]
    _ = ∑ i : Fin m, Fintype.card {A // color A = i} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv color).symm
    _ ≤ ∑ _ : Fin m, Nat.choose 116 28 := Finset.sum_le_sum fun i _ => hcount i
    _ = _ := by simp [Nat.mul_comm]

private theorem counts : 3148704 * Nat.choose 116 28 < Nat.choose 116 57 := by
  rw [Nat.choose_eq_factorial_div_factorial (n := 116) (k := 28) (by decide),
    Nat.choose_eq_factorial_div_factorial (n := 116) (k := 57) (by decide)]
  decide

end

end OMA.Mo102935
open OMA.Mo102935 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102935.main) := by
  intro h
  obtain ⟨vertices, hV⟩ := halfspaces_finite_hull functional P_compact
  have hP : convexHull ℝ (vertices : Set E) = P := hV
  have hspan : affineSpan ℝ P = ⊤ := halfspaces_span functional (by norm_num)
  let HasCover (Q : Set E) : Prop :=
    ∃ cover : Fin (S_mo_102935.facets Q).ncard → Set E,
      Q ⊆ ⋃ i, cover i ∧ ∀ i, Metric.ediam (cover i) < Metric.ediam Q
  have hc : HasCover (convexHull ℝ (vertices : Set E)) :=
    h dimension dimension_pos vertices (by rwa [hP])
  obtain ⟨cover, hcover, hdiam⟩ := (congrArg HasCover hP).mp hc
  have hchoose (A : ↥(layer 57)) : ∃ i, cut A.val ∈ cover i :=
    Set.mem_iUnion.mp (hcover (cut_mem A.val))
  choose color hcolor using hchoose
  have havoid (A B : ↥(layer 57)) (heq : color A = color B) :
      (A.val ∩ B.val).card ≠ 28 := by
    intro hinter
    have hd := ediam_le_balanced_cut A.val B.val (layer_mem.mp A.property)
      (layer_mem.mp B.property) hinter
    have hAB : edist (cut A.val) (cut B.val) ≤ Metric.ediam (cover (color A)) :=
      Metric.edist_le_ediam_of_mem (hcolor A) (heq ▸ hcolor B)
    exact (hdiam (color A)).not_ge (hd.trans hAB)
  have hfacets : (S_mo_102935.facets P).ncard ≤ 3148704 :=
    (num_facets_le dimension_pos functional (by norm_num)).trans constraint_count
  have hcount := coloring_requires_many color havoid
  exact counts.not_ge (hcount.trans (Nat.mul_le_mul_left _ hfacets))
