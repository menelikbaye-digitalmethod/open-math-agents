import OMAStatements.S_mo_446586

/-!
# Proof of MathOverflow 446586

Given a countable metric space `(X, d_X)` and a basepoint `o : X`, we construct a metric `d`
on `Y = X ⊕ {n : ℤ // n ≠ 0}` (identifying `o` with `0 ∈ ℤ` via `embedInt o`) extending `d_X`
on `X` and `|n - m|` on `ℤ` such that:
1. every cross-distance `d (inl x) (inr n)` (`x ≠ o, n ≠ 0`) avoids `range d_X ∪ ℕ`, and
2. the cross-distance map on `{x // x ≠ o} × {n : ℤ // n ≠ 0}` is injective.

## Method
We represent extending pseudometrics by their normalized cross-distance function
`g : CP X o →ᵇ ℝ`, where `d(x, n) = (d_X(x, o) + |n|) * g(x, n)`. The valid extending
pseudometrics form a nonempty closed subset `ValidSet o` of the complete metric space
`CP X o →ᵇ ℝ`, hence a Baire space. For each pair `p = (x₀, n₀)` and each forbidden value `r`,
and for each distinct pair `p₁ ≠ p₂`, the avoiding sets are open and dense: given any valid
metric `g` and `δ > 0`, we first form a convex combination `h = (1 - α) • g + α • g₀` with the
glued metric `g₀ ≡ 1`, then shorten the single cross-distance at `p₀` by a small `ε > 0` via
the shortest-path metric `min (H a b) (min (H a u + (H u v - ε) + H v b) (H a v + (H u v - ε) + H u b))`.
Baire's theorem yields a point in the countable intersection, which automatically satisfies
`d(x, n) > 0` (since `0 ∈ ℕ` is avoided) and therefore defines a genuine `MetricSpace`.
-/

namespace MO446586Proof

open OMA.S_mo_446586
open scoped Classical

universe u

abbrev NonzeroInt := {n : ℤ // n ≠ 0}
abbrev Y (X : Type u) := X ⊕ NonzeroInt
abbrev CrossPair (X : Type u) (o : X) := {x : X // x ≠ o} × NonzeroInt

/-- Discrete wrapper around `CrossPair X o` for `BoundedContinuousFunction`. -/
structure CP (X : Type u) (o : X) where
  val : CrossPair X o

instance {X : Type u} {o : X} : TopologicalSpace (CP X o) := ⊥

instance {X : Type u} {o : X} : DiscreteTopology (CP X o) := ⟨rfl⟩

section FixedSpace

variable {X : Type u} [MetricSpace X] (o : X)

/-- Scale factor `d_X(x, o) + |n|` for normalizing cross-distances. -/
noncomputable def scale (p : CrossPair X o) : ℝ :=
  dist p.1.val o + |(p.2.val : ℝ)|

theorem one_le_abs_nonzeroInt (n : NonzeroInt) : (1 : ℝ) ≤ |(n.val : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |n.val| := Int.one_le_abs n.property
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|n.val| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

theorem dist_pos_of_ne {x : X} (hx : x ≠ o) : 0 < dist x o :=
  dist_pos.mpr hx

theorem one_lt_scale (p : CrossPair X o) : (1 : ℝ) < scale o p := by
  unfold scale
  linarith [dist_pos_of_ne o p.1.property, one_le_abs_nonzeroInt p.2]

theorem scale_pos (p : CrossPair X o) : 0 < scale o p := by
  linarith [one_lt_scale o p]

/-- Candidate distance function on `Y X` determined by cross-distances `f`. -/
noncomputable def extDist (f : CrossPair X o → ℝ) : Y X → Y X → ℝ
  | Sum.inl x, Sum.inl y => dist x y
  | Sum.inr n, Sum.inr m => |(n.val : ℝ) - (m.val : ℝ)|
  | Sum.inl x, Sum.inr n => if h : x = o then |(n.val : ℝ)| else f (⟨x, h⟩, n)
  | Sum.inr n, Sum.inl x => if h : x = o then |(n.val : ℝ)| else f (⟨x, h⟩, n)

theorem extDist_inl_inl (f : CrossPair X o → ℝ) (x y : X) :
    extDist o f (Sum.inl x) (Sum.inl y) = dist x y := rfl

theorem extDist_inr_inr (f : CrossPair X o → ℝ) (n m : NonzeroInt) :
    extDist o f (Sum.inr n) (Sum.inr m) = |(n.val : ℝ) - (m.val : ℝ)| := rfl

theorem extDist_inl_inr_ne (f : CrossPair X o → ℝ) {x : X} (hx : x ≠ o) (n : NonzeroInt) :
    extDist o f (Sum.inl x) (Sum.inr n) = f (⟨x, hx⟩, n) := by
  simp [extDist, hx]

theorem extDist_inr_inl_ne (f : CrossPair X o → ℝ) {x : X} (hx : x ≠ o) (n : NonzeroInt) :
    extDist o f (Sum.inr n) (Sum.inl x) = f (⟨x, hx⟩, n) := by
  simp [extDist, hx]

theorem extDist_embedInt (f : CrossPair X o → ℝ) (n m : ℤ) :
    extDist o f (embedInt o n) (embedInt o m) = |(n : ℝ) - (m : ℝ)| := by
  by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [embedInt, extDist, hn, hm]

theorem extDist_self (f : CrossPair X o → ℝ) (a : Y X) : extDist o f a a = 0 := by
  cases a <;> simp [extDist]

theorem extDist_comm (f : CrossPair X o → ℝ) (a b : Y X) : extDist o f a b = extDist o f b a := by
  cases a <;> cases b <;> simp [extDist, dist_comm, abs_sub_comm]

/-- `f` defines an extending pseudometric on `Y X`. -/
def IsValid (f : CrossPair X o → ℝ) : Prop :=
  ∀ a b c : Y X, extDist o f a c ≤ extDist o f a b + extDist o f b c

theorem extDist_nonneg {f : CrossPair X o → ℝ} (hf : IsValid o f) (a b : Y X) :
    0 ≤ extDist o f a b := by
  have h1 := hf a b a
  rw [extDist_self, extDist_comm o f b a] at h1
  linarith

theorem valid_nonneg {f : CrossPair X o → ℝ} (hf : IsValid o f) (p : CrossPair X o) :
    0 ≤ f p := by
  have h := extDist_nonneg o hf (Sum.inl p.1.val) (Sum.inr p.2)
  rwa [extDist_inl_inr_ne o f p.1.property p.2] at h

theorem valid_le_scale {f : CrossPair X o → ℝ} (hf : IsValid o f) (p : CrossPair X o) :
    f p ≤ scale o p := by
  have h := hf (Sum.inl p.1.val) (Sum.inl o) (Sum.inr p.2)
  rw [extDist_inl_inr_ne o f p.1.property p.2, extDist_inl_inl] at h
  simpa [extDist, scale] using h

/-- Convert a normalized bounded function `g : CP X o →ᵇ ℝ` to cross-distances. -/
noncomputable def unnorm (g : BoundedContinuousFunction (CP X o) ℝ) : CrossPair X o → ℝ :=
  fun p => scale o p * g ⟨p⟩

/-- The set of normalized extending pseudometrics on `Y X`. -/
def ValidSet : Set (BoundedContinuousFunction (CP X o) ℝ) :=
  {g | IsValid o (unnorm o g)}

theorem continuous_extDist (a b : Y X) :
    Continuous (fun g : BoundedContinuousFunction (CP X o) ℝ => extDist o (unnorm o g) a b) := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact continuous_const
    | inr n =>
      by_cases hx : x = o
      · subst x
        simpa [extDist] using
          (continuous_const : Continuous fun _ : BoundedContinuousFunction (CP X o) ℝ => |(n.val : ℝ)|)
      · have heq : (fun g : BoundedContinuousFunction (CP X o) ℝ => extDist o (unnorm o g) (Sum.inl x) (Sum.inr n)) =
            (fun g => scale o (⟨x, hx⟩, n) * g (CP.mk (⟨x, hx⟩, n))) := by
          funext g; simp [extDist, hx, unnorm]
        rw [heq]
        exact continuous_const.mul
          ((continuous_apply (CP.mk (⟨x, hx⟩, n))).comp BoundedContinuousFunction.continuous_coe)
  | inr n =>
    cases b with
    | inl x =>
      by_cases hx : x = o
      · subst x
        simpa [extDist] using
          (continuous_const : Continuous fun _ : BoundedContinuousFunction (CP X o) ℝ => |(n.val : ℝ)|)
      · have heq : (fun g : BoundedContinuousFunction (CP X o) ℝ => extDist o (unnorm o g) (Sum.inr n) (Sum.inl x)) =
            (fun g => scale o (⟨x, hx⟩, n) * g (CP.mk (⟨x, hx⟩, n))) := by
          funext g; simp [extDist, hx, unnorm]
        rw [heq]
        exact continuous_const.mul
          ((continuous_apply (CP.mk (⟨x, hx⟩, n))).comp BoundedContinuousFunction.continuous_coe)
    | inr m => exact continuous_const

theorem isClosed_ValidSet : IsClosed (ValidSet o) := by
  have heq : ValidSet o =
      ⋂ a : Y X, ⋂ b : Y X, ⋂ c : Y X,
        {g : BoundedContinuousFunction (CP X o) ℝ |
          extDist o (unnorm o g) a c ≤ extDist o (unnorm o g) a b + extDist o (unnorm o g) b c} := by
    ext g; simp [ValidSet, IsValid]
  rw [heq]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
    isClosed_le (continuous_extDist o a c) ((continuous_extDist o a b).add (continuous_extDist o b c))

/-- The glued metric `d₀(x, n) = d_X(x, o) + |n|`, represented by the constant function `1`. -/
noncomputable def g0 : BoundedContinuousFunction (CP X o) ℝ :=
  BoundedContinuousFunction.const (CP X o) (1 : ℝ)

theorem extDist_g0_inl_inr (x : X) (n : NonzeroInt) :
    extDist o (unnorm o (g0 o)) (Sum.inl x) (Sum.inr n) = dist x o + |(n.val : ℝ)| := by
  by_cases hx : x = o
  · subst hx; simp [extDist]
  · simp [extDist, hx, unnorm, g0, scale]

theorem extDist_g0_inr_inl (n : NonzeroInt) (x : X) :
    extDist o (unnorm o (g0 o)) (Sum.inr n) (Sum.inl x) = dist x o + |(n.val : ℝ)| := by
  rw [extDist_comm, extDist_g0_inl_inr]

theorem g0_mem_ValidSet : g0 o ∈ ValidSet o := by
  intro a b c
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      cases c with
      | inl z => exact dist_triangle x y z
      | inr m =>
        rw [extDist_g0_inl_inr, extDist_inl_inl, extDist_g0_inl_inr]
        linarith [dist_triangle x y o]
    | inr n =>
      cases c with
      | inl z =>
        rw [extDist_inl_inl, extDist_g0_inl_inr, extDist_g0_inr_inl]
        have hn : (0 : ℝ) ≤ |(n.val : ℝ)| := abs_nonneg _
        linarith [dist_triangle x o z, dist_comm o z]
      | inr m =>
        rw [extDist_g0_inl_inr, extDist_g0_inl_inr, extDist_inr_inr]
        have hsub := abs_sub_le (m.val : ℝ) (n.val : ℝ) 0
        rw [abs_sub_comm (m.val : ℝ) (n.val : ℝ), sub_zero, sub_zero] at hsub
        linarith
  | inr n =>
    cases b with
    | inl y =>
      cases c with
      | inl z =>
        rw [extDist_g0_inr_inl, extDist_g0_inr_inl, extDist_inl_inl]
        linarith [dist_triangle z y o, dist_comm y z]
      | inr m =>
        rw [extDist_inr_inr, extDist_g0_inr_inl, extDist_g0_inl_inr]
        have hy : 0 ≤ dist y o := dist_nonneg
        have habs : |(n.val : ℝ) - (m.val : ℝ)| ≤ |(n.val : ℝ)| + |(m.val : ℝ)| := by
          simpa using abs_sub_le (n.val : ℝ) 0 (m.val : ℝ)
        linarith
    | inr k =>
      cases c with
      | inl z =>
        rw [extDist_g0_inr_inl, extDist_inr_inr, extDist_g0_inr_inl]
        have habs : |(n.val : ℝ)| ≤ |(n.val : ℝ) - (k.val : ℝ)| + |(k.val : ℝ)| := by
          simpa using abs_sub_le (n.val : ℝ) (k.val : ℝ) 0
        linarith
      | inr m =>
        rw [extDist_inr_inr, extDist_inr_inr, extDist_inr_inr]
        exact abs_sub_le (n.val : ℝ) (k.val : ℝ) (m.val : ℝ)

/-- Convex interpolation `h = (1 - α) • g + α • g₀`. -/
noncomputable def interp (α : ℝ) (g : BoundedContinuousFunction (CP X o) ℝ) :
    BoundedContinuousFunction (CP X o) ℝ :=
  (1 - α) • g + α • g0 o

theorem extDist_interp (α : ℝ) (g : BoundedContinuousFunction (CP X o) ℝ) (a b : Y X) :
    extDist o (unnorm o (interp o α g)) a b =
      (1 - α) * extDist o (unnorm o g) a b + α * extDist o (unnorm o (g0 o)) a b := by
  cases a with
  | inl x =>
    cases b with
    | inl y => simp [extDist]; ring
    | inr n =>
      by_cases hx : x = o
      · subst hx; simp [extDist]; ring
      · simp [extDist, hx, unnorm, interp, g0, scale]; ring
  | inr n =>
    cases b with
    | inl x =>
      by_cases hx : x = o
      · subst hx; simp [extDist]; ring
      · simp [extDist, hx, unnorm, interp, g0, scale]; ring
    | inr m => simp [extDist]; ring

theorem interp_mem_ValidSet {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {g : BoundedContinuousFunction (CP X o) ℝ} (hg : g ∈ ValidSet o) :
    interp o α g ∈ ValidSet o := by
  intro a b c
  rw [extDist_interp, extDist_interp, extDist_interp]
  have h1 := hg a b c
  have h2 := g0_mem_ValidSet o a b c
  nlinarith

theorem dist_interp_le {α : ℝ} (hα0 : 0 ≤ α)
    {g : BoundedContinuousFunction (CP X o) ℝ} (hg : g ∈ ValidSet o) :
    dist (interp o α g) g ≤ α := by
  rw [BoundedContinuousFunction.dist_le hα0]
  intro ⟨p⟩
  rw [Real.dist_eq]
  have hval : (interp o α g) ⟨p⟩ - g ⟨p⟩ = α * (1 - g ⟨p⟩) := by
    simp [interp, g0]; ring
  rw [hval, abs_mul, abs_of_nonneg hα0]
  have hpos := scale_pos o p
  have h0 : 0 ≤ g ⟨p⟩ := by
    have := valid_nonneg o hg p
    unfold unnorm at this
    nlinarith
  have h1 : g ⟨p⟩ ≤ 1 := by
    have := valid_le_scale o hg p
    unfold unnorm at this
    nlinarith
  have habs : |1 - g ⟨p⟩| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

/-- Shortest-path shortcut metric obtained by replacing `H u v` by `c`. -/
def shortcut (H : Y X → Y X → ℝ) (u v : Y X) (c : ℝ) (a b : Y X) : ℝ :=
  min (H a b) (min (H a u + c + H v b) (H a v + c + H u b))

omit [MetricSpace X] in
theorem shortcut_triangle {H : Y X → Y X → ℝ}
    (hnonneg : ∀ a b, 0 ≤ H a b)
    (htri : ∀ a b c, H a c ≤ H a b + H b c)
    {u v : Y X} {c : ℝ} (hc : 0 ≤ c) (a b z : Y X) :
    shortcut H u v c a z ≤ shortcut H u v c a b + shortcut H u v c b z := by
  unfold shortcut
  have h_ab_1 := htri a b z
  have h_ab_2 := htri a b u
  have h_ab_3 := htri a b v
  have h_bz_1 := htri u b z
  have h_bz_2 := htri v b z
  have h_az_u := htri a u z
  have h_az_v := htri a v z
  have hbu := hnonneg b u
  have hbv := hnonneg b v
  have hub := hnonneg u b
  have hvb := hnonneg v b
  rcases min_cases (H a b) (min (H a u + c + H v b) (H a v + c + H u b)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
    rcases min_cases (H b z) (min (H b u + c + H v z) (H b v + c + H u z)) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h2]; exact le_trans (min_le_left _ _) h_ab_1
    · rw [h2]
      rcases min_cases (H b u + c + H v z) (H b v + c + H u z) with ⟨h3, _⟩ | ⟨h3, _⟩
      · rw [h3]
        exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
      · rw [h3]
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
  · rw [h1]
    rcases min_cases (H a u + c + H v b) (H a v + c + H u b) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h2]
      rcases min_cases (H b z) (min (H b u + c + H v z) (H b v + c + H u z)) with ⟨h3, _⟩ | ⟨h3, _⟩
      · rw [h3]
        exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
      · rw [h3]
        rcases min_cases (H b u + c + H v z) (H b v + c + H u z) with ⟨h4, _⟩ | ⟨h4, _⟩
        · rw [h4]
          exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
        · rw [h4]
          exact le_trans (min_le_left _ _) (by linarith)
    · rw [h2]
      rcases min_cases (H b z) (min (H b u + c + H v z) (H b v + c + H u z)) with ⟨h3, _⟩ | ⟨h3, _⟩
      · rw [h3]
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
      · rw [h3]
        rcases min_cases (H b u + c + H v z) (H b v + c + H u z) with ⟨h4, _⟩ | ⟨h4, _⟩
        · rw [h4]
          exact le_trans (min_le_left _ _) (by linarith)
        · rw [h4]
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))

/-- Core density perturbation: given `g ∈ ValidSet o`, `0 < α < 1`, `p₀ = (x₀, n₀)`, and
`0 < ε ≤ 2 * α * min (dist x₀ o) |n₀|`, constructs `g' ∈ ValidSet o` within `α + ε` of `g`
that shortens the cross-distance at `p₀` to `H(p₀) - ε` while keeping every distinct pair `p₁ ≠ p₀`
that had `H(p₁) = H(p₀)` strictly above `H(p₀) - ε`. -/
theorem exists_shortened {g : BoundedContinuousFunction (CP X o) ℝ} (hg : g ∈ ValidSet o)
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p0 : CrossPair X o)
    (hε0 : 0 < ε) (hε_le : ε ≤ 2 * α * min (dist p0.1.val o) |(p0.2.val : ℝ)|) :
    ∃ g' ∈ ValidSet o,
      dist g' g ≤ α + ε ∧
      unnorm o g' p0 = unnorm o (interp o α g) p0 - ε ∧
      ∀ p1 : CrossPair X o, p1 ≠ p0 →
        unnorm o (interp o α g) p1 = unnorm o (interp o α g) p0 →
        unnorm o g' p0 < unnorm o g' p1 := by
  set h := interp o α g
  have hh : h ∈ ValidSet o := interp_mem_ValidSet o (le_of_lt hα0) (le_of_lt hα1) hg
  set H := extDist o (unnorm o h)
  have hH_interp : ∀ a b, H a b =
      (1 - α) * extDist o (unnorm o g) a b + α * extDist o (unnorm o (g0 o)) a b :=
    extDist_interp o α g
  have hH_tri : ∀ a b z, H a z ≤ H a b + H b z := hh
  set u : Y X := Sum.inl p0.1.val
  set v : Y X := Sum.inr p0.2
  have hHuv : H u v = unnorm o h p0 := extDist_inl_inr_ne o (unnorm o h) p0.1.property p0.2
  have hH_nonneg : ∀ a b, 0 ≤ H a b := extDist_nonneg o hh
  have hH_comm : ∀ a b, H a b = H b a := extDist_comm o (unnorm o h)
  have hG_nonneg : ∀ a b, 0 ≤ extDist o (unnorm o g) a b := extDist_nonneg o hg
  have hHuv_lb : ε ≤ H u v := by
    have h1 : H u v = (1 - α) * extDist o (unnorm o g) u v + α * (dist p0.1.val o + |(p0.2.val : ℝ)|) := by
      rw [hH_interp, extDist_g0_inl_inr]
    have hmin1 : min (dist p0.1.val o) |(p0.2.val : ℝ)| ≤ dist p0.1.val o := min_le_left _ _
    have hmin2 : min (dist p0.1.val o) |(p0.2.val : ℝ)| ≤ |(p0.2.val : ℝ)| := min_le_right _ _
    have hguv : 0 ≤ extDist o (unnorm o g) u v := hG_nonneg u v
    nlinarith
  set c := H u v - ε
  have hc0 : 0 ≤ c := by linarith
  set D := shortcut H u v c
  -- Step 1: bounds H a b - ε ≤ D a b ≤ H a b
  have hD_le : ∀ a b, D a b ≤ H a b := fun a b => min_le_left _ _
  have hD_ge : ∀ a b, H a b - ε ≤ D a b := by
    intro a b
    unfold D shortcut
    refine le_min (by linarith) (le_min ?_ ?_)
    · have h1 := hH_tri a u b
      have h2 := hH_tri u v b
      linarith
    · have h1 := hH_tri a v b
      have h2 := hH_tri v u b
      rw [hH_comm v u] at h2
      linarith
  -- Step 2: D agrees with dist on X
  have hD_inl_inl : ∀ x y : X, D (Sum.inl x) (Sum.inl y) = dist x y := by
    intro x y
    apply le_antisymm
    · exact hD_le (Sum.inl x) (Sum.inl y)
    · unfold D shortcut
      refine le_min le_rfl (le_min ?_ ?_)
      · have htri_g : dist x y ≤ extDist o (unnorm o g) (Sum.inl x) u +
            extDist o (unnorm o g) u v + extDist o (unnorm o g) v (Sum.inl y) :=
          le_trans (hg (Sum.inl x) u (Sum.inl y)) (by linarith [hg u v (Sum.inl y)])
        have htri_g0 : dist x y + 2 * |(p0.2.val : ℝ)| ≤
            extDist o (unnorm o (g0 o)) (Sum.inl x) u +
            extDist o (unnorm o (g0 o)) u v +
            extDist o (unnorm o (g0 o)) v (Sum.inl y) := by
          rw [extDist_inl_inl, extDist_g0_inl_inr, extDist_g0_inr_inl]
          have htx := dist_triangle x p0.1.val o
          have hty := dist_triangle x o y
          rw [dist_comm o y] at hty
          linarith
        have hsum : H (Sum.inl x) u + H u v + H v (Sum.inl y) =
            (1 - α) * (extDist o (unnorm o g) (Sum.inl x) u + extDist o (unnorm o g) u v +
              extDist o (unnorm o g) v (Sum.inl y)) +
            α * (extDist o (unnorm o (g0 o)) (Sum.inl x) u + extDist o (unnorm o (g0 o)) u v +
              extDist o (unnorm o (g0 o)) v (Sum.inl y)) := by
          rw [hH_interp, hH_interp, hH_interp]; ring
        have hmin2 : min (dist p0.1.val o) |(p0.2.val : ℝ)| ≤ |(p0.2.val : ℝ)| := min_le_right _ _
        nlinarith
      · have htri_g : dist x y ≤ extDist o (unnorm o g) (Sum.inl x) v +
            extDist o (unnorm o g) v u + extDist o (unnorm o g) u (Sum.inl y) :=
          le_trans (hg (Sum.inl x) v (Sum.inl y)) (by linarith [hg v u (Sum.inl y)])
        rw [extDist_comm o (unnorm o g) v u] at htri_g
        have htri_g0 : dist x y + 2 * |(p0.2.val : ℝ)| ≤
            extDist o (unnorm o (g0 o)) (Sum.inl x) v +
            extDist o (unnorm o (g0 o)) u v +
            extDist o (unnorm o (g0 o)) u (Sum.inl y) := by
          rw [extDist_g0_inl_inr, extDist_g0_inl_inr, extDist_inl_inl]
          have htx := dist_triangle x o p0.1.val
          have hty := dist_triangle x p0.1.val y
          rw [dist_comm o p0.1.val] at htx
          linarith
        have hsum : H (Sum.inl x) v + H u v + H u (Sum.inl y) =
            (1 - α) * (extDist o (unnorm o g) (Sum.inl x) v + extDist o (unnorm o g) u v +
              extDist o (unnorm o g) u (Sum.inl y)) +
            α * (extDist o (unnorm o (g0 o)) (Sum.inl x) v + extDist o (unnorm o (g0 o)) u v +
              extDist o (unnorm o (g0 o)) u (Sum.inl y)) := by
          rw [hH_interp, hH_interp, hH_interp]; ring
        have hmin2 : min (dist p0.1.val o) |(p0.2.val : ℝ)| ≤ |(p0.2.val : ℝ)| := min_le_right _ _
        nlinarith
  -- Step 3: D agrees with |n - m| on embedInt
  have hD_embedInt : ∀ n m : ℤ, D (embedInt o n) (embedInt o m) = |(n : ℝ) - (m : ℝ)| := by
    intro n m
    have hHnm : H (embedInt o n) (embedInt o m) = |(n : ℝ) - (m : ℝ)| :=
      extDist_embedInt o (unnorm o h) n m
    apply le_antisymm
    · rw [← hHnm]; exact hD_le _ _
    · unfold D shortcut
      refine le_min (le_of_eq hHnm.symm) (le_min ?_ ?_)
      · have htri_g : |(n : ℝ) - (m : ℝ)| ≤ extDist o (unnorm o g) (embedInt o n) u +
            extDist o (unnorm o g) u v + extDist o (unnorm o g) v (embedInt o m) := by
          rw [← extDist_embedInt o (unnorm o g) n m]
          exact le_trans (hg (embedInt o n) u (embedInt o m)) (by linarith [hg u v (embedInt o m)])
        have hg0_nu : extDist o (unnorm o (g0 o)) (embedInt o n) u = dist p0.1.val o + |(n : ℝ)| := by
          by_cases hn : n = 0
          · subst hn; simp [embedInt, u, extDist, dist_comm]
          · simp [embedInt, hn, u, extDist_g0_inr_inl]
        have hg0_vm : extDist o (unnorm o (g0 o)) v (embedInt o m) = |(p0.2.val : ℝ) - (m : ℝ)| := by
          have hv : v = embedInt o p0.2.val := by simp [embedInt, p0.2.property, v]
          rw [hv]; exact extDist_embedInt o (unnorm o (g0 o)) p0.2.val m
        have htri_g0 : |(n : ℝ) - (m : ℝ)| + 2 * dist p0.1.val o ≤
            extDist o (unnorm o (g0 o)) (embedInt o n) u +
            extDist o (unnorm o (g0 o)) u v +
            extDist o (unnorm o (g0 o)) v (embedInt o m) := by
          rw [hg0_nu, extDist_g0_inl_inr, hg0_vm]
          have h1 := abs_sub_le (m : ℝ) (p0.2.val : ℝ) 0
          rw [abs_sub_comm (m : ℝ) (p0.2.val : ℝ), sub_zero, sub_zero] at h1
          have h2 : |(n : ℝ) - (m : ℝ)| ≤ |(n : ℝ)| + |(m : ℝ)| := by
            simpa using abs_sub_le (n : ℝ) 0 (m : ℝ)
          linarith
        have hsum : H (embedInt o n) u + H u v + H v (embedInt o m) =
            (1 - α) * (extDist o (unnorm o g) (embedInt o n) u + extDist o (unnorm o g) u v +
              extDist o (unnorm o g) v (embedInt o m)) +
            α * (extDist o (unnorm o (g0 o)) (embedInt o n) u + extDist o (unnorm o (g0 o)) u v +
              extDist o (unnorm o (g0 o)) v (embedInt o m)) := by
          rw [hH_interp, hH_interp, hH_interp]; ring
        have hmin1 : min (dist p0.1.val o) |(p0.2.val : ℝ)| ≤ dist p0.1.val o := min_le_left _ _
        nlinarith
      · have htri_g : |(n : ℝ) - (m : ℝ)| ≤ extDist o (unnorm o g) (embedInt o n) v +
            extDist o (unnorm o g) u v + extDist o (unnorm o g) u (embedInt o m) := by
          rw [← extDist_embedInt o (unnorm o g) n m]
          have h1 := hg (embedInt o n) v (embedInt o m)
          have h2 := hg v u (embedInt o m)
          rw [extDist_comm o (unnorm o g) v u] at h2
          linarith
        have hg0_nv : extDist o (unnorm o (g0 o)) (embedInt o n) v = |(n : ℝ) - (p0.2.val : ℝ)| := by
          have hv : v = embedInt o p0.2.val := by simp [embedInt, p0.2.property, v]
          rw [hv]; exact extDist_embedInt o (unnorm o (g0 o)) n p0.2.val
        have hg0_um : extDist o (unnorm o (g0 o)) u (embedInt o m) = dist p0.1.val o + |(m : ℝ)| := by
          by_cases hm : m = 0
          · subst hm; simp [embedInt, u, extDist]
          · simp [embedInt, hm, u, extDist_g0_inl_inr]
        have htri_g0 : |(n : ℝ) - (m : ℝ)| + 2 * dist p0.1.val o ≤
            extDist o (unnorm o (g0 o)) (embedInt o n) v +
            extDist o (unnorm o (g0 o)) u v +
            extDist o (unnorm o (g0 o)) u (embedInt o m) := by
          rw [hg0_nv, extDist_g0_inl_inr, hg0_um]
          have h1 : |(n : ℝ)| ≤ |(n : ℝ) - (p0.2.val : ℝ)| + |(p0.2.val : ℝ)| := by
            simpa using abs_sub_le (n : ℝ) (p0.2.val : ℝ) 0
          have h2 : |(n : ℝ) - (m : ℝ)| ≤ |(n : ℝ)| + |(m : ℝ)| := by
            simpa using abs_sub_le (n : ℝ) 0 (m : ℝ)
          linarith
        have hsum : H (embedInt o n) v + H u v + H u (embedInt o m) =
            (1 - α) * (extDist o (unnorm o g) (embedInt o n) v + extDist o (unnorm o g) u v +
              extDist o (unnorm o g) u (embedInt o m)) +
            α * (extDist o (unnorm o (g0 o)) (embedInt o n) v + extDist o (unnorm o (g0 o)) u v +
              extDist o (unnorm o (g0 o)) u (embedInt o m)) := by
          rw [hH_interp, hH_interp, hH_interp]; ring
        have hmin1 : min (dist p0.1.val o) |(p0.2.val : ℝ)| ≤ dist p0.1.val o := min_le_left _ _
        nlinarith
  -- Step 4: D is symmetric and nonnegative
  have hD_comm : ∀ a b, D a b = D b a := by
    intro a b
    unfold D shortcut
    rw [hH_comm a b, hH_comm a u, hH_comm v b, hH_comm a v, hH_comm u b, min_comm (H u a + c + H b v)]
    congr 1; congr 1 <;> ring
  have hD_nonneg : ∀ a b, 0 ≤ D a b := by
    intro a b
    unfold D shortcut
    exact le_min (hH_nonneg a b) (le_min (by linarith [hH_nonneg a u, hH_nonneg v b])
      (by linarith [hH_nonneg a v, hH_nonneg u b]))
  -- Step 5: Package D as g' ∈ BoundedContinuousFunction (CP X o) ℝ
  let f' : CrossPair X o → ℝ := fun p => D (Sum.inl p.1.val) (Sum.inr p.2)
  have hf'_bounds : ∀ p : CrossPair X o, 0 ≤ f' p / scale o p ∧ f' p / scale o p ≤ 1 := by
    intro p
    have hsp := scale_pos o p
    constructor
    · exact div_nonneg (hD_nonneg _ _) (le_of_lt hsp)
    · rw [div_le_one hsp]
      calc f' p ≤ H (Sum.inl p.1.val) (Sum.inr p.2) := hD_le _ _
        _ = unnorm o h p := extDist_inl_inr_ne o (unnorm o h) p.1.property p.2
        _ ≤ scale o p := valid_le_scale o hh p
  let g' : BoundedContinuousFunction (CP X o) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun q => f' q.val / scale o q.val, continuous_of_discreteTopology⟩ 1 (by
        intro q1 q2
        rw [Real.dist_eq, abs_le]
        dsimp
        have b1 := hf'_bounds q1.val
        have b2 := hf'_bounds q2.val
        constructor <;> linarith)
  have hunnorm_g' : ∀ p, unnorm o g' p = f' p := by
    intro p
    unfold unnorm
    change scale o p * (f' p / scale o p) = f' p
    exact mul_div_cancel₀ _ (ne_of_gt (scale_pos o p))
  have hext_eq_D : ∀ a b, extDist o (unnorm o g') a b = D a b := by
    intro a b
    cases a with
    | inl x =>
      cases b with
      | inl y => rw [extDist_inl_inl, hD_inl_inl]
      | inr n =>
        by_cases hx : x = o
        · subst x
          have h0n := hD_embedInt 0 n.val
          simp [embedInt, n.property, extDist] at h0n ⊢
          exact h0n.symm
        · rw [extDist_inl_inr_ne o (unnorm o g') hx n, hunnorm_g']
    | inr n =>
      cases b with
      | inl x =>
        rw [extDist_comm, hD_comm]
        by_cases hx : x = o
        · subst x
          have h0n := hD_embedInt 0 n.val
          simp [embedInt, n.property, extDist] at h0n ⊢
          exact h0n.symm
        · rw [extDist_inl_inr_ne o (unnorm o g') hx n, hunnorm_g']
      | inr m =>
        have hnm := hD_embedInt n.val m.val
        simp [embedInt, n.property, m.property, extDist] at hnm ⊢
        exact hnm.symm
  have hg'_valid : g' ∈ ValidSet o := by
    intro a b z
    rw [hext_eq_D, hext_eq_D, hext_eq_D]
    exact shortcut_triangle hH_nonneg hh hc0 a b z
  have hdist_g'_h : dist g' h ≤ ε := by
    rw [BoundedContinuousFunction.dist_le (le_of_lt hε0)]
    intro ⟨p⟩
    rw [Real.dist_eq]
    have hsp := scale_pos o p
    have h1s : (1 : ℝ) ≤ scale o p := le_of_lt (one_lt_scale o p)
    have hHp : H (Sum.inl p.1.val) (Sum.inr p.2) = scale o p * h ⟨p⟩ :=
      extDist_inl_inr_ne o (unnorm o h) p.1.property p.2
    have hdiff : g' ⟨p⟩ - h ⟨p⟩ = (f' p - H (Sum.inl p.1.val) (Sum.inr p.2)) / scale o p := by
      have hg'p : g' ⟨p⟩ = f' p / scale o p := rfl
      rw [hg'p, hHp]
      field_simp [ne_of_gt hsp]
    have hle1 : f' p ≤ H (Sum.inl p.1.val) (Sum.inr p.2) := hD_le _ _
    have hge1 : H (Sum.inl p.1.val) (Sum.inr p.2) - ε ≤ f' p := hD_ge _ _
    rw [hdiff, abs_div, abs_of_pos hsp, div_le_iff₀ hsp, abs_le]
    constructor <;> nlinarith
  have hdist_g'_g : dist g' g ≤ α + ε := by
    have hdhg := dist_interp_le o (le_of_lt hα0) hg
    linarith [dist_triangle g' h g]
  have hp0_val : unnorm o g' p0 = unnorm o h p0 - ε := by
    rw [hunnorm_g', ← hHuv]
    change min (H u v) (min (H u u + c + H v v) (H u v + c + H u v)) = c
    have huu : H u u = 0 := extDist_self o (unnorm o h) u
    have hvv : H v v = 0 := extDist_self o (unnorm o h) v
    rw [huu, hvv]
    have h1 : H u v ≥ 0 := hH_nonneg u v
    apply le_antisymm
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
    · exact le_min (by linarith) (le_min (by linarith) (by linarith))
  refine ⟨g', hg'_valid, hdist_g'_g, hp0_val, ?_⟩
  intro p1 hp1_ne hp1_eq
  rw [hp0_val, hunnorm_g', ← hHuv]
  change c < min (H (Sum.inl p1.1.val) (Sum.inr p1.2))
    (min (H (Sum.inl p1.1.val) u + c + H v (Sum.inr p1.2))
         (H (Sum.inl p1.1.val) v + c + H u (Sum.inr p1.2)))
  have hHp1 : H (Sum.inl p1.1.val) (Sum.inr p1.2) = H u v := by
    change extDist o (unnorm o h) (Sum.inl p1.1.val) (Sum.inr p1.2) = H u v
    rw [extDist_inl_inr_ne o (unnorm o h) p1.1.property p1.2, hp1_eq, hHuv]
  refine lt_min (by linarith) (lt_min ?_ ?_)
  · have hpos : 0 < dist p1.1.val p0.1.val + |(p0.2.val : ℝ) - (p1.2.val : ℝ)| := by
      by_cases hx : p1.1.val = p0.1.val
      · have hn : p1.2.val ≠ p0.2.val := by
          intro hne
          apply hp1_ne
          exact Prod.ext (Subtype.ext hx) (Subtype.ext hne)
        have habs : 0 < |(p0.2.val : ℝ) - (p1.2.val : ℝ)| :=
          abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn))
        linarith [dist_nonneg (x := p1.1.val) (y := p0.1.val)]
      · have hd : 0 < dist p1.1.val p0.1.val := dist_pos.mpr hx
        linarith [abs_nonneg ((p0.2.val : ℝ) - (p1.2.val : ℝ))]
    have hH1 : H (Sum.inl p1.1.val) u = dist p1.1.val p0.1.val := rfl
    have hH2 : H v (Sum.inr p1.2) = |(p0.2.val : ℝ) - (p1.2.val : ℝ)| := rfl
    linarith
  · have h1 : α ≤ H (Sum.inl p1.1.val) v := by
      have he : H (Sum.inl p1.1.val) v = (1 - α) * extDist o (unnorm o g) (Sum.inl p1.1.val) v +
          α * (dist p1.1.val o + |(p0.2.val : ℝ)|) := by
        rw [hH_interp, extDist_g0_inl_inr]
      have hge := one_le_abs_nonzeroInt p0.2
      have hdn : 0 ≤ dist p1.1.val o := dist_nonneg
      have hgn : 0 ≤ extDist o (unnorm o g) (Sum.inl p1.1.val) v := hG_nonneg _ _
      nlinarith
    have h2 : 0 ≤ H u (Sum.inr p1.2) := hH_nonneg _ _
    linarith

theorem dense_avoid_val (p0 : CrossPair X o) (r : ℝ) :
    Dense {q : ValidSet o | unnorm o q.val p0 ≠ r} := by
  rw [Metric.dense_iff]
  intro ⟨g, hg⟩ δ hδ
  set α := min (δ / 4) (1 / 2)
  have hα0 : 0 < α := lt_min (by linarith) (by norm_num)
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hαδ : α ≤ δ / 4 := min_le_left _ _
  by_cases heq : unnorm o (interp o α g) p0 = r
  · set ε := min (δ / 4) (2 * α * min (dist p0.1.val o) |(p0.2.val : ℝ)|)
    have hm_pos : 0 < min (dist p0.1.val o) |(p0.2.val : ℝ)| :=
      lt_min (dist_pos_of_ne o p0.1.property) (lt_of_lt_of_le zero_lt_one (one_le_abs_nonzeroInt p0.2))
    have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_le : ε ≤ 2 * α * min (dist p0.1.val o) |(p0.2.val : ℝ)| := min_le_right _ _
    have hεδ : ε ≤ δ / 4 := min_le_left _ _
    obtain ⟨g', hg', hdist, hval, _⟩ := exists_shortened o hg hα0 hα1 p0 hε0 hε_le
    refine ⟨⟨g', hg'⟩, ?_, ?_⟩
    · change dist g' g < δ
      linarith
    · change unnorm o g' p0 ≠ r
      rw [hval, heq]; linarith
  · refine ⟨⟨interp o α g, interp_mem_ValidSet o (le_of_lt hα0) (le_of_lt hα1) hg⟩, ?_, heq⟩
    change dist (interp o α g) g < δ
    have hd := dist_interp_le o (le_of_lt hα0) hg
    linarith

theorem dense_avoid_eq {p0 p1 : CrossPair X o} (hne : p1 ≠ p0) :
    Dense {q : ValidSet o | unnorm o q.val p0 ≠ unnorm o q.val p1} := by
  rw [Metric.dense_iff]
  intro ⟨g, hg⟩ δ hδ
  set α := min (δ / 4) (1 / 2)
  have hα0 : 0 < α := lt_min (by linarith) (by norm_num)
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hαδ : α ≤ δ / 4 := min_le_left _ _
  by_cases heq : unnorm o (interp o α g) p1 = unnorm o (interp o α g) p0
  · set ε := min (δ / 4) (2 * α * min (dist p0.1.val o) |(p0.2.val : ℝ)|)
    have hm_pos : 0 < min (dist p0.1.val o) |(p0.2.val : ℝ)| :=
      lt_min (dist_pos_of_ne o p0.1.property) (lt_of_lt_of_le zero_lt_one (one_le_abs_nonzeroInt p0.2))
    have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_le : ε ≤ 2 * α * min (dist p0.1.val o) |(p0.2.val : ℝ)| := min_le_right _ _
    have hεδ : ε ≤ δ / 4 := min_le_left _ _
    obtain ⟨g', hg', hdist, _, hlt⟩ := exists_shortened o hg hα0 hα1 p0 hε0 hε_le
    refine ⟨⟨g', hg'⟩, ?_, ?_⟩
    · change dist g' g < δ
      linarith
    · change unnorm o g' p0 ≠ unnorm o g' p1
      exact ne_of_lt (hlt p1 hne heq)
  · refine ⟨⟨interp o α g, interp_mem_ValidSet o (le_of_lt hα0) (le_of_lt hα1) hg⟩,
      ?_, Ne.symm heq⟩
    change dist (interp o α g) g < δ
    have hd := dist_interp_le o (le_of_lt hα0) hg
    linarith

theorem continuous_unnorm_coe (p : CrossPair X o) :
    Continuous (fun q : ValidSet o => unnorm o q.val p) := by
  have heq : (fun q : ValidSet o => unnorm o q.val p) =
      (fun q : ValidSet o => scale o p * q.val (CP.mk p)) := rfl
  rw [heq]
  exact continuous_const.mul
    (((continuous_apply (CP.mk p)).comp BoundedContinuousFunction.continuous_coe).comp continuous_subtype_val)

theorem main_proof [Countable X] :
    ∃ d : MetricSpace (Y X),
      (∀ x y : X, @dist _ d.toDist (Sum.inl x) (Sum.inl y) = dist x y) ∧
      (∀ n m : ℤ, @dist _ d.toDist (embedInt o n) (embedInt o m) =
        |(n : ℝ) - (m : ℝ)|) ∧
      (∀ (x : X) (n : NonzeroInt), x ≠ o →
        @dist _ d.toDist (Sum.inl x) (Sum.inr n) ∉
          Set.range (fun p : X × X => dist p.1 p.2) ∪
          Set.range (fun k : ℕ => (k : ℝ))) ∧
      Function.Injective (fun p : CrossPair X o =>
        @dist _ d.toDist (Sum.inl p.1.val) (Sum.inr p.2)) := by
  have hclosed : IsClosed (ValidSet o) := isClosed_ValidSet o
  have : CompleteSpace (ValidSet o) := hclosed.completeSpace_coe
  let Forb : Set ℝ :=
    Set.range (fun p : X × X => dist p.1 p.2) ∪ Set.range (fun k : ℕ => (k : ℝ))
  have hForb_cnt : Forb.Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have : Countable Forb := hForb_cnt.to_subtype
  let Idx := (CrossPair X o × Forb) ⊕ {pq : CrossPair X o × CrossPair X o // pq.1 ≠ pq.2}
  let W : Idx → Set (ValidSet o)
    | Sum.inl ⟨p, r⟩ => {q : ValidSet o | unnorm o q.val p ≠ r.val}
    | Sum.inr ⟨⟨p0, p1⟩, _⟩ => {q : ValidSet o | unnorm o q.val p0 ≠ unnorm o q.val p1}
  have hW_open : ∀ i : Idx, IsOpen (W i) := by
    rintro (⟨p, r⟩ | ⟨⟨p0, p1⟩, _⟩)
    · exact isOpen_ne_fun (continuous_unnorm_coe o p) continuous_const
    · exact isOpen_ne_fun (continuous_unnorm_coe o p0) (continuous_unnorm_coe o p1)
  have hW_dense : ∀ i : Idx, Dense (W i) := by
    rintro (⟨p, r⟩ | ⟨⟨p0, p1⟩, hne⟩)
    · exact dense_avoid_val o p r.val
    · exact dense_avoid_eq o (Ne.symm hne)
  have hInter_dense : Dense (⋂ i : Idx, W i) := dense_iInter_of_isOpen hW_open hW_dense
  have hne_valid : Nonempty (ValidSet o) := ⟨⟨g0 o, g0_mem_ValidSet o⟩⟩
  obtain ⟨⟨g, hg⟩, hmem⟩ := hInter_dense.nonempty
  have havoid : ∀ p : CrossPair X o, unnorm o g p ∉ Forb := by
    intro p hr
    have h := Set.mem_iInter.mp hmem (Sum.inl ⟨p, ⟨unnorm o g p, hr⟩⟩)
    exact h rfl
  have hinj : Function.Injective (unnorm o g) := by
    intro p0 p1 heq
    by_contra hne
    have h := Set.mem_iInter.mp hmem (Sum.inr ⟨⟨p0, p1⟩, hne⟩)
    exact h heq
  have heq_zero : ∀ a b : Y X, extDist o (unnorm o g) a b = 0 → a = b := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (eq_of_dist_eq_zero hab)
      | inr n =>
        by_cases hx : x = o
        · subst hx
          simp [extDist] at hab
          exact absurd hab n.property
        · rw [extDist_inl_inr_ne o (unnorm o g) hx n] at hab
          exfalso
          apply havoid (⟨x, hx⟩, n)
          rw [hab]
          exact Or.inr ⟨0, by simp⟩
    | inr n =>
      cases b with
      | inl x =>
        rw [extDist_comm] at hab
        by_cases hx : x = o
        · subst hx
          simp [extDist] at hab
          exact absurd hab n.property
        · rw [extDist_inl_inr_ne o (unnorm o g) hx n] at hab
          exfalso
          apply havoid (⟨x, hx⟩, n)
          rw [hab]
          exact Or.inr ⟨0, by simp⟩
      | inr m =>
        simp only [extDist_inr_inr, abs_eq_zero, sub_eq_zero] at hab
        exact congrArg Sum.inr (Subtype.ext (Int.cast_inj.mp hab))
  let d : MetricSpace (Y X) :=
    { dist := extDist o (unnorm o g)
      dist_self := extDist_self o (unnorm o g)
      dist_comm := extDist_comm o (unnorm o g)
      dist_triangle := hg
      eq_of_dist_eq_zero := @heq_zero }
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x y; rfl
  · intro n m; exact extDist_embedInt o (unnorm o g) n m
  · intro x n hx
    change extDist o (unnorm o g) (Sum.inl x) (Sum.inr n) ∉ Forb
    rw [extDist_inl_inr_ne o (unnorm o g) hx n]
    exact havoid (⟨x, hx⟩, n)
  · intro p0 p1 heq
    change extDist o (unnorm o g) (Sum.inl p0.1.val) (Sum.inr p0.2) =
      extDist o (unnorm o g) (Sum.inl p1.1.val) (Sum.inr p1.2) at heq
    rw [extDist_inl_inr_ne o (unnorm o g) p0.1.property p0.2,
      extDist_inl_inr_ne o (unnorm o g) p1.1.property p1.2] at heq
    exact hinj heq

end FixedSpace

end MO446586Proof

theorem OMA.solution : type_of% @OMA.S_mo_446586.main := by
  intro X _ _ o
  exact MO446586Proof.main_proof o
