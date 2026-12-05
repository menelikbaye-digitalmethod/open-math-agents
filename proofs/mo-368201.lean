import OMAStatements.S_mo_368201
import Mathlib

namespace OMA.MO368201

noncomputable section

/-!
## Counterexample to MathOverflow #368201

We take `Q = [0, 1] × [0, 1]` with the `ℓ_∞` metric and `X = Bool × Q` with cross-component
distance `1 / 2`. Then `(X, d)` is a metric space without isolated points and of diameter `1`.
We place three points `q1 = (0, 1/2)`, `q2 = (1, 1/2)`, `q3 = (1/2, 1/2)` in each component
(six distinct points in total) with opposite-sign weights summing to `1` and `-1`, and build
an injective dense sequence `z : ℕ → Q` whose interleaved lifts `y (2k) = (false, z k)` and
`y (2k + 1) = (true, z k)` maintain `∑ i, a i * distProd y m (x i) = 0` for every `m : ℕ`.
-/

/-- The unit square `[0, 1] × [0, 1]` with the `ℓ_∞` metric inherited from `Prod`. -/
abbrev Q : Type := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

/-- Smart constructor for points of `Q`. -/
def mkQ (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : Q :=
  (⟨a, ha⟩, ⟨b, hb⟩)

/-- Horizontal reflection `(a, b) ↦ (1 - a, b)` on `Q`. -/
def reflectQ (z : Q) : Q :=
  (⟨1 - z.1.1, by constructor <;> linarith [z.1.2.1, z.1.2.2]⟩, z.2)

private lemma reflectQ_involutive (z : Q) : reflectQ (reflectQ z) = z := by
  rcases z with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  ext <;> simp [reflectQ]

private lemma reflectQ_injective : Function.Injective reflectQ :=
  Function.Involutive.injective reflectQ_involutive

private lemma dist_Q_eq (p q : Q) :
    dist p q = max |p.1.1 - q.1.1| |p.2.1 - q.2.1| := by
  rfl

private lemma dist_Q_le_one (p q : Q) : dist p q ≤ 1 := by
  rw [dist_Q_eq]
  refine max_le ?_ ?_
  · rw [abs_le]
    constructor <;> linarith [p.1.2.1, p.1.2.2, q.1.2.1, q.1.2.2]
  · rw [abs_le]
    constructor <;> linarith [p.2.2.1, p.2.2.2, q.2.2.1, q.2.2.2]

/-- Two copies of `Q` at mutual distance `1 / 2`. -/
structure X : Type where
  side : Bool
  pt : Q

private noncomputable def distX (p q : X) : ℝ :=
  if p.side = q.side then dist p.pt q.pt else 1 / 2

private lemma distX_self (p : X) : distX p p = 0 := by
  simp [distX]

private lemma distX_comm (p q : X) : distX p q = distX q p := by
  unfold distX
  by_cases h : p.side = q.side
  · simp [h, dist_comm]
  · have h' : q.side ≠ p.side := Ne.symm h
    simp [h, h']

private lemma distX_triangle (p q r : X) : distX p r ≤ distX p q + distX q r := by
  unfold distX
  by_cases hpq : p.side = q.side <;> by_cases hqr : q.side = r.side
  · simp [hpq, hqr, dist_triangle]
  · simp only [hpq, hqr, ↓reduceIte]
    linarith [dist_nonneg (x := p.pt) (y := q.pt)]
  · have hpr : p.side ≠ r.side := fun h => hpq (h.trans hqr.symm)
    simp only [hqr, hpr, ↓reduceIte]
    linarith [dist_nonneg (x := q.pt) (y := r.pt)]
  · cases hp : p.side <;> cases hq : q.side <;> cases hr : r.side <;>
      simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
    · linarith [dist_Q_le_one p.pt r.pt]
    · linarith [dist_Q_le_one p.pt r.pt]

private lemma eq_of_distX_eq_zero {p q : X} (h : distX p q = 0) : p = q := by
  unfold distX at h
  by_cases hs : p.side = q.side
  · simp only [hs, ↓reduceIte] at h
    have hp : p.pt = q.pt := eq_of_dist_eq_zero h
    cases p; cases q
    simp_all
  · simp only [hs, ↓reduceIte] at h
    norm_num at h

noncomputable instance instMetricSpaceX : MetricSpace X where
  dist := distX
  dist_self := distX_self
  dist_comm := distX_comm
  dist_triangle := distX_triangle
  eq_of_dist_eq_zero := eq_of_distX_eq_zero

private lemma distX_le_one (p q : X) : dist p q ≤ 1 := by
  change distX p q ≤ 1
  unfold distX
  split_ifs
  · exact dist_Q_le_one p.pt q.pt
  · norm_num

private lemma diam_X : Metric.diam (Set.univ : Set X) = 1 := by
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (by norm_num) fun p _ q _ => distX_le_one p q
  · have hb : Bornology.IsBounded (Set.univ : Set X) :=
      Metric.isBounded_iff.mpr ⟨1, fun p _ q _ => distX_le_one p q⟩
    let p0 : X := ⟨false, mkQ 0 0 (by constructor <;> norm_num) (by constructor <;> norm_num)⟩
    let p1 : X := ⟨false, mkQ 1 1 (by constructor <;> norm_num) (by constructor <;> norm_num)⟩
    have hd : dist p0 p1 = 1 := by
      change distX p0 p1 = 1
      simp [distX, p0, p1, mkQ, dist_Q_eq]
    rw [← hd]
    exact Metric.dist_le_diam_of_mem hb (Set.mem_univ p0) (Set.mem_univ p1)

private lemma no_isolated_X : ∀ p : X, ¬ IsOpen ({p} : Set X) := by
  intro p hopen
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen p rfl
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  by_cases hle : p.pt.1.1 ≤ 1 / 2
  · let q : X :=
      ⟨p.side, (⟨p.pt.1.1 + δ, by constructor <;> linarith [p.pt.1.2.1, p.pt.1.2.2]⟩, p.pt.2)⟩
    have hq_mem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball]
      change distX q p < ε
      simp only [distX, q, ↓reduceIte, dist_Q_eq, sub_self, abs_zero]
      have h1 : |p.pt.1.1 + δ - p.pt.1.1| = δ := by
        rw [show p.pt.1.1 + δ - p.pt.1.1 = δ by ring, abs_of_pos hδ_pos]
      rw [h1, max_eq_left hδ_pos.le]
      exact hδ_lt
    have hqp : q = p := Set.mem_singleton_iff.mp (hball hq_mem)
    have hval : p.pt.1.1 + δ = p.pt.1.1 := congrArg (fun x : X => x.pt.1.1) hqp
    linarith
  · push Not at hle
    let q : X :=
      ⟨p.side, (⟨p.pt.1.1 - δ, by constructor <;> linarith [p.pt.1.2.1, p.pt.1.2.2]⟩, p.pt.2)⟩
    have hq_mem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball]
      change distX q p < ε
      simp only [distX, q, ↓reduceIte, dist_Q_eq, sub_self, abs_zero]
      have h1 : |p.pt.1.1 - δ - p.pt.1.1| = δ := by
        rw [show p.pt.1.1 - δ - p.pt.1.1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      rw [h1, max_eq_left hδ_pos.le]
      exact hδ_lt
    have hqp : q = p := Set.mem_singleton_iff.mp (hball hq_mem)
    have hval : p.pt.1.1 - δ = p.pt.1.1 := congrArg (fun x : X => x.pt.1.1) hqp
    linarith

/-! ### The three base points in `Q` and their distance functions -/

private def q1 : Q := mkQ 0 (1 / 2) (by constructor <;> norm_num) (by constructor <;> norm_num)
private def q2 : Q := mkQ 1 (1 / 2) (by constructor <;> norm_num) (by constructor <;> norm_num)
private def q3 : Q := mkQ (1 / 2) (1 / 2) (by constructor <;> norm_num) (by constructor <;> norm_num)

private def d1 (z : Q) : ℝ := dist q1 z
private def d2 (z : Q) : ℝ := dist q2 z
private def d3 (z : Q) : ℝ := dist q3 z

private lemma d1_eq (z : Q) : d1 z = max z.1.1 |z.2.1 - 1 / 2| := by
  simp only [d1, q1, mkQ, dist_Q_eq]
  rw [show |(0 : ℝ) - z.1.1| = z.1.1 by rw [zero_sub, abs_neg, abs_of_nonneg z.1.2.1]]
  rw [abs_sub_comm]

private lemma d2_eq (z : Q) : d2 z = max (1 - z.1.1) |z.2.1 - 1 / 2| := by
  simp only [d2, q2, mkQ, dist_Q_eq]
  rw [show |(1 : ℝ) - z.1.1| = 1 - z.1.1 by rw [abs_of_nonneg]; linarith [z.1.2.2]]
  rw [abs_sub_comm]

private lemma d3_eq (z : Q) : d3 z = max |z.1.1 - 1 / 2| |z.2.1 - 1 / 2| := by
  simp only [d3, q3, mkQ, dist_Q_eq]
  rw [abs_sub_comm (1 / 2) z.1.1, abs_sub_comm (1 / 2) z.2.1]

private lemma d1_reflectQ (z : Q) : d1 (reflectQ z) = d2 z := by
  rw [d1_eq, d2_eq]
  rfl

private lemma d2_reflectQ (z : Q) : d2 (reflectQ z) = d1 z := by
  rw [d2_eq, d1_eq]
  simp [reflectQ]

private lemma d3_reflectQ (z : Q) : d3 (reflectQ z) = d3 z := by
  rw [d3_eq, d3_eq]
  simp only [reflectQ]
  congr 1
  rw [show 1 - z.1.1 - 1 / 2 = -(z.1.1 - 1 / 2) by ring, abs_neg]

/-! ### Valid steps, fresh paths, and the invariant regions `B1`, `B2` -/

/-- A single step `z ∈ Q` updating the normalized weights `(p.1, p.2, 1 - p.1 - p.2)`. -/
private def ValidStep (p p' : ℝ × ℝ) (z : Q) : Prop :=
  p.1 * d1 z + p.2 * d2 z + (1 - p.1 - p.2) * d3 z = 1 / 2 ∧
  p'.1 = 2 * p.1 * d1 z ∧ p'.2 = 2 * p.2 * d2 z

private lemma ValidStep.sum_eq {p p' : ℝ × ℝ} {z : Q} (h : ValidStep p p' z) :
    1 - p'.1 - p'.2 = 2 * (1 - p.1 - p.2) * d3 z := by
  rcases h with ⟨hsum, h1, h2⟩
  linarith

private lemma ValidStep.reflect {p p' : ℝ × ℝ} {z : Q}
    (h : ValidStep (p.2, p.1) (p'.2, p'.1) z) :
    ValidStep p p' (reflectQ z) := by
  rcases h with ⟨hsum, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [d1_reflectQ, d2_reflectQ, d3_reflectQ]
    linarith
  · rw [d1_reflectQ]; exact h2
  · rw [d2_reflectQ]; exact h1

/-- A finite sequence of valid steps transforming state `p` into `p'`. -/
private def ValidPath : ℝ × ℝ → ℝ × ℝ → List Q → Prop
  | p, p', [] => p' = p
  | p, p', z :: zs => ∃ q, ValidStep p q z ∧ ValidPath q p' zs

private lemma ValidPath.single {p p' : ℝ × ℝ} {z : Q} (h : ValidStep p p' z) :
    ValidPath p p' [z] :=
  ⟨p', h, rfl⟩

private lemma ValidPath.append {p q r : ℝ × ℝ} {l₁ l₂ : List Q}
    (h₁ : ValidPath p q l₁) (h₂ : ValidPath q r l₂) :
    ValidPath p r (l₁ ++ l₂) := by
  induction l₁ generalizing p with
  | nil =>
    simp only [ValidPath] at h₁
    subst h₁
    exact h₂
  | cons z zs ih =>
    rcases h₁ with ⟨m, hm, hzs⟩
    exact ⟨m, hm, ih hzs⟩

private lemma ValidPath.reflect {p p' : ℝ × ℝ} {l : List Q}
    (h : ValidPath (p.2, p.1) (p'.2, p'.1) l) :
    ValidPath p p' (l.map reflectQ) := by
  induction l generalizing p with
  | nil =>
    simp only [ValidPath, List.map_nil] at h ⊢
    ext
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  | cons z zs ih =>
    rcases h with ⟨q, hq, hzs⟩
    have hq' : ValidStep p (q.2, q.1) (reflectQ z) :=
      ValidStep.reflect (p := p) (p' := (q.2, q.1)) (by simpa using hq)
    exact ⟨(q.2, q.1), hq', ih (by simpa using hzs)⟩

/-- A valid path whose elements are pairwise distinct and disjoint from a forbidden finset `F`. -/
private def FreshPath (F : Finset Q) (p p' : ℝ × ℝ) (l : List Q) : Prop :=
  ValidPath p p' l ∧ l.Nodup ∧ ∀ z ∈ l, z ∉ F

private lemma FreshPath.nil (F : Finset Q) (p : ℝ × ℝ) : FreshPath F p p [] :=
  ⟨rfl, List.nodup_nil, by simp⟩

private lemma FreshPath.single {F : Finset Q} {p p' : ℝ × ℝ} {z : Q}
    (h : ValidStep p p' z) (hz : z ∉ F) : FreshPath F p p' [z] :=
  ⟨ValidPath.single h, List.nodup_singleton z, by simp [hz]⟩

private lemma FreshPath.append {F : Finset Q} {p q r : ℝ × ℝ} {l₁ l₂ : List Q}
    (h₁ : FreshPath F p q l₁) (h₂ : FreshPath (F ∪ l₁.toFinset) q r l₂) :
    FreshPath F p r (l₁ ++ l₂) := by
  refine ⟨h₁.1.append h₂.1, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h₁.2.1, h₂.2.1, fun x hx₁ y hy₂ hxy => ?_⟩
    subst hxy
    have hmem : x ∈ F ∪ l₁.toFinset := Finset.mem_union_right _ (List.mem_toFinset.mpr hx₁)
    exact h₂.2.2 x hy₂ hmem
  · intro z hz
    rcases List.mem_append.mp hz with hz₁ | hz₂
    · exact h₁.2.2 z hz₁
    · exact fun hF => h₂.2.2 z hz₂ (Finset.mem_union_left _ hF)

private lemma FreshPath.mono {F₁ F₂ : Finset Q} {p p' : ℝ × ℝ} {l : List Q}
    (hsub : F₁ ⊆ F₂) (h : FreshPath F₂ p p' l) : FreshPath F₁ p p' l :=
  ⟨h.1, h.2.1, fun z hz hF₁ => h.2.2 z hz (hsub hF₁)⟩

private lemma FreshPath.reflect {F : Finset Q} {p p' : ℝ × ℝ} {l : List Q}
    (h : FreshPath (F.image reflectQ) (p.2, p.1) (p'.2, p'.1) l) :
    FreshPath F p p' (l.map reflectQ) := by
  refine ⟨h.1.reflect, h.2.1.map reflectQ_injective, ?_⟩
  intro z hz hF
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  have hmem : w ∈ F.image reflectQ := by
    refine Finset.mem_image.mpr ⟨reflectQ w, hF, reflectQ_involutive w⟩
  exact h.2.2 w hw hmem

/-- Helper: every nonempty open real interval contains a point outside any finset. -/
private lemma exists_mem_Ioo_not_mem {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ x ∈ Set.Ioo a b, x ∉ S := by
  have hinf : (Set.Ioo a b \ (S : Set ℝ)).Infinite :=
    (Set.Ioo_infinite hab).sdiff S.finite_toSet
  obtain ⟨x, hx⟩ := hinf.nonempty
  exact ⟨x, hx.1, hx.2⟩

/-- First coordinates of a finset of points in `Q`. -/
private def firstCoords (F : Finset Q) : Finset ℝ :=
  F.image (fun z => z.1.1)

private lemma not_mem_of_firstCoord {F : Finset Q} {z : Q} (h : z.1.1 ∉ firstCoords F) :
    z ∉ F := by
  intro hz
  exact h (Finset.mem_image.mpr ⟨z, hz, rfl⟩)

/-- Bounded home zone `B1` (`0 < p₁ < 1/2`, `1 < p₂ / (1 - p₁) < 3/2`). -/
private def InB1 (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < 1 / 2 ∧ 1 - p.1 < p.2 ∧ p.2 < (3 / 2) * (1 - p.1)

/-- Symmetric home zone `B2` (`0 < p₂ < 1/2`, `1 < p₁ / (1 - p₂) < 3/2`). -/
private def InB2 (p : ℝ × ℝ) : Prop :=
  InB1 (p.2, p.1)

private lemma InB1.r_gt_one {p : ℝ × ℝ} (hp : InB1 p) : 1 < p.2 / (1 - p.1) := by
  have h1 : 0 < 1 - p.1 := by linarith [hp.2.1]
  rw [one_lt_div h1]
  exact hp.2.2.1

private lemma InB1.r_lt {p : ℝ × ℝ} (hp : InB1 p) : p.2 / (1 - p.1) < 3 / 2 := by
  have h1 : 0 < 1 - p.1 := by linarith [hp.2.1]
  rw [div_lt_iff₀ h1]
  exact hp.2.2.2

/-! ### Core steering moves (all using Region IIa and Region I) -/

/-- The fundamental Region IIa step from `p ∈ B1` to any `t ∈ (p.1, p.1 * (2 - p.1)]`.
It preserves the ratio `p.2 / (1 - p.1)` identically. -/
private lemma move_IIa_B1 {p : ℝ × ℝ} (hp : InB1 p) {t : ℝ}
    (ht1 : p.1 < t) (ht2 : t ≤ p.1 * (2 - p.1)) :
    ∃ z : Q, z.1.1 = t / (2 * p.1) ∧
      ValidStep p (t, (p.2 / (1 - p.1)) * (1 - t)) z := by
  rcases hp with ⟨hp1_pos, hp1_lt, hp2_gt, _⟩
  have h1p1 : 0 < 1 - p.1 := by linarith
  set u : ℝ := (t / p.1 - 1) / 2 with hu_def
  set v : ℝ := 1 / 2 - p.1 * u / (1 - p.1) with hv_def
  have hu_pos : 0 < u := by
    have : 1 < t / p.1 := (one_lt_div hp1_pos).mpr ht1
    linarith [hu_def]
  have hu_le : u ≤ (1 - p.1) / 2 := by
    have hdiv : t / p.1 ≤ 2 - p.1 := (div_le_iff₀ hp1_pos).mpr (by linarith)
    linarith [hu_def]
  have hu_lt : u < 1 / 2 := by linarith
  have hv_lt : v < 1 / 2 := by
    have : 0 < p.1 * u / (1 - p.1) := div_pos (mul_pos hp1_pos hu_pos) h1p1
    linarith [hv_def]
  have hv_ge_u : u ≤ v := by
    have hmul : u / (1 - p.1) ≤ 1 / 2 := by
      rw [div_le_iff₀ h1p1]; linarith
    have hsum : u + p.1 * u / (1 - p.1) = u / (1 - p.1) := by
      field_simp; ring
    linarith [hv_def]
  have hv_gt_half_sub : 1 / 2 - u < v := by
    have hmul : p.1 * u / (1 - p.1) < u := by
      rw [div_lt_iff₀ h1p1]
      nlinarith
    linarith [hv_def]
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos hv_ge_u
  let z : Q := mkQ (1 / 2 + u) (1 / 2 + v)
    (by constructor <;> linarith)
    (by constructor <;> linarith)
  have hz1 : z.1.1 = t / (2 * p.1) := by
    simp only [z, mkQ, u]
    field_simp
    ring
  have hd1 : d1 z = 1 / 2 + u := by
    rw [d1_eq]
    simp only [z, mkQ, add_sub_cancel_left, abs_of_pos hv_pos]
    exact max_eq_left (by linarith)
  have hd2 : d2 z = v := by
    rw [d2_eq]
    simp only [z, mkQ, add_sub_cancel_left, abs_of_pos hv_pos]
    exact max_eq_right (by linarith)
  have hd3 : d3 z = v := by
    rw [d3_eq]
    simp only [z, mkQ, add_sub_cancel_left, abs_of_pos hu_pos, abs_of_pos hv_pos]
    exact max_eq_right hv_ge_u
  refine ⟨z, hz1, ?_, ?_, ?_⟩
  · rw [hd1, hd2, hd3]
    simp only [v]
    field_simp
    ring
  · rw [hd1]
    simp only [u]
    field_simp
    ring
  · rw [hd2]
    simp only [v, u]
    field_simp
    ring

/-- Walking `p.1` upward to any `q ∈ (p.1, 1/2)` inside `B1` while avoiding `F`, keeping
`r = p.2 / (1 - p.1)` invariant. -/
private lemma walk_up_B1 (F : Finset Q) {p : ℝ × ℝ} (hp : InB1 p) {q : ℝ}
    (hpq : p.1 < q) (hq : q < 1 / 2) :
    ∃ l : List Q, FreshPath F p (q, (p.2 / (1 - p.1)) * (1 - q)) l := by
  -- Induction on the number of `(5/4)`-scaling steps needed before `q < (3/2) * p.1`.
  have hbase : ∀ (F₀ : Finset Q) (p₀ : ℝ × ℝ), InB1 p₀ → p₀.1 < q → q < (3 / 2) * p₀.1 →
      ∃ l : List Q, FreshPath F₀ p₀ (q, (p₀.2 / (1 - p₀.1)) * (1 - q)) l := by
    intro F₀ p₀ hp₀ hlt hq_small
    set S1 : Finset ℝ := (firstCoords F₀).image (fun c => c * (2 * p₀.1))
    set S2 : Finset ℝ := (firstCoords F₀).image (fun c => q / (2 * c))
    set S : Finset ℝ := S1 ∪ S2 ∪ {Real.sqrt (p₀.1 * q)}
    obtain ⟨s, ⟨hs1, hs2⟩, hs_not⟩ := exists_mem_Ioo_not_mem hlt S
    have hs_not1 : s ∉ S1 := fun h => hs_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hs_not2 : s ∉ S2 := fun h => hs_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hs_not3 : s ≠ Real.sqrt (p₀.1 * q) := fun h =>
      hs_not (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
    have hs_le1 : s ≤ p₀.1 * (2 - p₀.1) := by nlinarith [hp₀.1, hp₀.2.1]
    obtain ⟨z₁, hz₁x, hstep₁⟩ := move_IIa_B1 hp₀ hs1 hs_le1
    have hz₁_fresh : z₁ ∉ F₀ := by
      apply not_mem_of_firstCoord
      intro hc
      apply hs_not1
      refine Finset.mem_image.mpr ⟨z₁.1.1, hc, ?_⟩
      rw [hz₁x]
      have hp0_ne : p₀.1 ≠ 0 := ne_of_gt hp₀.1
      field_simp
    let p₁ : ℝ × ℝ := (s, (p₀.2 / (1 - p₀.1)) * (1 - s))
    have hr_eq : p₁.2 / (1 - p₁.1) = p₀.2 / (1 - p₀.1) := by
      simp only [p₁]
      have h1s : 1 - s ≠ 0 := by linarith
      field_simp
    have hp₁ : InB1 p₁ := by
      refine ⟨lt_trans hp₀.1 hs1, lt_trans hs2 hq, ?_, ?_⟩
      · simp only [p₁]
        have h1s : 0 < 1 - s := by linarith
        nlinarith [hp₀.r_gt_one]
      · simp only [p₁]
        have h1s : 0 < 1 - s := by linarith
        nlinarith [hp₀.r_lt]
    have hq_le2 : q ≤ s * (2 - s) := by nlinarith [hp₀.1, hp₀.2.1]
    obtain ⟨z₂, hz₂x, hstep₂⟩ := move_IIa_B1 hp₁ hs2 hq_le2
    rw [hr_eq] at hstep₂
    have hz₂_fresh : z₂ ∉ F₀ := by
      apply not_mem_of_firstCoord
      intro hc
      apply hs_not2
      refine Finset.mem_image.mpr ⟨z₂.1.1, hc, ?_⟩
      rw [hz₂x]
      simp only [p₁]
      have hs_pos : 0 < s := lt_trans hp₀.1 hs1
      have hq_pos : 0 < q := lt_trans hs_pos hs2
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      field_simp
    have hz₂_ne : z₂ ≠ z₁ := by
      intro heq
      have hx : z₂.1.1 = z₁.1.1 := congrArg (fun z : Q => z.1.1) heq
      rw [hz₂x, hz₁x] at hx
      simp only [p₁] at hx
      have hs_pos : 0 < s := lt_trans hp₀.1 hs1
      have hsq : s * s = p₀.1 * q := by
        have hp0_ne : p₀.1 ≠ 0 := ne_of_gt hp₀.1
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        field_simp at hx
        nlinarith
      apply hs_not3
      rw [← hsq, Real.sqrt_mul_self hs_pos.le]
    have hfp1 : FreshPath F₀ p₀ p₁ [z₁] := FreshPath.single hstep₁ hz₁_fresh
    have hfp2 : FreshPath (F₀ ∪ [z₁].toFinset) p₁ (q, (p₀.2 / (1 - p₀.1)) * (1 - q)) [z₂] := by
      refine FreshPath.single hstep₂ ?_
      simp [hz₂_fresh, hz₂_ne]
    exact ⟨[z₁] ++ [z₂], hfp1.append hfp2⟩
  -- Find `N : ℕ` with `q < (5/4)^N * p.1` and prove by induction on `N`.
  have hpow : ∃ N : ℕ, q < (5 / 4 : ℝ) ^ N * p.1 := by
    have hq_pos : 0 < q := lt_trans hp.1 hpq
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hp.1 hq_pos) (by norm_num : (4 / 5 : ℝ) < 1)
    refine ⟨N, ?_⟩
    have hinv : (4 / 5 : ℝ) ^ N = ((5 / 4 : ℝ) ^ N)⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [hinv] at hN
    have hpos54 : (0 : ℝ) < (5 / 4 : ℝ) ^ N := by positivity
    rw [inv_lt_comm₀ hpos54 (div_pos hp.1 hq_pos), inv_div] at hN
    exact (div_lt_iff₀ hp.1).mp hN
  obtain ⟨N, hN⟩ := hpow
  induction N generalizing F p with
  | zero =>
    simp at hN
    linarith
  | succ n ih =>
    by_cases hsmall : q < (3 / 2) * p.1
    · exact hbase F p hp hpq hsmall
    · push Not at hsmall
      set S : Finset ℝ := (firstCoords F).image (fun c => c * (2 * p.1))
      have hab : (5 / 4) * p.1 < (11 / 8) * p.1 := by linarith [hp.1]
      obtain ⟨s, ⟨hs1, hs2⟩, hs_not⟩ := exists_mem_Ioo_not_mem hab S
      have hs_gt : p.1 < s := by linarith [hp.1]
      have hs_lt_q : s < q := by linarith [hp.1]
      have hs_le : s ≤ p.1 * (2 - p.1) := by nlinarith [hp.1, hp.2.1]
      obtain ⟨z₁, hz₁x, hstep₁⟩ := move_IIa_B1 hp hs_gt hs_le
      have hz₁_fresh : z₁ ∉ F := by
        apply not_mem_of_firstCoord
        intro hc
        apply hs_not
        refine Finset.mem_image.mpr ⟨z₁.1.1, hc, ?_⟩
        rw [hz₁x]
        have hp_ne : p.1 ≠ 0 := ne_of_gt hp.1
        field_simp
      let p₁ : ℝ × ℝ := (s, (p.2 / (1 - p.1)) * (1 - s))
      have hr_eq : p₁.2 / (1 - p₁.1) = p.2 / (1 - p.1) := by
        simp only [p₁]
        have h1s : 1 - s ≠ 0 := by linarith
        field_simp
      have hp₁ : InB1 p₁ := by
        refine ⟨lt_trans hp.1 hs_gt, lt_trans hs_lt_q hq, ?_, ?_⟩
        · simp only [p₁]
          have h1s : 0 < 1 - s := by linarith
          nlinarith [hp.r_gt_one]
        · simp only [p₁]
          have h1s : 0 < 1 - s := by linarith
          nlinarith [hp.r_lt]
      have hN' : q < (5 / 4 : ℝ) ^ n * p₁.1 := by
        have hpow_pos : (0 : ℝ) < (5 / 4 : ℝ) ^ n := by positivity
        calc q < (5 / 4 : ℝ) ^ (n + 1) * p.1 := hN
          _ = (5 / 4 : ℝ) ^ n * ((5 / 4) * p.1) := by rw [pow_succ]; ring
          _ < (5 / 4 : ℝ) ^ n * p₁.1 := mul_lt_mul_of_pos_left hs1 hpow_pos
      obtain ⟨l₂, hl₂⟩ := ih (F ∪ [z₁].toFinset) hp₁ hs_lt_q hN'
      rw [hr_eq] at hl₂
      exact ⟨[z₁] ++ l₂, (FreshPath.single hstep₁ hz₁_fresh).append hl₂⟩

/-- Bounce from `B1` into `B2`, contracting `r - 1` by at most `6 / 11`. -/
private lemma bounce_B1_to_B2 (F : Finset Q) {p : ℝ × ℝ} (hp : InB1 p) :
    ∃ p' : ℝ × ℝ, InB2 p' ∧
      p'.1 / (1 - p'.2) - 1 ≤ (6 / 11) * (p.2 / (1 - p.1) - 1) ∧
      ∃ l : List Q, FreshPath F p p' l := by
  -- First ensure `p.1 ≥ 19 / 40` via `walk_up_B1`.
  have hprep : ∃ q : ℝ × ℝ, InB1 q ∧ 19 / 40 ≤ q.1 ∧
      q.2 / (1 - q.1) = p.2 / (1 - p.1) ∧ ∃ l₁ : List Q, FreshPath F p q l₁ := by
    by_cases hge : 19 / 40 ≤ p.1
    · exact ⟨p, hp, hge, rfl, [], FreshPath.nil F p⟩
    · push Not at hge
      obtain ⟨l₁, hl₁⟩ := walk_up_B1 F hp hge (by norm_num)
      let q : ℝ × ℝ := (19 / 40, (p.2 / (1 - p.1)) * (1 - 19 / 40))
      have hr : q.2 / (1 - q.1) = p.2 / (1 - p.1) := by simp [q]; ring
      have hq : InB1 q := by
        refine ⟨by norm_num, by norm_num, ?_, ?_⟩
        · simp only [q]; nlinarith [hp.r_gt_one]
        · simp only [q]; nlinarith [hp.r_lt]
      exact ⟨q, hq, le_rfl, hr, l₁, hl₁⟩
  obtain ⟨q, hq, hq_ge, hqr, l₁, hl₁⟩ := hprep
  set F₁ : Finset Q := F ∪ l₁.toFinset
  set S : Finset ℝ := (firstCoords F₁).image (fun c => c * (2 * q.1))
  obtain ⟨t, ⟨ht1, ht2⟩, ht_not⟩ := exists_mem_Ioo_not_mem (by norm_num : (7 / 10 : ℝ) < 71 / 100) S
  have ht_gt : q.1 < t := lt_trans hq.2.1 (lt_trans (by norm_num) ht1)
  have ht_le : t ≤ q.1 * (2 - q.1) := by
    -- `q.1 ∈ [19/40, 1/2)` implies `q.1*(2 - q.1) ≥ 19/40 * 61/40 = 1159/1600 > 71/100`.
    nlinarith [hq_ge, hq.2.1]
  obtain ⟨z, hzx, hstep⟩ := move_IIa_B1 hq ht_gt ht_le
  have hz_fresh : z ∉ F₁ := by
    apply not_mem_of_firstCoord
    intro hc
    apply ht_not
    refine Finset.mem_image.mpr ⟨z.1.1, hc, ?_⟩
    rw [hzx]
    have hq_ne : q.1 ≠ 0 := ne_of_gt hq.1
    field_simp
  set r : ℝ := p.2 / (1 - p.1)
  have hr_gt : 1 < r := hp.r_gt_one
  have hr_lt : r < 3 / 2 := hp.r_lt
  let p' : ℝ × ℝ := (t, r * (1 - t))
  rw [hqr] at hstep
  have hp'2_pos : 0 < p'.2 := by
    simp only [p']
    exact mul_pos (by linarith) (by linarith)
  have hp'2_lt : p'.2 < 1 / 2 := by
    simp only [p']
    nlinarith
  have h1p'2 : 11 / 20 < 1 - p'.2 := by
    simp only [p']
    nlinarith
  have hcontract : p'.1 / (1 - p'.2) - 1 ≤ (6 / 11) * (r - 1) := by
    have hpos : 0 < 1 - p'.2 := by linarith
    have hne : 1 - r * (1 - t) ≠ 0 := by simpa [p'] using hpos.ne'
    have hid : p'.1 / (1 - p'.2) - 1 = (1 - t) * (r - 1) / (1 - p'.2) := by
      simp only [p']
      field_simp [hne]
      ring
    rw [hid, div_le_iff₀ hpos]
    nlinarith
  have hp'B2 : InB2 p' := by
    refine ⟨hp'2_pos, hp'2_lt, ?_, ?_⟩
    · simp only [p']
      nlinarith
    · have hpos : 0 < 1 - p'.2 := by linarith
      have hr' : p'.1 / (1 - p'.2) < 3 / 2 := by linarith
      exact (div_lt_iff₀ hpos).mp hr'
  exact ⟨p', hp'B2, hcontract, l₁ ++ [z], hl₁.append (FreshPath.single hstep hz_fresh)⟩

/-- Bounce from `B2` into `B1`, contracting `r - 1` by at most `6 / 11`. -/
private lemma bounce_B2_to_B1 (F : Finset Q) {p : ℝ × ℝ} (hp : InB2 p) :
    ∃ p' : ℝ × ℝ, InB1 p' ∧
      p'.2 / (1 - p'.1) - 1 ≤ (6 / 11) * (p.1 / (1 - p.2) - 1) ∧
      ∃ l : List Q, FreshPath F p p' l := by
  obtain ⟨q, hqB2, hcon, l, hl⟩ := bounce_B1_to_B2 (F.image reflectQ) hp
  refine ⟨(q.2, q.1), hqB2, hcon, l.map reflectQ, ?_⟩
  exact FreshPath.reflect (p := p) (p' := (q.2, q.1)) (by simpa using hl)

/-- Shrink `p.2 / (1 - p.1) - 1` below any `η > 0` while staying in `B1`. -/
private lemma shrink_B1 (F : Finset Q) {p : ℝ × ℝ} (hp : InB1 p) {η : ℝ} (hη : 0 < η) :
    ∃ p' : ℝ × ℝ, InB1 p' ∧ p'.2 / (1 - p'.1) - 1 < η ∧
      ∃ l : List Q, FreshPath F p p' l := by
  have hex : ∃ n : ℕ, (6 / 11 : ℝ) ^ (2 * n) * (p.2 / (1 - p.1) - 1) < η := by
    have hr : 0 < p.2 / (1 - p.1) - 1 := by linarith [hp.r_gt_one]
    have hlt : (36 / 121 : ℝ) < 1 := by norm_num
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη hr) hlt
    refine ⟨n, ?_⟩
    have hpow : (6 / 11 : ℝ) ^ (2 * n) = (36 / 121 : ℝ) ^ n := by
      rw [pow_mul]; norm_num
    rw [hpow]
    exact (lt_div_iff₀ hr).mp hn
  obtain ⟨n, hn⟩ := hex
  induction n generalizing F p with
  | zero =>
    simp at hn
    exact ⟨p, hp, hn, [], FreshPath.nil F p⟩
  | succ k ih =>
    obtain ⟨p₁, hp₁, hc₁, l₁, hl₁⟩ := bounce_B1_to_B2 F hp
    obtain ⟨p₂, hp₂, hc₂, l₂, hl₂⟩ := bounce_B2_to_B1 (F ∪ l₁.toFinset) hp₁
    have hbound : (6 / 11 : ℝ) ^ (2 * k) * (p₂.2 / (1 - p₂.1) - 1) < η := by
      have hpow_pos : (0 : ℝ) < (6 / 11 : ℝ) ^ (2 * k) := by positivity
      have hc : p₂.2 / (1 - p₂.1) - 1 ≤ (6 / 11 : ℝ) ^ 2 * (p.2 / (1 - p.1) - 1) := by
        nlinarith
      calc (6 / 11 : ℝ) ^ (2 * k) * (p₂.2 / (1 - p₂.1) - 1)
          ≤ (6 / 11 : ℝ) ^ (2 * k) * ((6 / 11 : ℝ) ^ 2 * (p.2 / (1 - p.1) - 1)) :=
            mul_le_mul_of_nonneg_left hc hpow_pos.le
        _ = (6 / 11 : ℝ) ^ (2 * (k + 1)) * (p.2 / (1 - p.1) - 1) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
        _ < η := hn
    obtain ⟨p', hp', hlt', l₃, hl₃⟩ :=
      ih (F ∪ (l₁ ++ l₂).toFinset) hp₂ hbound
    have h12 : FreshPath F p p₂ (l₁ ++ l₂) := hl₁.append hl₂
    exact ⟨p', hp', hlt', (l₁ ++ l₂) ++ l₃, h12.append hl₃⟩

/-- Hit any target `z_star = (1/2 + u, 1/2 + v)` in Region I (`u < 0`, `|v| < 1/2 + u`)
from `p ∈ B1`, returning to `B1` with `r_after - 1 < η_out` and `p'.1 < 1 + 2 * u`. -/
private lemma hit_regionI_neg (F : Finset Q) {p : ℝ × ℝ} (hp : InB1 p)
    {u v : ℝ} (hu1 : -(1 / 2) < u) (hu2 : u < 0) (hv : |v| < 1 / 2 + u)
    (hstar_fresh :
      mkQ (1 / 2 + u) (1 / 2 + v)
        (by constructor <;> linarith)
        (by have := abs_lt.mp hv; constructor <;> linarith) ∉ F)
    {η_out : ℝ} (hη_out : 0 < η_out) :
    let z_star : Q := mkQ (1 / 2 + u) (1 / 2 + v)
      (by constructor <;> linarith)
      (by have := abs_lt.mp hv; constructor <;> linarith)
    ∃ p' : ℝ × ℝ, InB1 p' ∧ p'.2 / (1 - p'.1) - 1 < η_out ∧ p'.1 < 1 + 2 * u ∧
      ∃ l : List Q, z_star ∈ l ∧ FreshPath F p p' l := by
  intro z_star
  have hv_lt : |v| < 1 / 2 := by linarith
  have hd1 : d1 z_star = 1 / 2 + u := by
    rw [d1_eq]
    simp only [z_star, mkQ, add_sub_cancel_left]
    exact max_eq_left hv.le
  have hd2 : d2 z_star = 1 / 2 - u := by
    rw [d2_eq]
    simp only [z_star, mkQ, add_sub_cancel_left]
    rw [show 1 - (1 / 2 + u) = 1 / 2 - u by ring]
    exact max_eq_left (by linarith)
  have hd3 : d3 z_star = max (-u) |v| := by
    rw [d3_eq]
    simp only [z_star, mkQ, add_sub_cancel_left]
    rw [abs_of_neg hu2]
  have hd3_pos : 0 < d3 z_star := by
    rw [hd3]
    exact lt_max_of_lt_left (by linarith)
  have hd3_lt : d3 z_star < 1 / 2 := by
    rw [hd3]
    exact max_lt (by linarith) hv_lt
  set α : ℝ := (d3 z_star - 1 / 2) / u
  have hα_pos : 0 < α := div_pos_of_neg_of_neg (by linarith) hu2
  set η : ℝ := min η_out (min (1 / (1 + α)) ((-2 * u) / (1 + α)))
  have hη_pos : 0 < η := by
    refine lt_min hη_out (lt_min ?_ ?_)
    · exact div_pos one_pos (by linarith)
    · exact div_pos (by linarith) (by linarith)
  obtain ⟨p₁, hp₁, hr₁_lt, l₁, hl₁⟩ := shrink_B1 (F ∪ {z_star}) hp hη_pos
  set r : ℝ := p₁.2 / (1 - p₁.1)
  have hr_gt : 1 < r := hp₁.r_gt_one
  have hr_sub_lt1 : r - 1 < 1 / (1 + α) :=
    lt_of_lt_of_le hr₁_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_sub_lt2 : r - 1 < (-2 * u) / (1 + α) :=
    lt_of_lt_of_le hr₁_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr_sub_lt_out : r - 1 < η_out := lt_of_lt_of_le hr₁_lt (min_le_left _ _)
  set A : ℝ := (1 + α) * (r - 1)
  have hA_pos : 0 < A := mul_pos (by linarith) (by linarith)
  have hA_lt1 : A < 1 := by
    have h1α : 0 < 1 + α := by linarith
    calc A = (1 + α) * (r - 1) := rfl
      _ < (1 + α) * (1 / (1 + α)) := mul_lt_mul_of_pos_left hr_sub_lt1 h1α
      _ = 1 := by field_simp
  have hA_lt_u : A < -2 * u := by
    have h1α : 0 < 1 + α := by linarith
    calc A = (1 + α) * (r - 1) := rfl
      _ < (1 + α) * ((-2 * u) / (1 + α)) := mul_lt_mul_of_pos_left hr_sub_lt2 h1α
      _ = -2 * u := by field_simp
  set t : ℝ := (1 + A) / (2 + A)
  have ht_gt_half : 1 / 2 < t := by
    simp only [t]
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have ht_lt_710 : t < 7 / 10 := by
    simp only [t]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  -- Choose `q ∈ (max p₁.1 (19/40), 1/2)` so the jump point `z_jump` avoids `F₁`.
  set F₁ : Finset Q := F ∪ {z_star} ∪ l₁.toFinset
  set S_q : Finset ℝ := (firstCoords F₁).image (fun c => t / (2 * c))
  have hq_lo : max p₁.1 (19 / 40) < 1 / 2 := max_lt hp₁.2.1 (by norm_num)
  obtain ⟨q, ⟨hq1, hq2⟩, hq_not⟩ := exists_mem_Ioo_not_mem hq_lo S_q
  have hp1_lt_q : p₁.1 < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have h19_lt_q : 19 / 40 < q := lt_of_le_of_lt (le_max_right _ _) hq1
  let p₂ : ℝ × ℝ := (q, r * (1 - q))
  have hp₂ : InB1 p₂ := by
    refine ⟨by linarith, hq2, ?_, ?_⟩
    · simp only [p₂]; nlinarith [hr_gt]
    · simp only [p₂]; nlinarith [hp₁.r_lt]
  have hp₂_r : p₂.2 / (1 - p₂.1) = r := by
    simp only [p₂]
    have h1q : 1 - q ≠ 0 := by linarith
    field_simp
  have ht_gt_q : q < t := lt_trans hq2 ht_gt_half
  have ht_le_q : t ≤ q * (2 - q) := by nlinarith [h19_lt_q, hq2, ht_lt_710]
  obtain ⟨z_jump, hzj_x, hstep_jump⟩ := move_IIa_B1 hp₂ ht_gt_q ht_le_q
  rw [hp₂_r] at hstep_jump
  have hzj_not_F1 : z_jump ∉ F₁ := by
    apply not_mem_of_firstCoord
    intro hc
    apply hq_not
    refine Finset.mem_image.mpr ⟨z_jump.1.1, hc, ?_⟩
    rw [hzj_x]
    simp only [p₂]
    have hq_ne : q ≠ 0 := ne_of_gt (by linarith)
    have ht_ne : t ≠ 0 := ne_of_gt (by linarith)
    field_simp [hq_ne, ht_ne]
  -- Walk from `p₁` to `p₂` avoiding `F₁ ∪ {z_jump}`, so `z_jump` is fresh after `l₂` too!
  obtain ⟨l₂, hl₂⟩ := walk_up_B1 (F₁ ∪ {z_jump}) hp₁ hp1_lt_q hq2
  have hl₂_F1 : FreshPath F₁ p₁ p₂ l₂ := hl₂.mono Finset.subset_union_left
  have hzj_fresh : z_jump ∉ F₁ ∪ l₂.toFinset := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hF1 | hl2m
    · exact hzj_not_F1 hF1
    · exact hl₂.2.2 z_jump (List.mem_toFinset.mp hl2m)
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  -- Now take the target step `z_star` from `p₃ = (t, r * (1 - t))`!
  let p₃ : ℝ × ℝ := (t, r * (1 - t))
  let p₄ : ℝ × ℝ := (t * (1 + 2 * u), r * (1 - t) * (1 - 2 * u))
  have hstep_star : ValidStep p₃ p₄ z_star := by
    have h2A : 2 + A ≠ 0 := by linarith only [hA_pos]
    have hu_ne : u ≠ 0 := ne_of_lt hu2
    have hd3_eq_α : d3 z_star = 1 / 2 + α * u := by
      have : α * u = d3 z_star - 1 / 2 := div_mul_cancel₀ _ hu_ne
      linarith only [this]
    refine ⟨?_, ?_, ?_⟩
    · rw [hd1, hd2, hd3_eq_α]
      change t * (1 / 2 + u) + (r * (1 - t)) * (1 / 2 - u) +
        (1 - t - r * (1 - t)) * (1 / 2 + α * u) = 1 / 2
      have hA_eq : A = (1 + α) * (r - 1) := rfl
      have ht_eq : t = (1 + A) / (2 + A) := rfl
      rw [ht_eq]
      field_simp [h2A]
      rw [hA_eq]
      ring
    · rw [hd1]; change t * (1 + 2 * u) = 2 * t * (1 / 2 + u); ring
    · rw [hd2]; change r * (1 - t) * (1 - 2 * u) = 2 * (r * (1 - t)) * (1 / 2 - u); ring
  have hp₄1_pos : 0 < p₄.1 := mul_pos (by linarith only [ht_gt_half]) (by linarith only [hu1])
  have hp₄1_lt_u : p₄.1 < 1 + 2 * u := by
    change t * (1 + 2 * u) < 1 + 2 * u
    have h12u : 0 < 1 + 2 * u := by linarith only [hu1]
    nlinarith only [ht_lt_710, h12u]
  have hp₄1_lt_half : p₄.1 < 1 / 2 := by
    change ((1 + A) / (2 + A)) * (1 + 2 * u) < 1 / 2
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith only [hA_pos]) (by norm_num)]
    nlinarith only [hA_pos, hA_lt_u, hu2]
  have hp₄_sum_gt : 1 - p₄.1 < p₄.2 := by
    have h3 : 1 - p₄.1 - p₄.2 = 2 * (1 - p₃.1 - p₃.2) * d3 z_star := hstep_star.sum_eq
    have hp₃_sum : 1 - p₃.1 - p₃.2 < 0 := by
      have h2A_pos : 0 < 2 + A := by linarith only [hA_pos]
      have h2A_ne : 2 + A ≠ 0 := ne_of_gt h2A_pos
      have hcalc : 1 - p₃.1 - p₃.2 = -(r - 1) / (2 + A) := by
        change 1 - (1 + A) / (2 + A) - r * (1 - (1 + A) / (2 + A)) = -(r - 1) / (2 + A)
        field_simp [h2A_ne]
        ring
      rw [hcalc]
      exact div_neg_of_neg_of_pos (by linarith only [hr_gt]) h2A_pos
    nlinarith only [h3, hp₃_sum, hd3_pos]
  have hp₄_r_lt : p₄.2 / (1 - p₄.1) < r := by
    have h1p4 : 0 < 1 - p₄.1 := by linarith only [hp₄1_lt_half]
    rw [div_lt_iff₀ h1p4]
    have h2A_pos : 0 < 2 + A := by linarith only [hA_pos]
    have h2A_ne : 2 + A ≠ 0 := ne_of_gt h2A_pos
    have hdiff : r * (1 - p₄.1) - p₄.2 = r * (-2 * u * A) / (2 + A) := by
      change r * (1 - (1 + A) / (2 + A) * (1 + 2 * u)) -
        r * (1 - (1 + A) / (2 + A)) * (1 - 2 * u) = r * (-2 * u * A) / (2 + A)
      field_simp [h2A_ne]
      ring
    have hpos : 0 < r * (-2 * u * A) / (2 + A) :=
      div_pos (mul_pos (by linarith only [hr_gt]) (by nlinarith only [hu2, hA_pos])) h2A_pos
    linarith only [hdiff, hpos]
  have hp₄B1 : InB1 p₄ := by
    refine ⟨hp₄1_pos, hp₄1_lt_half, hp₄_sum_gt, ?_⟩
    have h1p4 : 0 < 1 - p₄.1 := by linarith only [hp₄1_lt_half]
    have hr_lt : p₄.2 / (1 - p₄.1) < 3 / 2 := lt_trans hp₄_r_lt hp₁.r_lt
    exact (div_lt_iff₀ h1p4).mp hr_lt
  have hpath12 : FreshPath (F ∪ {z_star}) p p₂ (l₁ ++ l₂) := hl₁.append hl₂_F1
  have hpath123 : FreshPath (F ∪ {z_star}) p p₃ ((l₁ ++ l₂) ++ [z_jump]) := by
    refine hpath12.append (FreshPath.single hstep_jump ?_)
    intro hm
    apply hzj_fresh
    rcases Finset.mem_union.mp hm with hFz | hl12
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hFz)
    · rw [List.toFinset_append] at hl12
      rcases Finset.mem_union.mp hl12 with hl1m | hl2m
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hl1m)
      · exact Finset.mem_union_right _ hl2m
  have hzstar_fresh : z_star ∉ F ∪ ((l₁ ++ l₂) ++ [z_jump]).toFinset := by
    intro hm
    rcases Finset.mem_union.mp hm with hF | hl
    · exact hstar_fresh hF
    · exact hpath123.2.2 z_star (List.mem_toFinset.mp hl)
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hpath_all : FreshPath F p p₄ (((l₁ ++ l₂) ++ [z_jump]) ++ [z_star]) :=
    (hpath123.mono Finset.subset_union_left).append (FreshPath.single hstep_star hzstar_fresh)
  exact ⟨p₄, hp₄B1, by linarith only [hp₄_r_lt, hr_sub_lt_out], hp₄1_lt_u,
    ((l₁ ++ l₂) ++ [z_jump]) ++ [z_star], by simp, hpath_all⟩

/-- Hit any target `z_star = (1/2 + u, 1/2 + v)` in Region II (`u > 0`, `1/2 - u < |v| < 1/2`,
and `p1_0 * (1 + 2 * u) ≠ 1 / 2`) from `p ∈ B1`, returning to `B1`. -/
private lemma hit_regionII_pos (F : Finset Q) {p : ℝ × ℝ} (hp : InB1 p)
    {u v : ℝ} (hu1 : 0 < u) (hu2 : u < 1 / 2)
    (hv1 : 1 / 2 - u < |v|) (hv2 : |v| < 1 / 2)
    (hne : ((1 / 2 - |v|) / (1 / 2 + u - |v|)) * (1 + 2 * u) ≠ 1 / 2)
    (hstar_fresh :
      mkQ (1 / 2 + u) (1 / 2 + v)
        (by constructor <;> linarith)
        (by have := abs_lt.mp hv2; constructor <;> linarith) ∉ F) :
    let z_star : Q := mkQ (1 / 2 + u) (1 / 2 + v)
      (by constructor <;> linarith)
      (by have := abs_lt.mp hv2; constructor <;> linarith)
    ∃ p' : ℝ × ℝ, InB1 p' ∧ ∃ l : List Q, z_star ∈ l ∧ FreshPath F p p' l := by
  intro z_star
  set av : ℝ := |v|
  have hav_pos : 0 < av := by linarith
  have hden0_pos : 0 < 1 / 2 + u - av := by linarith
  set p1_0 : ℝ := (1 / 2 - av) / (1 / 2 + u - av)
  have hp10_pos : 0 < p1_0 := div_pos (by linarith) hden0_pos
  have hp10_lt_half : p1_0 < 1 / 2 := by
    simp only [p1_0]
    rw [div_lt_div_iff₀ hden0_pos (by norm_num)]
    linarith
  set extra : ℝ := max 0 (u - av)
  have hextra_nonneg : 0 ≤ extra := le_max_left _ _
  have hd1 : d1 z_star = 1 / 2 + u := by
    rw [d1_eq]
    simp only [z_star, mkQ, add_sub_cancel_left]
    exact max_eq_left (by linarith)
  have hd2 : d2 z_star = av := by
    rw [d2_eq]
    simp only [z_star, mkQ, add_sub_cancel_left]
    rw [show 1 - (1 / 2 + u) = 1 / 2 - u by ring]
    exact max_eq_right hv1.le
  have hd3 : d3 z_star = av + extra := by
    rw [d3_eq]
    simp only [z_star, mkQ, add_sub_cancel_left, abs_of_pos hu1]
    simp only [av, extra]
    rw [max_comm]
    rcases le_or_gt u |v| with h | h
    · rw [max_eq_left h, max_eq_left (by linarith), add_zero]
    · rw [max_eq_right h.le, max_eq_right (by linarith)]; ring
  have hd3_pos : 0 < d3 z_star := by linarith
  -- Define the smooth functions of `r` near `r = 1`.
  let f : ℝ → ℝ := fun r => 1 - u / (1 / 2 + u - av + (r - 1) * extra)
  let g1 : ℝ → ℝ := fun r => f r * (1 + 2 * u)
  let g2 : ℝ → ℝ := fun r => r * (1 - f r) * (2 * av)
  have hden0_ne : 1 / 2 + u - av ≠ 0 := ne_of_gt hden0_pos
  have hf1 : f 1 = p1_0 := by
    simp only [f, p1_0, sub_self, zero_mul, add_zero]
    rw [one_sub_div hden0_ne]
    congr 1
    ring
  have hg_sum : g1 1 + g2 1 = 1 := by
    simp only [g1, g2, hf1, p1_0, one_mul]
    rw [one_sub_div hden0_ne]
    have hcomb : (1 / 2 - av) / (1 / 2 + u - av) * (1 + 2 * u) +
        (1 / 2 + u - av - (1 / 2 - av)) / (1 / 2 + u - av) * (2 * av) =
        ((1 / 2 - av) * (1 + 2 * u) + (1 / 2 + u - av - (1 / 2 - av)) * (2 * av)) /
          (1 / 2 + u - av) := by ring
    rw [hcomb, div_eq_iff hden0_ne]
    ring
  have hden_cont : ContinuousAt (fun r : ℝ => 1 / 2 + u - av + (r - 1) * extra) 1 := by
    fun_prop
  have hden_ne : (1 / 2 + u - av + ((1 : ℝ) - 1) * extra) ≠ 0 := by linarith
  have hf_cont : ContinuousAt f 1 := by
    exact continuousAt_const.sub (continuousAt_const.div hden_cont hden_ne)
  have hg1_cont : ContinuousAt g1 1 := hf_cont.mul continuousAt_const
  have hg2_cont : ContinuousAt g2 1 :=
    (continuousAt_id.mul (continuousAt_const.sub hf_cont)).mul continuousAt_const
  -- By continuity at `r = 1`, find `η_r > 0` so for all `r ∈ (1, 1 + η_r)` we get the desired bounds.
  have hη_ex : ∃ η_r > 0, ∀ r : ℝ, 1 < r → r < 1 + η_r →
      f r < 1 / 2 ∧
      ((g1 1 < 1 / 2 ∧ g1 r < 1 / 2 ∧ g2 r < (3 / 2) * (1 - g1 r)) ∨
       (1 / 2 < g1 1 ∧ g2 r < 1 / 2 ∧ g1 r < (3 / 2) * (1 - g2 r))) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hg1_lt : g1 1 < 1 / 2 := by simpa only [g1, hf1] using hlt
      have hg2_lt : g2 1 < (3 / 2) * (1 - g1 1) := by linarith
      have h1 : ∀ᶠ r in nhds (1 : ℝ), f r < 1 / 2 :=
        hf_cont.eventually (gt_mem_nhds (by rw [hf1]; exact hp10_lt_half))
      have h2 : ∀ᶠ r in nhds (1 : ℝ), g1 r < 1 / 2 :=
        hg1_cont.eventually (gt_mem_nhds hg1_lt)
      have h3 : ∀ᶠ r in nhds (1 : ℝ), g2 r < (3 / 2) * (1 - g1 r) := by
        have hc : ContinuousAt (fun r => (3 / 2) * (1 - g1 r) - g2 r) 1 :=
          (continuousAt_const.mul (continuousAt_const.sub hg1_cont)).sub hg2_cont
        have hev := hc.eventually (lt_mem_nhds (show (0 : ℝ) < (3 / 2) * (1 - g1 1) - g2 1 by linarith))
        exact hev.mono fun r hr => by linarith
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
      refine ⟨ε, hε, fun r hr1 hr2 => ?_⟩
      have hdist : dist r 1 < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
      obtain ⟨ha, hb, hc⟩ := hball hdist
      exact ⟨ha, Or.inl ⟨hg1_lt, hb, hc⟩⟩
    · have hg1_gt : 1 / 2 < g1 1 := by simpa only [g1, hf1] using hgt
      have hg2_lt : g2 1 < 1 / 2 := by linarith
      have hg1_lt2 : g1 1 < (3 / 2) * (1 - g2 1) := by linarith
      have h1 : ∀ᶠ r in nhds (1 : ℝ), f r < 1 / 2 :=
        hf_cont.eventually (gt_mem_nhds (by rw [hf1]; exact hp10_lt_half))
      have h2 : ∀ᶠ r in nhds (1 : ℝ), g2 r < 1 / 2 :=
        hg2_cont.eventually (gt_mem_nhds hg2_lt)
      have h3 : ∀ᶠ r in nhds (1 : ℝ), g1 r < (3 / 2) * (1 - g2 r) := by
        have hc : ContinuousAt (fun r => (3 / 2) * (1 - g2 r) - g1 r) 1 :=
          (continuousAt_const.mul (continuousAt_const.sub hg2_cont)).sub hg1_cont
        have hev := hc.eventually (lt_mem_nhds (show (0 : ℝ) < (3 / 2) * (1 - g2 1) - g1 1 by linarith))
        exact hev.mono fun r hr => by linarith
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
      refine ⟨ε, hε, fun r hr1 hr2 => ?_⟩
      have hdist : dist r 1 < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
      obtain ⟨ha, hb, hc⟩ := hball hdist
      exact ⟨ha, Or.inr ⟨hg1_gt, hb, hc⟩⟩
  obtain ⟨η_r, hη_r_pos, hη_r⟩ := hη_ex
  -- Pick `u0 ∈ ((p1_0 / 2 - 1) / 2, (p1_0 - 1) / 2)` so `(1/2 + u0, 1/2) ∉ F ∪ {z_star}`.
  set S_u0 : Finset ℝ := (firstCoords (F ∪ {z_star})).image (fun c => c - 1 / 2)
  have hu0_iv : (p1_0 / 2 - 1) / 2 < (p1_0 - 1) / 2 := by linarith
  obtain ⟨u0, ⟨hu0_lo, hu0_hi⟩, hu0_not⟩ := exists_mem_Ioo_not_mem hu0_iv S_u0
  have hu0_gt : -(1 / 2) < u0 := by linarith
  have hu0_neg : u0 < 0 := by linarith
  have hv0 : |(0 : ℝ)| < 1 / 2 + u0 := by rw [abs_zero]; linarith
  let z0 : Q := mkQ (1 / 2 + u0) (1 / 2 + 0)
    (by constructor <;> linarith)
    (by have := abs_lt.mp hv0; constructor <;> linarith)
  have hz0_fresh : z0 ∉ F ∪ {z_star} := by
    apply not_mem_of_firstCoord
    intro hc
    apply hu0_not
    refine Finset.mem_image.mpr ⟨z0.1.1, hc, ?_⟩
    simp [z0, mkQ]
  obtain ⟨p₁, hp₁, hr₁_lt, hp₁_lt_u0, l₁, _, hl₁⟩ :=
    hit_regionI_neg (F ∪ {z_star}) hp hu0_gt hu0_neg hv0 hz0_fresh hη_r_pos
  set r : ℝ := p₁.2 / (1 - p₁.1)
  have hr_gt : 1 < r := hp₁.r_gt_one
  have hr_lt : r < 1 + η_r := by linarith
  obtain ⟨hfr_lt, hcases⟩ := hη_r r hr_gt hr_lt
  have hfr_ge_p10 : p1_0 ≤ f r := by
    rw [← hf1]
    simp only [f]
    have hden_r : 0 < 1 / 2 + u - av + (r - 1) * extra := by nlinarith
    have hle : 1 / 2 + u - av + (1 - 1) * extra ≤ 1 / 2 + u - av + (r - 1) * extra := by nlinarith
    have hdiv : u / (1 / 2 + u - av + (r - 1) * extra) ≤ u / (1 / 2 + u - av + (1 - 1) * extra) :=
      div_le_div_of_nonneg_left hu1.le (by linarith) hle
    linarith
  have hp1_lt_fr : p₁.1 < f r := by linarith
  set F₁ : Finset Q := F ∪ {z_star} ∪ l₁.toFinset
  obtain ⟨l₂, hl₂⟩ := walk_up_B1 F₁ hp₁ hp1_lt_fr hfr_lt
  let p₂ : ℝ × ℝ := (f r, r * (1 - f r))
  let p₃ : ℝ × ℝ := (g1 r, g2 r)
  have hstep_star : ValidStep p₂ p₃ z_star := by
    set D : ℝ := 1 / 2 + u - av + (r - 1) * extra with hD_def
    have hD_ne : D ≠ 0 :=
      ne_of_gt (by rw [hD_def]; nlinarith only [hden0_pos, hr_gt, hextra_nonneg])
    refine ⟨?_, ?_, ?_⟩
    · rw [hd1, hd2, hd3]
      change f r * (1 / 2 + u) + r * (1 - f r) * av +
        (1 - f r - r * (1 - f r)) * (av + extra) = 1 / 2
      have h1fr : 1 - f r = u / D := by
        simp only [f, ← hD_def]; ring
      have hfr : f r = 1 - u / D := by
        simp only [f, ← hD_def]
      have hlin : f r * (1 / 2 + u) + r * (1 - f r) * av +
          (1 - f r - r * (1 - f r)) * (av + extra) =
          (1 / 2 + u) - (1 - f r) * D := by
        rw [hD_def]; ring
      rw [hlin, h1fr, div_mul_cancel₀ _ hD_ne]
      ring
    · rw [hd1]; change f r * (1 + 2 * u) = 2 * f r * (1 / 2 + u); ring
    · rw [hd2]; change r * (1 - f r) * (2 * av) = 2 * (r * (1 - f r)) * av; ring
  have hp₃_sum_gt : 1 < p₃.1 + p₃.2 := by
    have h3 : 1 - p₃.1 - p₃.2 = 2 * (1 - p₂.1 - p₂.2) * d3 z_star := hstep_star.sum_eq
    have hp₂_sum : 1 - p₂.1 - p₂.2 < 0 := by
      change 1 - f r - r * (1 - f r) < 0
      have h1f : 0 < 1 - f r := by linarith only [hfr_lt]
      nlinarith only [hr_gt, h1f]
    nlinarith only [h3, hp₂_sum, hd3_pos]
  have hp₃1_pos : 0 < p₃.1 :=
    mul_pos (by linarith only [hp10_pos, hfr_ge_p10]) (by linarith only [hu1])
  have hp₃2_pos : 0 < p₃.2 :=
    mul_pos (mul_pos (by linarith only [hr_gt]) (by linarith only [hfr_lt])) (by linarith only [hav_pos])
  have hpath12 : FreshPath (F ∪ {z_star}) p p₂ (l₁ ++ l₂) := hl₁.append hl₂
  have hzstar_fresh : z_star ∉ F ∪ (l₁ ++ l₂).toFinset := by
    intro hm
    rcases Finset.mem_union.mp hm with hF | hl
    · exact hstar_fresh hF
    · exact hpath12.2.2 z_star (List.mem_toFinset.mp hl)
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hpath123 : FreshPath F p p₃ ((l₁ ++ l₂) ++ [z_star]) :=
    (hpath12.mono Finset.subset_union_left).append (FreshPath.single hstep_star hzstar_fresh)
  rcases hcases with ⟨_, hg1_lt, hg2_lt⟩ | ⟨_, hg2_lt, hg1_lt⟩
  · have hp₃B1 : InB1 p₃ := ⟨hp₃1_pos, hg1_lt, by linarith only [hp₃_sum_gt], hg2_lt⟩
    exact ⟨p₃, hp₃B1, (l₁ ++ l₂) ++ [z_star], by simp, hpath123⟩
  · have hp₃B2 : InB2 p₃ := ⟨hp₃2_pos, hg2_lt, by linarith only [hp₃_sum_gt], hg1_lt⟩
    obtain ⟨p₄, hp₄B1, _, l₃, hl₃⟩ :=
      bounce_B2_to_B1 (F ∪ ((l₁ ++ l₂) ++ [z_star]).toFinset) hp₃B2
    exact ⟨p₄, hp₄B1, ((l₁ ++ l₂) ++ [z_star]) ++ l₃, by simp, hpath123.append hl₃⟩

/-- The dense set of good target points in `Q`. -/
private def IsGood (z : Q) : Prop :=
  -(1 / 2) < z.1.1 - 1 / 2 ∧ z.1.1 - 1 / 2 < 1 / 2 ∧
  -(1 / 2) < z.2.1 - 1 / 2 ∧ z.2.1 - 1 / 2 < 1 / 2 ∧
  z.1.1 - 1 / 2 ≠ 0 ∧ |z.2.1 - 1 / 2| ≠ 1 / 2 - |z.1.1 - 1 / 2| ∧
  ((1 / 2 - |z.2.1 - 1 / 2|) / (1 / 2 + |z.1.1 - 1 / 2| - |z.2.1 - 1 / 2|)) *
    (1 + 2 * |z.1.1 - 1 / 2|) ≠ 1 / 2

/-- From any `p ∈ B1`, we can hit any good target `z_star ∉ F` with a fresh path returning to `B1`. -/
private lemma hit_good_target (F : Finset Q) {p : ℝ × ℝ} (hp : InB1 p)
    {z_star : Q} (hgood : IsGood z_star) (hfresh : z_star ∉ F) :
    ∃ p' : ℝ × ℝ, InB1 p' ∧ ∃ l : List Q, z_star ∈ l ∧ FreshPath F p p' l := by
  set u : ℝ := z_star.1.1 - 1 / 2 with hu_def
  set v : ℝ := z_star.2.1 - 1 / 2 with hv_def
  simp only [IsGood, ← hu_def, ← hv_def] at hgood
  rcases hgood with ⟨hu1, hu2, hv1, hv2, hu_ne, hv_ne, hcurve⟩
  have hv_abs : |v| < 1 / 2 := abs_lt.mpr ⟨hv1, hv2⟩
  have hz_eq : z_star = mkQ (1 / 2 + u) (1 / 2 + v)
      (by constructor <;> linarith) (by constructor <;> linarith) := by
    rcases z_star with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    ext <;> simp [mkQ, u, v]
  rcases lt_or_gt_of_ne hv_ne with hreg1 | hreg2
  · -- Region I: `|v| < 1/2 - |u|`.
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have hv' : |v| < 1 / 2 + u := by rw [abs_of_neg hu_neg] at hreg1; linarith
      obtain ⟨p', hp', _, _, l, hmem, hfp⟩ :=
        hit_regionI_neg F hp hu1 hu_neg hv' (by convert hfresh using 2; exact hz_eq.symm) one_pos
      exact ⟨p', hp', l, by convert hmem using 1, hfp⟩
    · -- Reflect: bounce to `B2`, hit `reflectQ z_star` via `hit_regionI_neg`, bounce back to `B1`.
      obtain ⟨p₁, hp₁B2, _, l₁, hl₁⟩ := bounce_B1_to_B2 (F ∪ {z_star}) hp
      set F₁ : Finset Q := F ∪ l₁.toFinset
      have hstar_not_F1 : z_star ∉ F₁ := by
        intro hm
        rcases Finset.mem_union.mp hm with hF | hl
        · exact hfresh hF
        · exact hl₁.2.2 z_star (List.mem_toFinset.mp hl)
            (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      have href_eq : reflectQ z_star = mkQ (1 / 2 + (-u)) (1 / 2 + v)
          (by constructor <;> linarith) (by constructor <;> linarith) := by
        rcases z_star with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        ext
        · simp [reflectQ, mkQ, u]; ring
        · simp [reflectQ, mkQ, v]
      have href_fresh : reflectQ z_star ∉ F₁.image reflectQ := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨w, hw, hw_eq⟩
        exact hstar_not_F1 (reflectQ_injective hw_eq ▸ hw)
      have hv' : |v| < 1 / 2 + (-u) := by rw [abs_of_pos hu_pos] at hreg1; linarith
      obtain ⟨q₂, hq₂B1, _, _, l₂, hmem₂, hl₂⟩ :=
        hit_regionI_neg (F₁.image reflectQ) hp₁B2 (by linarith) (by linarith) hv'
          (by convert href_fresh using 2; exact href_eq.symm) one_pos
      let p₂ : ℝ × ℝ := (q₂.2, q₂.1)
      have hp₂B2 : InB2 p₂ := by simpa [InB2, p₂] using hq₂B1
      have hl₂_ref : FreshPath F₁ p₁ p₂ (l₂.map reflectQ) :=
        FreshPath.reflect (p := p₁) (p' := p₂) (by simpa [p₂] using hl₂)
      have hmem₂_ref : z_star ∈ l₂.map reflectQ := by
        refine List.mem_map.mpr ⟨reflectQ z_star, ?_, reflectQ_involutive z_star⟩
        convert hmem₂ using 1
      have h12 : FreshPath F p p₂ (l₁ ++ l₂.map reflectQ) :=
        (hl₁.mono Finset.subset_union_left).append hl₂_ref
      obtain ⟨p₃, hp₃B1, _, l₃, hl₃⟩ :=
        bounce_B2_to_B1 (F ∪ (l₁ ++ l₂.map reflectQ).toFinset) hp₂B2
      exact ⟨p₃, hp₃B1, (l₁ ++ l₂.map reflectQ) ++ l₃, by simp [hmem₂_ref], h12.append hl₃⟩
  · -- Region II or Region III: `|v| > 1/2 - |u|`.
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · -- Region III (`u < 0`): reflect via `B2`.
      obtain ⟨p₁, hp₁B2, _, l₁, hl₁⟩ := bounce_B1_to_B2 (F ∪ {z_star}) hp
      set F₁ : Finset Q := F ∪ l₁.toFinset
      have hstar_not_F1 : z_star ∉ F₁ := by
        intro hm
        rcases Finset.mem_union.mp hm with hF | hl
        · exact hfresh hF
        · exact hl₁.2.2 z_star (List.mem_toFinset.mp hl)
            (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      have href_eq : reflectQ z_star = mkQ (1 / 2 + (-u)) (1 / 2 + v)
          (by constructor <;> linarith) (by constructor <;> linarith) := by
        rcases z_star with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        ext
        · simp [reflectQ, mkQ, u]; ring
        · simp [reflectQ, mkQ, v]
      have href_fresh : reflectQ z_star ∉ F₁.image reflectQ := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨w, hw, hw_eq⟩
        exact hstar_not_F1 (reflectQ_injective hw_eq ▸ hw)
      have hv1' : 1 / 2 - (-u) < |v| := by rw [abs_of_neg hu_neg] at hreg2; linarith
      have hcurve' : ((1 / 2 - |v|) / (1 / 2 + (-u) - |v|)) * (1 + 2 * (-u)) ≠ 1 / 2 := by
        rw [abs_of_neg hu_neg] at hcurve; exact hcurve
      obtain ⟨q₂, hq₂B1, l₂, hmem₂, hl₂⟩ :=
        hit_regionII_pos (F₁.image reflectQ) hp₁B2 (by linarith) (by linarith) hv1' hv_abs hcurve'
          (by convert href_fresh using 2; exact href_eq.symm)
      let p₂ : ℝ × ℝ := (q₂.2, q₂.1)
      have hp₂B2 : InB2 p₂ := by simpa [InB2, p₂] using hq₂B1
      have hl₂_ref : FreshPath F₁ p₁ p₂ (l₂.map reflectQ) :=
        FreshPath.reflect (p := p₁) (p' := p₂) (by simpa [p₂] using hl₂)
      have hmem₂_ref : z_star ∈ l₂.map reflectQ := by
        refine List.mem_map.mpr ⟨reflectQ z_star, ?_, reflectQ_involutive z_star⟩
        convert hmem₂ using 1
      have h12 : FreshPath F p p₂ (l₁ ++ l₂.map reflectQ) :=
        (hl₁.mono Finset.subset_union_left).append hl₂_ref
      obtain ⟨p₃, hp₃B1, _, l₃, hl₃⟩ :=
        bounce_B2_to_B1 (F ∪ (l₁ ++ l₂.map reflectQ).toFinset) hp₂B2
      exact ⟨p₃, hp₃B1, (l₁ ++ l₂.map reflectQ) ++ l₃, by simp [hmem₂_ref], h12.append hl₃⟩
    · -- Region II (`u > 0`).
      have hv1' : 1 / 2 - u < |v| := by rw [abs_of_pos hu_pos] at hreg2; linarith
      have hcurve' : ((1 / 2 - |v|) / (1 / 2 + u - |v|)) * (1 + 2 * u) ≠ 1 / 2 := by
        rw [abs_of_pos hu_pos] at hcurve; exact hcurve
      obtain ⟨p', hp', l, hmem, hfp⟩ :=
        hit_regionII_pos F hp hu_pos hu2 hv1' hv_abs hcurve'
          (by convert hfresh using 2; exact hz_eq.symm)
      exact ⟨p', hp', l, by convert hmem using 1, hfp⟩

/-- Every open ball in `Q` contains a good point outside any given finset `F`. -/
private lemma exists_good_near (z₀ : Q) {ε : ℝ} (hε : 0 < ε) (F : Finset Q) :
    ∃ z : Q, IsGood z ∧ z ∉ F ∧ dist z z₀ < ε := by
  set u0 : ℝ := z₀.1.1 - 1 / 2 with hu0_def
  set v0 : ℝ := z₀.2.1 - 1 / 2 with hv0_def
  have hu0_lo : -(1 / 2) ≤ u0 := by linarith [z₀.1.2.1, hu0_def]
  have hu0_hi : u0 ≤ 1 / 2 := by linarith [z₀.1.2.2, hu0_def]
  have hv0_lo : -(1 / 2) ≤ v0 := by linarith [z₀.2.2.1, hv0_def]
  have hv0_hi : v0 ≤ 1 / 2 := by linarith [z₀.2.2.2, hv0_def]
  have hu_iv : max (-(1 / 2)) (u0 - ε) < min (1 / 2) (u0 + ε) := by
    apply lt_min
    · exact max_lt (by norm_num) (by linarith)
    · exact max_lt (by linarith) (by linarith)
  set S_u : Finset ℝ := insert 0 ((firstCoords F).image (fun c => c - 1 / 2))
  obtain ⟨u, ⟨hu_lo, hu_hi⟩, hu_not⟩ := exists_mem_Ioo_not_mem hu_iv S_u
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h] at hu_not
    exact hu_not (Finset.mem_insert_self 0 _)
  have hu_gt : -(1 / 2) < u := lt_of_le_of_lt (le_max_left _ _) hu_lo
  have hu_lt : u < 1 / 2 := lt_of_lt_of_le hu_hi (min_le_left _ _)
  have hu_dist : |u - u0| < ε := by
    rw [abs_lt]
    constructor
    · linarith [le_max_right (-(1 / 2)) (u0 - ε)]
    · linarith [min_le_right (1 / 2) (u0 + ε)]
  have hv_iv : max (-(1 / 2)) (v0 - ε) < min (1 / 2) (v0 + ε) := by
    apply lt_min
    · exact max_lt (by norm_num) (by linarith)
    · exact max_lt (by linarith) (by linarith)
  set c1 : ℝ := 1 / 2 - |u|
  set c2 : ℝ := (1 / 2 + |u|) / (1 + 4 * |u|)
  set S_v : Finset ℝ := {c1, -c1, c2, -c2}
  obtain ⟨v, ⟨hv_lo, hv_hi⟩, hv_not⟩ := exists_mem_Ioo_not_mem hv_iv S_v
  have hv_gt : -(1 / 2) < v := lt_of_le_of_lt (le_max_left _ _) hv_lo
  have hv_lt : v < 1 / 2 := lt_of_lt_of_le hv_hi (min_le_left _ _)
  have hv_dist : |v - v0| < ε := by
    rw [abs_lt]
    constructor
    · linarith [le_max_right (-(1 / 2)) (v0 - ε)]
    · linarith [min_le_right (1 / 2) (v0 + ε)]
  have hv_ne1 : |v| ≠ c1 := by
    intro h
    rcases eq_or_eq_neg_of_abs_eq h with h1 | h2
    · exact hv_not (by simp [S_v, h1])
    · exact hv_not (by simp [S_v, h2])
  have hv_ne2 : |v| ≠ c2 := by
    intro h
    rcases eq_or_eq_neg_of_abs_eq h with h1 | h2
    · exact hv_not (by simp [S_v, h1])
    · exact hv_not (by simp [S_v, h2])
  let z : Q := mkQ (1 / 2 + u) (1 / 2 + v)
    (by constructor <;> linarith) (by constructor <;> linarith)
  have hgood : IsGood z := by
    simp only [IsGood, z, mkQ, add_sub_cancel_left]
    refine ⟨hu_gt, hu_lt, hv_gt, hv_lt, hu_ne, hv_ne1, ?_⟩
    intro heq
    have hden_pos : 0 < 1 / 2 + |u| - |v| := by
      have hav : |v| < 1 / 2 := abs_lt.mpr ⟨hv_gt, hv_lt⟩
      have hau : 0 < |u| := abs_pos.mpr hu_ne
      linarith
    have hmul : (1 / 2 - |v|) * (1 + 2 * |u|) = (1 / 2) * (1 / 2 + |u| - |v|) := by
      have h1 : (1 / 2 - |v|) * (1 + 2 * |u|) / (1 / 2 + |u| - |v|) = 1 / 2 := by
        rw [← div_mul_eq_mul_div]; exact heq
      exact (div_eq_iff (ne_of_gt hden_pos)).mp h1
    apply hv_ne2
    simp only [c2]
    have h14 : 0 < 1 + 4 * |u| := by linarith [abs_nonneg u]
    rw [eq_div_iff (ne_of_gt h14)]
    linarith
  have hz_fresh : z ∉ F := by
    apply not_mem_of_firstCoord
    intro hc
    apply hu_not
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z.1.1, hc, ?_⟩)
    simp [z, mkQ]
  have hdist : dist z z₀ < ε := by
    rw [dist_Q_eq]
    simp only [z, mkQ]
    rw [show 1 / 2 + u - z₀.1.1 = u - u0 by simp [u0]; ring]
    rw [show 1 / 2 + v - z₀.2.1 = v - v0 by simp [v0]; ring]
    exact max_lt hu_dist hv_dist
  exact ⟨z, hgood, hz_fresh, hdist⟩

/-! ### Assembling the injective dense sequence `z : ℕ → Q` and interleaving `y : ℕ → X` -/

private def p0 : ℝ × ℝ := (1 / 4, 7 / 8)

private lemma p0_inB1 : InB1 p0 := by
  simp only [InB1, p0]
  norm_num

/-- Cumulative stage state for constructing `z : ℕ → Q`. -/
private structure StageState where
  p : ℝ × ℝ
  hp : InB1 p
  used : List Q
  hpath : ValidPath p0 p used
  hnodup : used.Nodup

/-- Advance a `StageState` to visit a fresh good point within `ε` of `z₀`. -/
private noncomputable def nextStage (st : StageState) (z₀ : Q) (ε : ℝ) (hε : 0 < ε) :
    { st' : StageState // ∃ l : List Q, st'.used = st.used ++ l ∧ ∃ z ∈ l, dist z z₀ < ε } := by
  have hex : ∃ z : Q, IsGood z ∧ z ∉ st.used.toFinset ∧ dist z z₀ < ε :=
    exists_good_near z₀ hε st.used.toFinset
  let z_star : Q := Classical.choose hex
  have hz_spec := Classical.choose_spec hex
  have hhit : ∃ p' : ℝ × ℝ, InB1 p' ∧ ∃ l : List Q, z_star ∈ l ∧
      FreshPath st.used.toFinset st.p p' l :=
    hit_good_target st.used.toFinset st.hp hz_spec.1 hz_spec.2.1
  let p' : ℝ × ℝ := Classical.choose hhit
  have hp'_spec := Classical.choose_spec hhit
  let l : List Q := Classical.choose hp'_spec.2
  have hl_spec := Classical.choose_spec hp'_spec.2
  have hnodup' : (st.used ++ l).Nodup := by
    rw [List.nodup_append]
    refine ⟨st.hnodup, hl_spec.2.2.1, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact hl_spec.2.2.2 x hy (List.mem_toFinset.mpr hx)
  refine ⟨⟨p', hp'_spec.1, st.used ++ l, st.hpath.append hl_spec.2.1, hnodup'⟩,
    l, rfl, z_star, hl_spec.1, hz_spec.2.2⟩

/-- Recursive step function tracking the state along an arbitrary sequence `z : ℕ → Q`. -/
private def stateSeq (z : ℕ → Q) : ℕ → ℝ × ℝ
  | 0 => p0
  | n + 1 => (2 * (stateSeq z n).1 * d1 (z n), 2 * (stateSeq z n).2 * d2 (z n))

private lemma validStep_of_validPath {p q : ℝ × ℝ} {l : List Q} (h : ValidPath p q l)
    {z : ℕ → Q} (hprefix : ∀ j (hj : j < l.length), z j = l[j])
    (hp : stateSeq z 0 = p) :
    ∀ j, j < l.length → ValidStep (stateSeq z j) (stateSeq z (j + 1)) (z j) := by
  have hgen : ∀ (k : ℕ) (p₁ q₁ : ℝ × ℝ) (l₁ : List Q),
      ValidPath p₁ q₁ l₁ →
      stateSeq z k = p₁ →
      (∀ j (hj : j < l₁.length), z (k + j) = l₁[j]) →
      ∀ j, j < l₁.length →
        ValidStep (stateSeq z (k + j)) (stateSeq z (k + j + 1)) (z (k + j)) := by
    intro k p₁ q₁ l₁
    induction l₁ generalizing k p₁ with
    | nil =>
      intro _ _ _ j hj
      simp at hj
    | cons a as ih =>
      intro hvp hsk hpref j hj
      rcases hvp with ⟨m, hstep, hrest⟩
      have hzk : z k = a := by
        have h0 := hpref 0 (Nat.zero_lt_succ as.length)
        simpa using h0
      have hstep' : ValidStep (stateSeq z k) (stateSeq z (k + 1)) (z k) := by
        rw [hsk, hzk]
        rcases hstep with ⟨hsum, h1, h2⟩
        refine ⟨hsum, ?_, ?_⟩
        · simp [stateSeq, hsk, hzk]
        · simp [stateSeq, hsk, hzk]
      have hsk1 : stateSeq z (k + 1) = m := by
        rcases hstep with ⟨_, h1, h2⟩
        ext
        · simp [stateSeq, hsk, hzk, h1]
        · simp [stateSeq, hsk, hzk, h2]
      cases j with
      | zero => simpa using hstep'
      | succ j' =>
        have hj' : j' < as.length := by simpa using hj
        have hpref' : ∀ i (hi : i < as.length), z (k + 1 + i) = as[i] := by
          intro i hi
          have := hpref (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        have hres := ih (k + 1) m hrest hsk1 hpref' j' hj'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
  intro j hj
  simpa using hgen 0 p q l h hp (by simpa using hprefix) j hj

/-- Existence of an injective dense sequence `z : ℕ → Q` satisfying `ValidStep` at every step. -/
private lemma exists_dense_valid_seq :
    ∃ z : ℕ → Q, Function.Injective z ∧ DenseRange z ∧
      ∀ n : ℕ, ValidStep (stateSeq z n) (stateSeq z (n + 1)) (z n) := by
  have : Nonempty Q := ⟨q1⟩
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq Q
  let stepFn : ℕ → StageState → StageState := fun k st =>
    (nextStage st (c (Nat.unpair k).1) (1 / ((Nat.unpair k).2 + 1 : ℝ)) (by positivity)).val
  let S : ℕ → StageState := fun k => Nat.rec ⟨p0, p0_inB1, [], rfl, List.nodup_nil⟩ stepFn k
  have hS_step : ∀ k : ℕ, ∃ l : List Q,
      (S (k + 1)).used = (S k).used ++ l ∧
      ∃ z ∈ l, dist z (c (Nat.unpair k).1) < 1 / ((Nat.unpair k).2 + 1 : ℝ) := by
    intro k
    exact (nextStage (S k) (c (Nat.unpair k).1) (1 / ((Nat.unpair k).2 + 1 : ℝ)) (by positivity)).2
  have hS_prefix : ∀ k m : ℕ, (S k).used <+: (S (k + m)).used := by
    intro k m
    induction m with
    | zero => exact List.prefix_rfl
    | succ m ih =>
      obtain ⟨l, hl, _⟩ := hS_step (k + m)
      have h1 : (S (k + m)).used <+: (S (k + m + 1)).used := ⟨l, hl.symm⟩
      exact ih.trans h1
  have hS_len : ∀ k : ℕ, k ≤ (S k).used.length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨l, hl, z, hz, _⟩ := hS_step k
      have hl_pos : 1 ≤ l.length := List.length_pos_of_mem hz
      rw [hl, List.length_append]
      omega
  let z : ℕ → Q := fun n => (S (n + 1)).used[n]'(by have := hS_len (n + 1); omega)
  have hz_get : ∀ k j (hj : j < (S k).used.length), z j = (S k).used[j] := by
    intro k j hj
    rcases le_or_gt (j + 1) k with hle | hgt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hpref := hS_prefix (j + 1) m
      have hj1 : j < (S (j + 1)).used.length := by have := hS_len (j + 1); omega
      exact List.IsPrefix.getElem hpref hj1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
      have hpref := hS_prefix k m
      have hget : (S k).used[j] = (S (k + m)).used[j]'(lt_of_lt_of_le hj hpref.length_le) :=
        List.IsPrefix.getElem hpref hj
      have hEq : ∀ a b (hab : a = b) (ha : j < (S a).used.length),
          (S a).used[j]'ha = (S b).used[j]'(hab ▸ ha) := by
        rintro a _ rfl _; rfl
      have hj1 : j < (S (j + 1)).used.length := by have := hS_len (j + 1); omega
      exact (hEq (j + 1) (k + m) hm hj1).trans hget.symm
  have hz_inj : Function.Injective z := by
    intro i j hij
    let k : ℕ := max i j + 1
    have hi : i < (S k).used.length := by
      have := hS_len k; omega
    have hj : j < (S k).used.length := by
      have := hS_len k; omega
    rw [hz_get k i hi, hz_get k j hj] at hij
    exact (List.Nodup.getElem_inj_iff (S k).hnodup).mp hij
  have hz_dense : DenseRange z := by
    rw [Metric.denseRange_iff]
    intro w ε hε
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hc_dense w (ε / 2) (half_pos hε)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    let k : ℕ := Nat.pair i j
    obtain ⟨l, hl, z_hit, hz_mem, hz_dist⟩ := hS_step k
    rw [Nat.unpair_pair] at hz_dist
    have hmem_S : z_hit ∈ (S (k + 1)).used := by rw [hl]; exact List.mem_append_right _ hz_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_S
    refine ⟨idx, ?_⟩
    rw [hz_get (k + 1) idx hidx, hget]
    have htri : dist w z_hit ≤ dist w (c i) + dist z_hit (c i) := by
      rw [dist_comm z_hit (c i)]
      exact dist_triangle w (c i) z_hit
    linarith
  have hz_valid : ∀ n : ℕ, ValidStep (stateSeq z n) (stateSeq z (n + 1)) (z n) := by
    intro n
    have hn : n < (S (n + 1)).used.length := by have := hS_len (n + 1); omega
    exact validStep_of_validPath (S (n + 1)).hpath (fun j hj => hz_get (n + 1) j hj) rfl n hn
  exact ⟨z, hz_inj, hz_dense, hz_valid⟩

/-! ### Putting together the 6-point counterexample in `X` -/

private def xPt : Fin 6 → X
  | ⟨0, _⟩ => ⟨false, q1⟩
  | ⟨1, _⟩ => ⟨false, q2⟩
  | ⟨2, _⟩ => ⟨false, q3⟩
  | ⟨3, _⟩ => ⟨true, q1⟩
  | ⟨4, _⟩ => ⟨true, q2⟩
  | ⟨5, _⟩ => ⟨true, q3⟩

private def aWt : Fin 6 → ℝ
  | ⟨0, _⟩ => 1 / 4
  | ⟨1, _⟩ => 7 / 8
  | ⟨2, _⟩ => -(1 / 8)
  | ⟨3, _⟩ => -(1 / 4)
  | ⟨4, _⟩ => -(7 / 8)
  | ⟨5, _⟩ => 1 / 8

private lemma q1_ne_q2 : q1 ≠ q2 := by
  intro h
  have := congrArg (fun z : Q => z.1.1) h
  norm_num [q1, q2, mkQ] at this

private lemma q1_ne_q3 : q1 ≠ q3 := by
  intro h
  have := congrArg (fun z : Q => z.1.1) h
  norm_num [q1, q3, mkQ] at this

private lemma q2_ne_q3 : q2 ≠ q3 := by
  intro h
  have := congrArg (fun z : Q => z.1.1) h
  norm_num [q2, q3, mkQ] at this

private lemma xPt_injective : Function.Injective xPt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [xPt, q1_ne_q2, q1_ne_q3, q2_ne_q3, q1_ne_q2.symm, q1_ne_q3.symm, q2_ne_q3.symm] at hij ⊢

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_368201.main) := by
  intro hmain
  obtain ⟨z, hz_inj, hz_dense, hz_valid⟩ := exists_dense_valid_seq
  let y : ℕ → X := fun m => ⟨m % 2 = 1, z (m / 2)⟩
  have hy_inj : Function.Injective y := by
    intro m₁ m₂ hm
    have hside : (m₁ % 2 = 1) ↔ (m₂ % 2 = 1) := by
      simpa [y] using congrArg X.side hm
    have hpt : z (m₁ / 2) = z (m₂ / 2) := congrArg X.pt hm
    have hdiv : m₁ / 2 = m₂ / 2 := hz_inj hpt
    have hmod : m₁ % 2 = m₂ % 2 := by
      have h1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₁
      have h2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₂
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
    omega
  have hy_dense : DenseRange y := by
    rw [Metric.denseRange_iff]
    intro p ε hε
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hz_dense p.pt ε hε
    cases hs : p.side with
    | false =>
      refine ⟨2 * k, ?_⟩
      change distX p (y (2 * k)) < ε
      simp only [distX, y, hs, Nat.mul_mod_right, zero_ne_one, decide_false, ↓reduceIte,
        Nat.mul_div_right k (by norm_num : 0 < 2)]
      exact hk
    | true =>
      refine ⟨2 * k + 1, ?_⟩
      change distX p (y (2 * k + 1)) < ε
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [distX, y, hs, hmod, decide_true, ↓reduceIte, hdiv]
      exact hk
  -- Inductive formulas for `aWt i * distProd y (2 * k) (xPt i)`.
  let P := stateSeq z
  have hP3 : ∀ k : ℕ, 1 - (P (k + 1)).1 - (P (k + 1)).2 =
      2 * (1 - (P k).1 - (P k).2) * d3 (z k) := by
    intro k
    rcases hz_valid k with ⟨hsum, h1, h2⟩
    linarith
  have heven : ∀ k : ℕ,
      aWt ⟨0, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨0, by omega⟩) =
        (1 / 2 : ℝ) ^ (2 * k) * (P k).1 ∧
      aWt ⟨1, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨1, by omega⟩) =
        (1 / 2 : ℝ) ^ (2 * k) * (P k).2 ∧
      aWt ⟨2, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨2, by omega⟩) =
        (1 / 2 : ℝ) ^ (2 * k) * (1 - (P k).1 - (P k).2) ∧
      aWt ⟨3, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨3, by omega⟩) =
        -((1 / 2 : ℝ) ^ (2 * k) * (P k).1) ∧
      aWt ⟨4, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨4, by omega⟩) =
        -((1 / 2 : ℝ) ^ (2 * k) * (P k).2) ∧
      aWt ⟨5, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨5, by omega⟩) =
        -((1 / 2 : ℝ) ^ (2 * k) * (1 - (P k).1 - (P k).2)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, OMA.S_mo_368201.distProd, Finset.range_zero, Finset.prod_empty,
        mul_one, pow_zero, one_mul, aWt, P, stateSeq, p0]
      norm_num
    | succ k ih =>
      rcases ih with ⟨h0, h1, h2, h3, h4, h5⟩
      have hstep : ∀ i : Fin 6,
          OMA.S_mo_368201.distProd y (2 * (k + 1)) (xPt i) =
            OMA.S_mo_368201.distProd y (2 * k) (xPt i) *
              dist (xPt i) (y (2 * k)) * dist (xPt i) (y (2 * k + 1)) := by
        intro i
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        simp only [OMA.S_mo_368201.distProd, Finset.prod_range_succ]
      have hy0 : y (2 * k) = ⟨false, z k⟩ := by
        simp [y, Nat.mul_mod_right, Nat.mul_div_right k (by norm_num : 0 < 2)]
      have hy1 : y (2 * k + 1) = ⟨true, z k⟩ := by
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [y, hmod, hdiv]
      have hdF : ∀ q : Q, dist (⟨false, q⟩ : X) ⟨false, z k⟩ = dist q (z k) := fun q => by
        change distX ⟨false, q⟩ ⟨false, z k⟩ = dist q (z k); simp [distX]
      have hdFT : ∀ q : Q, dist (⟨false, q⟩ : X) ⟨true, z k⟩ = 1 / 2 := fun q => by
        change distX ⟨false, q⟩ ⟨true, z k⟩ = 1 / 2; simp [distX]
      have hdTF : ∀ q : Q, dist (⟨true, q⟩ : X) ⟨false, z k⟩ = 1 / 2 := fun q => by
        change distX ⟨true, q⟩ ⟨false, z k⟩ = 1 / 2; simp [distX]
      have hdT : ∀ q : Q, dist (⟨true, q⟩ : X) ⟨true, z k⟩ = dist q (z k) := fun q => by
        change distX ⟨true, q⟩ ⟨true, z k⟩ = dist q (z k); simp [distX]
      have hP12 := hz_valid k
      have hP3k := hP3 k
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep, hy0, hy1]; simp only [xPt, hdF, hdFT]
        calc aWt ⟨0, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨0, by omega⟩) *
              dist q1 (z k) * (1 / 2))
            = (aWt ⟨0, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨0, by omega⟩)) *
              d1 (z k) * (1 / 2) := by simp [d1]; ring
          _ = (1 / 2 : ℝ) ^ (2 * k) * (P k).1 * d1 (z k) * (1 / 2) := by rw [h0]
          _ = (1 / 2 : ℝ) ^ (2 * (k + 1)) * (P (k + 1)).1 := by
              rw [hP12.2.1, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      · rw [hstep, hy0, hy1]; simp only [xPt, hdF, hdFT]
        calc aWt ⟨1, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨1, by omega⟩) *
              dist q2 (z k) * (1 / 2))
            = (aWt ⟨1, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨1, by omega⟩)) *
              d2 (z k) * (1 / 2) := by simp [d2]; ring
          _ = (1 / 2 : ℝ) ^ (2 * k) * (P k).2 * d2 (z k) * (1 / 2) := by rw [h1]
          _ = (1 / 2 : ℝ) ^ (2 * (k + 1)) * (P (k + 1)).2 := by
              rw [hP12.2.2, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      · rw [hstep, hy0, hy1]; simp only [xPt, hdF, hdFT]
        calc aWt ⟨2, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨2, by omega⟩) *
              dist q3 (z k) * (1 / 2))
            = (aWt ⟨2, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨2, by omega⟩)) *
              d3 (z k) * (1 / 2) := by simp [d3]; ring
          _ = (1 / 2 : ℝ) ^ (2 * k) * (1 - (P k).1 - (P k).2) * d3 (z k) * (1 / 2) := by rw [h2]
          _ = (1 / 2 : ℝ) ^ (2 * (k + 1)) * (1 - (P (k + 1)).1 - (P (k + 1)).2) := by
              rw [hP3k, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      · rw [hstep, hy0, hy1]; simp only [xPt, hdTF, hdT]
        calc aWt ⟨3, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨3, by omega⟩) *
              (1 / 2) * dist q1 (z k))
            = (aWt ⟨3, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨3, by omega⟩)) *
              (1 / 2) * d1 (z k) := by simp [d1]; ring
          _ = -((1 / 2 : ℝ) ^ (2 * k) * (P k).1) * (1 / 2) * d1 (z k) := by rw [h3]
          _ = -((1 / 2 : ℝ) ^ (2 * (k + 1)) * (P (k + 1)).1) := by
              rw [hP12.2.1, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      · rw [hstep, hy0, hy1]; simp only [xPt, hdTF, hdT]
        calc aWt ⟨4, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨4, by omega⟩) *
              (1 / 2) * dist q2 (z k))
            = (aWt ⟨4, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨4, by omega⟩)) *
              (1 / 2) * d2 (z k) := by simp [d2]; ring
          _ = -((1 / 2 : ℝ) ^ (2 * k) * (P k).2) * (1 / 2) * d2 (z k) := by rw [h4]
          _ = -((1 / 2 : ℝ) ^ (2 * (k + 1)) * (P (k + 1)).2) := by
              rw [hP12.2.2, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      · rw [hstep, hy0, hy1]; simp only [xPt, hdTF, hdT]
        calc aWt ⟨5, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨5, by omega⟩) *
              (1 / 2) * dist q3 (z k))
            = (aWt ⟨5, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨5, by omega⟩)) *
              (1 / 2) * d3 (z k) := by simp [d3]; ring
          _ = -((1 / 2 : ℝ) ^ (2 * k) * (1 - (P k).1 - (P k).2)) * (1 / 2) * d3 (z k) := by rw [h5]
          _ = -((1 / 2 : ℝ) ^ (2 * (k + 1)) * (1 - (P (k + 1)).1 - (P (k + 1)).2)) := by
              rw [hP3k, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
  have hsum_zero : ∀ m : ℕ, ∑ i : Fin 6, aWt i * OMA.S_mo_368201.distProd y m (xPt i) = 0 := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]
      rcases heven k with ⟨h0, h1, h2, h3, h4, h5⟩
      rw [Fin.sum_univ_six]
      change aWt ⟨0, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨0, by omega⟩) +
        aWt ⟨1, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨1, by omega⟩) +
        aWt ⟨2, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨2, by omega⟩) +
        aWt ⟨3, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨3, by omega⟩) +
        aWt ⟨4, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨4, by omega⟩) +
        aWt ⟨5, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k) (xPt ⟨5, by omega⟩) = 0
      rw [h0, h1, h2, h3, h4, h5]
      ring
    · rcases heven k with ⟨h0, h1, h2, h3, h4, h5⟩
      have hsucc : ∀ i : Fin 6,
          OMA.S_mo_368201.distProd y (2 * k + 1) (xPt i) =
            OMA.S_mo_368201.distProd y (2 * k) (xPt i) * dist (xPt i) (y (2 * k)) := by
        intro i
        simp only [OMA.S_mo_368201.distProd, Finset.prod_range_succ]
      have hy0 : y (2 * k) = ⟨false, z k⟩ := by
        simp [y, Nat.mul_mod_right, Nat.mul_div_right k (by norm_num : 0 < 2)]
      have hdF : ∀ q : Q, dist (⟨false, q⟩ : X) ⟨false, z k⟩ = dist q (z k) := fun q => by
        change distX ⟨false, q⟩ ⟨false, z k⟩ = dist q (z k); simp [distX]
      have hdTF : ∀ q : Q, dist (⟨true, q⟩ : X) ⟨false, z k⟩ = 1 / 2 := fun q => by
        change distX ⟨true, q⟩ ⟨false, z k⟩ = 1 / 2; simp [distX]
      rw [Fin.sum_univ_six]
      change aWt ⟨0, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k + 1) (xPt ⟨0, by omega⟩) +
        aWt ⟨1, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k + 1) (xPt ⟨1, by omega⟩) +
        aWt ⟨2, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k + 1) (xPt ⟨2, by omega⟩) +
        aWt ⟨3, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k + 1) (xPt ⟨3, by omega⟩) +
        aWt ⟨4, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k + 1) (xPt ⟨4, by omega⟩) +
        aWt ⟨5, by omega⟩ * OMA.S_mo_368201.distProd y (2 * k + 1) (xPt ⟨5, by omega⟩) = 0
      rw [hsucc, hsucc, hsucc, hsucc, hsucc, hsucc]
      simp only [hy0, xPt, hdF, hdTF]
      have h0' : aWt ⟨0, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) ⟨false, q1⟩ * dist q1 (z k)) =
          (1 / 2 : ℝ) ^ (2 * k) * ((P k).1 * d1 (z k)) := by
        have := congrArg (· * d1 (z k)) h0
        simp only [xPt, d1] at this ⊢
        linarith
      have h1' : aWt ⟨1, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) ⟨false, q2⟩ * dist q2 (z k)) =
          (1 / 2 : ℝ) ^ (2 * k) * ((P k).2 * d2 (z k)) := by
        have := congrArg (· * d2 (z k)) h1
        simp only [xPt, d2] at this ⊢
        linarith
      have h2' : aWt ⟨2, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) ⟨false, q3⟩ * dist q3 (z k)) =
          (1 / 2 : ℝ) ^ (2 * k) * ((1 - (P k).1 - (P k).2) * d3 (z k)) := by
        have := congrArg (· * d3 (z k)) h2
        simp only [xPt, d3] at this ⊢
        linarith
      have h3' : aWt ⟨3, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) ⟨true, q1⟩ * (1 / 2)) =
          -((1 / 2 : ℝ) ^ (2 * k) * (P k).1) * (1 / 2) := by
        have := congrArg (· * (1 / 2)) h3
        simp only [xPt] at this ⊢
        linarith
      have h4' : aWt ⟨4, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) ⟨true, q2⟩ * (1 / 2)) =
          -((1 / 2 : ℝ) ^ (2 * k) * (P k).2) * (1 / 2) := by
        have := congrArg (· * (1 / 2)) h4
        simp only [xPt] at this ⊢
        linarith
      have h5' : aWt ⟨5, by omega⟩ * (OMA.S_mo_368201.distProd y (2 * k) ⟨true, q3⟩ * (1 / 2)) =
          -((1 / 2 : ℝ) ^ (2 * k) * (1 - (P k).1 - (P k).2)) * (1 / 2) := by
        have := congrArg (· * (1 / 2)) h5
        simp only [xPt] at this ⊢
        linarith
      rw [h0', h1', h2', h3', h4', h5']
      have hstep_sum := (hz_valid k).1
      calc (1 / 2 : ℝ) ^ (2 * k) * ((P k).1 * d1 (z k)) +
            (1 / 2 : ℝ) ^ (2 * k) * ((P k).2 * d2 (z k)) +
            (1 / 2 : ℝ) ^ (2 * k) * ((1 - (P k).1 - (P k).2) * d3 (z k)) +
            -((1 / 2 : ℝ) ^ (2 * k) * (P k).1) * (1 / 2) +
            -((1 / 2 : ℝ) ^ (2 * k) * (P k).2) * (1 / 2) +
            -((1 / 2 : ℝ) ^ (2 * k) * (1 - (P k).1 - (P k).2)) * (1 / 2)
          = (1 / 2 : ℝ) ^ (2 * k) *
              ((P k).1 * d1 (z k) + (P k).2 * d2 (z k) + (1 - (P k).1 - (P k).2) * d3 (z k) -
                1 / 2) := by ring
        _ = 0 := by rw [hstep_sum, sub_self, mul_zero]
  have ha0 : aWt ⟨0, by omega⟩ = 0 :=
    hmain X no_isolated_X diam_X y hy_inj hy_dense 6 xPt aWt xPt_injective hsum_zero ⟨0, by omega⟩
  norm_num [aWt] at ha0

end

end OMA.MO368201

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368201.main) :=
  OMA.MO368201.main_disproof
