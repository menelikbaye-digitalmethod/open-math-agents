import OMAStatements.S_mo_437584

/-!
# Equal-volume ordinary Voronoi cells by first variation

Fix a point and project the initial directions of minimizing geodesics onto a tangent plane.
An angular quantile parametrizes this circle of directions by mass. A cyclic shift gives
equal-mass sectors with all openings strictly smaller than a half-turn. They are the normal
cones of the polygon cut out by consecutive tangents to the unit circle. Its vertices give
the tangent displacements of the sites.

Changing the sector masses by a vector minus its mean gives a small ball of perturbations.
The first-variation comparison gives almost-everywhere convergence of the cell indicators.
Compactness makes the mass errors uniformly small on the ball. At a Brouwer fixed point
of the error map, all finite-scale cell masses agree. Two sites are handled by continuously
exchanging them, and in dimension one the finite rotation subgroups of the arclength circle
give all site counts.

Saúl RM posed the question and gave the two-site and isometric-orbit observations at
https://mathoverflow.net/questions/437584 . The transfer of the smooth atlas and intrinsic
metric to an isometric representative in Type adapts @tkaiman's Hilbert–Smith R1 proof in
this repository (reductions/Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.lean).
Brouwer's theorem is already formalized by harfe at
https://github.com/harfe/fixed-point-theorems-lean4 and used in proofs/mo-309804.lean.
-/

namespace OMA.R_mo_437584_R1

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology BigOperators
open OMA.S_mo_437584 (Space cell)

noncomputable section

/-- Classification by arclength of connected compact one-dimensional manifolds. -/
def H1 : Prop :=
  ∀ (M : Type) [MetricSpace M]
    [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space 1) M] [CompactSpace M] [ConnectedSpace M],
    ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ᵢ AddCircle L)

/-- Finiteness of intrinsic volume and nullity of equidistance bisectors. -/
def H2 : Prop :=
  ∀ (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (Space m) M] [IsManifold 𝓘(ℝ, Space m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space m) M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M], 2 ≤ m →
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) ∧
      ∀ a b : M, a ≠ b → ∀ᵐ x ∂(Measure.hausdorffMeasure (m : ℝ)), dist x a ≠ dist x b

/-- In a normal disk based at a fixed point, shrink two planar tangent displacements
toward the origin. Off the cut locus, first variation compares their scalar products
with the initial geodesic direction. Projecting that direction to the plane gives θ.
Individual rays have null preimage, whereas each open wedge has positive volume in
a normal ball. Thus the inverse angular distribution function gives the lift q. -/
def H3 : Prop :=
  ∀ (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (Space m) M] [IsManifold 𝓘(ℝ, Space m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space m) M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M], 2 ≤ m →
    let μ : Measure M := Measure.hausdorffMeasure (m : ℝ)
    let InArc (t a b : ℝ) : Prop := ∃ k : ℤ, a < t + k ∧ t + k < b
    let score (t : ℝ) (v : ℂ) : ℝ :=
      Real.cos (2 * Real.pi * t) * v.re + Real.sin (2 * Real.pi * t) * v.im
    ∃ e : ℕ → ℂ → M, (∀ k, Continuous (e k)) ∧ (∀ k, Function.Injective (e k)) ∧
      ∃ θ : M → ℝ, Measurable θ ∧
      ∃ q : ℝ → ℝ, Continuous q ∧ StrictMono q ∧ (∀ t, q (t+1) = q t + 1) ∧
      ∃ c : ℝ, 0 < c ∧
        (∀ a b : ℝ, a < b → b ≤ a + 1 →
          μ.real {x | InArc (θ x) (q a) (q b)} = c * (b-a)) ∧
        ∀ v w : ℂ, v ≠ w → ∀ᵐ x ∂μ,
          ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
            dist x (e z.1 z.2.1) < dist x (e z.1 z.2.2) ↔ score (θ x) w < score (θ x) v

/-- Brouwer's fixed-point theorem on a closed sup-norm ball. The general
compact-convex version is proved by harfe and in proofs/mo-309804.lean. -/
def H4 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 0 < r → ∀ f : C(Metric.closedBall (0 : Fin n → ℝ) r,
    Metric.closedBall (0 : Fin n → ℝ) r), ∃ x, f x = x

section VoronoiGeometry

private theorem find_phase {n : ℕ} (hn : 3 ≤ n) (q : ℝ → ℝ) (hq : Continuous q)
    (inc : StrictMono q) (period : ∀ t, q (t + n) = q t + 1) :
    ∃ t : ℝ, ∀ i : Fin n, q (t + i.val + 1) - q (t + i.val) < 1/2 := by
  classical
  let w (i : Fin n) (t : ℝ) := q (t + i.val + 1) - q (t + i.val)
  have pos (i : Fin n) (t : ℝ) : 0 < w i t := sub_pos.mpr (inc (by linarith))
  have cont (i : Fin n) : Continuous (w i) := by dsimp [w]; fun_prop
  have total (t : ℝ) : ∑ i : Fin n, w i t = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => q (t + k + 1) - q (t + k))]
    have tel := Finset.sum_range_sub (fun k : ℕ => q (t + k)) n
    simpa [Nat.cast_succ, ← add_assoc, period] using tel
  have uniqueBig {i j : Fin n} {t : ℝ} (hi : 1/2 ≤ w i t) (hj : 1/2 ≤ w j t) : i = j := by
    by_contra ne
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    have le := Finset.sum_le_univ_sum_of_nonneg (s := {i,j,k}) (f := fun l => w l t)
      (fun l => (pos l t).le)
    rw [total] at le
    simp [ne, hki.symm, hkj.symm] at le
    linarith [pos k t]
  by_contra none
  push Not at none
  change ∀ t, ∃ i, 1/2 ≤ w i t at none
  obtain ⟨i, hi⟩ := none 0
  let S := {t | 1/2 ≤ w i t}
  have closed : IsClosed S := isClosed_le continuous_const (cont i)
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have small : ∀ j : {j : Fin n // j ≠ i}, w j t < 1/2 :=
      fun j => lt_of_not_ge (fun h => j.property (uniqueBig h ht))
    have ev : ∀ᶠ u in 𝓝 t, ∀ j : {j : Fin n // j ≠ i}, w j u < 1/2 :=
      Filter.eventually_all.mpr (fun j => (cont j).continuousAt.eventually_lt
        continuousAt_const (small j))
    filter_upwards [ev] with u hu
    obtain ⟨j, hj⟩ := none u
    by_cases eq : j = i
    · simpa [S, eq] using hj
    · exact ((hu ⟨j, eq⟩).not_ge hj).elim
  have allS := IsClopen.eq_univ ⟨closed, op⟩ ⟨0, hi⟩
  have big (j : Fin n) : 1/2 ≤ w j 0 := by
    have h : (j.val - (i.val : ℝ)) ∈ S := allS.symm ▸ Set.mem_univ _
    simpa [S, w] using h
  obtain ⟨k, hk, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i hn
  exact hk (uniqueBig (big k) (big i))


/-- A sector of width less than half a turn is the normal cone of the intersection
of its two unit-circle tangents. The score at that vertex exceeds one precisely
in the open sector. At a boundary ray the two adjacent scores are both one. -/
private theorem planar_polygons :
  let InArc (t a b : ℝ) : Prop := ∃ k : ℤ, a < t + k ∧ t + k < b
  let score (t : ℝ) (v : ℂ) : ℝ :=
    Real.cos (2 * Real.pi * t) * v.re + Real.sin (2 * Real.pi * t) * v.im
  let Fan (n : ℕ) := {a : Fin (n+1) → ℝ //
    a (Fin.last n) = a 0 + 1 ∧
    ∀ i : Fin n, 0 < a i.succ - a i.castSucc ∧ a i.succ - a i.castSucc < 1/2}
  ∀ n : ℕ, 3 ≤ n → ∃ v : Fan n → Fin n → ℂ, Continuous v ∧
    (∀ a, Function.Injective (v a)) ∧ ∀ a t i,
      (∀ j, j ≠ i → score t (v a j) < score t (v a i)) ↔
        InArc t (a.val i.castSucc) (a.val i.succ) := by
  intro InArc score Fan
  let corner (a b : ℝ) : ℂ :=
    ⟨Real.cos (Real.pi * (a+b)) / Real.cos (Real.pi * (b-a)),
     Real.sin (Real.pi * (a+b)) / Real.cos (Real.pi * (b-a))⟩

  have score_turn (t : ℝ) (k : ℤ) (v : ℂ) : score (t+k) v = score t v := by
    simp [score, show 2 * Real.pi * (t+k) = 2 * Real.pi * t + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

  have corner_cos {a b : ℝ} (lo : 0 < b-a) (hi : b-a < 1/2) :
      0 < Real.cos (Real.pi * (b-a)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [mul_pos Real.pi_pos lo, Real.pi_pos]
    · nlinarith [mul_lt_mul_of_pos_left hi Real.pi_pos]

  have corner_score (a b t : ℝ) : score t (corner a b) =
      Real.cos (2 * Real.pi * t - Real.pi * (a+b)) / Real.cos (Real.pi * (b-a)) := by
    simp [score, corner, Real.cos_sub, add_div, mul_div_assoc]

  have ends_score {a b : ℝ} (lo : 0 < b-a) (hi : b-a < 1/2) :
      score a (corner a b) = 1 ∧ score b (corner a b) = 1 := by
    rw [corner_score, corner_score, show 2 * Real.pi * a - Real.pi * (a+b) = -(Real.pi * (b-a)) by ring,
      show 2 * Real.pi * b - Real.pi * (a+b) = Real.pi * (b-a) by ring]
    simp [div_self (corner_cos lo hi).ne']

  have lift_turn (t a : ℝ) : ∃ k : ℤ, a ≤ t+k ∧ t+k < a+1 := by
    refine ⟨-⌊t-a⌋, ?_⟩
    push_cast
    constructor <;> linarith [Int.floor_le (t-a), Int.lt_floor_add_one (t-a)]

  have corner_above {a b : ℝ} (lo : 0 < b-a) (hi : b-a < 1/2) (t : ℝ) :
      1 < score t (corner a b) ↔ InArc t a b := by
    have test (u : ℝ) (left : a ≤ u) (right : u < a+1) :
        1 < score u (corner a b) ↔ a < u ∧ u < b := by
      rw [corner_score, lt_div_iff₀ (corner_cos lo hi), one_mul, ← sub_pos, Real.cos_sub_cos]
      rw [show (2*Real.pi*u - Real.pi*(a+b) + Real.pi*(b-a))/2 = Real.pi*(u-a) by ring,
        show (2*Real.pi*u - Real.pi*(a+b) - Real.pi*(b-a))/2 = Real.pi*(u-b) by ring]
      rcases left.eq_or_lt with h | h
      · simp [← h]
      have s1 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr h))
        (show Real.pi * (u-a) < Real.pi by nlinarith [mul_lt_mul_of_pos_left right Real.pi_pos])
      rcases lt_trichotomy u b with lt | eq | gt
      · have s2 := Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr lt))
          (show -Real.pi < Real.pi*(u-b) by nlinarith [mul_pos Real.pi_pos (show 0 < 1+(u-b) by linarith)])
        exact iff_of_true (by nlinarith [mul_neg_of_pos_of_neg s1 s2]) ⟨h, lt⟩
      · simp [eq]
      · have s2 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr gt))
          (show Real.pi*(u-b) < Real.pi by nlinarith [mul_pos Real.pi_pos (show 0 < 1-(u-b) by linarith)])
        exact iff_of_false (by nlinarith [mul_pos s1 s2]) (fun hab => gt.not_gt hab.2)
    constructor
    · intro h
      obtain ⟨k, hk, hk'⟩ := lift_turn t a
      exact ⟨k, (test _ hk hk').mp (by rwa [score_turn])⟩
    · rintro ⟨k, hk, hk'⟩
      rw [← score_turn t k]
      exact (test _ hk.le (by linarith)).mpr ⟨hk,hk'⟩

  have covering_interval {n : ℕ} (a : Fin (n+1) → ℝ) (t : ℝ) (lo : a 0 ≤ t)
      (hi : t < a (Fin.last n)) : ∃ j : Fin n, a j.castSucc ≤ t ∧ t < a j.succ := by
    induction n with
    | zero => exact (hi.not_ge lo).elim
    | succ n ih =>
      by_cases h : t < a (Fin.castSucc (Fin.last n))
      · obtain ⟨j, hj, hj'⟩ := ih (fun k => a k.castSucc) lo h
        exact ⟨j.castSucc, hj, hj'⟩
      · exact ⟨Fin.last n, le_of_not_gt h, hi⟩

  intro n hn
  let v (a : Fan n) (i : Fin n) := corner (a.val i.castSucc) (a.val i.succ)
  have mono (a : Fan n) : StrictMono a.val :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => sub_pos.mp (a.property.2 i).1)
  have left (a : Fan n) (j : Fin (n+1)) : a.val 0 ≤ a.val j := (mono a).monotone (Fin.zero_le j)
  have right (a : Fan n) (j : Fin (n+1)) : a.val j ≤ a.val 0 + 1 := by
    rw [← a.property.1]
    exact (mono a).monotone (Fin.le_last _)
  have uniqueArc (a : Fan n) (t : ℝ) (i j : Fin n)
      (h : InArc t (a.val i.castSucc) (a.val i.succ)) (g : InArc t (a.val j.castSucc) (a.val j.succ)) : i = j := by
    obtain ⟨k, hk, hk'⟩ := h
    obtain ⟨l, hl, hl'⟩ := g
    have eq : k = l := by
      have h1 : (k : ℝ) - l < 1 := by linarith [left a j.castSucc, right a i.succ]
      have h2 : (l : ℝ) - k < 1 := by linarith [left a i.castSucc, right a j.succ]
      have e1 : k-l < 1 := by exact_mod_cast h1
      have e2 : l-k < 1 := by exact_mod_cast h2
      omega
    subst l
    rcases lt_trichotomy i j with h | h | h
    · have e := (mono a).monotone (show i.succ ≤ j.castSucc from h)
      linarith
    · exact h
    · have e := (mono a).monotone (show j.succ ≤ i.castSucc from h)
      linarith
  have above (a : Fan n) (i : Fin n) := corner_above (a.property.2 i).1 (a.property.2 i).2
  have win (a : Fan n) (t : ℝ) (i : Fin n) (h : InArc t (a.val i.castSucc) (a.val i.succ)) :
      ∀ j ≠ i, score t (v a j) < score t (v a i) := by
    intro j ne
    apply lt_of_le_of_lt _ ((above a i t).mpr h)
    exact le_of_not_gt (fun g => ne (uniqueArc a t j i ((above a j t).mp g) h))
  refine ⟨v, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    have c (k : Fin (n+1)) : Continuous (fun a : Fan n => a.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    have den (a : Fan n) := (corner_cos (a.property.2 i).1 (a.property.2 i).2).ne'
    unfold v corner
    exact Complex.equivRealProdCLM.symm.continuous.comp (((Real.continuous_cos.comp
      (continuous_const.mul ((c _).add (c _)))).div
      (Real.continuous_cos.comp (continuous_const.mul ((c _).sub (c _)))) den).prodMk
      ((Real.continuous_sin.comp (continuous_const.mul ((c _).add (c _)))).div
        (Real.continuous_cos.comp (continuous_const.mul ((c _).sub (c _)))) den))
  · intro a i j eq
    by_contra ne
    let t := (a.val i.castSucc + a.val i.succ)/2
    have h : InArc t (a.val i.castSucc) (a.val i.succ) := by
      refine ⟨0, ?_⟩
      dsimp [t]
      push_cast
      constructor <;> linarith [(a.property.2 i).1]
    exact (win a t i h j (Ne.symm ne)).ne (congrArg (score t) eq.symm)
  · intro a t i
    refine ⟨?_, win a t i⟩
    intro h
    by_contra miss
    have low : score t (v a i) ≤ 1 := le_of_not_gt (fun g => miss ((above a i t).mp g))
    obtain ⟨k, h0, h1⟩ := lift_turn t (a.val 0)
    obtain ⟨j, hj, hj'⟩ := covering_interval a.val (t+k) h0 (by rwa [a.property.1])
    have endpoints (l : Fin n) := ends_score (a.property.2 l).1 (a.property.2 l).2
    rcases hj.eq_or_lt with boundary | interior
    · have at_j : score t (v a j) = 1 := by
        rw [← score_turn t k, ← boundary]
        exact (endpoints j).1
      by_cases eq : j = i
      · subst j
        by_cases first : i.val = 0
        · let prev : Fin n := ⟨n-1, by omega⟩
          have different : prev ≠ i := fun eq => (show n-1 ≠ i.val by omega) (congrArg Fin.val eq)
          have endPrev : prev.succ = Fin.last n := Fin.ext (by dsimp [prev]; omega)
          have start : i.castSucc = 0 := Fin.ext first
          have wrap : t + ((k+1 : ℤ) : ℝ) = a.val (Fin.last n) := by
            rw [a.property.1]
            rw [start] at boundary
            push_cast
            linarith
          have other : score (a.val prev.succ) (v a prev) = 1 := (endpoints prev).2
          rw [endPrev, ← wrap, score_turn] at other
          exact (h prev different).not_ge (at_j.le.trans other.ge)
        · let prev : Fin n := ⟨i.val-1, by omega⟩
          have different : prev ≠ i := fun eq => (show i.val-1 ≠ i.val by omega) (congrArg Fin.val eq)
          have prevEnd : prev.succ = i.castSucc := Fin.ext (by dsimp [prev]; omega)
          have other : score (a.val prev.succ) (v a prev) = 1 := (endpoints prev).2
          rw [prevEnd, boundary, score_turn] at other
          exact (h prev different).not_ge (at_j.le.trans other.ge)
      · exact (h j eq).not_ge (at_j.symm ▸ low)
    · have inside : InArc t (a.val j.castSucc) (a.val j.succ) := ⟨k,interior,hj'⟩
      have ne : j ≠ i := fun eq => miss (eq ▸ inside)
      exact (h j ne).not_ge (low.trans ((above a j t).mpr inside).le)


private theorem cell_open {M : Type*} [MetricSpace M] {n : ℕ} (p : Fin n → M) (i : Fin n) :
    IsOpen (cell p i) := by
  have eq : cell p i = ⋂ j : {j : Fin n // j ≠ i}, {x | dist x (p i) < dist x (p j)} := by
    ext x
    simp [cell]
  rw [eq]
  exact isOpen_iInter_of_finite (fun _ => isOpen_lt (by fun_prop) (by fun_prop))

private theorem continuous_cell_mass {M X : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (bis : ∀ a b : M, a ≠ b → ∀ᵐ x ∂μ, dist x a ≠ dist x b)
    [TopologicalSpace X] [FirstCountableTopology X] {n : ℕ} (p : X → Fin n → M)
    (hp : Continuous p) (inj : ∀ t, Function.Injective (p t)) (i : Fin n) :
    Continuous (fun t => μ.real (cell (p t) i)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 t)
    (cell_open _ _).measurableSet (fun _ => (cell_open _ _).measurableSet)
  let J := {j : Fin n // j ≠ i}
  have nt : ∀ᵐ x ∂μ, ∀ j : J, dist x (p t i) ≠ dist x (p t j) :=
    ae_all_iff.mpr fun j => bis _ _ (fun eq => j.property ((inj t eq).symm))
  filter_upwards [nt] with x hx
  have dc (j : Fin n) : ContinuousAt (fun s => dist x (p s j)) t :=
    continuousAt_const.dist (((continuous_apply j).comp hp).continuousAt)
  have ev (j : J) : ∀ᶠ s in 𝓝 t,
      dist x (p s i) < dist x (p s j) ↔ dist x (p t i) < dist x (p t j) := by
    rcases lt_or_gt_of_ne (hx j) with h | h
    · filter_upwards [(dc i).eventually_lt (dc j) h] with s hs
      exact iff_of_true hs h
    · filter_upwards [(dc j).eventually_lt (dc i) h] with s hs
      exact iff_of_false hs.not_gt h.not_gt
  filter_upwards [Filter.eventually_all.mpr ev] with s hs
  exact forall_congr' fun j => forall_congr' fun h => hs ⟨j,h⟩

private theorem measurable_arc {M : Type*} [MeasurableSpace M] {θ : M → ℝ}
    (hθ : Measurable θ) (a b : ℝ) : MeasurableSet {x | ∃ k : ℤ, a < θ x + k ∧ θ x + k < b} := by
  have eq : {x | ∃ k : ℤ, a < θ x + k ∧ θ x + k < b} = ⋃ k : ℤ, (fun x => θ x + k) ⁻¹' Ioo a b := by
    ext x
    simp [Set.mem_Ioo]
  rw [eq]
  exact MeasurableSet.iUnion fun _ => (hθ.add measurable_const) measurableSet_Ioo

private theorem polar_cell_limit {M X : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ] [TopologicalSpace X] [FirstCountableTopology X]
    (e : ℕ → ℂ → M) (θ : M → ℝ) {score : ℝ → ℂ → ℝ} {region : Set M} (hr : MeasurableSet region)
    (cmp : ∀ v w : ℂ, v ≠ w → ∀ᵐ x ∂μ, ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
      dist x (e z.1 z.2.1) < dist x (e z.1 z.2.2) ↔ score (θ x) w < score (θ x) v)
    {n : ℕ} (v : X → Fin n → ℂ) (hv : Continuous v) (inj : ∀ t, Function.Injective (v t))
    (t : X) (i : Fin n)
    (sector : ∀ x : M, (∀ j, j ≠ i → score (θ x) (v t j) < score (θ x) (v t i)) ↔ x ∈ region) :
    Tendsto (fun z : ℕ × X => μ.real (cell (fun j => e z.1 (v z.2 j)) i))
      (atTop ×ˢ 𝓝 t) (𝓝 (μ.real region)) := by
  classical
  apply (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (atTop ×ˢ 𝓝 t)
    hr (fun _ => (cell_open _ _).measurableSet)
  let J := {j : Fin n // j ≠ i}
  have pull (j : Fin n) : Tendsto (fun z : ℕ × X => (z.1, v z.2 i, v z.2 j))
      (atTop ×ˢ 𝓝 t) (atTop ×ˢ (𝓝 (v t i) ×ˢ 𝓝 (v t j))) :=
    tendsto_fst.prodMk <| ((((continuous_apply i).comp hv).continuousAt.tendsto).comp tendsto_snd).prodMk
      ((((continuous_apply j).comp hv).continuousAt.tendsto).comp tendsto_snd)
  have ev (j : J) := cmp (v t i) (v t j) (fun eq => j.property ((inj t eq).symm))
  filter_upwards [ae_all_iff.mpr ev] with x hx
  have ev' (j : J) := (pull j).eventually (hx j)
  filter_upwards [Filter.eventually_all.mpr ev'] with z hz
  exact (forall_congr' fun j => forall_congr' fun h => hz ⟨j,h⟩).trans (sector x)

private theorem equiv_cells {M : Type*} [MetricSpace M] {n : ℕ} (p : Fin n → M)
    (e : M ≃ᵢ M) (σ : Equiv.Perm (Fin n)) (h : ∀ i, e (p i) = p (σ i)) (i : Fin n) :
    e ⁻¹' cell p (σ i) = cell p i := by
  ext x
  constructor
  · intro hx j hj
    have hh := hx (σ j) (σ.injective.ne hj)
    simpa only [← h, e.dist_eq] using hh
  · intro hx j hj
    obtain ⟨l, rfl⟩ := σ.surjective j
    simpa only [← h, e.dist_eq] using hx l (fun eq => hj (congrArg σ eq))

private theorem circle_config {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {L : ℝ} (hL : 0 < L) (e : M ≃ᵢ AddCircle L) (n : ℕ) (hn : 0 < n) (d : ℝ) :
    ∃ p : Fin n → M, Function.Injective p ∧ ∀ i j,
      Measure.hausdorffMeasure d (cell p i) = Measure.hausdorffMeasure d (cell p j) := by
  classical
  let : Fact (0 < L) := ⟨hL⟩
  let H := AddSubgroup.zmultiples ((L / n : ℝ) : AddCircle L)
  have card : Nat.card H = n := (Nat.card_zmultiples _).trans (AddCircle.addOrderOf_period_div hn)
  let : Finite H := Nat.finite_of_card_ne_zero (card.trans_ne hn.ne')
  let : Fintype H := Fintype.ofFinite _
  let f : Fin n ≃ H := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans card)).symm
  let p (i : Fin n) : M := e.symm (f i : AddCircle L)
  refine ⟨p, e.symm.injective.comp (Subtype.val_injective.comp f.injective), ?_⟩
  intro i j
  let h : H := f j - f i
  let σ := (f.trans (Equiv.addLeft h)).trans f.symm
  let T := (e.trans (IsometryEquiv.addLeft (h : AddCircle L))).trans e.symm
  have rot (l : Fin n) : T (p l) = p (σ l) := by simp [T, σ, p]
  have at_i : σ i = j := by simp [σ, h]
  rw [← at_i, ← equiv_cells p T σ rot i]
  exact T.hausdorffMeasure_preimage d _

private theorem two_sites {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (bis : ∀ a b : M, a ≠ b → ∀ᵐ x ∂μ, dist x a ≠ dist x b)
    (e : ℂ → M) (ce : Continuous e) (ie : Function.Injective e) :
    ∃ p : Fin 2 → M, Function.Injective p ∧ ∀ i j, μ (cell p i) = μ (cell p j) := by
  classical
  let u (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  let p (t : ℝ) (i : Fin 2) := if i = 0 then e (u t) else e (-u t)
  have cp : Continuous p := by
    apply continuous_pi
    intro i
    by_cases h : i = 0 <;> simp only [p, h, ite_true, ite_false] <;> dsimp [u] <;> fun_prop
  have ip (t : ℝ) : Function.Injective (p t) := by
    have ne : e (u t) ≠ e (-u t) := fun h =>
      Complex.exp_ne_zero _ (CharZero.eq_neg_self_iff.mp (ie h))
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, ne, ne.symm]
  let mass (i : Fin 2) (t : ℝ) := μ.real (cell (p t) i)
  have cm (i) : Continuous (mass i) := continuous_cell_mass μ bis p cp ip i
  have swap (i : Fin 2) : mass i Real.pi = mass (Equiv.swap 0 1 i) 0 := by
    have h : ∀ j, p Real.pi j = p 0 ((Equiv.swap (0 : Fin 2) 1) j) := by
      intro j
      fin_cases j <;> simp [p, u, Complex.exp_pi_mul_I]
    have eq : cell (p Real.pi) i = cell (p 0) ((Equiv.swap 0 1) i) := by
      ext x
      constructor
      · intro hx j hj
        obtain ⟨k, rfl⟩ := (Equiv.swap (0 : Fin 2) 1).surjective j
        simpa only [h] using hx k (fun e => hj (congrArg _ e))
      · intro hx j hj
        simpa only [h] using hx ((Equiv.swap 0 1) j) ((Equiv.swap (0 : Fin 2) 1).injective.ne hj)
    simp only [mass, eq]
  have reverse : mass 0 Real.pi = mass 1 0 ∧ mass 1 Real.pi = mass 0 0 := by
    simpa using And.intro (swap 0) (swap 1)
  obtain ⟨t, eq⟩ : ∃ t, mass 0 t = mass 1 t := by
    rcases le_total (mass 0 0) (mass 1 0) with le | le
    · exact intermediate_value_univ₂ (a := 0) (b := Real.pi) (cm 0) (cm 1) le (by simpa [reverse.1, reverse.2])
    · exact intermediate_value_univ₂ (a := Real.pi) (b := 0) (cm 0) (cm 1) (by simpa [reverse.1, reverse.2]) le
  refine ⟨p t, ip t, fun i j => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_⟩
  change mass i t = mass j t
  fin_cases i <;> fin_cases j <;> first | rfl | exact eq | exact eq.symm


/-- The interval widths are 1 plus the individual perturbations minus their mean.
Their sum stays equal to n. At a fixed point all actual cell masses coincide. -/
private theorem many_sites {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (bis : ∀ a b : M, a ≠ b → ∀ᵐ x ∂μ, dist x a ≠ dist x b)
    (fixedPoint : H4) :
    let InArc (t a b : ℝ) : Prop := ∃ k : ℤ, a < t + k ∧ t + k < b
    let score (t : ℝ) (v : ℂ) : ℝ :=
      Real.cos (2 * Real.pi * t) * v.re + Real.sin (2 * Real.pi * t) * v.im
    (∃ e : ℕ → ℂ → M, (∀ k, Continuous (e k)) ∧ (∀ k, Function.Injective (e k)) ∧
  ∃ θ : M → ℝ, Measurable θ ∧
  ∃ q : ℝ → ℝ, Continuous q ∧ StrictMono q ∧ (∀ t, q (t+1) = q t + 1) ∧
  ∃ c : ℝ, 0 < c ∧
    (∀ a b : ℝ, a < b → b ≤ a + 1 →
      μ.real {x | InArc (θ x) (q a) (q b)} = c * (b-a)) ∧
    ∀ v w : ℂ, v ≠ w → ∀ᵐ x ∂μ,
      ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
        dist x (e z.1 z.2.1) < dist x (e z.1 z.2.2) ↔ score (θ x) w < score (θ x) v) → ∀ (n : ℕ), 3 ≤ n →
    ∃ p : Fin n → M, Function.Injective p ∧ ∀ i j, μ (cell p i) = μ (cell p j) := by
  intro InArc score polar n hn
  classical
  let Fan (n : ℕ) := {a : Fin (n+1) → ℝ //
    a (Fin.last n) = a 0 + 1 ∧
    ∀ i : Fin n, 0 < a i.succ - a i.castSucc ∧ a i.succ - a i.castSucc < 1/2}
  obtain ⟨e, ce, ie, θ, mθ, q, cq, iq, pq, c, hc, massArc, cmp⟩ := polar
  obtain ⟨v, cv, iv, supportFan⟩ := planar_polygons n hn
  have N : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let Q (z : ℝ) := q (z / n)
  have qcont : Continuous Q := cq.comp (continuous_id.div_const _)
  have qinc : StrictMono Q := fun _ _ h => iq (div_lt_div_of_pos_right h N)
  have qperiod (z : ℝ) : Q (z + n) = Q z + 1 := by simp [Q, add_div, N.ne', pq]
  obtain ⟨s, phase⟩ := find_phase hn Q qcont qinc qperiod
  let mean (x : Fin n → ℝ) := (∑ j, x j) / n
  let width (x : Fin n → ℝ) (j : Fin n) := 1 + x j - mean x
  let cut (x : Fin n → ℝ) (j : Fin (n+1)) := s + Fin.partialSum (width x) j
  have cMean : Continuous mean := by dsimp [mean]; fun_prop
  have cWidth (i) : Continuous (fun x => width x i) := by dsimp [width]; fun_prop
  have first (x) : cut x 0 = s := by simp [cut]
  have step (x) (j : Fin n) : cut x j.succ = cut x j.castSucc + width x j := by
    simp only [cut, Fin.partialSum_succ, add_assoc]
  have last (x) : cut x (Fin.last n) = s + n := by
    simp only [cut, Fin.partialSum, Fin.val_last]
    rw [List.take_of_length_le (by simp), Fin.sum_ofFn]
    simp [width, mean, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    field_simp [N.ne']
    ring
  have cCut (j) : Continuous (fun x => cut x j) := by
    induction j using Fin.inductionOn with
    | zero => simpa only [first] using (continuous_const : Continuous (fun _ : Fin n → ℝ => s))
    | succ i ih => simpa only [step, Pi.add_def] using ih.add (cWidth i)
  have baseline (j) : cut 0 j = s + j.val := by
    induction j using Fin.inductionOn with
    | zero => simp [first]
    | succ i ih => simp [step, ih, width, mean, add_assoc]
  let angle (x : Fin n → ℝ) (j : Fin (n+1)) := Q (cut x j)
  have ca (j) : Continuous (fun x => angle x j) := qcont.comp (cCut j)
  let valid (x : Fin n → ℝ) := ∀ i : Fin n,
    0 < angle x i.succ - angle x i.castSucc ∧ angle x i.succ - angle x i.castSucc < 1/2
  have nearby : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), valid x := by
    apply Filter.eventually_all.mpr
    intro i
    have pos : 0 < angle 0 i.succ - angle 0 i.castSucc := by
      apply sub_pos.mpr
      apply qinc
      simp [baseline]
    have small : angle 0 i.succ - angle 0 i.castSucc < 1/2 := by
      simpa [angle, baseline, ← add_assoc] using phase i
    have cd := ((ca i.succ).sub (ca i.castSucc)).continuousAt (x := 0)
    exact (continuousAt_const.eventually_lt cd pos).and (cd.eventually_lt continuousAt_const small)
  obtain ⟨r, hr, good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nearby
  let B := Metric.closedBall (0 : Fin n → ℝ) r
  let b (x : B) : Fan n := ⟨angle x.val, by simp [angle, first, last, qperiod], good x.property⟩
  have cb : Continuous b :=
    (continuous_pi (fun j => (ca j).comp continuous_subtype_val)).subtype_mk _
  let verts (x : B) := v (b x)
  have cvs : Continuous verts := cv.comp cb
  have ivs (x : B) : Function.Injective (verts x) := iv (b x)
  let p (k : ℕ) (x : B) (j : Fin n) := e k (verts x j)
  have cp (k) : Continuous (p k) := continuous_pi fun j =>
    (ce k).comp ((continuous_apply j).comp cvs)
  have ip (k) (x : B) : Function.Injective (p k x) := (ie k).comp (ivs x)
  let mass (k : ℕ) (x : B) (i : Fin n) := μ.real (cell (p k x) i) / (c/n)
  have cm (k i) : Continuous (fun x => mass k x i) := (continuous_cell_mass μ bis (p k) (cp k) (ip k) i).div_const _
  have limit (x : B) (i : Fin n) : Tendsto (fun z : ℕ × B => mass z.1 z.2 i)
      (atTop ×ˢ 𝓝 x) (𝓝 (width x.val i)) := by
    have lim := polar_cell_limit μ e θ (measurable_arc mθ _ _) cmp verts cvs ivs x i
      (fun y => supportFan (b x) (θ y) i)
    change Tendsto _ _ (𝓝 (μ.real {y | InArc (θ y) (q (cut x.val i.castSucc / n)) (q (cut x.val i.succ / n))})) at lim
    have bounds := (good x.property) i
    have lo : cut x.val i.castSucc < cut x.val i.succ := qinc.lt_iff_lt.mp (sub_pos.mp bounds.1)
    have hi : cut x.val i.succ < cut x.val i.castSucc + n := by
      apply qinc.lt_iff_lt.mp
      rw [qperiod]
      have bounds_right : Q (cut x.val i.succ) - Q (cut x.val i.castSucc) < 1/2 := bounds.2
      linarith
    rw [massArc _ _ (div_lt_div_of_pos_right lo N) (by
      rw [← div_self N.ne', ← add_div]
      exact (div_le_div_iff_of_pos_right N).mpr hi.le)] at lim
    have calcWidth : c * (cut x.val i.succ / n - cut x.val i.castSucc / n) / (c/n) = width x.val i := by
      rw [step]
      field_simp [N.ne', hc.ne']
      ring
    exact calcWidth ▸ lim.div_const (c/n)
  have uniform (i : Fin n) : TendstoUniformly (fun k x => mass k x i) (fun x : B => width x.val i) atTop := by
    apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro x
    exact ((((cWidth i).comp continuous_subtype_val).continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
      (limit x i)).mono_right (nhds_le_uniformity _)
  have envelope (i : Fin n) := Metric.tendstoUniformly_iff.mp (uniform i) r hr
  obtain ⟨k, close⟩ := (Filter.eventually_all.mpr envelope).exists
  let err (x : B) (i : Fin n) := width x.val i - mass k x i
  have into (x : B) : err x ∈ B := by
    change dist (err x) 0 ≤ r
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    exact fun i => (close i x).le
  let T : C(B,B) := ⟨fun x => ⟨err x, into x⟩,
    (continuous_pi (fun i => ((cWidth i).comp continuous_subtype_val).sub (cm k i))).subtype_mk _⟩
  obtain ⟨x, fixed⟩ := fixedPoint n r hr T
  have same (i : Fin n) : mass k x i = 1 - mean x.val := by
    have h := congrArg (fun y : B => y.val i) fixed
    change 1 + x.val i - mean x.val - mass k x i = x.val i at h
    linarith
  refine ⟨p k x, ip k x, fun i j => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_⟩
  exact (div_left_inj' (div_pos hc N).ne').mp ((same i).trans (same j).symm)


private theorem equal_volume_small : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_437584.main.{0} := by
  intro circle regular polar fixedPoint m M _ _ _ _ _ _ _ _ _ _ hm n
  classical
  by_cases zero : n = 0
  · subst n
    exact ⟨Fin.elim0, isEmptyElim, fun i => i.elim0⟩
  by_cases line : m = 1
  · subst m
    obtain ⟨L, hL, ⟨e⟩⟩ := circle M
    simpa only [Nat.cast_one] using circle_config hL e n (Nat.pos_of_ne_zero zero) 1
  have dim : 2 ≤ m := by omega
  obtain ⟨finite, bis⟩ := regular m M dim
  let μ : Measure M := Measure.hausdorffMeasure (m : ℝ)
  let : IsFiniteMeasure μ := finite
  have model := polar m M dim
  by_cases one : n = 1
  · subst n
    exact ⟨fun _ => Classical.arbitrary M, Function.injective_of_subsingleton _,
      fun i j => by rw [Subsingleton.elim i j]⟩
  by_cases two : n = 2
  · subst n
    obtain ⟨e, ce, ie, _⟩ := model
    exact two_sites μ bis (e 0) (ce 0) (ie 0)
  exact many_sites μ bis fixedPoint model n (by omega)


open scoped Bundle ENNReal Classical
open Metric

private lemma small_of_countable {α : Type*} [Countable α] : Small.{0} α :=
  small_of_injective (Countable.exists_injective_nat α).choose_spec

private lemma small_of_secondCountable_t2 {α : Type*} [TopologicalSpace α] [T2Space α]
    [SecondCountableTopology α] : Small.{0} α := by
  let b := TopologicalSpace.countableBasis α
  have hb_cnt : b.Countable := TopologicalSpace.countable_countableBasis α
  have hb_basis : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isBasis_countableBasis α
  have : Countable b := hb_cnt.to_subtype
  have : Small.{0} b := small_of_countable
  let f : α → Set b := fun x => {u : b | x ∈ u.1}
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hopen : IsOpen ({y}ᶜ : Set α) := isClosed_singleton.isOpen_compl
    obtain ⟨u, hub, hxu, huy⟩ := hb_basis.isOpen_iff.mp hopen x hne
    have hmem : (⟨u, hub⟩ : b) ∈ f x := hxu
    rw [hxy] at hmem
    exact huy hmem rfl
  exact small_of_injective hf

/- Isometric transport allows each geometric hypothesis to be stated in Type. -/
set_option maxHeartbeats 1600000 in
private theorem transfer_from_small (small : type_of% @OMA.S_mo_437584.main.{0}) :
    type_of% @OMA.S_mo_437584.main := by
  intro n X _ _ _ hRB hCRB hRM _ _ _ _ hn k
  classical
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (Space n) X
  have : Small.{0} X := small_of_secondCountable_t2
  let X' : Type := Shrink.{0} X
  let q : X' ≃ X := (equivShrink X).symm
  let _ : MetricSpace X' := MetricSpace.induced q q.injective inferInstance
  let iso : X' ≃ᵢ X := ⟨q, fun _ _ => rfl⟩
  let f := iso.toHomeomorph
  have : CompactSpace X' := f.symm.compactSpace
  have : ConnectedSpace X' := f.symm.surjective.connectedSpace f.symm.continuous
  let _ : MeasurableSpace X' := borel X'
  have : BorelSpace X' := ⟨rfl⟩
  let homeomorphChartedSpace (e : X' ≃ₜ X) : ChartedSpace (Space n) X' :=
    { atlas := { c' | ∃ c ∈ atlas (Space n) X, c' = e.toOpenPartialHomeomorph.trans c }
      chartAt x' := e.toOpenPartialHomeomorph.trans (chartAt (Space n) (e x'))
      mem_chart_source x' := by simp
      chart_mem_atlas x' := ⟨chartAt (Space n) (e x'), chart_mem_atlas (Space n) (e x'), rfl⟩ }
  have homeomorphChartedSpace_isManifold (e : X' ≃ₜ X) :
      let _ := homeomorphChartedSpace e
      IsManifold (𝓡 n) ∞ X' := by
    intro cs
    refine isManifold_of_contDiffOn (𝓡 n) ∞ X' ?_
    intro c₁' c₂' hc₁' hc₂'
    rcases hc₁' with ⟨c₁, hc₁, rfl⟩
    rcases hc₂' with ⟨c₂, hc₂, rfl⟩
    have hmem := (contDiffGroupoid ∞ (𝓡 n)).compatible hc₁ hc₂
    have hcd : ContDiffOn ℝ ∞ ((c₁.symm.trans c₂) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (c₁.symm.trans c₂).source := by
      simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hmem.1
    have hsrc : ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
        (e.toOpenPartialHomeomorph.trans c₂)).source = (c₁.symm.trans c₂).source := by
      ext y
      simp
    have hfun : ∀ y ∈ (c₁.symm.trans c₂).source,
        ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
          (e.toOpenPartialHomeomorph.trans c₂)) y = (c₁.symm.trans c₂) y := by
      intro y _
      simp
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    rw [hsrc]
    exact hcd.congr hfun
  have homeomorphChartedSpace_contMDiff_coe {k : ℕ∞ω} (e : X' ≃ₜ X) :
      let _ := homeomorphChartedSpace e
      ContMDiff (𝓡 n) (𝓡 n) k e := by
    intro cs x'
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 n) x' x' = chartAt (EuclideanSpace ℝ (Fin n)) (e x') (e x') := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).target ∈
        𝓝 (extChartAt (𝓡 n) x' x') := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).open_target.mem_nhds
        (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := k) (s := Set.range (𝓡 n))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) (e x')).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).symm
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')) (e x'))))) =
        (chartAt (EuclideanSpace ℝ (Fin n)) (e x')) (e x')
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) (e x')).left_inv (mem_chart_source _ _)]
  have homeomorphChartedSpace_contMDiff_symm {k : ℕ∞ω} (e : X' ≃ₜ X) :
      let _ := homeomorphChartedSpace e
      ContMDiff (𝓡 n) (𝓡 n) k e.symm := by
    intro cs x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 n) x x = chartAt (EuclideanSpace ℝ (Fin n)) x x := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∈
        𝓝 (extChartAt (𝓡 n) x x) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := k) (s := Set.range (𝓡 n))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) x).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin n)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm
          ((chartAt (EuclideanSpace ℝ (Fin n)) x) x)))) =
        (chartAt (EuclideanSpace ℝ (Fin n)) x) x
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ _)]
  have homeomorphChartedSpace_mfderiv_coe (e : X' ≃ₜ X) (x' : X') :
      let _ := homeomorphChartedSpace e
      mfderiv (𝓡 n) (𝓡 n) e x' = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro cs
    have hmd : MDifferentiableAt (𝓡 n) (𝓡 n) e x' :=
      (homeomorphChartedSpace_contMDiff_coe (k := ∞) e x').mdifferentiableAt (by simp)
    simp only [mfderiv, hmd, ↓reduceIte]
    have hpt : extChartAt (𝓡 n) x' x' = chartAt (EuclideanSpace ℝ (Fin n)) (e x') (e x') := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).target ∈
        𝓝 (extChartAt (𝓡 n) x' x') := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).open_target.mem_nhds (mem_chart_target _ _)
    have hev : writtenInExtChartAt (𝓡 n) (𝓡 n) x' e =ᶠ[𝓝 (extChartAt (𝓡 n) x' x')] id := by
      filter_upwards [htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) (e x')).right_inv hy]
    rw [show Set.range (𝓡 n) = Set.univ by simp, fderivWithin_univ]
    rw [hev.fderiv_eq, fderiv_id]
  have homeomorphChartedSpace_mfderiv_symm (e : X' ≃ₜ X) (x : X) :
      let _ := homeomorphChartedSpace e
      mfderiv (𝓡 n) (𝓡 n) e.symm x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro cs
    have hmd : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm x :=
      (homeomorphChartedSpace_contMDiff_symm (k := ∞) e x).mdifferentiableAt (by simp)
    simp only [mfderiv, hmd, ↓reduceIte]
    have hpt : extChartAt (𝓡 n) x x = chartAt (EuclideanSpace ℝ (Fin n)) x x := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∈
        𝓝 (extChartAt (𝓡 n) x x) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds (mem_chart_target _ _)
    have hev : writtenInExtChartAt (𝓡 n) (𝓡 n) x e.symm =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] id := by
      filter_upwards [htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) x).right_inv hy]
    rw [show Set.range (𝓡 n) = Set.univ by simp, fderivWithin_univ]
    rw [hev.fderiv_eq, fderiv_id]
  let homeomorphRiemannianMetric (e : X' ≃ₜ X) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      Bundle.RiemannianMetric (fun x' : X' => TangentSpace (𝓡 n) x') :=
    { inner := fun x' => hRB.g.inner (e x')
      symm := fun x' => hRB.g.symm (e x')
      pos := fun x' => hRB.g.pos (e x')
      continuousAt := fun x' => hRB.g.continuousAt (e x')
      isVonNBounded := fun x' => hRB.g.isVonNBounded (e x') }
  have homeomorph_symmL_eq (e : X' ≃ₜ X) (x₀' x' : X') (v : EuclideanSpace ℝ (Fin n)) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      let _ : IsManifold (𝓡 n) ∞ X' := homeomorphChartedSpace_isManifold e
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL ℝ x' v :
        EuclideanSpace ℝ (Fin n)) =
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL ℝ (e x') v :
        EuclideanSpace ℝ (Fin n)) := by
    intro csX' hMan'
    have hchart_src :
        x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀').source ↔
          e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := by
      change x' ∈ (e.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀'))).source ↔ _
      simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        Set.mem_inter_iff, Set.mem_univ, Set.mem_preimage, true_and]
      rfl
    by_cases hx : x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀').source
    · have hxe : e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := hchart_src.mp hx
      have hL : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
          ℝ x' v : EuclideanSpace ℝ (Fin n)) =
          fderivWithin ℝ ((chartAt (EuclideanSpace ℝ (Fin n)) x').extend (𝓡 n) ∘
            ((chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n)).symm)
            (Set.range (𝓡 n)) ((chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n) x') v := by
        rw [TangentBundle.symmL_trivializationAt_eq_core hx]; rfl
      have hR : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
          ℝ (e x') v : EuclideanSpace ℝ (Fin n)) =
          fderivWithin ℝ ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).extend (𝓡 n) ∘
            ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n)).symm)
            (Set.range (𝓡 n)) ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n) (e x')) v := by
        rw [TangentBundle.symmL_trivializationAt_eq_core hxe]; rfl
      rw [hL, hR]
      have hcomp : ((chartAt (EuclideanSpace ℝ (Fin n)) x').extend (𝓡 n) ∘
          ((chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n)).symm) =
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).extend (𝓡 n) ∘
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n)).symm) := by
        funext y
        change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
          (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).symm y))) =
          (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).symm y)
        simp
      have hpt : (chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n) x' =
          (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n) (e x') := rfl
      rw [hcomp, hpt]
    · have hxe : e x' ∉ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := mt hchart_src.mpr hx
      have hL : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
          ℝ x' v : EuclideanSpace ℝ (Fin n)) = 0 :=
        Bundle.Trivialization.symmL_apply_of_notMem _ (by simpa using hx) v
      have hR : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
          ℝ (e x') v : EuclideanSpace ℝ (Fin n)) = 0 :=
        Bundle.Trivialization.symmL_apply_of_notMem _ (by simpa using hxe) v
      exact hL.trans hR.symm
  have homeomorph_isContMDiffRiemannianBundle (e : X' ≃ₜ X) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      let _ : IsManifold (𝓡 n) ∞ X' := homeomorphChartedSpace_isManifold e
      let _ : Bundle.RiemannianBundle (fun x' : X' => TangentSpace (𝓡 n) x') :=
        ⟨homeomorphRiemannianMetric e⟩
      IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x' : X' => TangentSpace (𝓡 n) x') := by
    intro csX' hMan' instRB'
    obtain ⟨gX, hgX_mdiff, hgX_inner⟩ := hCRB.exists_contMDiff
    refine ⟨fun x' => gX (e x'), ?_, fun x' v w => hgX_inner (e x') v w⟩
    intro x₀'
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hX := (contMDiffAt_hom_bundle _ (x₀ := e x₀')).mp (hgX_mdiff (e x₀'))
    have hcomp := hX.2.comp x₀' (homeomorphChartedSpace_contMDiff_coe (k := ∞) e x₀')
    refine hcomp.congr_of_eventuallyEq ?_
    let T' := trivializationAt (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀'
    let T := trivializationAt (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) (e x₀')
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin n)) x₀'] with x' hx
    have hxe : e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := by
      change x' ∈ (e.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀'))).source at hx
      simpa [OpenPartialHomeomorph.trans_source] using hx
    have hbx : x' ∈ T'.baseSet := by
      change x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀').source ∩ Set.univ
      exact ⟨hx, trivial⟩
    have hbxe : e x' ∈ T.baseSet := by
      change e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source ∩ Set.univ
      exact ⟨hxe, trivial⟩
    ext v w
    let φ' : TangentSpace (𝓡 n) x' →L[ℝ] ℝ :=
      (gX (e x')) ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
        ℝ x' v)
    let φ : TangentSpace (𝓡 n) (e x') →L[ℝ] ℝ :=
      (gX (e x')) ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
        ℝ (e x') v)
    change (T'.continuousLinearMapAt ℝ x' φ') w = (T.continuousLinearMapAt ℝ (e x') φ) w
    have hL : (T'.continuousLinearMapAt ℝ x' φ') w =
        φ' ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
          ℝ x' w) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hbx]
      change (ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) ℝ (Bundle.Trivial X' ℝ) x₀' x' x₀' x' φ') w = _
      simp [ContinuousLinearMap.inCoordinates]
    have hR : (T.continuousLinearMapAt ℝ (e x') φ) w =
        φ ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
          ℝ (e x') w) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hbxe]
      change (ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) ℝ (Bundle.Trivial X ℝ) (e x₀') (e x') (e x₀') (e x') φ) w = _
      simp [ContinuousLinearMap.inCoordinates]
    rw [hL, hR]
    exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) => gX (e x') a b)
      (homeomorph_symmL_eq e x₀' x' v) (homeomorph_symmL_eq e x₀' x' w)
  have homeomorph_isRiemannianManifold (e : X' ≃ₜ X) (he_iso : Isometry e) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      let _ : Bundle.RiemannianBundle (fun x' : X' => TangentSpace (𝓡 n) x') :=
        ⟨homeomorphRiemannianMetric e⟩
      IsRiemannianManifold (𝓡 n) X' := by
    intro csX' instRB'
    refine ⟨fun x' y' => ?_⟩
    have hed : edist x' y' = Manifold.riemannianEDist (𝓡 n) (e x') (e y') := by
      rw [← he_iso x' y', hRM.out (e x') (e y')]
    rw [hed]
    have he_mdiff : ContMDiff (𝓡 n) (𝓡 n) 1 e :=
      homeomorphChartedSpace_contMDiff_coe (k := 1) e
    have hes_mdiff : ContMDiff (𝓡 n) (𝓡 n) 1 e.symm :=
      homeomorphChartedSpace_contMDiff_symm (k := 1) e
    have hnorm_eq : ∀ (z' : X') (v : EuclideanSpace ℝ (Fin n)),
        @enorm (TangentSpace (𝓡 n) z') _ v = @enorm (TangentSpace (𝓡 n) (e z')) _ v := by
      intro z' v
      rfl
    apply le_antisymm
    · conv_rhs => rw [Manifold.riemannianEDist]
      rw [le_iInf₂_iff]
      intro γ' hγ'
      let γ : Path (e x') (e y') := γ'.map e.continuous
      have hγ : ContMDiff (𝓡∂ 1) (𝓡 n) 1 γ := he_mdiff.comp hγ'
      have hle : Manifold.riemannianEDist (𝓡 n) (e x') (e y') ≤
          ∫⁻ t, ‖mfderiv (𝓡∂ 1) (𝓡 n) γ t 1‖ₑ := by
        rw [Manifold.riemannianEDist]; exact biInf_le _ hγ
      refine hle.trans_eq ?_
      congr 1; funext t
      have hmd_e : MDifferentiableAt (𝓡 n) (𝓡 n) e (γ' t) :=
        he_mdiff.mdifferentiable one_ne_zero (γ' t)
      have hmd_γ' : MDifferentiableAt (𝓡∂ 1) (𝓡 n) γ' t :=
        hγ'.mdifferentiable one_ne_zero t
      have hchain : mfderiv (𝓡∂ 1) (𝓡 n) γ t =
          (mfderiv (𝓡 n) (𝓡 n) e (γ' t)).comp (mfderiv (𝓡∂ 1) (𝓡 n) γ' t) :=
        mfderiv_comp t hmd_e hmd_γ'
      rw [hchain, homeomorphChartedSpace_mfderiv_coe e (γ' t)]
      exact (hnorm_eq (γ' t) _).symm
    · conv_rhs => rw [Manifold.riemannianEDist]
      rw [le_iInf₂_iff]
      intro γ hγ
      let γ' : Path x' y' :=
        (γ.map e.symm.continuous).cast
          (e.symm_apply_apply x').symm (e.symm_apply_apply y').symm
      have hγ' : ContMDiff (𝓡∂ 1) (𝓡 n) 1 γ' := hes_mdiff.comp hγ
      have hle : Manifold.riemannianEDist (𝓡 n) x' y' ≤
          ∫⁻ t, ‖mfderiv (𝓡∂ 1) (𝓡 n) γ' t 1‖ₑ := by
        rw [Manifold.riemannianEDist]; exact biInf_le _ hγ'
      refine hle.trans_eq ?_
      congr 1; funext t
      have hmd_es : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (γ t) :=
        hes_mdiff.mdifferentiable one_ne_zero (γ t)
      have hmd_γ : MDifferentiableAt (𝓡∂ 1) (𝓡 n) γ t :=
        hγ.mdifferentiable one_ne_zero t
      have hchain : mfderiv (𝓡∂ 1) (𝓡 n) γ' t =
          (mfderiv (𝓡 n) (𝓡 n) e.symm (γ t)).comp (mfderiv (𝓡∂ 1) (𝓡 n) γ t) :=
        mfderiv_comp t hmd_es hmd_γ
      rw [hchain, homeomorphChartedSpace_mfderiv_symm e (γ t)]
      let v : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡∂ 1) (𝓡 n) γ t 1
      have h1 : @enorm (TangentSpace (𝓡 n) (γ' t)) _ v =
          @enorm (TangentSpace (𝓡 n) (e (γ' t))) _ v := rfl
      have h2 : ∀ z₁ z₂ : X, z₁ = z₂ →
          @enorm (TangentSpace (𝓡 n) z₁) _ v = @enorm (TangentSpace (𝓡 n) z₂) _ v := by
        rintro z _ rfl; rfl
      exact h1.trans (h2 (e (γ' t)) (γ t) (e.apply_symm_apply (γ t)))
  let _ : ChartedSpace (Space n) X' := homeomorphChartedSpace f
  have : IsManifold (𝓡 n) ∞ X' := homeomorphChartedSpace_isManifold f
  let _ : Bundle.RiemannianBundle (fun x : X' => TangentSpace (𝓡 n) x) :=
    ⟨homeomorphRiemannianMetric f⟩
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Space n) (fun x : X' => TangentSpace (𝓡 n) x) :=
    homeomorph_isContMDiffRiemannianBundle f
  have : IsRiemannianManifold (𝓡 n) X' := homeomorph_isRiemannianManifold f iso.isometry
  obtain ⟨p, ip, equal⟩ := small n X' hn k
  refine ⟨iso ∘ p, iso.injective.comp ip, fun i j => ?_⟩
  have cells (l : Fin k) : iso ⁻¹' cell (iso ∘ p) l = cell p l := by
    ext x
    simp [cell, iso.dist_eq]
  simpa only [← cells, iso.hausdorffMeasure_preimage] using equal i j

end VoronoiGeometry

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_437584.main := by
  intro circle regular polar fixedPoint
  exact transfer_from_small (equal_volume_small circle regular polar fixedPoint)

end
end OMA.R_mo_437584_R1
