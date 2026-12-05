import OMAStatements.S_mo_380310
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

open Set Filter Topology Metric
open scoped NNReal

namespace OMA.S_mo_380310

/-- Properness of the action and a compact set of orbit representatives give compact
small balls of uniform radius. Geodesic interpolation then gives compact larger balls. -/
private lemma geometric_proper {G X : Type*} [Group G] [Group.FG G] [MetricSpace X]
    [MulAction G X] (hc : IsCATZero X) (ha : IsGeometric G X) (p : X) : ProperSpace X := by
  classical
  obtain ⟨K, hK, hcover⟩ := ha.2.2
  have : Countable G := by
    obtain ⟨A, hA, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
      (inferInstance : Group.FG G)
    exact hf.countable
  let _ : Encodable G := Encodable.ofCountable G
  have hlocal (x : X) : ∃ r > 0, IsCompact (closedBall x r) := by
    by_contra! hn
    have he (n : ℕ) : ∃ y ∈ ball x (1 / ((n : ℝ) + 1)),
        ∀ g : G, Encodable.encode g ≤ n → y ∉ (fun k : X => g • k) '' K := by
      by_contra! hn'
      let T : Set G := {g | Encodable.encode g ≤ n}
      have hT : T.Finite :=
        (Set.finite_le_nat n).preimage Encodable.encode_injective.injOn
      have hU : IsCompact (⋃ g ∈ T, (fun k : X => g • k) '' K) :=
        hT.isCompact_biUnion fun g _ => hK.image (ha.1 g).continuous
      have hp : 0 < (1 / ((n : ℝ) + 1)) / 2 := by positivity
      apply hn _ hp
      apply hU.of_isClosed_subset isClosed_closedBall
      intro y hy
      have hb : y ∈ ball x (1 / ((n : ℝ) + 1)) :=
        closedBall_subset_ball (by linarith) hy
      obtain ⟨g, hg, hy'⟩ := hn' y hb
      exact mem_iUnion₂.mpr ⟨g, hg, hy'⟩
    choose y hy hex using he
    have hlim : Tendsto y atTop (𝓝 x) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      have hlim' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim' ε hε
      refine ⟨N, fun n hn' => (mem_ball.mp (hy n)).trans ?_⟩
      have hnε := hN n hn'
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hnε
    let L : Set X := K ∪ insert x (range y)
    have hL : IsCompact L := hK.union hlim.isCompact_insert_range
    obtain ⟨N, hN⟩ := ((ha.2.1 L hL).image Encodable.encode).bddAbove
    obtain ⟨g, k, hk, hgy⟩ := hcover (y N)
    have hgL : g ∈ {g : G | ∃ z ∈ L, g • z ∈ L} :=
      ⟨k, Or.inl hk, Or.inr (Or.inr (hgy ▸ mem_range_self N))⟩
    exact hex N g (hN (mem_image_of_mem _ hgL)) ⟨k, hk, hgy⟩
  choose ρ hρ hcompact using hlocal
  obtain ⟨ε, hε, huniform⟩ := lebesgue_number_lemma_of_metric
    (c := fun x => ball x (ρ x)) hK (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (hρ x)⟩)
  let d : ℝ := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hsmall (x : X) : IsCompact (closedBall x (2 * d)) := by
    obtain ⟨g, k, hk, rfl⟩ := hcover x
    obtain ⟨z, hz⟩ := huniform k hk
    have hkball : IsCompact (closedBall k (2 * d)) :=
      (hcompact z).of_isClosed_subset isClosed_closedBall
        ((closedBall_subset_ball (by dsimp [d]; linarith)).trans
          (hz.trans ball_subset_closedBall))
    apply (hkball.image (ha.1 g).continuous).of_isClosed_subset isClosed_closedBall
    intro w hw
    refine ⟨g⁻¹ • w, ?_, by simp⟩
    rw [mem_closedBall] at hw ⊢
    rw [← (ha.1 g).dist_eq, smul_inv_smul]
    exact hw
  have hlarge (n : ℕ) : IsCompact (closedBall p ((n : ℝ) * d)) := by
    induction n with
    | zero =>
      simp
    | succ n ih =>
      let B := closedBall p ((n : ℝ) * d)
      obtain ⟨F, hF⟩ := ih.elim_finite_subcover (fun z : B => ball z.1 d)
        (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hd⟩)
      apply ((Finset.finite_toSet F).isCompact_biUnion
        (fun z _ => hsmall (z : B).1)).of_isClosed_subset isClosed_closedBall
      intro w hw
      have hz : ∃ z ∈ B, dist w z ≤ d := by
        by_cases h : w ∈ B
        · exact ⟨w, h, by simp [hd.le]⟩
        · have hw' : dist p w ≤ (n + 1 : ℕ) * d := by
            simpa only [mem_closedBall, dist_comm] using hw
          have hlt : (n : ℝ) * d < dist p w := by
            simpa only [B, mem_closedBall, dist_comm, not_le] using h
          have hpos : 0 < dist p w := lt_of_le_of_lt (by positivity) hlt
          let s := (n : ℝ) * d / dist p w
          have hs0 : 0 ≤ s := by dsimp [s]; positivity
          have hs1 : s ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hlt.le)
          have hs : s * dist p w = (n : ℝ) * d := div_mul_cancel₀ _ hpos.ne'
          obtain ⟨z, hz₁, hz₂⟩ := hc.1 p w s hs0 hs1
          refine ⟨z, ?_, ?_⟩
          · simp only [B, mem_closedBall, dist_comm z p, hz₁, hs, le_rfl]
          · rw [dist_comm w z, hz₂, sub_mul, one_mul, hs]
            push_cast at hw'
            linarith
      obtain ⟨z, hz, hwz⟩ := hz
      obtain ⟨a, haF, hza⟩ := mem_iUnion₂.mp (hF hz)
      refine mem_iUnion₂.mpr ⟨a, haF, ?_⟩
      rw [mem_closedBall]
      exact (dist_triangle w z a.1).trans (by linarith [mem_ball.mp hza])
  refine ⟨fun x r => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((r + dist x p) / d)
  exact (hlarge n).of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall' ((div_lt_iff₀ hd).mp hn).le)

private abbrev compactification {X : Type*} [MetricSpace X] (p : X) : Set (X → ℝ) :=
  closure (range (normalizedDistance p))

private lemma normalized_continuous {X : Type*} [MetricSpace X] (p : X) :
    Continuous (normalizedDistance p) :=
  continuous_pi fun x => ((continuous_const (y := x)).dist continuous_id).sub
    ((continuous_const (y := p)).dist continuous_id)

private lemma normalized_difference {X : Type*} [MetricSpace X] (p y x z : X) :
    normalizedDistance p y x - normalizedDistance p y z ≤ dist x z := by
  unfold normalizedDistance
  linarith [dist_triangle x z y]

private lemma closure_difference {X : Type*} [MetricSpace X] {p : X} {h : X → ℝ}
    (hh : h ∈ compactification p) (x z : X) : h x - h z ≤ dist x z := by
  apply closure_minimal (t := {g : X → ℝ | g x - g z ≤ dist x z}) _ _ hh
  · rintro _ ⟨y, rfl⟩
    exact normalized_difference p y x z
  · exact isClosed_le ((continuous_apply x).sub (continuous_apply z)) continuous_const

private lemma closure_at_base {X : Type*} [MetricSpace X] {p : X} {h : X → ℝ}
    (hh : h ∈ compactification p) : h p = 0 := by
  apply closure_minimal (t := {g : X → ℝ | g p = 0}) _ _ hh
  · rintro _ ⟨y, rfl⟩
    simp [normalizedDistance]
  · exact isClosed_eq (continuous_apply p) continuous_const

private lemma isCompact_compactification {X : Type*} [MetricSpace X] (p : X) :
    IsCompact (compactification p) := by
  refine (isCompact_univ_pi (fun x : X => isCompact_Icc (a := -dist x p) (b := dist x p))).of_isClosed_subset
    isClosed_closure ?_
  intro h hh
  have h0 := closure_at_base hh
  intro x _
  exact ⟨by linarith [closure_difference hh p x, dist_comm p x],
    by linarith [closure_difference hh x p]⟩

private lemma normalized_center_bound {X : Type*} [MetricSpace X] (p y z x : X) :
    |normalizedDistance p y x - normalizedDistance p z x| ≤ 2 * dist y z := by
  rw [abs_le]
  unfold normalizedDistance
  constructor
  · linarith [dist_triangle x y z, dist_triangle p z y, dist_comm z y]
  · linarith [dist_triangle x z y, dist_triangle p y z, dist_comm z y]

private lemma interpolate_dist {X : Type*} [MetricSpace X] (hc : IsCATZero X)
    {a b z : X} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : IsInterpolation a b z s) (x : X) :
    dist x z ≤ (1 - s) * dist x a + s * dist x b := by
  have h₁ : 0 ≤ 1 - s := by linarith
  have h₂ : 0 ≤ (1 - s) * dist x a + s * dist x b := by positivity
  have habs : |dist x a - dist x b| ≤ dist a b := by
    rw [abs_le]
    constructor <;> linarith only [dist_triangle x a b, dist_triangle x b a, dist_comm b a]
  have hd : (dist x a - dist x b) ^ 2 ≤ dist a b ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) dist_nonneg).2 habs
  have hm := mul_le_mul_of_nonneg_left hd (mul_nonneg hs h₁)
  apply (sq_le_sq₀ dist_nonneg h₂).1
  nlinarith only [hc.2 a b z s hs hs' hz x, hm]

private lemma closure_convex {X : Type*} [MetricSpace X] (hc : IsCATZero X)
    {p : X} {h : X → ℝ} (hh : h ∈ compactification p)
    {a b z : X} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : IsInterpolation a b z s) : h z ≤ (1 - s) * h a + s * h b := by
  apply closure_minimal (t := {g : X → ℝ | g z ≤ (1 - s) * g a + s * g b}) _ _ hh
  · rintro _ ⟨y, rfl⟩
    unfold normalizedDistance
    dsimp
    have hdist := interpolate_dist hc hs hs' hz y
    rw [dist_comm y z, dist_comm y a, dist_comm y b] at hdist
    nlinarith only [hdist]
  · exact isClosed_le (continuous_apply z)
      ((continuous_const.mul (continuous_apply a)).add (continuous_const.mul (continuous_apply b)))

/-- Truncating the geodesic from `p` to `y` at radius `t` raises its normalized
distance function at `x` by at most `dist x p ^ 2 / (2 * t)`. -/
private lemma prefix_estimate {X : Type*} [MetricSpace X] (hc : IsCATZero X)
    {p y : X} {t : ℝ} (ht : 0 < t) (htR : t ≤ dist p y) :
    ∃ z : sphere p t, ∀ x : X,
      normalizedDistance p y x ≤ normalizedDistance p z.1 x ∧
      normalizedDistance p z.1 x ≤ normalizedDistance p y x + dist x p ^ 2 / (2 * t) := by
  let R := dist p y
  have hR : 0 < R := ht.trans_le htR
  let s := t / R
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs' : s ≤ 1 := (div_le_one hR).2 htR
  have hsR : s * R = t := div_mul_cancel₀ _ hR.ne'
  obtain ⟨z, hz⟩ := hc.1 p y s hs hs'
  have hz₁ : dist p z = t := hz.1.trans hsR
  have hz₂ : dist z y = R - t := by rw [hz.2, sub_mul, one_mul, hsR]
  refine ⟨⟨z, by simpa only [mem_sphere, dist_comm z p] using hz₁⟩, fun x => ⟨?_, ?_⟩⟩
  · simp only [normalizedDistance, hz₁]
    change dist x y - R ≤ dist x z - t
    linarith [dist_triangle x z y]
  · have habs : |dist x y - R| ≤ dist x p := by
      rw [abs_le]
      constructor <;> linarith [dist_triangle x p y, dist_triangle p x y, dist_comm p x]
    have hsq : (dist x y - R) ^ 2 ≤ dist x p ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) dist_nonneg).2 habs
    have hmul := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hsq) hs
    have hquad := hc.2 p y z s hs hs' hz x
    change dist x z ^ 2 ≤ (1 - s) * dist x p ^ 2 + s * dist x y ^ 2 -
      s * (1 - s) * R ^ 2 at hquad
    have hrw : (1 - s) * dist x p ^ 2 + s * dist x y ^ 2 - s * (1 - s) * R ^ 2 =
        dist x p ^ 2 + s * ((dist x y - R) ^ 2 - dist x p ^ 2) +
          2 * (s * R) * (dist x y - R) + (s * R) ^ 2 := by ring
    rw [hrw, hsR] at hquad
    simp only [normalizedDistance, hz₁]
    change dist x z - t ≤ dist x y - R + dist x p ^ 2 / (2 * t)
    have hdiff : dist x z - t - (dist x y - R) ≤ dist x p ^ 2 / (2 * t) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
      nlinarith only [hquad, hmul, sq_nonneg (dist x z - t)]
    linarith only [hdiff]

private def prefixFunctions {X : Type*} [MetricSpace X] (p : X) (t : ℝ) : Set (X → ℝ) :=
  {h | ∃ z : sphere p t, ∀ x : X, h x ≤ normalizedDistance p z.1 x ∧
    normalizedDistance p z.1 x ≤ h x + dist x p ^ 2 / (2 * t)}

private lemma isClosed_prefixFunctions {X : Type*} [MetricSpace X] [ProperSpace X]
    (p : X) (t : ℝ) : IsClosed (prefixFunctions p t) := by
  let P := fun (x : X) (q : (X → ℝ) × sphere p t) =>
    q.1 x ≤ normalizedDistance p q.2.1 x ∧
      normalizedDistance p q.2.1 x ≤ q.1 x + dist x p ^ 2 / (2 * t)
  have hP (x : X) : IsClosed {q | P x q} := by
    have h₁ : Continuous (fun q : (X → ℝ) × sphere p t => q.1 x) :=
      (continuous_apply x).comp continuous_fst
    have h₂ : Continuous (fun q : (X → ℝ) × sphere p t =>
        normalizedDistance p q.2.1 x) :=
      (continuous_apply x).comp ((normalized_continuous p).comp
        (continuous_subtype_val.comp continuous_snd))
    exact (isClosed_le h₁ h₂).inter (isClosed_le h₂ (h₁.add continuous_const))
  have hi : IsClosed (⋂ x : X, {q | P x q}) := isClosed_iInter hP
  have he : prefixFunctions p t = Prod.fst '' (⋂ x : X, {q | P x q}) := by
    ext h
    simp only [prefixFunctions, mem_ofPred_eq, mem_image, mem_iInter, Prod.exists, P]
    exact ⟨fun ⟨z, hz⟩ => ⟨h, z, hz, rfl⟩,
      fun ⟨f, z, hz, hf⟩ => ⟨z, hf ▸ hz⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hi

private lemma compactification_split {X : Type*} [MetricSpace X] [ProperSpace X]
    (hc : IsCATZero X) (p : X) {S : Set X} (hS : IsClosed S) {t : ℝ} (ht : 0 < t) :
    closure (normalizedDistance p '' S) ⊆
      normalizedDistance p '' (S ∩ closedBall p t) ∪ prefixFunctions p t := by
  have hball := (isCompact_closedBall p t).of_isClosed_subset
    (hS.inter isClosed_closedBall) inter_subset_right
  refine closure_minimal ?_ ((hball.image (normalized_continuous p)).isClosed.union
    (isClosed_prefixFunctions p t))
  rintro _ ⟨y, hy, rfl⟩
  by_cases h : y ∈ closedBall p t
  · exact Or.inl ⟨y, ⟨hy, h⟩, rfl⟩
  · exact Or.inr (prefix_estimate hc ht
      (le_of_lt (by simpa only [mem_closedBall, dist_comm y p, not_le] using h)))

private lemma boundary_prefix {X : Type*} [MetricSpace X] [ProperSpace X]
    (hc : IsCATZero X) {p : X} (h : Boundary p) {t : ℝ} (ht : 0 < t) :
    h.1 ∈ prefixFunctions p t := by
  have hs := compactification_split hc p isClosed_univ ht
    (by simpa only [image_univ] using h.2.1)
  rcases hs with ⟨y, _, hy⟩ | hp
  · exact (h.2.2 ⟨y, hy⟩).elim
  · exact hp

private lemma support_of_prefix {X : Type*} [MetricSpace X]
    {p : X} {h : X → ℝ} (hh : h ∈ compactification p) {t : ℝ}
    {z : sphere p t} (hz : ∀ x, h x ≤ normalizedDistance p z.1 x ∧
      normalizedDistance p z.1 x ≤ h x + dist x p ^ 2 / (2 * t)) : h z.1 = -t := by
  have hdist : dist p z.1 = t := by exact (dist_comm p z.1).trans (mem_sphere.mp z.2)
  have hzp := closure_difference hh p z.1
  have hp := closure_at_base hh
  have hz' := (hz z.1).1
  simp only [normalizedDistance, dist_self, hdist, zero_sub] at hz'
  linarith

private lemma boundary_unbounded_below {X : Type*} [MetricSpace X] [ProperSpace X]
    (hc : IsCATZero X) {p : X} (h : Boundary p) (C : ℝ) : ∃ x, h.1 x < C := by
  obtain ⟨z, hz⟩ := boundary_prefix hc h (t := |C| + 1) (by positivity)
  exact ⟨z.1, by linarith [support_of_prefix h.2.1 hz, neg_abs_le C]⟩

private lemma boundary_of_unbounded_below {X : Type*} [MetricSpace X] {p : X} {h : X → ℝ}
    (hh : h ∈ compactification p) (hb : ∀ C : ℝ, ∃ x, h x < C) : h ∈ Boundary p := by
  refine ⟨hh, ?_⟩
  rintro ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hb (-dist p y)
  exact (not_lt_of_ge (show 0 ≤ dist x y from dist_nonneg)) (by
    simpa only [normalizedDistance, sub_lt_iff_lt_add, neg_add_cancel] using hx)

private lemma isCompact_boundary {X : Type*} [MetricSpace X] [ProperSpace X]
    (hc : IsCATZero X) (p : X) : IsCompact (Boundary p) := by
  have hb : Boundary p = compactification p ∩ ⋂ t : {t : ℝ // 0 < t},
      prefixFunctions p t.1 := by
    ext h
    simp only [mem_inter_iff, mem_iInter]
    constructor
    · intro hh
      exact ⟨hh.1, fun t => boundary_prefix hc ⟨h, hh⟩ t.2⟩
    · rintro ⟨hh, hp⟩
      apply boundary_of_unbounded_below hh
      intro C
      obtain ⟨z, hz⟩ := hp ⟨|C| + 1, by positivity⟩
      exact ⟨z.1, by linarith [support_of_prefix hh hz, neg_abs_le C]⟩
  rw [hb]
  exact (isCompact_compactification p).inter_right
    (isClosed_iInter fun t => isClosed_prefixFunctions p t.1)

private lemma support_unique {X : Type*} [MetricSpace X]
    (hc : IsCATZero X) {p z w : X} {h : X → ℝ}
    (hh : h ∈ compactification p) {t : ℝ} (ht : 0 ≤ t)
    (hz : dist p z = t) (hw : dist p w = t) (hhz : h z = -t) (hhw : h w = -t) :
    z = w := by
  obtain ⟨m, hm⟩ := hc.1 z w (1 / 2) (by norm_num) (by norm_num)
  have hval := closure_convex hc hh (by norm_num) (by norm_num) hm
  have hr : t ≤ dist p m := by
    linarith only [hval, closure_difference hh p m, closure_at_base hh, hhz, hhw]
  have hs := (sq_le_sq₀ ht dist_nonneg).2 hr
  have hq := hc.2 _ _ _ _ (by norm_num) (by norm_num) hm p
  rw [hz, hw] at hq
  have hzero : dist z w ^ 2 = 0 := by
    nlinarith only [hs, hq, sq_nonneg (dist z w)]
  exact dist_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hzero)

private lemma ray_dist_base {X : Type*} [MetricSpace X] {p : X} {γ : ℝ≥0 → X}
    (hγ : Isometry γ) (hγ₀ : γ 0 = p) (t : ℝ≥0) : dist p (γ t) = (t : ℝ) := by
  rw [← hγ₀, hγ.dist_eq, dist_comm]
  simp [NNReal.dist_eq]

private lemma ray_distance_ordered {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X}
    (hγ : Isometry γ) {s t : ℝ≥0} (hst : s ≤ t) :
    dist (γ s) (γ t) = (t : ℝ) - (s : ℝ) := by
  rw [hγ.dist_eq, NNReal.dist_eq, abs_of_nonpos]
  · ring
  · exact sub_nonpos.mpr hst

private lemma represents_from_support {X : Type*} [MetricSpace X] [ProperSpace X]
    (hc : IsCATZero X) {p : X} (h : Boundary p) {γ : ℝ≥0 → X}
    (hγ : Isometry γ) (hγ₀ : γ 0 = p) (hs : ∀ t, h.1 (γ t) = -(t : ℝ)) :
    RayRepresents γ h := by
  refine ⟨hγ, hγ₀, fun x => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let T : ℝ≥0 := ⟨dist x p ^ 2 / (2 * ε) + 1, by positivity⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht' : dist x p ^ 2 / (2 * ε) + 1 ≤ (t : ℝ) := ht
  have ht₀ : 0 < (t : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < dist x p ^ 2 / (2 * ε) + 1) ht'
  obtain ⟨z, hz⟩ := boundary_prefix hc h ht₀
  have hdist : dist p z.1 = (t : ℝ) := by exact (dist_comm p z.1).trans (mem_sphere.mp z.2)
  have hzγ : z.1 = γ t := support_unique hc h.2.1 ht₀.le hdist
    (ray_dist_base hγ hγ₀ t) (support_of_prefix h.2.1 hz) (hs t)
  have hbound := hz x
  rw [hzγ] at hbound
  simp only [normalizedDistance, ray_dist_base hγ hγ₀] at hbound
  have hsmall : dist x p ^ 2 / (2 * (t : ℝ)) < ε := by
    have hl : dist x p ^ 2 / (2 * ε) < (t : ℝ) := by linarith
    have hl' := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).1 hl
    exact (div_lt_iff₀ (by positivity : 0 < 2 * (t : ℝ))).2
      (by simpa [mul_left_comm, mul_comm, mul_assoc] using hl')
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbound.1)]
  linarith only [hbound.2, hsmall]

private lemma ray_of_boundary {X : Type*} [MetricSpace X] [ProperSpace X]
    (hc : IsCATZero X) {p : X} (h : Boundary p) :
    ∃ γ : ℝ≥0 → X, RayRepresents γ h ∧ ∀ t, h.1 (γ t) = -(t : ℝ) := by
  classical
  have hex (t : ℝ≥0) : ∃ z : X, dist p z = (t : ℝ) ∧ h.1 z = -(t : ℝ) := by
    by_cases ht : t = 0
    · subst t
      exact ⟨p, by simp, by simpa using closure_at_base h.2.1⟩
    · have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (by exact_mod_cast Ne.symm ht)
      obtain ⟨z, hz⟩ := boundary_prefix hc h ht'
      exact ⟨z.1, (dist_comm p z.1).trans (mem_sphere.mp z.2), support_of_prefix h.2.1 hz⟩
  choose γ hd hh using hex
  have hγ₀ : γ 0 = p := (dist_eq_zero.mp (by simpa using hd 0)).symm
  have hstep (s t : ℝ≥0) (hst : s ≤ t) :
      dist (γ s) (γ t) = (t : ℝ) - (s : ℝ) := by
    by_cases ht : t = 0
    · have hs : s = 0 := le_antisymm (ht ▸ hst) bot_le
      simp [ht, hs]
    have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (by exact_mod_cast Ne.symm ht)
    let u : ℝ := (s : ℝ) / (t : ℝ)
    have hu₀ : 0 ≤ u := by dsimp [u]; positivity
    have hu₁ : u ≤ 1 := (div_le_one ht').2 hst
    have hu : u * (t : ℝ) = (s : ℝ) := div_mul_cancel₀ _ ht'.ne'
    obtain ⟨z, hz⟩ := hc.1 p (γ t) u hu₀ hu₁
    have hz₁ : dist p z = (s : ℝ) := by rw [hz.1, hd, hu]
    have hz₂ : dist z (γ t) = (t : ℝ) - (s : ℝ) := by
      rw [hz.2, hd, sub_mul, one_mul, hu]
    have hval : h.1 z = -(s : ℝ) := by
      linarith only [closure_difference h.2.1 z (γ t),
        closure_difference h.2.1 p z, closure_at_base h.2.1, hz₁, hz₂, hh t]
    have he := support_unique hc h.2.1 s.2 hz₁ (hd s) hval (hh s)
    exact he ▸ hz₂
  have hγ : Isometry γ := by
    apply Isometry.of_dist_eq
    intro s t
    rw [NNReal.dist_eq]
    rcases le_total s t with hst | hts
    · rw [hstep s t hst, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))]
      ring
    · rw [dist_comm (γ s), hstep t s hts, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from hts))]
  exact ⟨γ, represents_from_support hc h hγ hγ₀ hh, hh⟩

private lemma boundary_of_ray {X : Type*} [MetricSpace X] {p : X} {γ : ℝ≥0 → X}
    (hγ : Isometry γ) (hγ₀ : γ 0 = p) : ∃ h : Boundary p, RayRepresents γ h := by
  let F := fun (x : X) (t : ℝ≥0) => dist x (γ t) - (t : ℝ)
  have hanti (x : X) : Antitone (F x) := by
    intro s t hst
    dsimp [F]
    linarith only [dist_triangle x (γ s) (γ t), ray_distance_ordered hγ hst]
  have hbdd (x : X) : BddBelow (range (F x)) := by
    refine ⟨-dist x p, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp [F]
    linarith only [dist_triangle p x (γ t), ray_dist_base hγ hγ₀ t, dist_comm p x]
  let h := fun x => ⨅ t : ℝ≥0, F x t
  have hlim (x : X) : Tendsto (F x) atTop (𝓝 (h x)) := tendsto_atTop_ciInf (hanti x) (hbdd x)
  have hc : h ∈ compactification p := by
    have hl : Tendsto (fun t => normalizedDistance p (γ t)) atTop (𝓝 h) :=
      tendsto_pi_nhds.mpr fun x => by
        simpa only [normalizedDistance, ray_dist_base hγ hγ₀, F] using hlim x
    exact mem_closure_of_tendsto hl (Eventually.of_forall fun t => mem_range_self (γ t))
  have hv (s : ℝ≥0) : h (γ s) = -(s : ℝ) := by
    apply tendsto_nhds_unique (hlim (γ s))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop s] with t hst
    dsimp [F]
    rw [ray_distance_ordered hγ hst]
    ring
  have hh := boundary_of_unbounded_below hc (fun C => by
    let t : ℝ≥0 := ⟨|C| + 1, by positivity⟩
    refine ⟨γ t, ?_⟩
    rw [hv]
    change -(|C| + 1) < C
    linarith only [neg_abs_le C])
  exact ⟨⟨h, hh⟩, hγ, hγ₀, hlim⟩

/-- Along the ray for `h`, convexity forces `k` to decrease at unit speed whenever
`h` and `k` differ by a bounded amount. -/
private lemma boundary_bounded_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    (hc : IsCATZero X) {p : X} (h k : Boundary p) (C : ℝ)
    (hclose : ∀ x, |h.1 x - k.1 x| ≤ C) : h = k := by
  obtain ⟨γ, hγ, hγv⟩ := ray_of_boundary hc h
  have hC : 0 ≤ C := (abs_nonneg _).trans (hclose p)
  have hk0 := closure_at_base k.2.1
  have hkv (s : ℝ≥0) : k.1 (γ s) = -(s : ℝ) := by
    have hlow : -(s : ℝ) ≤ k.1 (γ s) := by
      linarith only [closure_difference k.2.1 p (γ s), hk0, ray_dist_base hγ.1 hγ.2.1 s]
    refine le_antisymm ?_ hlow
    by_contra! hbad
    let a := k.1 (γ s) + (s : ℝ)
    have ha : 0 < a := by dsimp [a]; linarith
    let t : ℝ≥0 := ⟨(s : ℝ) * C / a + (s : ℝ) + 1, by positivity⟩
    have hst : s ≤ t := by
      change (s : ℝ) ≤ (s : ℝ) * C / a + (s : ℝ) + 1
      have hn : 0 ≤ (s : ℝ) * C / a := by positivity
      linarith
    have ht : 0 < (t : ℝ) := by
      change 0 < (s : ℝ) * C / a + (s : ℝ) + 1
      positivity
    let u := (s : ℝ) / (t : ℝ)
    have hu₀ : 0 ≤ u := by dsimp [u]; positivity
    have hu₁ : u ≤ 1 := (div_le_one ht).2 hst
    have hut : u * (t : ℝ) = (s : ℝ) := div_mul_cancel₀ _ ht.ne'
    have hi : IsInterpolation p (γ t) (γ s) u := by
      constructor
      · rw [ray_dist_base hγ.1 hγ.2.1, ray_dist_base hγ.1 hγ.2.1, hut]
      · rw [ray_distance_ordered hγ.1 hst, ray_dist_base hγ.1 hγ.2.1, sub_mul, one_mul, hut]
    have hbound : k.1 (γ t) + (t : ℝ) ≤ C := by
      have hh := (abs_le.mp (hclose (γ t))).1
      linarith only [hh, hγv t]
    have hconv := closure_convex hc k.2.1 hu₀ hu₁ hi
    rw [hk0, mul_zero, zero_add] at hconv
    have hsa : a ≤ u * (k.1 (γ t) + (t : ℝ)) := by
      dsimp [a]
      linarith only [hconv, hut, mul_add u (k.1 (γ t)) (t : ℝ)]
    have hsa' := hsa.trans (mul_le_mul_of_nonneg_left hbound hu₀)
    have hm := mul_le_mul_of_nonneg_right hsa' ht.le
    rw [mul_right_comm u C, hut] at hm
    have hlt : (s : ℝ) * C / a < (t : ℝ) := by
      change (s : ℝ) * C / a < (s : ℝ) * C / a + (s : ℝ) + 1
      rw [add_assoc]
      exact lt_add_of_pos_right _ (by positivity)
    have hlt' := (div_lt_iff₀ ha).1 hlt
    linarith only [hm, hlt', mul_comm a (t : ℝ)]
  have hkγ := represents_from_support hc k hγ.1 hγ.2.1 hkv
  apply Subtype.ext
  funext x
  exact tendsto_nhds_unique (hγ.2.2 x) (hkγ.2.2 x)

private lemma closed_orbit {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (ha : IsGeometric G X) (p : X) :
    IsClosed (range (fun g : G => g • p)) := by
  let S := range (fun g : G => g • p)
  change IsClosed S
  rw [← closure_subset_iff_isClosed]
  intro x hx
  let B := closedBall x 1
  let K := insert p B
  have hK : IsCompact K := (isCompact_closedBall x 1).insert p
  have ht : {g : G | g • p ∈ B}.Finite :=
    (ha.2.1 K hK).subset fun g hg => ⟨p, mem_insert _ _, mem_insert_of_mem _ hg⟩
  have hfinite : (S ∩ B).Finite := by
    apply (ht.image (fun g : G => g • p)).subset
    rintro _ ⟨⟨g, rfl⟩, hg⟩
    exact ⟨g, hg, rfl⟩
  apply (hfinite.isClosed.closure_subset_iff.mpr subset_rfl : closure (S ∩ B) ⊆ S ∩ B)
    |>.trans inter_subset_left
  rw [_root_.mem_closure_iff]
  intro U hU hxU
  have hxb : x ∈ ball x 1 := mem_ball_self zero_lt_one
  obtain ⟨y, ⟨hyU, hyb⟩, hyS⟩ :=
    _root_.mem_closure_iff.mp hx _ (hU.inter isOpen_ball) ⟨hxU, hxb⟩
  exact ⟨y, hyU, hyS, ball_subset_closedBall hyb⟩

private lemma boundary_or_orbit_point {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (hc : IsCATZero X) (ha : IsGeometric G X)
    {p : X} {h : X → ℝ} (hh : h ∈ closure
      (normalizedDistance p '' range (fun g : G => g • p))) :
    h ∈ Boundary p ∨ ∃ g : G, normalizedDistance p (g • p) = h := by
  have hcl : h ∈ compactification p :=
    closure_mono (image_subset_range _ _) hh
  by_cases hm : h ∈ range (normalizedDistance p)
  · right
    obtain ⟨y, rfl⟩ := hm
    have ht : 0 < dist p y + 1 := by positivity
    rcases compactification_split hc p (closed_orbit ha p) ht hh with hh' | hp
    · obtain ⟨_, ⟨⟨g, rfl⟩, _⟩, he⟩ := hh'
      exact ⟨g, he⟩
    · obtain ⟨z, hz⟩ := hp
      have hn := support_of_prefix hcl hz
      unfold normalizedDistance at hn
      linarith only [hn, dist_nonneg (x := z.1) (y := y)]
  · exact Or.inl ⟨hcl, hm⟩

/-- Approximate the centers by orbit points, then use compactness to pass the
uniform bound on the normalized distance functions to the closure. -/
private lemma closure_orbit_approximation {G X : Type*} [Group G] [MetricSpace X]
    [MulAction G X] {p : X} {C : ℝ} (hd : ∀ x : X, ∃ g : G, dist x (g • p) ≤ C)
    {h : X → ℝ} (hh : h ∈ compactification p) :
    ∃ k ∈ closure (normalizedDistance p '' range (fun g : G => g • p)),
      ∀ x, |h x - k x| ≤ 2 * C := by
  let L := closure (normalizedDistance p '' range (fun g : G => g • p))
  have hL : IsCompact L := (isCompact_compactification p).of_isClosed_subset
    isClosed_closure (closure_mono (image_subset_range _ _))
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let P := fun (x : X) (q : (X → ℝ) × L) => |q.1 x - q.2.1 x| ≤ 2 * C
  let F : Set ((X → ℝ) × L) := ⋂ x : X, {q | P x q}
  have hF : IsClosed F := by
    apply isClosed_iInter
    intro x
    have h₁ : Continuous (fun q : (X → ℝ) × L => q.1 x) :=
      (continuous_apply x).comp continuous_fst
    have h₂ : Continuous (fun q : (X → ℝ) × L => q.2.1 x) :=
      (continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)
    exact isClosed_le (h₁.sub h₂).abs continuous_const
  have hsub : range (normalizedDistance p) ⊆ Prod.fst '' F := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨g, hg⟩ := hd y
    let k : L := ⟨normalizedDistance p (g • p),
      subset_closure ⟨g • p, mem_range_self g, rfl⟩⟩
    refine ⟨(normalizedDistance p y, k), mem_iInter.mpr fun x => ?_, rfl⟩
    exact (normalized_center_bound p y (g • p) x).trans (by linarith)
  obtain ⟨⟨f, k⟩, hk, he⟩ := closure_minimal hsub
    (isClosedMap_fst_of_compactSpace _ hF) hh
  change f = h at he
  subst f
  exact ⟨k.1, k.2, fun x => mem_iInter.mp hk x⟩

private lemma restriction_homeomorph {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (p : X) (hc : IsCATZero X) (ha : IsGeometric G X)
    (hinj : Function.Injective (fun g : G => g • p)) :
    let _ : MetricSpace G := MetricSpace.induced (fun g : G => g • p) hinj inferInstance
    ∃ e : Boundary p ≃ₜ Boundary (1 : G),
      ∀ (h : Boundary p) (g : G), (e h).1 g = h.1 (g • p) := by
  classical
  let _ : MetricSpace G := MetricSpace.induced (fun g : G => g • p) hinj inferInstance
  let R : (X → ℝ) → (G → ℝ) := fun h g => h (g • p)
  let S : Set X := range (fun g : G => g • p)
  let L := closure (normalizedDistance p '' S)
  have hR : Continuous R := continuous_pi fun _ => continuous_apply _
  have hS : L ⊆ compactification p := closure_mono (image_subset_range _ _)
  have hL : IsCompact L :=
    (isCompact_compactification p).of_isClosed_subset isClosed_closure hS
  have hpoint (g : G) : R (normalizedDistance p (g • p)) = normalizedDistance (1 : G) g := by
    funext k
    change dist (k • p) (g • p) - dist p (g • p) =
      dist (k • p) (g • p) - dist ((1 : G) • p) (g • p)
    rw [one_smul]
  have hpointImage : R '' (normalizedDistance p '' S) = range (normalizedDistance (1 : G)) := by
    ext f
    constructor
    · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩
      exact ⟨g, (hpoint g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g • p, mem_range_self g, rfl⟩, hpoint g⟩
  have hImage : R '' L = compactification (1 : G) := by
    apply subset_antisymm
    · simpa only [L, hpointImage] using
        (image_closure_subset_closure_image (s := normalizedDistance p '' S) hR)
    · apply closure_minimal _ (hL.image hR).isClosed
      rw [← hpointImage]
      exact image_mono subset_closure
  obtain ⟨K, hK, hcover⟩ := ha.2.2
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall p
  have hd (x : X) : ∃ g : G, dist x (g • p) ≤ C := by
    obtain ⟨g, y, hy, rfl⟩ := hcover x
    exact ⟨g, by rw [(ha.1 g).dist_eq]; exact mem_closedBall.mp (hC hy)⟩
  have unbounded_restriction (h : Boundary p) (a : ℝ) : ∃ g : G, R h.1 g < a := by
    obtain ⟨x, hx⟩ := boundary_unbounded_below hc h (a - C)
    obtain ⟨g, hg⟩ := hd x
    refine ⟨g, ?_⟩
    change h.1 (g • p) < a
    linarith only [closure_difference h.2.1 (g • p) x, hg, hx, dist_comm x (g • p)]
  have hmem (h : Boundary p) : h.1 ∈ L := by
    obtain ⟨k, hk, hdiff⟩ := closure_orbit_approximation hd h.2.1
    have hkb : k ∈ Boundary p := by
      apply boundary_of_unbounded_below (hS hk)
      intro a
      obtain ⟨x, hx⟩ := boundary_unbounded_below hc h (a - 2 * C)
      exact ⟨x, by linarith only [hx, (abs_le.mp (hdiff x)).1]⟩
    exact (congrArg Subtype.val (boundary_bounded_eq hc h ⟨k, hkb⟩ (2 * C) hdiff)).symm ▸ hk
  let r : Boundary p → Boundary (1 : G) := fun h =>
    ⟨R h.1, boundary_of_unbounded_below
      (hImage ▸ (mem_image_of_mem R (hmem h) : R h.1 ∈ R '' L)) (unbounded_restriction h)⟩
  have hcont : Continuous r := (hR.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective r := by
    intro k
    have hk : k.1 ∈ R '' L := hImage.symm ▸ k.2.1
    obtain ⟨h, hh, hr⟩ := hk
    rcases boundary_or_orbit_point hc ha hh with hB | ⟨g, hg⟩
    · exact ⟨⟨h, hB⟩, Subtype.ext hr⟩
    · exact (k.2.2 ⟨g, (hpoint g).symm.trans (hg ▸ hr)⟩).elim
  have hinj' : Function.Injective r := by
    intro h k he
    apply boundary_bounded_eq hc h k (2 * C)
    intro x
    obtain ⟨g, hg⟩ := hd x
    have hr : h.1 (g • p) = k.1 (g • p) :=
      congrArg (fun a : Boundary (1 : G) => a.1 g) he
    rw [abs_le]
    constructor
    · linarith only [hr, hg, dist_comm x (g • p), closure_difference k.2.1 x (g • p),
        closure_difference h.2.1 (g • p) x]
    · linarith only [hr, hg, dist_comm x (g • p), closure_difference h.2.1 x (g • p),
        closure_difference k.2.1 (g • p) x]
  let _ : CompactSpace (Boundary p) := isCompact_iff_compactSpace.mp (isCompact_boundary hc p)
  let e := (Equiv.ofBijective r ⟨hinj', hsurj⟩).toHomeomorphOfContinuousClosed
    hcont hcont.isClosedMap
  exact ⟨e, fun _ _ => rfl⟩

end OMA.S_mo_380310

open OMA.S_mo_380310

theorem OMA.solution : type_of% @OMA.S_mo_380310.main := by
  intro X _ _ G _ _ _ p hc ha hinj
  let _ : MetricSpace G := MetricSpace.induced (fun g : G => g • p) hinj inferInstance
  let _ : ProperSpace X := geometric_proper hc ha p
  obtain ⟨e, he⟩ := restriction_homeomorph p hc ha hinj
  refine ⟨e, he, ?_, ?_⟩
  · intro h
    obtain ⟨γ, hγ, _⟩ := ray_of_boundary hc h
    exact ⟨γ, hγ⟩
  · intro γ hγ hγ₀
    obtain ⟨h, hh⟩ := boundary_of_ray hγ hγ₀
    exact ⟨h, hh, fun g => (he h g⁻¹).symm ▸ hh.2.2 (g⁻¹ • p)⟩
