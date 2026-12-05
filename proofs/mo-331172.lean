import OMAStatements.S_mo_331172
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Baire.CompleteMetrizable

open Filter Set
open scoped Topology

noncomputable section

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev coord (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

private def point (x y z : ℝ) : Space := !₂[x, y, z]

@[simp] private lemma coord_point_zero (x y z : ℝ) : coord 0 (point x y z) = x := rfl
@[simp] private lemma coord_point_one (x y z : ℝ) : coord 1 (point x y z) = y := rfl
@[simp] private lemma coord_point_two (x y z : ℝ) : coord 2 (point x y z) = z := rfl

private lemma continuous_point {T : Type*} [TopologicalSpace T] {x y z : T → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t ↦ point (x t) (y t) (z t)) := by
  apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i <;> assumption

private def cube : Set Space := ⋂ i : Fin 3, coord i ⁻¹' Ioo (-3) 3

private lemma point_mem_cube {x y z : ℝ}
    (hx : x ∈ Ioo (-3) 3) (hy : y ∈ Ioo (-3) 3) (hz : z ∈ Ioo (-3) 3) :
    point x y z ∈ cube := by
  apply mem_iInter.2
  intro i
  fin_cases i <;> assumption

private def base : Set Space := cube ∩ coord 2 ⁻¹' Iio 0

private def height (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

private lemma height_pos (i : ℕ) : 0 < height i := by
  unfold height
  positivity

private lemma height_strictAnti : StrictAnti height := by
  intro i j hij
  apply one_div_lt_one_div_of_lt (by positivity)
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  linarith

private def strip (i : ℕ) : Set ℝ := Ioo (height (i + 1)) (height i)

private def branchCenter (i : ℕ) : ℝ :=
  ((Encodable.decode (α := ℚ) (Nat.unpair i).1).getD 0 : ℚ)

private lemma center_pair (q : ℚ) (k : ℕ) : branchCenter (Nat.pair (Encodable.encode q) k) = q := by
  simp [branchCenter, Nat.unpair_pair, Encodable.encodek]

private def branch (i : ℕ) : Set Space :=
  cube ∩ (coord 1 ⁻¹' strip i ∩
    ((coord 0 - coord 1) ⁻¹' Iio (branchCenter i) ∩ (coord 0 + coord 1) ⁻¹' Ioi (branchCenter i)))

private def domain : Set Space := base ∪ ⋃ i, branch i

private lemma branch_mem_iff {i : ℕ} {v : Space} :
    v ∈ branch i ↔ v ∈ cube ∧ coord 1 v ∈ strip i ∧ |coord 0 v - branchCenter i| < coord 1 v := by
  simp only [branch, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi,
    sub_apply, add_apply, abs_lt]
  constructor
  · rintro ⟨hv, hs, hl, hu⟩
    exact ⟨hv, hs, by constructor <;> linarith⟩
  · rintro ⟨hv, hs, hl, hu⟩
    exact ⟨hv, hs, by constructor <;> linarith⟩

private lemma domain_open : IsOpen domain := by
  have hcube : IsOpen cube :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (coord i).continuous
  exact (hcube.inter (isOpen_Iio.preimage (coord 2).continuous)).union
    (isOpen_iUnion fun i ↦ hcube.inter
      ((isOpen_Ioo.preimage (coord 1).continuous).inter
        ((isOpen_Iio.preimage (coord 0 - coord 1).continuous).inter
          (isOpen_Ioi.preimage (coord 0 + coord 1).continuous))))

private lemma domain_connected : IsConnected domain := by
  have hcube : Convex ℝ cube := convex_iInter fun i ↦
    (convex_Ioo _ _).linear_preimage (coord i).toLinearMap
  have hbase : IsPreconnected base :=
    (hcube.inter ((convex_Iio _).linear_preimage (coord 2).toLinearMap)).isPreconnected
  have hbranch (i : ℕ) : IsPreconnected (branch i) :=
    (hcube.inter (((convex_Ioo _ _).linear_preimage (coord 1).toLinearMap).inter
      (((convex_Iio _).linear_preimage (coord 0 - coord 1).toLinearMap).inter
        ((convex_Ioi _).linear_preimage (coord 0 + coord 1).toLinearMap)))).isPreconnected
  have hanchor : point 0 0 (-1) ∈ base := by
    refine ⟨point_mem_cube ?_ ?_ ?_, ?_⟩
    · norm_num [mem_Ioo]
    · norm_num [mem_Ioo]
    · norm_num [mem_Ioo]
    · change (-1 : ℝ) < 0
      norm_num
  refine ⟨⟨_, Or.inl hanchor⟩, isPreconnected_of_forall (point 0 0 (-1)) ?_⟩
  intro v hv
  rcases hv with hv | hv
  · exact ⟨base, subset_union_left, hanchor, hv, hbase⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    obtain ⟨hbox, hstrip, hwidth⟩ := branch_mem_iff.1 hi
    let w := point (coord 0 v) (coord 1 v) (-1)
    have hwbox : w ∈ cube := point_mem_cube
      (mem_iInter.1 hbox 0) (mem_iInter.1 hbox 1) (by norm_num [mem_Ioo])
    have hwbase : w ∈ base := ⟨hwbox, by
      change (-1 : ℝ) < 0
      norm_num⟩
    have hwbranch : w ∈ branch i := branch_mem_iff.2 ⟨hwbox, by simpa [w], by simpa [w]⟩
    exact ⟨base ∪ branch i, union_subset subset_union_left
      ((subset_iUnion branch i).trans subset_union_right), Or.inl hanchor, Or.inr hi,
      hbase.union w hwbase hwbranch (hbranch i)⟩

private lemma domain_bounded : Bornology.IsBounded domain := by
  refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 6)).subset ?_
  intro v hv
  have hbox : v ∈ cube := by
    rcases hv with hv | hv
    · exact hv.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      exact hi.1
  have hsq (i : Fin 3) : (v i) ^ 2 < 9 := by
    have hi : v i ∈ Ioo (-3) 3 := mem_iInter.1 hbox i
    simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using sq_lt_sq' hi.1 hi.2
  rw [Metric.mem_closedBall, dist_zero_right]
  have hvnorm := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_three] at hvnorm
  nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg v]

private lemma rational_point_mem_closure (q : ℚ) (hq : (q : ℝ) ∈ Ioo (-3) 3) :
    point q 0 1 ∈ closure domain := by
  let mid (i : ℕ) := (height (i + 1) + height i) / 2
  have hmid (i : ℕ) : mid i ∈ strip i := by
    have h := height_strictAnti (Nat.lt_succ_self i)
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_pos (i : ℕ) : 0 < mid i := (height_pos _).trans (hmid i).1
  have ht : Tendsto height atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmid_lim : Tendsto mid atTop (𝓝 0) := by
    have hnext : Tendsto (fun i : ℕ ↦ height (i + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 ht
    simpa [mid] using (hnext.add ht).div_const 2
  have hpair : Tendsto (Nat.pair (Encodable.encode q)) atTop atTop :=
    tendsto_atTop_mono (Nat.right_le_pair _) tendsto_id
  have hp : Continuous (fun y : ℝ ↦ point q y 1) :=
    continuous_point continuous_const continuous_id continuous_const
  apply mem_closure_of_tendsto (hp.continuousAt.tendsto.comp (hmid_lim.comp hpair))
  refine Eventually.of_forall fun k ↦ ?_
  let i := Nat.pair (Encodable.encode q) k
  change point (q : ℝ) (mid i) 1 ∈ domain
  refine Or.inr (mem_iUnion.2 ⟨i, branch_mem_iff.2 ⟨?_, ?_, ?_⟩⟩)
  · apply point_mem_cube hq _ (by norm_num [mem_Ioo])
    have hu : height i ≤ 1 := by simpa [height] using height_strictAnti.antitone (Nat.zero_le i)
    exact ⟨by linarith [hmid_pos i], by linarith [(hmid i).2]⟩
  · exact hmid i
  · change |(q : ℝ) - branchCenter i| < mid i
    rw [show branchCenter i = (q : ℝ) from center_pair q k, sub_self, abs_zero]
    exact hmid_pos i

private lemma point_mem_closure {x : ℝ} (hx : x ∈ Ioo (-3) 3) :
    point x 0 1 ∈ closure domain := by
  let p (a : ℝ) := point a 0 1
  have hp : Continuous p := continuous_point continuous_id continuous_const continuous_const
  let s := p ⁻¹' closure domain
  have hs : IsClosed s := isClosed_closure.preimage hp
  change x ∈ s
  rw [← hs.closure_eq, mem_closure_iff]
  intro U hU hxU
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (hU.inter isOpen_Ioo) ⟨x, hxU, hx⟩
  exact ⟨q, hq.1, rational_point_mem_closure q hq.2⟩

private def trace (t : ℝ) : closure domain :=
  ⟨point (Real.sigmoid t) 0 1, point_mem_closure
    ⟨by linarith [Real.sigmoid_pos t], by linarith [Real.sigmoid_lt_one t]⟩⟩

private lemma trace_continuous : Continuous trace :=
  (continuous_point continuous_sigmoid continuous_const continuous_const).subtype_mk _

private lemma height_not_mem_strip (j i : ℕ) : height j ∉ strip i := by
  intro h
  rcases le_or_gt j i with hj | hj
  · exact h.2.not_ge (height_strictAnti.antitone hj)
  · exact h.1.not_ge (height_strictAnti.antitone (Nat.succ_le_of_lt hj))

private lemma same_strip {s : Set ℝ} (hconn : IsPreconnected s)
    (hsub : s ⊆ ⋃ i, strip i) {u v : ℝ} {i j : ℕ}
    (hu : u ∈ s) (hv : v ∈ s) (hi : u ∈ strip i) (hj : v ∈ strip j) : i = j := by
  have exclude {a b : ℝ} {m n : ℕ} (ha : a ∈ s) (hb : b ∈ s)
      (hm : a ∈ strip m) (hn : b ∈ strip n) (hmn : m < n) : False := by
    have hwall : height (m + 1) ∈ Icc b a :=
      ⟨hn.2.le.trans (height_strictAnti.antitone (Nat.succ_le_of_lt hmn)), hm.1.le⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub (hconn.ordConnected.out hb ha hwall))
    exact height_not_mem_strip _ _ hk
  exact le_antisymm (le_of_not_gt (exclude hv hu hj hi)) (le_of_not_gt (exclude hu hv hi hj))

private lemma upper_point_mem_branch {v : Space} (hv : v ∈ domain) (hz : 0 < coord 2 v) :
    ∃ i, v ∈ branch i := by
  rcases hv with hv | hv
  · exact (hz.not_gt hv.2).elim
  · exact mem_iUnion.1 hv

/-- A bounded open connected domain with no such sequence, even for continuous maps. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331172.main) := by
  intro h
  obtain ⟨F, hF, hlim⟩ := h 3 domain domain_open domain_connected domain_bounded
  let g (k : ℕ) (t : ℝ) := F k (trace t)
  have hg (k : ℕ) : Continuous (g k) := by
    obtain ⟨L, hL⟩ := (hF k).1
    exact hL.continuous.comp trace_continuous
  have hdom (k : ℕ) (t : ℝ) : g k t ∈ domain := (hF k).2.2.2 ⟨trace t, rfl⟩
  have hcoord (i : Fin 3) (t : ℝ) :
      Tendsto (fun k ↦ coord i (g k t)) atTop (𝓝 (coord i (trace t))) :=
    (coord i).continuous.continuousAt.tendsto.comp (hlim (trace t))

  -- Baire gives an interval on which the images eventually stay above the base.
  let A (N : ℕ) : Set ℝ := ⋂ k ≥ N, {t | (1 / 2 : ℝ) ≤ coord 2 (g k t)}
  have hclosed (N : ℕ) : IsClosed (A N) :=
    isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((coord 2).continuous.comp (hg k))
  have hcover : ⋃ N, A N = univ := by
    apply eq_univ_of_forall
    intro t
    have ht : Tendsto (fun k ↦ coord 2 (g k t)) atTop (𝓝 1) := by
      exact hcoord 2 t
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1))
    exact mem_iUnion.2 ⟨N, mem_iInter.2 fun k ↦ mem_iInter.2 (hN k)⟩
  obtain ⟨N, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds ha)
  let b := a + r / 2
  have hab : a < b := by dsimp [b]; linarith
  have hinterval : Icc a b ⊆ A N := by
    intro t ht
    apply interior_subset (hball ?_)
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2, show b = a + r / 2 from rfl]⟩

  -- Each of those interval images lies in a single branch. Its endpoints can be
  -- separated horizontally by at most the sum of their second coordinates.
  have hclose : ∀ᶠ k in atTop,
      |coord 0 (g k a) - coord 0 (g k b)| ≤ coord 1 (g k a) + coord 1 (g k b) := by
    refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
    have hbranch (t : ℝ) (ht : t ∈ Icc a b) : ∃ i, g k t ∈ branch i := by
      apply upper_point_mem_branch (hdom k t)
      have hz : (1 / 2 : ℝ) ≤ coord 2 (g k t) := mem_iInter.1 (mem_iInter.1 (hinterval ht) k) hk
      linarith
    have ha' : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have hb' : b ∈ Icc a b := right_mem_Icc.2 hab.le
    obtain ⟨i, hi⟩ := hbranch a ha'
    obtain ⟨j, hj⟩ := hbranch b hb'
    let y (t : ℝ) := coord 1 (g k t)
    have hconn : IsPreconnected (y '' Icc a b) :=
      isPreconnected_Icc.image y ((coord 1).continuous.comp (hg k)).continuousOn
    have hsub : y '' Icc a b ⊆ ⋃ i, strip i := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨m, hm⟩ := hbranch t ht
      exact mem_iUnion.2 ⟨m, (branch_mem_iff.1 hm).2.1⟩
    have hij : i = j := same_strip hconn hsub (mem_image_of_mem y ha') (mem_image_of_mem y hb')
      (branch_mem_iff.1 hi).2.1 (branch_mem_iff.1 hj).2.1
    subst j
    have hai := (branch_mem_iff.1 hi).2.2
    have hbi := (branch_mem_iff.1 hj).2.2
    exact (abs_sub_le (coord 0 (g k a)) (branchCenter i) (coord 0 (g k b))).trans
      (add_le_add hai.le (by simpa only [abs_sub_comm (branchCenter i)] using hbi.le))
  have hx (t : ℝ) : Tendsto (fun k ↦ coord 0 (g k t)) atTop (𝓝 (Real.sigmoid t)) := by
    exact hcoord 0 t
  have hy (t : ℝ) : Tendsto (fun k ↦ coord 1 (g k t)) atTop (𝓝 0) := by
    exact hcoord 1 t
  have hcollapse : |Real.sigmoid a - Real.sigmoid b| ≤ 0 := by
    simpa only [zero_add] using
      (le_of_tendsto_of_tendsto (((hx a).sub (hx b)).abs) ((hy a).add (hy b)) hclose)
  exact (abs_pos.2 (sub_ne_zero.2 (Real.sigmoid_strictMono hab).ne)).not_ge hcollapse
