import OMAStatements.S_mo_219860

/-!
# Bisection of Euclidean unit disks

A Borel partition can simultaneously bisect any prescribed finite family of unit disks.
For a fixed partition, bisection on a dense set of centers extends to every center.
The exact problem is equivalent to finding finite-prefix bisections with summable
areas of successive changes in each test disk. The reduction separates uniform local
translation estimates for finite-prefix bisections (H1) from local L¹ compactness (H2).
-/

open Metric Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff

open OMA.S_mo_219860 (Plane)

namespace OMA.R_mo_219860_R1

/-- The area of the part of a moving closed disk in a fixed set is jointly continuous
in the center and radius. Restriction of volume handles Lebesgue measurable colors as well. -/
theorem continuous_disk_area (S : Set Plane) :
    Continuous fun p : Plane × ℝ => volume (S ∩ closedBall p.1 p.2) := by
  let μ : Measure Plane := volume.restrict S
  have apply_disk (c : Plane) (r : ℝ) : μ (closedBall c r) = volume (S ∩ closedBall c r) := by
    rw [show μ = volume.restrict S from rfl, Measure.restrict_apply isClosed_closedBall.measurableSet,
      inter_comm]
  simp_rw [← apply_disk]
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 p) isClosed_closedBall.measurableSet
    (fun _ => isClosed_closedBall.measurableSet) (B := closedBall p.1 (p.2 + 2))
    isClosed_closedBall.measurableSet
  · exact ((Measure.restrict_le_self (s := S) (μ := volume) _) |>.trans_lt
      (measure_closedBall_lt_top (μ := volume) ..)).ne
  · have hc : ∀ᶠ q : Plane × ℝ in 𝓝 p, dist q.1 p.1 < 1 :=
      (continuous_fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simp)
    have hr : ∀ᶠ q : Plane × ℝ in 𝓝 p, q.2 < p.2 + 1 :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [hc, hr] with q hqc hqr
    intro x hx
    exact (dist_triangle x q.1 p.1).trans (by linarith [mem_closedBall.mp hx])
  · have hoff : ∀ᵐ x ∂μ, x ∉ sphere p.1 p.2 :=
      ae_mono Measure.restrict_le_self (by
        change ∀ᵐ x ∂(volume : Measure Plane), x ∉ sphere p.1 p.2
        exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume p.1 p.2))
    filter_upwards [hoff] with x hx
    have hd : dist x p.1 ≠ p.2 := hx
    have hdist : ContinuousAt (fun q : Plane × ℝ => dist x q.1) p :=
      (continuous_const.dist continuous_fst).continuousAt
    rcases hd.lt_or_gt with h | h
    · filter_upwards [hdist.eventually_lt continuous_snd.continuousAt h] with q hq
      exact iff_of_true hq.le h.le
    · filter_upwards [continuous_snd.continuousAt.eventually_lt hdist h] with q hq
      exact iff_of_false (not_le.mpr hq) (not_le.mpr h)

set_option maxHeartbeats 1000000 in
/-- Any bounded Borel set can be bisected by cutting it with a disk about the origin. -/
private theorem cut_cell {S : Set Plane} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) :
    ∃ A ⊆ S, MeasurableSet A ∧ volume A = volume S / 2 := by
  obtain ⟨R, hR, hcover⟩ := hb.subset_closedBall_lt 0 (0 : Plane)
  let f := fun r : ℝ => volume (S ∩ closedBall 0 r)
  have cp : Continuous (fun r : ℝ => ((0 : Plane), r)) := continuous_const.prodMk continuous_id
  have hc : Continuous f := (continuous_disk_area S).comp (f := fun r : ℝ => ((0 : Plane), r)) cp
  have low : f (-1) = 0 := by simp [f]
  have high : f R = volume S := by simp [f, inter_eq_left.mpr hcover]
  have interval : volume S / 2 ∈ Icc (f (-1)) (f R) := by
    rw [low, high]
    exact ⟨bot_le, ENNReal.half_le_self⟩
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith : (-1:ℝ) ≤ R) hc.continuousOn interval
  exact ⟨_, inter_subset_left, hS.inter isClosed_closedBall.measurableSet, hr⟩

/-- Bisections of two disjoint regions can be combined. -/
private theorem glue {A B S T : Set Plane} (hB : MeasurableSet B) (hT : MeasurableSet T)
    (hd : Disjoint S T) (ha : A ⊆ S) (hb : B ⊆ T)
    (h₁ : volume A = volume S / 2) (h₂ : volume B = volume T / 2) :
    volume (A ∪ B) = volume (S ∪ T) / 2 := by
  rw [measure_union (hd.mono ha hb) hB, measure_union hd hT, ENNReal.add_div, h₁, h₂]

/-- Recursively cut the Boolean cells determined by the prescribed disks inside a window. -/
private theorem bisect_window (C : Finset Plane) (S : Set Plane)
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S) :
    ∃ A ⊆ S, MeasurableSet A ∧ volume A = volume S / 2 ∧
      ∀ c ∈ C, volume (A ∩ closedBall c 1) = volume (S ∩ closedBall c 1) / 2 := by
  classical
  induction C using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨A, hA, hm, hv⟩ := cut_cell hS hb
    exact ⟨A, hA, hm, hv, by simp⟩
  | @insert c C _ ih =>
    let D := closedBall c 1
    have hD : MeasurableSet D := isClosed_closedBall.measurableSet
    obtain ⟨A, hA, hmA, hvA, ha⟩ := ih (S ∩ D) (hS.inter hD) (hb.subset inter_subset_left)
    obtain ⟨B, hB, hmB, hvB, hb'⟩ := ih (S \ D) (hS.diff hD) (hb.subset sdiff_subset)
    have hd : Disjoint (S ∩ D) (S \ D) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    have hun : (S ∩ D) ∪ (S \ D) = S := by ext; grind
    refine ⟨A ∪ B, union_subset (hA.trans inter_subset_left) (hB.trans sdiff_subset),
      hmA.union hmB, hun ▸ glue hmB (hS.diff hD) hd hA hB hvA hvB, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have he : (A ∪ B) ∩ D = A := by
        ext y
        constructor
        · rintro ⟨hy | hy, hd'⟩
          · exact hy
          · exact False.elim ((hB hy).2 hd')
        · intro hy
          exact ⟨Or.inl hy, (hA hy).2⟩
      change volume ((A ∪ B) ∩ D) = _
      rwa [he]
    · let E := closedBall x 1
      have hE : MeasurableSet E := isClosed_closedBall.measurableSet
      have hg := glue (hmB.inter hE) ((hS.diff hD).inter hE)
        (hd.mono (inter_subset_left (t := E)) (inter_subset_left (t := E)))
        (inter_subset_inter_left E hA) (inter_subset_inter_left E hB) (ha x hx) (hb' x hx)
      simpa only [← union_inter_distrib_right, hun] using hg

/-- A single Borel partition bisects the unit disk at every center in any prescribed finite set. -/
theorem finite_centers (C : Finset Plane) :
    ∃ A B : Set Plane, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧ A ∪ B = univ ∧
      ∀ c ∈ C, volume (A ∩ closedBall c 1) = volume (closedBall c 1) / 2 ∧
        volume (B ∩ closedBall c 1) = volume (closedBall c 1) / 2 := by
  obtain ⟨r, hr⟩ := C.finite_toSet.isBounded.subset_closedBall (0 : Plane)
  let S := closedBall (0 : Plane) (1 + r)
  obtain ⟨A, _, hA, _, ha⟩ := bisect_window C S isClosed_closedBall.measurableSet isBounded_closedBall
  refine ⟨A, Aᶜ, hA, hA.compl, disjoint_compl_right, union_compl_self A, ?_⟩
  intro c hc
  have hsub : closedBall c 1 ⊆ S := by
    intro x hx
    exact (dist_triangle x c 0).trans (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp (hr hc)))
  have hv := ha c hc
  rw [inter_eq_right.mpr hsub] at hv
  refine ⟨hv, ?_⟩
  have he : Aᶜ ∩ closedBall c 1 = closedBall c 1 \ (A ∩ closedBall c 1) := by ext; grind
  rw [he, measure_sdiff inter_subset_right (hA.inter isClosed_closedBall.measurableSet).nullMeasurableSet
    (measure_ne_top_of_subset inter_subset_right (measure_closedBall_lt_top ..).ne), hv,
    ENNReal.sub_half (measure_closedBall_lt_top ..).ne]

set_option maxHeartbeats 1000000 in
/-- The same set of centers suffices for both colors of a fixed partition. -/
theorem all_centers_of_dense {C : Set Plane} (hC : Dense C) (A : Set Plane)
    (hA : ∀ c ∈ C, volume (A ∩ closedBall c 1) = volume (closedBall c 1) / 2) :
    ∀ c : Plane, volume (A ∩ closedBall c 1) = volume (closedBall c 1) / 2 := by
  have cp : Continuous (fun c : Plane => (c, (1 : ℝ))) := continuous_id.prodMk continuous_const
  have leftSide : Continuous fun c : Plane => volume (A ∩ closedBall c 1) :=
    (continuous_disk_area A).comp (f := fun c : Plane => (c, (1 : ℝ))) cp
  have disk : Continuous fun c : Plane => volume (closedBall c 1) := by
    simpa only [univ_inter, Function.comp_def] using (continuous_disk_area univ).comp (f := fun c : Plane => (c, (1 : ℝ))) cp
  have rightSide := (ENNReal.continuous_div_const 2 (by norm_num)).comp disk
  exact fun c => congrFun (Continuous.ext_on hC leftSide rightSide (fun _ hx => hA _ hx)) c

/-- Summably small successive changes produce almost-everywhere stabilization in a disk. -/
private theorem disk_limit (A : ℕ → Set Plane) (hA : ∀ n, MeasurableSet (A n))
    (D : Set Plane) (hD : MeasurableSet D) (hfin : volume D ≠ ∞)
    (hsum : (∑' n, volume ((A n ∆ A (n+1)) ∩ D)) ≠ ∞) :
    Tendsto (fun n => volume (A n ∩ D)) atTop (𝓝 (volume (liminf A atTop ∩ D))) := by
  apply tendsto_measure_of_ae_tendsto_indicator atTop ((MeasurableSet.measurableSet_liminf hA).inter hD)
    (fun n => (hA n).inter hD) hD hfin (Eventually.of_forall fun _ => inter_subset_right)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  by_cases hd : x ∈ D
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    have same : ∀ n ≥ N, (x ∈ A n ↔ x ∈ A N) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hstep : x ∉ A k ∆ A (k+1) := fun h => hN k hk ⟨h, hd⟩
        rw [Set.mem_symmDiff] at hstep
        exact (show x ∈ A (k+1) ↔ x ∈ A k by tauto).trans ih
    have tail := eventually_atTop.mpr ⟨N, same⟩
    have limit : x ∈ liminf A atTop ↔ x ∈ A N := by
      rw [mem_liminf_iff_eventually_mem, eventually_congr tail, eventually_const]
    filter_upwards [tail] with n hn
    exact and_congr_left fun _ => hn.trans limit.symm
  · exact Eventually.of_forall fun _ => iff_of_false (fun h => hd h.2) (fun h => hd h.2)

/-- The exact upstream proposition is equivalent to choosing bisections of finite prefixes
whose successive recolorings have summable area on each test disk. -/
theorem summable_changes_iff (d : ℕ → Plane) (hd : DenseRange d) :
    (type_of% @OMA.S_mo_219860.main) ↔
      ∃ A : ℕ → Set Plane, (∀ n, MeasurableSet (A n)) ∧
        (∀ n k, k ≤ n → volume (A n ∩ closedBall (d k) 1) = volume (closedBall (d k) 1) / 2) ∧
        ∀ k, (∑' n, volume ((A n ∆ A (n+1)) ∩ closedBall (d k) 1)) ≠ ∞ := by
  constructor
  · rintro ⟨A, _, hm, _, _, _, h⟩
    obtain ⟨S, hS, he⟩ := hm
    refine ⟨fun _ => S, fun _ => hS, ?_, by simp⟩
    intro _ k _
    exact (measure_congr (ae_eq_set_inter he.symm (ae_eq_refl _))).trans (h (d k)).1
  · rintro ⟨A, hm, hv, hsum⟩
    let S := liminf A atTop
    have hS : MeasurableSet S := MeasurableSet.measurableSet_liminf hm
    have balance := all_centers_of_dense hd S (by
      rintro _ ⟨k, rfl⟩
      have hl := disk_limit A hm _ isClosed_closedBall.measurableSet
        (measure_closedBall_lt_top ..).ne (hsum k)
      have he := (eventually_ge_atTop k).mono fun n hn => hv n k hn
      exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)))
    refine ⟨S, Sᶜ, hS.nullMeasurableSet, hS.compl.nullMeasurableSet, disjoint_compl_right,
      union_compl_self S, fun c => ⟨balance c, ?_⟩⟩
    have he : Sᶜ ∩ closedBall c 1 = closedBall c 1 \ (S ∩ closedBall c 1) := by ext; grind
    rw [he, measure_sdiff inter_subset_right (hS.inter isClosed_closedBall.measurableSet).nullMeasurableSet
      (measure_ne_top_of_subset inter_subset_right (measure_closedBall_lt_top ..).ne), balance,
      ENNReal.sub_half (measure_closedBall_lt_top ..).ne]

/-- Finite-prefix bisections can be chosen uniformly continuous under translation in local L¹.
The uniformity over all stages is the additional geometric requirement. -/
def H1 : Prop :=
  ∃ (d : ℕ → Plane) (A : ℕ → Set Plane), DenseRange d ∧ (∀ n, MeasurableSet (A n)) ∧
    (∀ n k, k ≤ n → volume (A n ∩ closedBall (d k) 1) = volume (closedBall (d k) 1) / 2) ∧
    ∀ k (ε : ℝ≥0∞), 0 < ε → ∀ᶠ v : Plane in 𝓝 0, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall (d k) 1) < ε

/-- Local L¹ compactness for uniformly translation-continuous indicators, with a fast
subsequence selected simultaneously on countably many unit disks. -/
def H2 : Prop :=
  ∀ (d : ℕ → Plane) (A : ℕ → Set Plane), DenseRange d → (∀ n, MeasurableSet (A n)) →
    (∀ k (ε : ℝ≥0∞), 0 < ε → ∀ᶠ v : Plane in 𝓝 0, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall (d k) 1) < ε) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      (∑' n, volume ((A (φ n) ∆ A (φ (n + 1))) ∩ closedBall (d k) 1)) ≠ ∞

theorem main : H1 → H2 → type_of% @OMA.S_mo_219860.main := by
  rintro ⟨d, A, hd, hm, hv, hu⟩ compactness
  obtain ⟨φ, hφ, hsum⟩ := compactness d A hd hm hu
  exact (summable_changes_iff d hd).2 ⟨A ∘ φ, fun n => hm (φ n),
    fun n k hk => hv (φ n) k (hk.trans (hφ.id_le n)), hsum⟩

end OMA.R_mo_219860_R1
