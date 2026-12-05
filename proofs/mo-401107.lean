import OMAStatements.S_mo_401107

open Set Filter MeasureTheory Function
open scoped unitInterval ENNReal Topology

namespace Rearrangement

noncomputable section

def idx (n : ℕ) (x : I) : Fin (n+1) :=
  ⟨min n ⌊(n+1 : ℝ)*x⌋₊, by omega⟩

theorem idx_mono (n : ℕ) : Monotone (idx n) := by
  intro x y h
  change min n ⌊(n+1 : ℝ)*x⌋₊ ≤ min n ⌊(n+1 : ℝ)*y⌋₊
  exact min_le_min_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity)))

theorem idx_meas (n : ℕ) : Measurable (idx n) := (idx_mono n).measurable

theorem idx_bounds {n : ℕ} (x : I) (hx : x ≠ 1) :
    ((idx n x).val : ℝ) ≤ (n+1 : ℝ)*x ∧ (n+1 : ℝ)*x < (idx n x).val+1 := by
  have h0 : 0 ≤ (n+1 : ℝ)*x := mul_nonneg (by positivity) x.2.1
  have h1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun h => hx (Subtype.ext h))
  have hf : ⌊(n+1 : ℝ)*x⌋₊ < n+1 := (Nat.floor_lt h0).2 (by push_cast; nlinarith)
  simp only [idx, min_eq_right (by omega : ⌊(n+1 : ℝ)*x⌋₊ ≤ n)]
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩

theorem recognize {n : ℕ} {x : I} {j : Fin (n+1)}
    (lo : (j.val : ℝ) ≤ (n+1 : ℝ)*x) (hi : (n+1 : ℝ)*x < j.val+1) : idx n x = j := by
  have h := (Nat.floor_eq_iff (mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) x.2.1)).2 ⟨lo,hi⟩
  exact Fin.ext (by simp [idx,h,min_eq_right (Nat.le_of_lt_succ j.isLt)])

def offset {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin (n+1)) : ℝ :=
  (((p j).val : ℝ)-j.val)/(n+1)

theorem scaled_offset {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin (n+1)) :
    (n+1 : ℝ)*offset p j = (p j).val - (j.val : ℝ) := by
  unfold offset
  field_simp

theorem shifted_bounds {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (x : I) (hx : x ≠ 1) :
    ((p (idx n x)).val : ℝ) ≤ (n+1 : ℝ)*(offset p (idx n x) + x) ∧
      (n+1 : ℝ)*(offset p (idx n x) + x) < (p (idx n x)).val+1 := by
  rw [mul_add, scaled_offset]
  obtain ⟨lo,hi⟩ := idx_bounds (n := n) x hx
  constructor <;> linarith

def shift {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (x : I) : I :=
  if hx : x = 1 then 1 else
    ⟨offset p (idx n x) + x, by
      obtain ⟨lo,hi⟩ := shifted_bounds p x hx
      have hj : ((p (idx n x)).val : ℝ) + 1 ≤ n+1 := by exact_mod_cast (p (idx n x)).isLt
      have hN : (0 : ℝ) < n+1 := by positivity
      constructor
      · apply nonneg_of_mul_nonneg_right _ hN
        exact (Nat.cast_nonneg _).trans lo
      · exact (lt_of_mul_lt_mul_left (hi.trans_le hj |> (by simpa using ·)) hN.le).le⟩

theorem shift_val {n : ℕ} (p : Equiv.Perm (Fin (n+1))) {x : I} (hx : x ≠ 1) :
    (shift p x : ℝ) = offset p (idx n x) + x := by simp [shift,hx]

theorem shift_ne {n : ℕ} (p : Equiv.Perm (Fin (n+1))) {x : I} (hx : x ≠ 1) : shift p x ≠ 1 := by
  intro he
  have v := shift_val p hx
  rw [he] at v
  have hi := (shifted_bounds p x hx).2
  have hj : ((p (idx n x)).val : ℝ)+1 ≤ n+1 := by exact_mod_cast (p (idx n x)).isLt
  change (1 : ℝ) = _ at v
  rw [← v, mul_one] at hi
  linarith

theorem idx_shift {n : ℕ} (p : Equiv.Perm (Fin (n+1))) {x : I} (hx : x ≠ 1) :
    idx n (shift p x) = p (idx n x) := by
  apply recognize <;> rw [shift_val p hx]
  exacts [(shifted_bounds p x hx).1, (shifted_bounds p x hx).2]

theorem undo {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (x : I) : shift p.symm (shift p x) = x := by
  by_cases hx : x = 1
  · simp [hx, shift]
  · apply Subtype.ext
    rw [shift_val _ (shift_ne p hx), idx_shift p hx, shift_val p hx]
    simp [offset]
    ring

def perm {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : I ≃ I where
  toFun := shift p
  invFun := shift p.symm
  left_inv := undo p
  right_inv := undo p.symm

theorem shift_meas {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Measurable (shift p) := by
  apply Measurable.subtype_mk
  change Measurable (fun x : I => (shift p x : ℝ))
  have form : (fun x : I => (shift p x : ℝ)) =
      fun x => if x = 1 then 1 else offset p (idx n x) + x := by
    funext x
    by_cases h : x = 1 <;> simp [shift, h]
  rw [form]
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (((measurable_of_countable (offset p)).comp (idx_meas n)).add measurable_subtype_coe)

def cell {n : ℕ} (j : Fin (n+1)) : Set I := {x | x ≠ 1 ∧ idx n x = j}

theorem cell_meas {n : ℕ} (j : Fin (n+1)) : MeasurableSet (cell j) :=
  (measurableSet_singleton (1 : I)).compl.inter ((idx_meas n) (measurableSet_singleton j))

theorem split_volume (n : ℕ) {s : Set I} (hs : MeasurableSet s) :
    volume s = ∑ j : Fin (n+1), volume (s ∩ cell j) := by
  have cover : s =ᵐ[volume] ⋃ j : Fin (n+1), s ∩ cell j := by
    filter_upwards [volume.ae_ne (1 : I)] with x hx
    apply propext
    change x ∈ s ↔ x ∈ ⋃ j : Fin (n+1), s ∩ cell j
    simp [cell, hx]
  rw [measure_congr cover, measure_iUnion, tsum_fintype]
  · intro i j h
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact h (hi.2.2.symm.trans hj.2.2)
  · exact fun j => hs.inter (cell_meas j)

theorem perm_mp {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : MeasurePreserving (perm p) volume volume := by
  have hm : Measurable (perm p) := shift_meas p
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, split_volume n (hm hs), split_volume n hs]
  apply Eq.trans _ (Equiv.sum_comp p (fun j => volume (s ∩ cell j)))
  apply Finset.sum_congr rfl
  intro j _
  rw [unitInterval.volume_apply, unitInterval.volume_apply]
  let d := offset p j
  have eq : Subtype.val '' ((perm p ⁻¹' s) ∩ cell j) =
      (fun t : ℝ => d+t) ⁻¹' (Subtype.val '' (s ∩ cell (p j))) := by
    ext t
    constructor
    · rintro ⟨x, ⟨hsx,hx,hj⟩,rfl⟩
      refine ⟨shift p x, ⟨hsx, shift_ne p hx, (idx_shift p hx).trans (congrArg p hj)⟩, ?_⟩
      rw [shift_val p hx, hj]
    · rintro ⟨y, ⟨hsy,hy,hj⟩, he⟩
      have hidx : idx n (shift p.symm y) = j := by rw [idx_shift _ hy,hj]; simp
      refine ⟨shift p.symm y, ⟨?_, shift_ne _ hy, hidx⟩, ?_⟩
      · change perm p ((perm p).symm y) ∈ s
        simpa using hsy
      · rw [shift_val _ hy, hj]
        change (y : ℝ) = offset p j + t at he
        rw [he]
        simp [offset]
        ring
  rw [eq, measure_preimage_add]

theorem triangle (f g h : I → ℝ) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    eLpNorm (f-h) 1 volume ≤ eLpNorm (f-g) 1 volume + eLpNorm (g-h) 1 volume := by
  simpa only [sub_add_sub_cancel] using eLpNorm_add_le (hf.sub hg) (hg.sub hh) (le_refl (1 : ℝ≥0∞))

def leftEnd {n : ℕ} (j : Fin (n+1)) : I :=
  ⟨(j.val : ℝ)/(n+1), div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).2 (by exact_mod_cast j.isLt.le)⟩

theorem approx_sort (f : I → ℝ) (hf : MemLp f 1 volume)
    {M ε : ℝ} (hM : 0 < M) (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ M) (hε : 0 < ε) :
    ∃ (T : I ≃ I) (s : I → ℝ), MeasurePreserving T volume volume ∧ Monotone s ∧
      (∀ x, ‖s x‖ ≤ M) ∧ eLpNorm (f ∘ T - s) 1 volume ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
  obtain ⟨g, herr, _⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ENNReal.ofReal_ne_zero_iff.mpr hε)
  let v (x : I) := min M (max (-M) (g x))
  have vc : Continuous v := continuous_const.min (continuous_const.max g.continuous)
  have vb (x) : ‖v x‖ ≤ M := by
    change |min M (max (-M) (g x))| ≤ M
    exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have ev : eLpNorm (f-v) 1 volume ≤ ENNReal.ofReal ε := by
    apply le_trans (eLpNorm_mono_ae (g := f - (g : I → ℝ)) ?_) herr
    filter_upwards [hb] with x hx
    change |f x - min M (max (-M) (g x))| ≤ |f x - g x|
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    rcases le_or_gt (g x) (-M) with hg | hg
    · rw [max_eq_left hg, min_eq_right (by linarith : -M ≤ M),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right hg.le]
      rcases le_or_gt M (g x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h.le]
  obtain ⟨δ, hδ, osc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous vc) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let sample (j : Fin (n+1)) := v (leftEnd j)
  let step (x : I) := sample (idx n x)
  have ms : Measurable step := (measurable_of_countable sample).comp (idx_meas n)
  let p := Tuple.sort sample
  let s (x : I) := sample (p (idx n x))
  have mp := perm_mp p
  refine ⟨perm p, s, mp, (Tuple.monotone_sort sample).comp (idx_mono n), fun x => vb _, ?_⟩
  have approx : eLpNorm (v-step) 1 volume ≤ ENNReal.ofReal ε := by
    have bound : ∀ᵐ x ∂volume, ‖(v-step) x‖ ≤ ε := by
      filter_upwards [volume.ae_ne (1 : I)] with x hx
      obtain ⟨lo,hi⟩ := idx_bounds (n := n) x hx
      have hdist : dist x (leftEnd (idx n x)) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(x : ℝ) - (idx n x).val/(n+1)| < δ
        have hp : 0 < (n+1 : ℝ) := by positivity
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).2 (by linarith)))]
        apply lt_trans _ hn
        apply (lt_div_iff₀ hp).2
        field_simp
        nlinarith
      exact (osc hdist).le
    simpa using eLpNorm_le_of_ae_bound (p := 1) bound
  have total := (triangle f v step hf.aestronglyMeasurable vc.measurable.aestronglyMeasurable
    ms.aestronglyMeasurable).trans (add_le_add ev approx)
  have eq : (f ∘ perm p - s) =ᵐ[volume] ((f-step) ∘ perm p) := by
    filter_upwards [volume.ae_ne (1 : I)] with x hx
    change f (shift p x) - sample (p (idx n x)) = f (shift p x) - sample (idx n (shift p x))
    rw [idx_shift p hx]
  rw [eLpNorm_congr_ae eq, eLpNorm_comp_measurePreserving (hf.aestronglyMeasurable.sub ms.aestronglyMeasurable) mp]
  exact total

theorem selection {M : ℝ} (s : ℕ → I → ℝ) (hm : ∀ i, Monotone (s i))
    (hb : ∀ i x, ‖s i x‖ ≤ M) :
    ∃ (n : ℕ → ℕ) (h : I → ℝ), StrictMono n ∧ MemLp h 1 volume ∧
      Tendsto (fun k => eLpNorm (s (n k) - h) 1 volume) atTop (𝓝 0) := by
  let cut (k : ℕ) (q : ℚ) : I := sSup {x : I | s k x ≤ q}
  obtain ⟨c, _, n, hn, hc⟩ := isCompact_univ.tendsto_subseq
    (x := cut) (fun _ => Set.mem_univ _)
  let h (x : I) := liminf (fun k => s (n k) x) atTop
  have lower (x : I) : IsBoundedUnder (· ≥ ·) atTop (fun k => s (n k) x) :=
    isBoundedUnder_of_eventually_ge (a := -M) (Eventually.of_forall fun k =>
      (abs_le.mp (hb (n k) x)).1)
  have upper (x : I) : IsBoundedUnder (· ≤ ·) atTop (fun k => s (n k) x) :=
    isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun k =>
      (abs_le.mp (hb (n k) x)).2)
  have hle (x) := liminf_le_limsup (upper x) (lower x)
  have bh (x) : ‖h x‖ ≤ M := by
    apply abs_le.mpr
    refine ⟨le_liminf_of_le (upper x).isCoboundedUnder_ge
      (Eventually.of_forall fun k => (abs_le.mp (hb (n k) x)).1), (hle x).trans ?_⟩
    exact limsup_le_of_le (lower x).isCoboundedUnder_le
      (Eventually.of_forall fun k => (abs_le.mp (hb (n k) x)).2)
  have hmeas : Measurable h := Measurable.liminf (fun k => (hm (n k)).measurable)
  have hconv : ∀ᵐ x ∂volume, Tendsto (fun k => s (n k) x) atTop (𝓝 (h x)) := by
    have good : ∀ᵐ x ∂(volume : Measure I), ∀ q : ℚ, x ≠ c q :=
      ae_all_iff.mpr fun q => volume.ae_ne (c q)
    filter_upwards [good] with x hx
    apply tendsto_of_liminf_eq_limsup rfl _ (upper x) (lower x)
    apply le_antisymm _ (hle x)
    by_contra! gap
    obtain ⟨q, hl, hu⟩ := exists_rat_btwn gap
    have hcoord : Tendsto (fun k => cut (n k) q) atTop (𝓝 (c q)) :=
      (tendsto_pi_nhds.mp hc) q
    rcases lt_or_gt_of_ne (hx q) with lt | gt
    · apply hu.not_ge
      apply limsup_le_of_le (lower x).isCoboundedUnder_le
      filter_upwards [tendsto_const_nhds.eventually_lt hcoord lt] with k hk
      obtain ⟨y, hy, hxy⟩ := lt_sSup_iff.mp hk
      exact ((hm _) hxy.le).trans hy
    · apply hl.not_ge
      apply le_liminf_of_le (upper x).isCoboundedUnder_ge
      filter_upwards [hcoord.eventually_lt tendsto_const_nhds gt] with k hk
      exact le_of_not_ge (fun hle => hk.not_ge (le_sSup hle))
  refine ⟨n, h, hn, MemLp.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall bh), ?_⟩
  have lim := tendsto_lintegral_norm_of_dominated_convergence
    (fun k => (hm (n k)).measurable.aestronglyMeasurable (μ := volume))
    (integrable_const M).hasFiniteIntegral
    (fun k => Eventually.of_forall (hb (n k))) hconv
  simpa only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply, ofReal_norm] using lim

theorem transfer (u s : ℕ → I → ℝ) (T : ℕ → I ≃ I) (n : ℕ → ℕ) (h : I → ℝ)
    (hu : ∀ i, MemLp (u i) 1 volume) (mp : ∀ i, MeasurePreserving (T i) volume volume)
    (mono : ∀ i, Monotone (s i)) (hn : StrictMono n) (hh : MemLp h 1 volume)
    (err : ∀ i : ℕ, eLpNorm (u i ∘ T i - s i) 1 volume ≤
      ENNReal.ofReal (1 / (i+1 : ℝ)) + ENNReal.ofReal (1 / (i+1 : ℝ)))
    (conv : Tendsto (fun k => eLpNorm (s (n k)-h) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (u (n k) ∘ T (n k) - h) 1 volume) atTop (𝓝 0) := by
  have small : Tendsto (fun k => ENNReal.ofReal (1 / (n k + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hn.tendsto_atTop)
  have lim := (small.add small).add conv
  simp only [zero_add] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds lim (fun _ => bot_le) ?_
  intro k
  have hm : AEStronglyMeasurable (u (n k) ∘ T (n k)) volume :=
    (hu (n k)).aestronglyMeasurable.comp_quasiMeasurePreserving (mp (n k)).quasiMeasurePreserving
  exact (triangle (u (n k) ∘ T (n k)) (s (n k)) h hm
    (mono (n k)).measurable.aestronglyMeasurable hh.aestronglyMeasurable).trans (add_le_add_left (err (n k)) _)

end

end Rearrangement

open Rearrangement

theorem OMA.solution : type_of% @OMA.S_mo_401107.main := by
  intro u f hu ⟨M,hM,hsup⟩ _ _
  have bounds (i : ℕ) : ∀ᵐ x ∂volume, ‖u i x‖ ≤ M := by
    have h := (le_iSup (fun j => eLpNorm (u j) ∞ volume) i).trans hsup.le
    rw [eLpNorm_exponent_top] at h
    filter_upwards [ae_le_eLpNormEssSup (f := u i) (μ := volume)] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp (by simpa only [ofReal_norm] using hx.trans h)
  let ε (i : ℕ) : ℝ := 1/(i+1)
  have good (i) := approx_sort (u i) (hu i).1 hM (bounds i) (show 0 < ε i by dsimp [ε]; positivity)
  choose T s mp mono bd err using good
  obtain ⟨n,h,hn,hh,conv⟩ := selection s mono bd
  exact ⟨n, fun k => T (n k), h, hn, fun k => mp _, hh,
    transfer u s T n h (fun i => (hu i).1) mp mono hn hh err conv⟩
