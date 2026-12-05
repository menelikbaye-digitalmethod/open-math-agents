import OMAStatements.S_mo_217515
import Mathlib
open MeasureTheory Filter Topology NNReal
namespace OMA.S_mo_217515

noncomputable def ff (t : ℝ≥0) : ℝ := (⌊t⌋₊ : ℝ)

lemma ff_mono : Monotone ff := fun a b h => by
  unfold ff; exact_mod_cast Nat.floor_mono h

lemma ff_cad : IsCadlag (fun (t : ℝ≥0) (_ : Unit) => ff t) := by
  intro _ t
  refine ⟨?_, fun _ => ?_⟩
  swap
  · first
      | exact ⟨_, ff_mono.tendsto_nhdsLT t⟩
      | exact ⟨_, ff_mono.tendsto_nhdsWithin_Iio t⟩
      | exact ⟨_, Monotone.tendsto_nhdsWithin_Iio ff_mono t⟩
  have : ∀ᶠ s in 𝓝[≥] t, ff s = ff t := by
    have h : Set.Iio ((⌊t⌋₊:ℝ≥0)+1) ∈ 𝓝 t := Iio_mem_nhds (Nat.lt_floor_add_one t)
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with s hs hs2
    unfold ff
    have h1 : ⌊s⌋₊ ≤ ⌊t⌋₊ := by
      have : ⌊s⌋₊ < ⌊t⌋₊ + 1 := by
        rw [Nat.floor_lt (zero_le)]; exact_mod_cast hs
      omega
    have := Nat.floor_mono (show t ≤ s from hs2)
    exact_mod_cast le_antisymm h1 this
  exact (continuousWithinAt_const).congr_of_eventuallyEq this rfl

lemma qv (t : ℝ≥0) (N : ℕ) (p : ℕ → ℝ≥0) (h0 : p 0 = 0) (hN : p N = t) (hm : Monotone p)
    (hs : ∀ i < N, p (i + 1) - p i < 1) :
    qvSum (fun (t : ℝ≥0) (_ : Unit) => ff t) p N () = ff t := by
  unfold qvSum
  have key : ∀ i ∈ Finset.range N, (ff (p (i+1)) - ff (p i))^2 = ff (p (i+1)) - ff (p i) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have h1 : ⌊p i⌋₊ ≤ ⌊p (i+1)⌋₊ := Nat.floor_mono (hm (Nat.le_succ i))
    have h2 : ⌊p (i+1)⌋₊ < ⌊p i⌋₊ + 2 := by
      rw [Nat.floor_lt (zero_le)]
      have := hs i hi
      have h3 := Nat.lt_floor_add_one (p i)
      have : p (i+1) < p i + 1 := (tsub_lt_iff_left (hm (Nat.le_succ i))).1 (hs i hi)
      push_cast
      calc p (i+1) < p i + 1 := this
        _ < ⌊p i⌋₊ + 1 + 1 := by gcongr
        _ = _ := by ring
    unfold ff
    rcases (by omega : ⌊p (i+1)⌋₊ = ⌊p i⌋₊ ∨ ⌊p (i+1)⌋₊ = ⌊p i⌋₊ + 1) with h | h <;> rw [h] <;> push_cast <;> ring
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub (fun i => ff (p i)), hN, h0]
  simp [ff]

lemma zero_cad : IsCadlag (fun (_ : ℝ≥0) (_ : Unit) => (0:ℝ)) := by
  intro ω t
  refine ⟨continuousWithinAt_const, fun _ => ⟨0, ?_⟩⟩
  exact tendsto_const_nhds

lemma top_st (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit)) :
    IsStoppingTime ℱ (fun _ : Unit => (⊤ : WithTop ℝ≥0)) := by
  intro t
  have : {ω : Unit | (⊤ : WithTop ℝ≥0) ≤ t} = ∅ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, top_le_iff]
    exact WithTop.coe_ne_top
  rw [this]; exact @MeasurableSet.empty Unit (ℱ t)

lemma zero_lm (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit)) :
    IsLocalMartingale ℱ (Measure.dirac ()) (fun (_ : ℝ≥0) (_ : Unit) => (0:ℝ)) := by
  refine ⟨zero_cad, fun _ _ => (⊤ : WithTop ℝ≥0), fun _ => top_st ℱ, ?_, ?_, ?_⟩
  · intro ω a b _; exact le_rfl
  · exact Filter.Eventually.of_forall (fun ω t => Filter.Eventually.of_forall fun n => le_top)
  · intro n
    have : stoppedProcess (fun (_ : ℝ≥0) (_ : Unit) => (0:ℝ)) (fun _ => (⊤ : WithTop ℝ≥0)) = fun _ _ => 0 := by
      ext; simp [stoppedProcess]
    rw [this]; exact martingale_zero _ _ _

lemma ff_bv (t : ℝ≥0) : BoundedVariationOn ff (Set.Icc 0 t) := by
  have := MonotoneOn.locallyBoundedVariationOn (ff_mono.monotoneOn Set.univ) (a := (0:ℝ≥0)) (b := t) trivial trivial
  simpa using this

end OMA.S_mo_217515
open OMA.S_mo_217515
open MeasureTheory Filter Topology NNReal
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217515.main) := by
  intro h
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  have hM := zero_lm ℱ
  have hS : IsSemimartingale ℱ (Measure.dirac ()) (fun t (_ : Unit) => ff t) := by
    refine ⟨?_, fun (_ : ℝ≥0) (_ : Unit) => (0:ℝ), fun t (_ : Unit) => ff t, hM, fun _ => rfl, ?_, ff_cad, ?_, ?_, ?_⟩
    · exact (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Unit => ff 0))
    · intro t; exact measurable_const
    · intro ω; simp [ff]
    · intro ω t; exact ff_bv t
    · intro t ω; simp [ff]
  have hQ : IsQuadVar (Measure.dirac ()) (fun t (_ : Unit) => ff t) (fun t (_ : Unit) => ff t) := by
    intro t δ hδ η hη
    refine ⟨1, one_pos, fun N p h0 hN hm hs => ?_⟩
    convert (show (Measure.dirac ()) (∅ : Set Unit) < ENNReal.ofReal η by simpa using hη) using 2
    ext ω; cases ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rw [qv t N p h0 hN hm hs]
    simp [hδ.le]
  have hae := h Unit (Measure.dirac ()) ℱ _ _ hS hQ
  obtain ⟨ω, hω⟩ := hae.exists
  have : ∀ᶠ t in atTop, ff t / ff t = 1 := by
    filter_upwards [eventually_ge_atTop (1:ℝ≥0)] with t ht
    have : (1:ℝ) ≤ ff t := by
      unfold ff; exact_mod_cast (Nat.one_le_floor_iff t).2 ht
    exact div_self (by linarith : (0:ℝ) < ff t).ne'
  have h2 : Tendsto (fun _ : ℝ≥0 => (1:ℝ)) atTop (𝓝 0) :=
    hω.congr' (this.mono fun t ht => ht)
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at h3
