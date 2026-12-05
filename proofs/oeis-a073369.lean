import OMAStatements.S_oeis_a073369

/-!
An odd excursion unwinds to one below its starting value. The resulting
contracting map has preimage widths obtained by iterating an even ceiling.
Weighted phase averages give a lower bound greater than three for the
normalized sum of hitting times, conditional on termination.
-/

section

open Function

namespace A073369

noncomputable def ascend (α : ℝ) (n : ℕ) : ℕ := ⌊α * n⌋₊

noncomputable def descend (α : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) / α⌋₊

noncomputable def dynamics (α : ℝ) (n : ℕ) : ℕ :=
  if Even n then descend α n else ascend α n

noncomputable def parent (α : ℝ) (n : ℕ) : ℕ := descend α (2 * (n/2))

noncomputable def inverseParent (α : ℝ) (m : ℕ) : ℕ := 2 * ⌈α * m / 2⌉₊

noncomputable def batchCost (α : ℝ) (n : ℕ) : ℕ := by
  classical
  exact if n < 2 then 0 else
    1 + 2 * ((Finset.range 4).filter (fun j => ∀ i ≤ j, Odd ((ascend α)^[i] n))).card

theorem batchCost_le_nine (α : ℝ) (n : ℕ) : batchCost α n ≤ 9 := by
  classical
  unfold batchCost
  split
  · omega
  · have h := Finset.card_filter_le (s := Finset.range 4)
        (fun j => ∀ i ≤ j, Odd ((ascend α)^[i] n))
    rw [Finset.card_range] at h
    omega

theorem inverseParent_le_iff {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    inverseParent α m ≤ n ↔ m ≤ parent α n := by
  unfold inverseParent parent descend
  have hdiv : (0 : ℝ) ≤ ↑(2 * (n / 2) : ℕ) / α := by positivity
  rw [show 2 * ⌈α * (m : ℝ) / 2⌉₊ ≤ n ↔ ⌈α * (m : ℝ) / 2⌉₊ ≤ n / 2 by omega]
  rw [Nat.ceil_le, Nat.le_floor_iff hdiv, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    le_div_iff₀ hα]
  push_cast
  rw [mul_comm α, mul_comm (2 : ℝ)]

@[simp] theorem dynamics_zero (α : ℝ) : dynamics α 0 = 0 := by
  simp [dynamics, descend]

@[simp] theorem parent_zero (α : ℝ) : parent α 0 = 0 := by
  simp [parent, descend]

@[simp] theorem parent_one (α : ℝ) : parent α 1 = 0 := by
  simp [parent, descend]

private theorem ascent_pos {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 0 < n) :
    0 < ascend α n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα' : 0 ≤ α := by linarith
  have h : (1 : ℝ) ≤ α * n := by nlinarith [mul_le_mul_of_nonneg_left hn' hα']
  exact Nat.one_le_floor_iff (α * n) |>.2 h

private theorem ascent_iterate_pos {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 0 < n)
    (i : ℕ) : 0 < (ascend α)^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ascent_pos hα ih

private theorem floor_ascent_bounds {α : ℝ} (hα : 2 < α) (n : ℕ) :
    (ascend α n : ℝ) ≤ α*n ∧ α*n < (ascend α n : ℝ)+1 := by
  have ha : 0 ≤ α := by linarith
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private theorem descent_after_ascent {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 0 < n)
    (hstrict : (ascend α n : ℝ) < α*n) : descend α (ascend α n) = n-1 := by
  have hα' : 0 < α := by linarith
  have hb := (floor_ascent_bounds hα n).2
  have hc : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
  unfold descend
  rw [Nat.floor_eq_iff (by positivity), hc]
  constructor
  · apply (le_div_iff₀ hα').mpr
    linarith
  · apply (div_lt_iff₀ hα').mpr
    linarith

private theorem descent_after_ascent_sub {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 0 < n) :
    descend α (ascend α n-1) = n-1 := by
  have hα' : 0 < α := by linarith
  have hb := floor_ascent_bounds hα n
  have hc : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
  have hd : ((ascend α n-1 : ℕ) : ℝ) = (ascend α n : ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ ascend α n from ascent_pos hα hn), Nat.cast_one]
  unfold descend
  rw [Nat.floor_eq_iff (by positivity), hc, hd]
  constructor
  · apply (le_div_iff₀ hα').mpr
    linarith [hb.2]
  · apply (div_lt_iff₀ hα').mpr
    linarith [hb.1]

private theorem odd_sub_one_even {n : ℕ} (hn : Odd n) : Even (n-1) := by
  obtain ⟨k, rfl⟩ := hn
  exact ⟨k, by omega⟩

private theorem dynamics_iterate_ascent (α : ℝ) (n r : ℕ)
    (hodd : ∀ i < r, Odd ((ascend α)^[i] n)) :
    (dynamics α)^[r] n = (ascend α)^[r] n := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih (fun i hi => hodd i (by omega))]
      simp [dynamics, Nat.not_even_iff_odd.mpr (hodd r (by omega))]

private theorem ascent_strict_when_turning {α : ℝ} (hα : 2 < α)
    (hterm : ∀ n : ℕ, 0 < n → ∃ k, (dynamics α)^[k] n = 0)
    {n : ℕ} (hn : 0 < n) (hodd : Odd n) (heven : Even (ascend α n)) :
    (ascend α n : ℝ) < α*n := by
  have hp := (floor_ascent_bounds hα n).1
  rcases hp.lt_or_eq with h | h
  · exact h
  · have hα' : 0 < α := by linarith
    have hdown : descend α (ascend α n) = n := by
      unfold descend
      rw [h, mul_comm α, mul_div_cancel_right₀ _ hα'.ne', Nat.floor_natCast]
    have hstep : dynamics α n = ascend α n := by
      simp [dynamics, Nat.not_even_iff_odd.mpr hodd]
    have hstep' : dynamics α (ascend α n) = n := by
      simp [dynamics, heven, hdown]
    have hcycle : (dynamics α)^[2] n = n := by
      change dynamics α (dynamics α n) = n
      rw [hstep, hstep']
    have hnz : ∀ k : ℕ, (dynamics α)^[k] n ≠ 0 := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => exact hn.ne'
      | one => simpa only [Function.iterate_one, hstep] using (ascent_pos hα hn).ne'
      | more k ih _ =>
          rw [Function.iterate_add_apply, hcycle]
          exact ih
    obtain ⟨k, hk⟩ := hterm n hn
    exact (hnz k hk).elim

private theorem descents_unwind {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 0 < n)
    (r : ℕ) (hodd : ∀ i ≤ r, Odd ((ascend α)^[i] n)) :
    (dynamics α)^[r] ((ascend α)^[r] n - 1) = n-1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have he := odd_sub_one_even (hodd (r+1) le_rfl)
      rw [Function.iterate_succ_apply]
      have hd : dynamics α ((ascend α)^[r+1] n - 1) = (ascend α)^[r] n - 1 := by
        rw [dynamics, if_pos he, Function.iterate_succ_apply']
        exact descent_after_ascent_sub hα (ascent_iterate_pos hα hn r)
      rw [hd]
      exact ih (fun i hi => hodd i (by omega))

private theorem no_hit_before_positive {α : ℝ} {n l : ℕ}
    (h : 0 < (dynamics α)^[l] n) : ∀ i ≤ l, (dynamics α)^[i] n ≠ 0 := by
  intro i hi hz
  have he : l = (l-i)+i := by omega
  rw [he, Function.iterate_add_apply, hz] at h
  have h₀ (k : ℕ) : (dynamics α)^[k] 0 = 0 := Function.iterate_fixed (dynamics_zero α) k
  rw [h₀] at h
  omega

private theorem batch_complete {α : ℝ} (hα : 2 < α)
    (hterm : ∀ n : ℕ, 0 < n → ∃ k, (dynamics α)^[k] n = 0)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ l : ℕ, batchCost α n ≤ l ∧ (dynamics α)^[l] n = parent α n ∧
      ∀ i < l, (dynamics α)^[i] n ≠ 0 := by
  classical
  have hn₀ : 0 < n := by omega
  by_cases he : Even n
  · have hp : 2*(n/2) = n := by obtain ⟨k, hk⟩ := he; omega
    have hcost : batchCost α n = 1 := by
      unfold batchCost
      rw [if_neg (not_lt_of_ge hn)]
      have hf : ((Finset.range 4).filter (fun j => ∀ i ≤ j, Odd ((ascend α)^[i] n))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hh := (Finset.mem_filter.mp hj).2 0 (Nat.zero_le j)
        exact (Nat.not_even_iff_odd.mpr hh) he
      simp [hf]
    refine ⟨1, hcost.le, ?_, ?_⟩
    · simp [dynamics, he, parent, hp]
    · intro i hi
      have : i = 0 := by omega
      simpa [this] using hn₀.ne'
  · have hodd := Nat.not_even_iff_odd.mp he
    have hp : 2*(n/2) = n-1 := by obtain ⟨k, hk⟩ := hodd; omega
    have hEven : ∃ r, Even ((ascend α)^[r] n) := by
      by_contra! h
      obtain ⟨k, hk⟩ := hterm n hn₀
      rw [dynamics_iterate_ascent α n k (fun i _ => Nat.not_even_iff_odd.mp (h i))] at hk
      exact (ascent_iterate_pos hα hn₀ k).ne' hk
    let r := Nat.find hEven
    have hrEven : Even ((ascend α)^[r] n) := Nat.find_spec hEven
    have hr₀ : 0 < r := by
      by_contra! hr
      have hz : r = 0 := by omega
      rw [hz] at hrEven
      exact he hrEven
    have hrOdd (i : ℕ) (hi : i < r) : Odd ((ascend α)^[i] n) :=
      Nat.not_even_iff_odd.mp (Nat.find_min hEven hi)
    have hAsc := dynamics_iterate_ascent α n r hrOdd
    have hUnwind : (dynamics α)^[r] ((ascend α)^[r] n) = n-1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr₀.ne'
      rw [hk] at hrEven ⊢
      rw [Function.iterate_succ_apply]
      have hhe : Even (ascend α ((ascend α)^[k] n)) := by
        simpa only [Function.iterate_succ_apply'] using hrEven
      have hm : 0 < (ascend α)^[k] n := ascent_iterate_pos hα hn₀ k
      have hStrict := ascent_strict_when_turning hα hterm hm (hrOdd k (by omega)) hhe
      have heq : dynamics α ((ascend α)^[k+1] n) = ((ascend α)^[k] n)-1 := by
        rw [dynamics, if_pos hrEven, Function.iterate_succ_apply']
        exact descent_after_ascent hα hm hStrict
      rw [heq]
      exact descents_unwind hα hn₀ k (fun i hi => hrOdd i (by omega))
    have hMid : (dynamics α)^[2*r] n = n-1 := by
      rw [two_mul, Function.iterate_add_apply, hAsc, hUnwind]
    have hCost : batchCost α n ≤ 1+2*r := by
      unfold batchCost
      rw [if_neg (not_lt_of_ge hn)]
      have hsubset : ((Finset.range 4).filter
          (fun j => ∀ i ≤ j, Odd ((ascend α)^[i] n))) ⊆ Finset.range r := by
        intro j hj
        apply Finset.mem_range.mpr
        by_contra! hle
        exact (Nat.not_even_iff_odd.mpr ((Finset.mem_filter.mp hj).2 r hle)) hrEven
      have hc := Finset.card_le_card hsubset
      rw [Finset.card_range] at hc
      omega
    refine ⟨2*r+1, by omega, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hMid, dynamics, if_pos (odd_sub_one_even hodd), parent, hp]
    · intro i hi
      exact no_hit_before_positive (by rw [hMid]; omega) i (by omega)

noncomputable def stoppingTime (α : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | (dynamics α)^[k] n = 0}

theorem batchCost_add_stoppingTime_le {α : ℝ} (hα : 2 < α)
    (hterm : ∀ n : ℕ, 0 < n → ∃ k, (dynamics α)^[k] n = 0) (n : ℕ) :
    batchCost α n + stoppingTime α (parent α n) ≤ stoppingTime α n := by
  have hz : stoppingTime α 0 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le rfl)
  by_cases hn : 2 ≤ n
  · obtain ⟨l, hl, he, hBefore⟩ := batch_complete hα hterm hn
    have hh : (dynamics α)^[stoppingTime α n] n = 0 :=
      Nat.sInf_mem (hterm n (by omega))
    have hlo : l ≤ stoppingTime α n := by
      by_contra! hlt
      exact hBefore _ hlt hh
    have hEq : stoppingTime α n = (stoppingTime α n - l) + l := by omega
    rw [hEq, Function.iterate_add_apply, he] at hh
    have hs : stoppingTime α (parent α n) ≤ stoppingTime α n - l := Nat.sInf_le hh
    omega
  · have hp : parent α n = 0 := by
      have h : n=0 ∨ n=1 := by omega
      rcases h with rfl | rfl <;> simp
    simp [batchCost, show n<2 by omega, hp, hz]

theorem depth_cost_le_stoppingTime {α : ℝ} (hα : 2 < α)
    (hterm : ∀ n : ℕ, 0 < n → ∃ k, (dynamics α)^[k] n = 0) (n L : ℕ) :
    ∑ j ∈ Finset.range L, batchCost α ((parent α)^[j] n) ≤ stoppingTime α n := by
  induction L generalizing n with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
      have h := ih (parent α n)
      have h' := batchCost_add_stoppingTime_le hα hterm n
      omega

end A073369

end

section

open MeasureTheory Set Filter Function
open scoped Topology

namespace A073369

abbrev PhaseVector (J : ℕ) := Fin J → UnitAddCircle

noncomputable def phaseValue (x : UnitAddCircle) : ℝ :=
  2 * ((AddCircle.equivIco 1 0 x : Ico (0 : ℝ) (0+1)) : ℝ)

noncomputable def phaseParity (x : UnitAddCircle) : ℤ := ⌊phaseValue x⌋

noncomputable def phaseFraction (x : UnitAddCircle) : ℝ := Int.fract (phaseValue x)

theorem phaseValue_range (x : UnitAddCircle) : phaseValue x ∈ Ico (0 : ℝ) 2 := by
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  unfold phaseValue
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem phaseParity_zero_or_one (x : UnitAddCircle) : phaseParity x = 0 ∨ phaseParity x = 1 := by
  have h1 : 0 ≤ phaseParity x := Int.floor_nonneg.mpr (phaseValue_range x).1
  have h2 : phaseParity x < 2 := Int.floor_lt.mpr (by simpa using (phaseValue_range x).2)
  omega

theorem measurable_phaseValue : Measurable phaseValue := by
  exact measurable_const.mul
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)

theorem measurable_phaseParity : Measurable phaseParity :=
  Int.measurable_floor.comp measurable_phaseValue

theorem measurable_phaseFraction : Measurable phaseFraction := by
  unfold phaseFraction Int.fract
  exact measurable_phaseValue.sub
    ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp measurable_phaseParity)

theorem phaseValue_coe_half (x : ℝ) :
    phaseValue (((x/2 : ℝ) : UnitAddCircle)) = x - 2 * (⌊x/2⌋ : ℤ) := by
  have hmem : Int.fract (x/2) ∈ Ico (0 : ℝ) (0+1) := by
    exact ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one (x/2)⟩
  unfold phaseValue
  rw [← AddCircle.coe_fract (x/2), AddCircle.equivIco_coe_eq hmem]
  simp only [Int.fract]
  ring

theorem phaseParity_coe_half (x : ℝ) :
    phaseParity (((x/2 : ℝ) : UnitAddCircle)) = ⌊x⌋ - 2 * ⌊x/2⌋ := by
  unfold phaseParity
  rw [phaseValue_coe_half, ← Int.cast_ofNat, ← Int.cast_mul, Int.floor_sub_intCast]

theorem phaseFraction_coe_half (x : ℝ) :
    phaseFraction (((x/2 : ℝ) : UnitAddCircle)) = Int.fract x := by
  unfold phaseFraction
  rw [phaseValue_coe_half, ← Int.cast_ofNat, ← Int.cast_mul, Int.fract_sub_intCast]

noncomputable def splitPhases (J : ℕ) :
    PhaseVector (J+1) ≃ᵐ UnitAddCircle × PhaseVector J :=
  MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) 0

@[simp] theorem splitPhases_apply {J : ℕ} (x : PhaseVector (J+1)) :
    splitPhases J x = (x 0, Fin.tail x) := by
  rfl

@[simp] theorem splitPhases_symm_apply {J : ℕ} (x : UnitAddCircle × PhaseVector J) :
    (splitPhases J).symm x = Fin.cons x.1 x.2 := by
  simp [splitPhases, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem measurePreserving_splitPhases (J : ℕ) :
    MeasurePreserving (splitPhases J) volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ => UnitAddCircle) 0

noncomputable def develop (α : ℝ) : (J : ℕ) → ℝ → PhaseVector J → PhaseVector J
  | 0, _, x => x
  | J+1, δ, x =>
      let y : UnitAddCircle := x 0 + ((α*δ/2 : ℝ) : UnitAddCircle)
      Fin.cons y (develop α J (α*δ-phaseFraction y) (Fin.tail x))

theorem measurable_develop (α : ℝ) (J : ℕ) :
    Measurable (fun z : ℝ × PhaseVector J => develop α J z.1 z.2) := by
  induction J with
  | zero => exact measurable_snd
  | succ J ih =>
      let y (z : ℝ × PhaseVector (J+1)) :=
        z.2 0 + ((α*z.1/2 : ℝ) : UnitAddCircle)
      have hy : Measurable y :=
        ((measurable_pi_apply 0).comp measurable_snd).add
          (AddCircle.measurable_mk'.comp ((measurable_const.mul measurable_fst).div_const 2))
      have hδ : Measurable (fun z : ℝ × PhaseVector (J+1) => α*z.1 - phaseFraction (y z)) :=
        (measurable_const.mul measurable_fst).sub (measurable_phaseFraction.comp hy)
      have ht : Measurable (fun z : ℝ × PhaseVector (J+1) => Fin.tail z.2) :=
        measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
      apply measurable_pi_lambda
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [develop, Fin.cons_zero] using hy
      · simpa only [develop, Fin.cons_succ, Function.comp_def, y] using
          (measurable_pi_apply j).comp (ih.comp (hδ.prodMk ht))

theorem measurePreserving_develop (α : ℝ) (J : ℕ) (δ : ℝ) :
    MeasurePreserving (develop α J δ) volume volume := by
  induction J generalizing δ with
  | zero => exact MeasurePreserving.id volume
  | succ J ih =>
      let shift : UnitAddCircle := ((α*δ/2 : ℝ) : UnitAddCircle)
      let correction (x : UnitAddCircle) := α*δ-phaseFraction (x+shift)
      have hc : Measurable correction := measurable_const.sub
        (measurable_phaseFraction.comp (measurable_id.add_const shift))
      have hs : MeasurePreserving (fun x : UnitAddCircle => x+shift) volume volume :=
        measurePreserving_add_right volume shift
      have ht : Measurable (fun z : UnitAddCircle × PhaseVector J =>
          develop α J (correction z.1) z.2) :=
        (measurable_develop α J).comp ((hc.comp measurable_fst).prodMk measurable_snd)
      have hshear := hs.skew_product (g := fun x z => develop α J (correction x) z) ht
        (Filter.Eventually.of_forall (fun x => (ih (correction x)).map_eq))
      have hsplit := measurePreserving_splitPhases J
      convert (hsplit.symm.comp hshear).comp hsplit using 1
      funext z
      simp [develop, shift, correction, Function.comp_def]

noncomputable def rawPhases (α : ℝ) (J : ℕ) (x : ℝ) : PhaseVector J :=
  fun i => ((α^(i.val+1)*x/2 : ℝ) : UnitAddCircle)

noncomputable def orbitPhases (α : ℝ) (J m : ℕ) : PhaseVector J :=
  fun i => ((α*((ascend α)^[i.val] m : ℕ)/2 : ℝ) : UnitAddCircle)

theorem develop_on_rawPhases {α : ℝ} (hα : 0 ≤ α) (J m : ℕ) (x : ℝ) :
    develop α J ((m : ℝ)-x) (rawPhases α J x) = orbitPhases α J m := by
  induction J generalizing m x with
  | zero => exact Subsingleton.elim _ _
  | succ J ih =>
      have hy : rawPhases α (J+1) x 0 + ((α*((m : ℝ)-x)/2 : ℝ) : UnitAddCircle) =
          ((α*m/2 : ℝ) : UnitAddCircle) := by
        unfold rawPhases
        rw [← AddCircle.coe_add]
        congr 1
        simp only [Fin.val_zero, Nat.zero_add, pow_one]
        ring
      have hδ : α*((m : ℝ)-x) - phaseFraction ((α*m/2 : ℝ) : UnitAddCircle) =
          (ascend α m : ℝ) - α*x := by
        rw [phaseFraction_coe_half]
        unfold Int.fract ascend
        rw [natCast_floor_eq_intCast_floor (by positivity)]
        ring
      have ht : Fin.tail (rawPhases α (J+1) x) = rawPhases α J (α*x) := by
        funext i
        unfold Fin.tail rawPhases
        congr 1
        rw [Fin.val_succ, show i.val+1+1 = i.val+1+1 from rfl, pow_succ]
        ring
      rw [develop, hy, hδ, ht, ih (ascend α m) (α*x)]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [orbitPhases]
      · simp [orbitPhases, Function.iterate_succ_apply]

theorem phaseParity_orbit_iff {α : ℝ} (hα : 0 ≤ α) (J m : ℕ) (i : Fin J) :
    phaseParity (orbitPhases α J m i) = 1 ↔ Odd ((ascend α)^[i.val+1] m) := by
  let k := (ascend α)^[i.val] m
  have hp := phaseParity_zero_or_one ((α*k/2 : ℝ) : UnitAddCircle)
  rw [phaseParity_coe_half] at hp
  change phaseParity ((α*k/2 : ℝ) : UnitAddCircle) = 1 ↔ _
  rw [phaseParity_coe_half, Function.iterate_succ_apply']
  unfold ascend
  have hf : (⌊α*(k : ℝ)⌋₊ : ℤ) = ⌊α*(k : ℝ)⌋ := Int.natCast_floor_eq_floor (by positivity)
  change _ ↔ Odd ⌊α*(k : ℝ)⌋₊
  rw [Nat.odd_iff]
  omega

end A073369

end

section

open Set MeasureTheory intervalIntegral

namespace A073369

noncomputable def roundEven (x : ℝ) : ℝ := 2 * (⌈x/2⌉ : ℝ)

noncomputable def roundingError (x : ℝ) : ℝ := roundEven x - x

theorem roundingError_bounds (x : ℝ) : 0 ≤ roundingError x ∧ roundingError x < 2 := by
  have h := Int.le_ceil (x/2)
  have h' := Int.ceil_lt_add_one (x/2)
  unfold roundingError roundEven
  constructor <;> linarith

theorem measurable_roundEven : Measurable roundEven := by
  unfold roundEven
  fun_prop

theorem measurable_roundingError : Measurable roundingError :=
  measurable_roundEven.sub measurable_id

theorem roundingError_add_even (x : ℝ) (k : ℤ) :
    roundingError (x + 2*k) = roundingError x := by
  unfold roundingError roundEven
  rw [show (x+2*(k : ℝ))/2 = x/2 + k by ring, Int.ceil_add_intCast, Int.cast_add]
  ring

theorem roundingError_periodic : Function.Periodic roundingError 2 := by
  intro x
  simpa only [Int.cast_one, mul_one] using roundingError_add_even x 1

theorem roundEven_val {x : ℝ} {k : ℤ} (hlo : 2*((k : ℝ)-1) < x) (hhi : x ≤ 2*k) :
    roundEven x = 2*k := by
  unfold roundEven
  have hceil : ⌈x/2⌉ = k := Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hceil]

private theorem roundingError_shift_intervalIntegrable (d a b : ℝ) :
    IntervalIntegrable (fun x => roundingError (x+d)) volume a b := by
  have hmeas : Measurable (fun x => roundingError (x+d)) :=
    measurable_roundingError.comp (measurable_id.add_const d)
  constructor
  all_goals
    apply Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc]) hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (roundingError_bounds (x+d)).1]
      exact (roundingError_bounds _).2.le)

private theorem integral_linear_ramp (c a b : ℝ) :
    (∫ x in a..b, c-x) = c*(b-a) - (b^2-a^2)/2 := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

private theorem integral_roundingError_ramp {a b : ℝ} {k : ℤ}
    (hlo : 2*((k : ℝ)-1) ≤ a) (hab : a ≤ b) (hhi : b ≤ 2*k) :
    (∫ x in a..b, roundingError x) = 2*(k : ℝ)*(b-a) - (b^2-a^2)/2 := by
  rw [← integral_linear_ramp]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  unfold roundingError
  rw [roundEven_val (hlo.trans_lt hx.1) (hx.2.le.trans hhi)]

theorem integral_roundingError_full (d : ℝ) :
    (∫ x in (0 : ℝ)..2, roundingError (x+d)) = 2 := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 : ℝ),
    roundingError_periodic.intervalIntegral_add_eq d 0, zero_add]
  rw [integral_roundingError_ramp (k := 1) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private theorem integral_roundingError_unit_shift {s : ℝ} (hs : 0 ≤ s) (hs' : s < 2) :
    1/2 ≤ (∫ x in s..s+1, roundingError x) ∧ (∫ x in s..s+1, roundingError x) ≤ 3/2 := by
  by_cases h : s ≤ 1
  · rw [integral_roundingError_ramp (k := 1) (by norm_num; linarith) (by linarith)
      (by norm_num; linarith)]
    constructor <;> norm_num <;> nlinarith
  · have hi₁ : IntervalIntegrable roundingError volume s 2 := by
      simpa only [add_zero] using roundingError_shift_intervalIntegrable 0 s 2
    have hi₂ : IntervalIntegrable roundingError volume 2 (s+1) := by
      simpa only [add_zero] using roundingError_shift_intervalIntegrable 0 2 (s+1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      integral_roundingError_ramp (k := 1) (by norm_num; linarith) hs'.le (by norm_num),
      integral_roundingError_ramp (k := 2) (by norm_num) (by linarith) (by norm_num; linarith)]
    constructor <;> norm_num <;> nlinarith

theorem integral_roundingError_unit (d : ℝ) :
    1/2 ≤ (∫ x in (0 : ℝ)..1, roundingError (x+d)) ∧
      (∫ x in (0 : ℝ)..1, roundingError (x+d)) ≤ 3/2 := by
  let k := ⌊d/2⌋
  let s := d - 2 * (k : ℝ)
  have hlo := Int.floor_le (d/2)
  have hhi := Int.lt_floor_add_one (d/2)
  have hs : 0 ≤ s := by dsimp [s,k]; linarith
  have hs' : s < 2 := by dsimp [s,k]; linarith
  have he (x : ℝ) : roundingError (x+d) = roundingError (x+s) := by
    rw [show x+d = x+s + 2*(k : ℝ) by dsimp [s]; ring, roundingError_add_even]
  simp_rw [he, intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ) s]
  exact integral_roundingError_unit_shift hs hs'

noncomputable def roundedGap (α upper lower t : ℝ) : ℝ :=
  roundEven (t + α*upper) - roundEven (t + α*lower)

theorem roundedGap_eq (α upper lower t : ℝ) :
    roundedGap α upper lower t =
      α*(upper-lower) + roundingError (t+α*upper) - roundingError (t+α*lower) := by
  unfold roundedGap roundingError
  ring

theorem intervalIntegrable_roundedGap_shift (α upper lower d a b : ℝ) :
    IntervalIntegrable (fun t => roundedGap α upper lower (t+d)) volume a b := by
  simp_rw [roundedGap_eq, add_assoc]
  exact (intervalIntegrable_const.add
    (roundingError_shift_intervalIntegrable (d+α*upper) a b)).sub
    (roundingError_shift_intervalIntegrable (d+α*lower) a b)

theorem integral_roundedGap_full (α upper lower : ℝ) :
    (∫ t in (0 : ℝ)..2, roundedGap α upper lower t) = 2*α*(upper-lower) := by
  simp_rw [roundedGap_eq]
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_const.add (roundingError_shift_intervalIntegrable (α*upper) 0 2))
    (roundingError_shift_intervalIntegrable (α*lower) 0 2),
    intervalIntegral.integral_add intervalIntegrable_const
      (roundingError_shift_intervalIntegrable (α*upper) 0 2),
    integral_roundingError_full, integral_roundingError_full, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_roundedGap_odd_lower (α upper lower : ℝ) :
    α*(upper-lower)-1 ≤ (∫ t in (0 : ℝ)..1, roundedGap α upper lower (t+1)) := by
  simp_rw [roundedGap_eq, add_assoc]
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_const.add (roundingError_shift_intervalIntegrable (1+α*upper) 0 1))
    (roundingError_shift_intervalIntegrable (1+α*lower) 0 1),
    intervalIntegral.integral_add intervalIntegrable_const
      (roundingError_shift_intervalIntegrable (1+α*upper) 0 1),
    intervalIntegral.integral_const, smul_eq_mul]
  linarith [ (integral_roundingError_unit (1+α*upper)).1,
    (integral_roundingError_unit (1+α*lower)).2]

theorem integral_roundedGap_first_odd {α : ℝ} (ha : 2 < α) (ha' : α < 3) :
    (∫ t in (0 : ℝ)..1, roundedGap α 1 0 (t+1)) = 2*α-2 := by
  let τ := 3-α
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith
  have hτ' : τ ≤ 1 := by dsimp [τ]; linarith
  have h₁ : (∫ x in (0 : ℝ)..τ, roundedGap α 1 0 (x+1)) = 2*τ := by
    have hc : (∫ x in (0 : ℝ)..τ, roundedGap α 1 0 (x+1)) =
        ∫ _ in (0 : ℝ)..τ, (2 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hτ
      intro x hx
      have hUp : roundEven (x+1+α) = 4 := by
        have hh := roundEven_val (x := x+1+α) (k := 2)
          (by norm_num; linarith [hx.1]) (by norm_num; linarith [show x < 3-α from hx.2])
        norm_num at hh
        exact hh
      have hLow : roundEven (x+1) = 2 := by
        have hh := roundEven_val (x := x+1) (k := 1)
          (by norm_num; linarith [hx.1]) (by norm_num; linarith [hx.2.trans_le hτ'])
        norm_num at hh
        exact hh
      norm_num [roundedGap, hUp, hLow]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h₂ : (∫ x in τ..(1 : ℝ), roundedGap α 1 0 (x+1)) = 4*(1-τ) := by
    have hc : (∫ x in τ..(1 : ℝ), roundedGap α 1 0 (x+1)) =
        ∫ _ in τ..(1 : ℝ), (4 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hτ'
      intro x hx
      have hUp : roundEven (x+1+α) = 6 := by
        have hh := roundEven_val (x := x+1+α) (k := 3)
          (by norm_num; linarith [show 3-α < x from hx.1]) (by norm_num; linarith [hx.2])
        norm_num at hh
        exact hh
      have hLow : roundEven (x+1) = 2 := by
        have hh := roundEven_val (x := x+1) (k := 1)
          (by norm_num; linarith [hτ.trans_lt hx.1]) (by norm_num; linarith [hx.2])
        norm_num at hh
        exact hh
      norm_num [roundedGap, hUp, hLow]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_roundedGap_shift α 1 0 1 0 τ)
    (intervalIntegrable_roundedGap_shift α 1 0 1 τ 1), h₁, h₂]
  dsimp [τ]
  ring

end A073369

end

section

open MeasureTheory Set Filter Function
open scoped Topology

namespace A073369

noncomputable def phaseOffset (α : ℝ) (x : UnitAddCircle) (D : ℝ) : ℝ :=
  roundEven (phaseValue x + α*D) - (phaseParity x : ℝ)

noncomputable def finalOffset (α : ℝ) : (J : ℕ) → PhaseVector J → ℝ → ℝ
  | 0, _, D => D
  | J+1, x, D => finalOffset α J (Fin.tail x) (phaseOffset α (x 0) D)

noncomputable def finalGap (α : ℝ) (J : ℕ) (x : PhaseVector J) (upper lower : ℝ) : ℝ :=
  finalOffset α J x upper - finalOffset α J x lower

noncomputable def oddPrefix : (J : ℕ) → ℕ → PhaseVector J → ℝ
  | 0, _, _ => 1
  | _+1, 0, _ => 1
  | J+1, k+1, x => if phaseParity (x 0) = 1 then oddPrefix J k (Fin.tail x) else 0

theorem oddPrefix_bounds (J k : ℕ) (x : PhaseVector J) :
    0 ≤ oddPrefix J k x ∧ oddPrefix J k x ≤ 1 := by
  induction J generalizing k with
  | zero => simp [oddPrefix]
  | succ J ih =>
      cases k with
      | zero => simp [oddPrefix]
      | succ k => rw [oddPrefix]; split <;> simp [ih]

theorem oddPrefix_eq_ite (J k : ℕ) (hk : k ≤ J) (x : PhaseVector J) :
    oddPrefix J k x = if ∀ i : Fin J, i.val < k → phaseParity (x i) = 1 then 1 else 0 := by
  induction J generalizing k with
  | zero => simp [oddPrefix]
  | succ J ih =>
      cases k with
      | zero => simp [oddPrefix]
      | succ k =>
          have h : (∀ i : Fin (J+1), i.val < k+1 → phaseParity (x i) = 1) ↔
              phaseParity (x 0) = 1 ∧ ∀ i : Fin J, i.val < k → phaseParity (Fin.tail x i) = 1 := by
            constructor
            · intro hh
              exact ⟨hh 0 (by simp), fun i hi => hh i.succ (by simpa using hi)⟩
            · rintro ⟨h0, hRest⟩ i
              refine Fin.cases ?_ (fun j => ?_) i
              · intro _; exact h0
              · intro hj; exact hRest j (by simpa using hj)
          rw [oddPrefix, ih k (by omega)]
          simp only [h]
          split <;> simp [*]

theorem measurable_phaseOffset (α : ℝ) :
    Measurable (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) := by
  unfold phaseOffset
  exact (measurable_roundEven.comp
    ((measurable_phaseValue.comp measurable_fst).add (measurable_const.mul measurable_snd))).sub
    ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      (measurable_phaseParity.comp measurable_fst))

set_option maxHeartbeats 600000 in
theorem measurable_finalOffset (α : ℝ) (J : ℕ) :
    Measurable (fun z : PhaseVector J × ℝ => finalOffset α J z.1 z.2) := by
  induction J with
  | zero => exact measurable_snd
  | succ J ih =>
      have ht : Measurable (fun z : PhaseVector (J+1) × ℝ => Fin.tail z.1) :=
        measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_fst)
      have hhead : Measurable (fun z : PhaseVector (J+1) × ℝ => z.1 0) := by
        fun_prop
      have hp : Measurable (fun z : PhaseVector (J+1) × ℝ => (z.1 0,z.2)) :=
        hhead.prodMk measurable_snd
      have ho : Measurable (fun z : PhaseVector (J+1) × ℝ => phaseOffset α (z.1 0) z.2) := by
        change Measurable ((fun p : UnitAddCircle × ℝ => phaseOffset α p.1 p.2) ∘
          (fun z : PhaseVector (J+1) × ℝ => (z.1 0,z.2)))
        exact (measurable_phaseOffset α).comp hp
      change Measurable ((fun p : PhaseVector J × ℝ => finalOffset α J p.1 p.2) ∘
        (fun z : PhaseVector (J+1) × ℝ => (Fin.tail z.1, phaseOffset α (z.1 0) z.2)))
      exact ih.comp (ht.prodMk ho)

theorem measurable_finalGap (α : ℝ) (J : ℕ) (u l : ℝ) :
    Measurable (fun x : PhaseVector J => finalGap α J x u l) := by
  exact ((measurable_finalOffset α J).comp (measurable_id.prodMk measurable_const)).sub
    ((measurable_finalOffset α J).comp (measurable_id.prodMk measurable_const))

theorem measurable_oddPrefix (J k : ℕ) : Measurable (oddPrefix J k) := by
  induction J generalizing k with
  | zero => exact measurable_const
  | succ J ih =>
      cases k with
      | zero => exact measurable_const
      | succ k =>
          have ht : Measurable (Fin.tail : PhaseVector (J+1) → PhaseVector J) :=
            measurable_pi_lambda _ (fun i => measurable_pi_apply i.succ)
          have hs : MeasurableSet {x : PhaseVector (J+1) | phaseParity (x 0) = 1} :=
            (measurable_phaseParity.comp (measurable_pi_apply 0)) (measurableSet_singleton 1)
          exact (ih k).comp ht |>.ite hs measurable_const

private theorem phaseOffset_bound (α : ℝ) (z : UnitAddCircle) (D : ℝ) :
    |phaseOffset α z D|+1 ≤ (|α|+4)*(|D|+1) := by
  have h₁ := roundingError_bounds (phaseValue z + α*D)
  have h₂ : 0 ≤ phaseValue z - (phaseParity z : ℝ) ∧
      phaseValue z - (phaseParity z : ℝ) < 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h : phaseOffset α z D = α*D + (phaseValue z - (phaseParity z : ℝ)) +
      roundingError (phaseValue z + α*D) := by unfold phaseOffset roundingError; ring
  rw [h]
  have ha := (abs_add_le (α*D + (phaseValue z - (phaseParity z : ℝ)))
    (roundingError (phaseValue z + α*D))).trans
    (add_le_add_left (abs_add_le (α*D) (phaseValue z - (phaseParity z : ℝ))) _)
  rw [abs_mul, abs_of_nonneg h₂.1, abs_of_nonneg h₁.1] at ha
  nlinarith [abs_nonneg α, abs_nonneg D, h₁.2, h₂.2]

theorem finalOffset_bound (α : ℝ) (J : ℕ) (x : PhaseVector J) (D : ℝ) :
    |finalOffset α J x D|+1 ≤ (|α|+4)^J*(|D|+1) := by
  induction J generalizing D with
  | zero => simp [finalOffset]
  | succ J ih =>
      rw [finalOffset, pow_succ, mul_assoc]
      exact (ih (Fin.tail x) (phaseOffset α (x 0) D)).trans
        (mul_le_mul_of_nonneg_left (phaseOffset_bound α (x 0) D) (by positivity))

theorem finalGap_bound (α : ℝ) (J : ℕ) (x : PhaseVector J) (upper lower : ℝ) :
    |finalGap α J x upper lower| ≤ (|α|+4)^J*(|upper|+|lower|+2) := by
  unfold finalGap
  have hh := abs_sub_le (finalOffset α J x upper) 0 (finalOffset α J x lower)
  rw [sub_zero, zero_sub, abs_neg] at hh
  exact hh.trans (by nlinarith [finalOffset_bound α J x upper, finalOffset_bound α J x lower])

private theorem roundEven_sub_even (x : ℝ) (k : ℤ) :
    roundEven (x-2*k) = roundEven x-2*k := by
  have h := roundingError_add_even x (-k)
  simp only [Int.cast_neg] at h
  rw [mul_neg, ← sub_eq_add_neg] at h
  unfold roundingError at h
  linarith

private theorem phaseOffset_on_orbit {α : ℝ} (hα : 0 ≤ α) (m n : ℕ) :
    phaseOffset α ((α*m/2 : ℝ) : UnitAddCircle) ((n : ℝ)-m) =
      (inverseParent α n : ℝ) - (ascend α m : ℝ) := by
  unfold phaseOffset
  rw [phaseValue_coe_half, phaseParity_coe_half, Int.cast_sub, Int.cast_mul]
  have he : α * (m : ℝ) - 2 * (⌊α * (m : ℝ)/2⌋ : ℤ) + α*((n : ℝ)-m) =
      α*n - 2 * (⌊α * (m : ℝ)/2⌋ : ℤ) := by ring
  rw [he, roundEven_sub_even]
  unfold roundEven inverseParent ascend
  push_cast
  rw [natCast_ceil_eq_intCast_ceil (by positivity), natCast_floor_eq_intCast_floor (by positivity)]
  ring

theorem finalOffset_on_orbit {α : ℝ} (hα : 0 ≤ α) (J m n : ℕ) :
    finalOffset α J (orbitPhases α J m) ((n : ℝ)-m) =
      ((inverseParent α)^[J] n : ℝ) - ((ascend α)^[J] m : ℝ) := by
  induction J generalizing m n with
  | zero => rfl
  | succ J ih =>
      have ht : Fin.tail (orbitPhases α (J+1) m) = orbitPhases α J (ascend α m) := by
        funext i
        simp [Fin.tail, orbitPhases, Function.iterate_succ_apply]
      rw [finalOffset, ht]
      rw [show orbitPhases α (J+1) m 0 = ((α*m/2 : ℝ) : UnitAddCircle) by simp [orbitPhases]]
      rw [phaseOffset_on_orbit hα m n, ih (ascend α m) (inverseParent α n)]
      simp only [Function.iterate_succ_apply]

theorem finalGap_on_orbit {α : ℝ} (hα : 0 ≤ α) (J m : ℕ) :
    finalGap α J (orbitPhases α J m) 1 0 =
      ((inverseParent α)^[J] (m+1) : ℝ) - ((inverseParent α)^[J] m : ℝ) := by
  unfold finalGap
  rw [show (1 : ℝ) = ((m+1 : ℕ) : ℝ) - (m : ℝ) by push_cast; ring,
    finalOffset_on_orbit hα, show (0 : ℝ) = (m : ℝ) - (m : ℝ) by ring,
    finalOffset_on_orbit hα]
  ring

end A073369

end

section

open MeasureTheory Set Filter Function

namespace A073369

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

noncomputable def oddGate (k : ℕ) (x : UnitAddCircle) : ℝ :=
  if k = 0 ∨ phaseParity x = 1 then 1 else 0

theorem oddGate_nonneg (k : ℕ) (x : UnitAddCircle) : 0 ≤ oddGate k x := by
  unfold oddGate
  split <;> norm_num

private theorem oddPrefix_succ (J k : ℕ) (x : PhaseVector (J+1)) :
    oddPrefix (J+1) k x = oddGate k (x 0) * oddPrefix J (k-1) (Fin.tail x) := by
  cases k with
  | zero =>
      simp only [oddPrefix, oddGate, true_or, if_true, one_mul]
      cases J <;> rfl
  | succ k =>
      by_cases h : phaseParity (x 0) = 1 <;> simp [oddPrefix, oddGate, h]

theorem integral_phaseValue (F : ℝ → ℝ) :
    (∫ x : UnitAddCircle, F (phaseValue x)) = (1/2) * ∫ t in (0 : ℝ)..2, F t := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  calc
    _ = ∫ t in (0 : ℝ)..1, F (2*t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      have ht' : t ∈ Ico (0 : ℝ) (0+1) := ⟨ht.1.le, by simpa using ht.2⟩
      unfold phaseValue
      change F (2 * ((AddCircle.equivIco 1 0 (t : UnitAddCircle)) : ℝ)) = F (2*t)
      rw [AddCircle.equivIco_coe_eq ht']
    _ = _ := by
      simpa only [mul_zero, mul_one, smul_eq_mul, one_div] using
        (intervalIntegral.integral_comp_mul_left (f := F) (a := 0) (b := 1)
          (c := 2) (by norm_num))

theorem phaseParity_eq_one {x : UnitAddCircle} :
    phaseParity x = 1 ↔ 1 ≤ phaseValue x := by
  unfold phaseParity
  have hx := (phaseValue_range x).2
  rw [Int.floor_eq_iff]
  norm_num
  intro _
  exact hx

theorem integral_odd_phaseValue (F : ℝ → ℝ) :
    (∫ x : UnitAddCircle, oddGate 1 x * F (phaseValue x)) =
      (1/2) * ∫ t in (0 : ℝ)..1, F (t+1) := by
  have hEq (x : UnitAddCircle) :
      oddGate 1 x * F (phaseValue x) = (Ici (1 : ℝ)).indicator F (phaseValue x) := by
    by_cases h : 1 ≤ phaseValue x <;> simp [oddGate, phaseParity_eq_one, h]
  simp_rw [hEq]
  rw [integral_phaseValue, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have hI : Ici (1 : ℝ) ∩ Ioc 0 2 = Icc 1 2 := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂.2⟩
    · exact ⟨h₁, by linarith, h₂⟩
  rw [hI, integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_comp_add_right, zero_add, show (1 : ℝ)+1 = 2 by norm_num,
    intervalIntegral.integral_of_le (by norm_num)]

theorem integral_oddGate : (∫ x : UnitAddCircle, oddGate 1 x) = 1/2 := by
  simpa [intervalIntegral.integral_const] using integral_odd_phaseValue (fun _ => (1 : ℝ))

private theorem integrable_oddGate : Integrable (oddGate 1) := by
  refine Integrable.of_bound ?_ 1 ?_
  · have h : Measurable (oddGate 1) := by
      unfold oddGate
      simp only [one_ne_zero, false_or]
      exact measurable_const.ite (measurable_phaseParity (measurableSet_singleton 1))
        measurable_const
    exact h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by unfold oddGate; split <;> norm_num

noncomputable def gapMean (α : ℝ) (J k : ℕ) (u l : ℝ) : ℝ :=
  ∫ x : PhaseVector J, finalGap α J x u l * oddPrefix J k x

theorem integrable_weightedGap (α : ℝ) (J k : ℕ) (u l : ℝ) :
    Integrable (fun x : PhaseVector J => finalGap α J x u l * oddPrefix J k x) := by
  apply Integrable.of_bound
    ((measurable_finalGap α J u l).mul (measurable_oddPrefix J k)).aestronglyMeasurable
    ((|α|+4)^J*(|u|+|l|+2))
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖finalGap α J x u l * oddPrefix J k x‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (oddPrefix_bounds J k x).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (oddPrefix_bounds J k x).2).trans
    (finalGap_bound α J x u l)

private theorem gapMean_step_aux (α : ℝ) (J k : ℕ) (u l : ℝ) :
    Integrable (fun x : UnitAddCircle =>
      oddGate k x * gapMean α J (k-1) (phaseOffset α x u) (phaseOffset α x l)) ∧
    gapMean α (J+1) k u l =
      ∫ x : UnitAddCircle,
        oddGate k x * gapMean α J (k-1) (phaseOffset α x u) (phaseOffset α x l) := by
  let f (x : PhaseVector (J+1)) := finalGap α (J+1) x u l * oddPrefix (J+1) k x
  let es := splitPhases J
  have hes := (measurePreserving_splitPhases J).symm
  have hf : Integrable (fun z : UnitAddCircle × PhaseVector J => f (es.symm z))
      (volume.prod volume) := hes.integrable_comp_of_integrable (integrable_weightedGap α (J+1) k u l)
  have hEq (z : UnitAddCircle × PhaseVector J) :
      f (es.symm z) =
        oddGate k z.1 *
          (finalGap α J z.2 (phaseOffset α z.1 u) (phaseOffset α z.1 l) *
            oddPrefix J (k-1) z.2) := by
    change (_ * _) = _
    dsimp only [es, f]
    rw [splitPhases_symm_apply, oddPrefix_succ]
    simp only [finalGap, finalOffset, Fin.cons_zero, Fin.tail_cons]
    ring
  refine ⟨?_, ?_⟩
  · have hInt := hf.integral_prod_left
    simpa only [hEq, integral_const_mul, gapMean] using hInt
  · change (∫ z, f z) = _
    rw [← hes.integral_comp' f, integral_prod _ hf]
    simp only [hEq, integral_const_mul, gapMean]

theorem gapMean_succ (α : ℝ) (J k : ℕ) (u l : ℝ) :
    gapMean α (J+1) k u l =
      ∫ x : UnitAddCircle,
        oddGate k x * gapMean α J (k-1) (phaseOffset α x u) (phaseOffset α x l) :=
  (gapMean_step_aux α J k u l).2

theorem gapMean_zero (α : ℝ) (k : ℕ) (u l : ℝ) :
    gapMean α 0 k u l = u-l := by
  simp [gapMean, finalGap, finalOffset, oddPrefix]

private theorem phaseOffset_sub (α : ℝ) (x : UnitAddCircle) (u l : ℝ) :
    phaseOffset α x u - phaseOffset α x l = roundedGap α u l (phaseValue x) := by
  unfold phaseOffset roundedGap
  ring

theorem gapMean_unconstrained (α : ℝ) (J : ℕ) (u l : ℝ) :
    gapMean α J 0 u l = α^J*(u-l) := by
  induction J generalizing u l with
  | zero => simp [gapMean_zero]
  | succ J ih =>
      rw [gapMean_succ]
      simp_rw [oddGate, true_or, if_true, one_mul, Nat.zero_sub, ih, phaseOffset_sub,
        integral_const_mul, integral_phaseValue, integral_roundedGap_full, pow_succ]
      ring

theorem gapMean_initial (α : ℝ) (J k : ℕ) (u l : ℝ) :
    gapMean α (J+k) k u l = α^J*gapMean α k k u l := by
  induction k generalizing u l with
  | zero => simp [gapMean_unconstrained]
  | succ k ih =>
      rw [Nat.add_succ, gapMean_succ, gapMean_succ]
      simp_rw [Nat.succ_sub_one, ih]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring

theorem gapMean_one_odd (α u l : ℝ) :
    gapMean α 1 1 u l = (1/2)*∫ t in (0 : ℝ)..1, roundedGap α u l (t+1) := by
  rw [gapMean_succ α 0 1 u l]
  simp only [gapMean_zero, phaseOffset_sub, integral_odd_phaseValue]

theorem gapMean_one_odd_exact {α : ℝ} (hlo : 2 < α) (hhi : α < 3) :
    gapMean α 1 1 1 0 = α-1 := by
  rw [gapMean_one_odd, integral_roundedGap_first_odd hlo hhi]
  ring

theorem gapMean_one_odd_lower (α u l : ℝ) :
    (α/2)*(u-l)-1/2 ≤ gapMean α 1 1 u l := by
  rw [gapMean_one_odd]
  linarith [integral_roundedGap_odd_lower α u l]

private theorem oddWidth_integrable (α u l : ℝ) :
    Integrable (fun x : UnitAddCircle => oddGate 1 x*(phaseOffset α x u-phaseOffset α x l)) := by
  simpa only [gapMean_zero] using (gapMean_step_aux α 0 1 u l).1

private theorem gapMean_odd_step_lower (α : ℝ) (j : ℕ) {a b : ℝ}
    (h : ∀ u l : ℝ, a*(u-l)-b ≤ gapMean α j j u l) (u l : ℝ) :
    a*gapMean α 1 1 u l-b/2 ≤ gapMean α (j+1) (j+1) u l := by
  let G (x : UnitAddCircle) := oddGate 1 x * (phaseOffset α x u-phaseOffset α x l)
  have hG : Integrable G := oddWidth_integrable α u l
  have hI : Integrable (fun x : UnitAddCircle =>
      a*G x-b*oddGate 1 x) := (hG.const_mul a).sub (integrable_oddGate.const_mul b)
  have hR := (gapMean_step_aux α j (j+1) u l).1
  have hF : oddGate (j+1) = oddGate 1 := by funext x; simp [oddGate]
  rw [gapMean_succ α j (j+1) u l]
  calc
    _ = ∫ x : UnitAddCircle, a*G x-b*oddGate 1 x := by
      rw [integral_sub (hG.const_mul a) (integrable_oddGate.const_mul b),
        integral_const_mul, integral_const_mul, integral_oddGate, gapMean_succ α 0 1]
      simp [G, gapMean_zero]
      ring
    _ ≤ _ := by
      apply integral_mono hI hR
      intro x
      rw [hF, Nat.succ_sub_one]
      calc
        _ = oddGate 1 x*(a*(phaseOffset α x u-phaseOffset α x l)-b) := by dsimp [G]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h _ _) (oddGate_nonneg 1 x)

theorem gapMean_two_odd_lower (α u l : ℝ) :
    (α/2)*gapMean α 1 1 u l-1/4 ≤ gapMean α 2 2 u l := by
  have h := gapMean_odd_step_lower α 1 (gapMean_one_odd_lower α) u l
  linarith

theorem gapMean_three_odd_lower {α : ℝ} (ha : 0 ≤ α) (u l : ℝ) :
    (α^2/4)*gapMean α 1 1 u l-(α+1)/8 ≤ gapMean α 3 3 u l := by
  have h (x y : ℝ) : (α^2/4)*(x-y)-(α+1)/4 ≤ gapMean α 2 2 x y := by
    have hh := mul_le_mul_of_nonneg_left (gapMean_one_odd_lower α x y)
      (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith [gapMean_two_odd_lower α x y]
  have hh := gapMean_odd_step_lower α 2 h u l
  linarith

noncomputable def weightedMean (α : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range 4, gapMean α k k 1 0 / α^k

theorem weightedMean_lower {α : ℝ} (hlo : 8/3 ≤ α) (hhi : α < 3) :
    12429/4096 ≤ weightedMean α := by
  have hn : 0 < α := by linarith
  have h1 := gapMean_one_odd_exact (by linarith) hhi
  have h2 := div_le_div_of_nonneg_right
    (gapMean_two_odd_lower α 1 0) (by positivity : 0 ≤ α^2)
  have h3 := div_le_div_of_nonneg_right
    (gapMean_three_odd_lower hn.le 1 0) (by positivity : 0 ≤ α^3)
  have hbound : 15/4 - 7/(4*α) - 3/(8*α^2) - 1/(8*α^3) ≤ weightedMean α := by
    unfold weightedMean
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, gapMean_zero, h1, pow_zero,
      pow_one, div_one, sub_zero, zero_add] at *
    have hEq : 15/4 - 7/(4*α) - 3/(8*α^2) - 1/(8*α^3) =
        1 + 1 + (α-1)/α + ((α/2)*(α-1)-1/4)/α^2 +
        ((α^2/4)*(α-1)-(α+1)/8)/α^3 := by
      field_simp
      ring
    rw [hEq]
    linarith
  refine le_trans ?_ hbound
  have h1' : 7/(4*α) ≤ 7/(4*(8/3)) := by gcongr
  have h2' : 3/(8*α^2) ≤ 3/(8*(8/3)^2) := by gcongr
  have h3' : 1/(8*α^3) ≤ 1/(8*(8/3)^3) := by gcongr
  norm_num at h1' h2' h3' ⊢
  linarith

end A073369

end

section

open MeasureTheory Set Filter Function Topology

namespace A073369

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private theorem unitCircle_nullSingleton : NullSingletonClass (volume : Measure UnitAddCircle) := by
  constructor
  intro z
  have hm := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [zero_add] at hm
  rw [← hm, Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton z),
    Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton z))]
  have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' {z} ∩ Ioc 0 1 ⊆
      {((AddCircle.equivIoc (1 : ℝ) 0 z) : ℝ)} := by
    rintro t ⟨ht, ht'⟩
    change (t : UnitAddCircle) = z at ht
    have ht'' : t ∈ Ioc (0 : ℝ) (0+1) := by simpa using ht'
    have this := AddCircle.equivIoc_coe_eq ht''
    rw [ht] at this
    exact (congrArg Subtype.val this).symm
  exact measure_mono_null hsub (measure_singleton _)

local instance : NullSingletonClass (volume : Measure UnitAddCircle) :=
  unitCircle_nullSingleton

theorem phaseValue_injective : Injective phaseValue := by
  intro x y h
  have he : ((AddCircle.equivIco (1 : ℝ) 0 x) : ℝ) =
      ((AddCircle.equivIco (1 : ℝ) 0 y) : ℝ) := by
    unfold phaseValue at h
    linarith
  exact (AddCircle.equivIco 1 0).injective (Subtype.ext he)

theorem continuousAt_phaseValue {z : UnitAddCircle} (hz : z ≠ 0) :
    ContinuousAt phaseValue z := by
  have he := AddCircle.continuousAt_equivIco (1 : ℝ) 0
    (by simpa only [AddCircle.coe_zero] using hz)
  exact continuousAt_const.mul (continuous_subtype_val.continuousAt.comp he)

def PhaseGood (x : UnitAddCircle) : Prop :=
  x ≠ 0 ∧ phaseValue x ∉ Set.range (fun k : ℤ => (k : ℝ))

theorem measurableSet_phaseGood : MeasurableSet {x | PhaseGood x} := by
  have hZ := (Set.countable_range (fun k : ℤ => (k : ℝ))).measurableSet
  exact (measurableSet_singleton 0).compl.inter (measurable_phaseValue hZ).compl

private theorem ae_affine_phase_not_int (d s : ℝ) (hs : s ≠ 0) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      (phaseValue x+d)/s ∉ Set.range (fun k : ℤ => (k : ℝ)) := by
  have hInj : Injective (fun x : UnitAddCircle => (phaseValue x+d)/s) := by
    intro x y h
    exact phaseValue_injective (by
      have he := congrArg (fun v : ℝ => v*s) h
      simp only [div_mul_cancel₀ _ hs] at he
      linarith)
  exact ((Set.countable_range _).preimage hInj).ae_notMem volume

theorem ae_phaseGood :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), PhaseGood x := by
  filter_upwards [(volume : Measure UnitAddCircle).ae_ne 0,
    ae_affine_phase_not_int 0 1 one_ne_zero] with x hx hy
  exact ⟨hx, by simpa using hy⟩

private theorem ae_coordinates_good (J : ℕ) :
    ∀ᵐ z ∂(volume : Measure (PhaseVector J)), ∀ i, PhaseGood (z i) := by
  apply ae_all_iff.2
  intro i
  exact (measurePreserving_eval (fun _ : Fin J => (volume : Measure UnitAddCircle)) i).quasiMeasurePreserving.ae
    ae_phaseGood

private theorem eventually_floor_constant {x : ℝ}
    (h : x ∉ Set.range (fun k : ℤ => (k : ℝ))) :
    (Int.floor : ℝ → ℤ) =ᶠ[𝓝 x] (fun _ => ⌊x⌋) := by
  have hx : (⌊x⌋ : ℝ) < x := (Int.floor_le x).lt_of_ne (fun he => h ⟨⌊x⌋, he⟩)
  filter_upwards [Ico_mem_nhds hx (Int.lt_floor_add_one x)] with y hy
  exact Int.floor_eq_on_Ico _ _ hy

private theorem eventually_ceil_constant {x : ℝ}
    (h : x ∉ Set.range (fun k : ℤ => (k : ℝ))) :
    (Int.ceil : ℝ → ℤ) =ᶠ[𝓝 x] (fun _ => ⌈x⌉) := by
  have hx : x < (⌈x⌉ : ℝ) := (Int.le_ceil x).lt_of_ne (fun he => h ⟨⌈x⌉, he.symm⟩)
  have hl : (⌈x⌉ : ℝ)-1 < x := by linarith [Int.ceil_lt_add_one x]
  filter_upwards [Ioc_mem_nhds hl hx] with y hy
  exact Int.ceil_eq_on_Ioc _ _ hy

theorem eventually_phaseParity_constant {z : UnitAddCircle} (hz : PhaseGood z) :
    phaseParity =ᶠ[𝓝 z] (fun _ => phaseParity z) :=
  (eventually_floor_constant hz.2).comp_tendsto (continuousAt_phaseValue hz.1)

theorem continuousAt_phaseFraction {z : UnitAddCircle} (hz : PhaseGood z) :
    ContinuousAt phaseFraction z := by
  have hn : phaseValue z ≠ (⌊phaseValue z⌋ : ℝ) :=
    fun h => hz.2 ⟨⌊phaseValue z⌋, h.symm⟩
  exact (continuousAt_fract hn).comp (continuousAt_phaseValue hz.1)

private theorem continuousAt_tail {J : ℕ} (z : PhaseVector (J+1)) :
    ContinuousAt (Fin.tail : PhaseVector (J+1) → PhaseVector J) z :=
  continuousAt_pi.2 (fun i => (continuous_apply i.succ).continuousAt)

theorem continuousAt_develop_of_good (α : ℝ) (J : ℕ) (δ : ℝ) (z : PhaseVector J)
    (h : ∀ i, PhaseGood (develop α J δ z i)) :
    ContinuousAt (fun w : ℝ × PhaseVector J => develop α J w.1 w.2) (δ,z) := by
  induction J generalizing δ with
  | zero => exact continuous_snd.continuousAt
  | succ J ih =>
      let y (w : ℝ × PhaseVector (J+1)) :=
        w.2 0 + ((α*w.1/2 : ℝ) : UnitAddCircle)
      let δ' (w : ℝ × PhaseVector (J+1)) := α*w.1 - phaseFraction (y w)
      have hy : ContinuousAt y (δ,z) := by
        exact ((continuous_apply 0).continuousAt.comp continuousAt_snd).add
          ((AddCircle.continuous_mk' 1).continuousAt.comp
            ((continuousAt_const.mul continuousAt_fst).div_const 2))
      have hyGood : PhaseGood (y (δ,z)) := by simpa only [develop, Fin.cons_zero, y] using h 0
      have hδ' : ContinuousAt δ' (δ,z) :=
        (continuousAt_const.mul continuousAt_fst).sub
          ((continuousAt_phaseFraction hyGood).comp hy)
      have hTail : ContinuousAt (fun w : ℝ × PhaseVector (J+1) => Fin.tail w.2) (δ,z) := by
        change ContinuousAt ((Fin.tail : PhaseVector (J+1) → PhaseVector J) ∘ Prod.snd) (δ, z)
        exact (continuousAt_tail z).comp continuousAt_snd
      have hGoodTail (i : Fin J) :
          PhaseGood (develop α J (δ' (δ,z)) (Fin.tail z) i) := by
        simpa only [δ', y, develop, Fin.cons_succ] using h i.succ
      have hRec : ContinuousAt (fun w : ℝ × PhaseVector (J+1) =>
          develop α J (δ' w) (Fin.tail w.2)) (δ, z) :=
        ContinuousAt.comp' (f := fun w => (δ' w, Fin.tail w.2))
          (ih (δ' (δ,z)) (Fin.tail z) hGoodTail) (hδ'.prodMk hTail)
      apply continuousAt_pi.2
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [develop, Fin.cons_zero, y] using hy
      · simpa only [develop, Fin.cons_succ, Function.comp_def, δ', y] using
          (ContinuousAt.comp' (g := fun v : PhaseVector J => v j)
            (continuous_apply j).continuousAt hRec)

theorem ae_continuousAt_develop (α : ℝ) (J : ℕ) (δ : ℝ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (develop α J δ) x := by
  have hMeas : MeasurableSet {z : PhaseVector J | ∀ i, PhaseGood (z i)} := by
    rw [show {z : PhaseVector J | ∀ i, PhaseGood (z i)} =
      ⋂ i : Fin J, {z : PhaseVector J | PhaseGood (z i)} by ext z; simp]
    apply MeasurableSet.iInter
    intro i
    change MeasurableSet ((fun z : PhaseVector J => z i) ⁻¹' {x : UnitAddCircle | PhaseGood x})
    exact measurable_pi_apply i measurableSet_phaseGood
  have hmp := measurePreserving_develop α J δ
  have hGood := ae_coordinates_good J
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hMeas] at hGood
  filter_upwards [hGood] with x hx
  exact (continuousAt_develop_of_good α J δ x hx).comp (continuousAt_const.prodMk continuousAt_id)

theorem ae_continuousAt_oddPrefix (J k : ℕ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (oddPrefix J k) x := by
  have hh (x : PhaseVector J) (h : ∀ i, PhaseGood (x i)) :
      oddPrefix J k =ᶠ[𝓝 x] (fun _ => oddPrefix J k x) := by
    induction J generalizing k with
    | zero => exact Filter.Eventually.of_forall fun _ => rfl
    | succ J ih =>
        cases k with
        | zero => exact Filter.Eventually.of_forall fun _ => rfl
        | succ k =>
            have h₁ := (eventually_phaseParity_constant (h 0)).comp_tendsto
              ((continuous_apply 0).continuousAt (x := x))
            have h₂ := (ih k (Fin.tail x) (fun i => h i.succ)).comp_tendsto (continuousAt_tail x)
            filter_upwards [h₁, h₂] with y hy hy'
            simp only [Function.comp_apply] at hy hy'
            simp only [oddPrefix, hy, hy']
  exact (ae_coordinates_good J).mono fun x hx => (hh x hx).continuousAt

private theorem continuousAt_phaseOffset {α D : ℝ} {x : UnitAddCircle}
    (hx : PhaseGood x)
    (hceil : (phaseValue x+α*D)/2 ∉ Set.range (fun k : ℤ => (k : ℝ))) :
    ContinuousAt (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) (x,D) := by
  have hLeft : ContinuousAt (fun z : UnitAddCircle × ℝ => phaseValue z.1) (x, D) :=
    ContinuousAt.comp' (f := (Prod.fst : UnitAddCircle × ℝ → UnitAddCircle))
      (continuousAt_phaseValue hx.1) continuousAt_fst
  have hRight : ContinuousAt (fun z : UnitAddCircle × ℝ => α * z.2) (x, D) :=
    continuousAt_const.mul continuousAt_snd
  have hInput : ContinuousAt
      (fun z : UnitAddCircle × ℝ => (phaseValue z.1+α*z.2)/2) (x,D) :=
    (hLeft.add hRight).div_const (2 : ℝ)
  have hC := (eventually_ceil_constant hceil).comp_tendsto hInput
  have hP := (eventually_phaseParity_constant hx).comp_tendsto
    (continuousAt_fst : ContinuousAt Prod.fst (x,D))
  have hloc : (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) =ᶠ[𝓝 (x, D)]
      (fun _ => phaseOffset α x D) := by
    filter_upwards [hC, hP] with y hy hy'
    simp only [Function.comp_apply] at hy hy'
    simp only [phaseOffset, roundEven, hy, hy']
  exact hloc.continuousAt

private theorem ae_continuousAt_phaseOffset (α D : ℝ) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      ContinuousAt (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) (x,D) := by
  filter_upwards [ae_phaseGood, ae_affine_phase_not_int (α*D) 2 (by norm_num)] with x hx hy
  exact continuousAt_phaseOffset hx hy

set_option maxHeartbeats 500000 in
private theorem ae_continuousAt_finalOffset_pair (α : ℝ) (J : ℕ) (D : ℝ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)),
      ContinuousAt (fun z : PhaseVector J × ℝ => finalOffset α J z.1 z.2) (x,D) := by
  induction J generalizing D with
  | zero => exact Filter.Eventually.of_forall fun x => continuous_snd.continuousAt
  | succ J ih =>
      let F (z : PhaseVector J × ℝ) := finalOffset α J z.1 z.2
      let d (x : UnitAddCircle) := phaseOffset α x D
      have hpair : Measurable (fun x : UnitAddCircle => (x, D)) :=
        measurable_id.prodMk measurable_const
      have hd : Measurable d := by
        change Measurable ((fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) ∘
          (fun x : UnitAddCircle => (x, D)))
        exact (measurable_phaseOffset α).comp hpair
      let P (p : UnitAddCircle × PhaseVector J) : PhaseVector J × ℝ := (p.2, d p.1)
      have hds : Measurable (fun p : UnitAddCircle × PhaseVector J => d p.1) :=
        hd.comp (measurable_fst : Measurable (Prod.fst : UnitAddCircle × PhaseVector J → UnitAddCircle))
      have hP : Measurable P := measurable_snd.prodMk hds
      have hMeas : MeasurableSet {p : UnitAddCircle × PhaseVector J |
          ContinuousAt F (p.2, d p.1)} := by
        change MeasurableSet (P ⁻¹' {z | ContinuousAt F z})
        exact hP (measurableSet_of_continuousAt F)
      have hProd : ∀ᵐ p ∂((volume : Measure UnitAddCircle).prod
          (volume : Measure (PhaseVector J))), ContinuousAt F (p.2, d p.1) :=
        (Measure.ae_prod_iff_ae_ae hMeas).2 (Filter.Eventually.of_forall fun x => ih (d x))
      have hs := measurePreserving_splitPhases J
      have hTail : ∀ᵐ x ∂(volume : Measure (PhaseVector (J+1))),
          ContinuousAt F (Fin.tail x, d (x 0)) := by
        simpa only [splitPhases_apply] using hs.quasiMeasurePreserving.ae hProd
      have hHead := (measurePreserving_eval
        (fun _ : Fin (J+1) => (volume : Measure UnitAddCircle)) 0).quasiMeasurePreserving.ae
        (ae_continuousAt_phaseOffset α D)
      filter_upwards [hTail,hHead] with x ht h₀
      have hc₁ : ContinuousAt (fun z : PhaseVector (J+1) × ℝ => Fin.tail z.1) (x,D) :=
        ContinuousAt.comp' (f := Prod.fst) (continuousAt_tail x) continuousAt_fst
      have hEval : Continuous (fun v : PhaseVector (J+1) => v 0) := continuous_apply 0
      have hcHead : ContinuousAt (fun z : PhaseVector (J+1) × ℝ => z.1 0) (x, D) :=
        (hEval.comp continuous_fst).continuousAt
      have h₀' : ContinuousAt (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) (x 0, D) := h₀
      have hc₂ : ContinuousAt (fun z : PhaseVector (J+1) × ℝ => phaseOffset α (z.1 0) z.2) (x,D) :=
        ContinuousAt.comp₂ h₀' hcHead continuousAt_snd
      have ht' : ContinuousAt F (Fin.tail x, phaseOffset α (x 0) D) := ht
      have hcomp := ContinuousAt.comp₂ (f := F) ht' hc₁ hc₂
      simpa only [F, finalOffset] using hcomp

theorem ae_continuousAt_finalGap (α : ℝ) (J : ℕ) (u l : ℝ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (fun z => finalGap α J z u l) x := by
  filter_upwards [ae_continuousAt_finalOffset_pair α J u,
    ae_continuousAt_finalOffset_pair α J l] with x hu hl
  have huPair : ContinuousAt (fun z : PhaseVector J => (z, u)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hlPair : ContinuousAt (fun z : PhaseVector J => (z, l)) x :=
    continuousAt_id.prodMk continuousAt_const
  exact (ContinuousAt.comp' (f := fun z : PhaseVector J => (z, u)) hu huPair).sub
    (ContinuousAt.comp' (f := fun z : PhaseVector J => (z, l)) hl hlPair)

end A073369

end

section

open Filter Finset Function Topology
open scoped BigOperators

namespace A073369Depth

variable {p q : ℕ → ℕ} {g : ℕ → ℝ}

/-- The left and right adjoint functions remain adjoint after iteration. -/
theorem iterate_adjoint (hpq : ∀ m n, q m ≤ n ↔ m ≤ p n) (j m n : ℕ) :
    q^[j] m ≤ n ↔ m ≤ p^[j] n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', hpq, ih, Function.iterate_succ_apply]

noncomputable def width (q : ℕ → ℕ) (j m : ℕ) : ℝ :=
  ((q^[j] (m + 1) : ℕ) - q^[j] m : ℕ) / Real.exp j

/-- The contribution of complete fibers through `M` fits inside `[1,N]`. -/
theorem contribution (hpq : ∀ m n, q m ≤ n ↔ m ≤ p n)
    (hge : ∀ j m, m ≤ q^[j] m) (hg : ∀ m, 0 ≤ g m)
    {j M N : ℕ} (hM : q^[j] (M + 1) ≤ N + 1) :
    Real.exp j * (∑ m ∈ Icc 1 M, width q j m * g m) ≤
      ∑ n ∈ Icc 1 N, g (p^[j] n) := by
  classical
  have hmap : ∀ n ∈ Icc 1 N, p^[j] n ∈ Icc 0 N := by
    intro n hn
    have h := (iterate_adjoint hpq j (p^[j] n) n).mpr le_rfl
    exact mem_Icc.mpr ⟨Nat.zero_le _, (hge j _).trans (h.trans (mem_Icc.mp hn).2)⟩
  have hsub : Icc 1 M ⊆ Icc 0 N := by
    intro m hm
    have hMN : M ≤ N := by have := (hge j (M + 1)).trans hM; omega
    exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hm).2.trans hMN⟩
  rw [← sum_fiberwise_of_maps_to hmap (fun n => g (p^[j] n)), mul_sum]
  refine (sum_congr rfl ?_).le.trans (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro m hm
    have hfilter : (Icc 1 N).filter (fun n => p^[j] n = m) =
        Ico (q^[j] m) (q^[j] (m + 1)) := by
      ext n
      rw [mem_filter, mem_Ico]
      constructor
      · rintro ⟨_, hn⟩
        refine ⟨(iterate_adjoint hpq j m n).mpr hn.ge, ?_⟩
        by_contra! h
        have := (iterate_adjoint hpq j (m + 1) n).mp h
        omega
      · rintro ⟨hl, hu⟩
        have hmle := (mem_Icc.mp hm).2
        have hmono : Monotone (q^[j]) := by
          intro m₁ m₂ hm₁₂
          apply (iterate_adjoint hpq j m₁ (q^[j] m₂)).mpr
          exact hm₁₂.trans ((iterate_adjoint hpq j m₂ (q^[j] m₂)).mp le_rfl)
        have hnUpper := hu.trans_le (hmono (Nat.succ_le_succ hmle) |>.trans hM)
        have hnLower := (mem_Icc.mp hm).1.trans ((hge j m).trans hl)
        have hleft := (iterate_adjoint hpq j m n).mp hl
        have hright : ¬ m + 1 ≤ p^[j] n := fun h =>
          (not_le_of_gt hu) ((iterate_adjoint hpq j (m + 1) n).mpr h)
        exact ⟨mem_Icc.mpr ⟨hnLower, by omega⟩, by omega⟩
    have hconst : ∑ n ∈ (Icc 1 N).filter (fun n => p^[j] n = m), g (p^[j] n) =
        ∑ _n ∈ (Icc 1 N).filter (fun n => p^[j] n = m), g m := by
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    rw [hconst, hfilter, sum_const, nsmul_eq_mul, Nat.card_Ico, width]
    have he : Real.exp (j : ℝ) ≠ 0 := Real.exp_ne_zero _
    field_simp
  · intro m _ _
    exact sum_nonneg (fun _ _ => hg _)

/-- A uniform contribution per depth yields a lower bound of order `N log N`. -/
theorem eventually_lower
    (hpq : ∀ m n, q m ≤ n ↔ m ≤ p n) (hge : ∀ j m, m ≤ q^[j] m)
    (hg : ∀ m, 0 ≤ g m) (hit : ℕ → ℝ)
    (hhit : ∀ n J K, (∑ j ∈ Icc J K, g (p^[j] n)) ≤ hit n)
    {A c ρ γ β : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hγ : 0 ≤ γ) (hγβ : γ < β) (hβ : β < 1)
    (hupper : ∀ (j m : ℕ), (q^[j] m : ℝ) ≤ Real.exp j * (m + A))
    {J M₀ : ℕ} (hmean : ∀ j ≥ J, ∀ M ≥ M₀,
      c * M ≤ ∑ m ∈ Icc 1 M, width q j m * g m) :
    ∀ᶠ N : ℕ in atTop,
      (γ * ρ * c) * ((N : ℝ) * Real.log N) ≤ ∑ n ∈ Icc 1 N, hit n := by
  let L (N : ℕ) : ℝ := Real.log (N : ℝ)
  let E (N : ℕ) : ℝ := Real.exp ((1 - β) * L N)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto E atTop atTop := Real.tendsto_exp_atTop.comp
    (hL.const_mul_atTop (sub_pos.mpr hβ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hL.eventually_ge_atTop ((J + 1 : ℝ) / (β - γ)),
    hE.eventually_ge_atTop (A + M₀ + 3),
    hE.eventually_ge_atTop ((A + 2) / (1 - ρ))] with N hN hLlarge hElarge hErho
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlnn : 0 ≤ L N := Real.log_nonneg (by exact_mod_cast hN)
  let K : ℕ := ⌊β * L N⌋₊
  have hβL : 0 ≤ β * L N := mul_nonneg (hγ.trans hγβ.le) hlnn
  have hlarge : (J : ℝ) + 1 ≤ (β - γ) * L N := by
    have h := (div_le_iff₀ (sub_pos.mpr hγβ)).mp hLlarge
    linarith
  have hKfloor : β * L N < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJreal : (J : ℝ) ≤ (K : ℝ) + 1 := by nlinarith
  have hJ : J ≤ K + 1 := by exact_mod_cast hJreal
  have hcard : γ * L N ≤ ((Icc J K).card : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub hJ, Nat.cast_add, Nat.cast_one]
    linarith
  have hdepth (j : ℕ) (hj : j ∈ Icc J K) :
      ρ * c * (N : ℝ) ≤ ∑ n ∈ Icc 1 N, g (p^[j] n) := by
    have hjK := (mem_Icc.mp hj).2
    have hjlog : (j : ℝ) ≤ β * L N := (Nat.cast_le.mpr hjK).trans (Nat.floor_le hβL)
    have he : 0 < Real.exp (j : ℝ) := Real.exp_pos _
    have hEN : E N ≤ (N : ℝ) / Real.exp j := by
      apply (le_div_iff₀ he).mpr
      rw [show E N * Real.exp (j : ℝ) = Real.exp ((1 - β) * L N + j) from
        (Real.exp_add _ _).symm, ← Real.exp_log hNpos]
      apply Real.exp_le_exp.mpr
      change (1 - β) * L N + j ≤ L N
      linarith
    let Y := (N : ℝ) / Real.exp j - A
    have hY : 1 ≤ Y := by
      dsimp only [Y]
      have h := hElarge.trans hEN
      linarith [Nat.cast_nonneg (α := ℝ) M₀]
    let M : ℕ := ⌊Y⌋₊ - 1
    have hYf : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
    have hMcast : (M : ℝ) + 1 = (⌊Y⌋₊ : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_sub hYf, Nat.cast_one, sub_add_cancel]
    have hMt : Y < (M : ℝ) + 2 := by
      have h := Nat.lt_floor_add_one Y
      linarith
    have hM₀ : M₀ ≤ M := by
      have h := hElarge.trans hEN
      dsimp only [Y] at hMt
      exact_mod_cast (show (M₀ : ℝ) ≤ (M : ℝ) by linarith)
    have hqM : q^[j] (M + 1) ≤ N + 1 := by
      have h := (Nat.floor_le (show 0 ≤ Y by linarith) : (⌊Y⌋₊ : ℝ) ≤ Y)
      have hmul : Real.exp j * ((M : ℝ) + 1 + A) ≤ N := by
        have h' : (M : ℝ) + 1 + A ≤ (N : ℝ) / Real.exp j := by
          rw [hMcast]
          dsimp only [Y] at h
          linarith
        exact (le_div_iff₀' he).mp h'
      have hcast : (q^[j] (M + 1) : ℝ) ≤ N := by
        refine (hupper j (M + 1)).trans ?_
        push_cast
        exact hmul
      exact (Nat.cast_le.mp hcast).trans (Nat.le_succ _)
    have hmass : ρ * (N : ℝ) ≤ Real.exp j * M := by
      have hy : (A + 2) / (1 - ρ) ≤ (N : ℝ) / Real.exp j := hErho.trans hEN
      have h' := (div_le_iff₀ (sub_pos.mpr hρ₁)).mp hy
      have hm : ρ * ((N : ℝ) / Real.exp j) ≤ (M : ℝ) := by
        dsimp only [Y] at hMt
        linarith
      apply (div_le_iff₀' he).mp
      rwa [mul_div_assoc]
    calc
      ρ * c * (N : ℝ) = c * (ρ * (N : ℝ)) := by ring
      _ ≤ c * (Real.exp j * (M : ℝ)) := mul_le_mul_of_nonneg_left hmass hc
      _ = Real.exp j * (c * (M : ℝ)) := by ring
      _ ≤ Real.exp j * ∑ m ∈ Icc 1 M, width q j m * g m :=
        mul_le_mul_of_nonneg_left (hmean j (mem_Icc.mp hj).1 M hM₀) he.le
      _ ≤ _ := contribution hpq hge hg hqM
  calc
    (γ * ρ * c) * ((N : ℝ) * Real.log N) = (γ * L N) * (ρ * c * (N : ℝ)) := by
      dsimp only [L]
      ring
    _ ≤ ((Icc J K).card : ℝ) * (ρ * c * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _j ∈ Icc J K, ρ * c * (N : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ Icc J K, ∑ n ∈ Icc 1 N, g (p^[j] n) := sum_le_sum hdepth
    _ = ∑ n ∈ Icc 1 N, ∑ j ∈ Icc J K, g (p^[j] n) := sum_comm
    _ ≤ ∑ n ∈ Icc 1 N, hit n := sum_le_sum (fun n _ => hhit n J K)


/-- Rounding errors in deeper iterates change each normalized fiber width by a uniformly
small amount. -/
theorem width_close (hqmono : Monotone q) {A : ℝ}
    (hlo : ∀ (j m : ℕ), (m : ℝ) ≤ (q^[j] m : ℝ) / Real.exp j)
    (hhi : ∀ (j m : ℕ), (q^[j] m : ℝ) / Real.exp j ≤ m + A)
    {J j : ℕ} (hj : J ≤ j) (m : ℕ) :
    |width q j m - width q J m| ≤ A / Real.exp J := by
  have hdecomp (m' : ℕ) : (q^[j] m' : ℝ) / Real.exp j =
      ((q^[j - J] (q^[J] m') : ℝ) / Real.exp (j - J : ℕ)) / Real.exp J := by
    rw [div_div]
    have he : Real.exp (j - J : ℕ) * Real.exp J = Real.exp (j : ℝ) := by
      rw [← Real.exp_add, ← Nat.cast_add, Nat.sub_add_cancel hj]
    rw [he]
    congr 2
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  have hz (m' : ℕ) : 0 ≤ (q^[j] m' : ℝ) / Real.exp j - (q^[J] m' : ℝ) / Real.exp J ∧
      (q^[j] m' : ℝ) / Real.exp j - (q^[J] m' : ℝ) / Real.exp J ≤ A / Real.exp J := by
    rw [hdecomp, ← sub_div]
    exact ⟨div_nonneg (sub_nonneg.mpr (hlo (j-J) _)) (Real.exp_pos _).le,
      div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (hhi (j-J) _)) (Real.exp_pos _).le⟩
  have hc (k : ℕ) : width q k m = (q^[k] (m + 1) : ℝ) / Real.exp k -
      (q^[k] m : ℝ) / Real.exp k := by
    rw [width, Nat.cast_sub ((hqmono.iterate k) (Nat.le_succ _)), sub_div]
  rw [hc j, hc J, abs_le]
  constructor <;> linarith [(hz m).1, (hz m).2, (hz (m+1)).1, (hz (m+1)).2]

/-- Pointwise convergence of each fixed-depth mean, combined with uniform width control,
is sufficient for the lower bound on a growing range of depths. -/
theorem uniform_mean (hqmono : Monotone q) {A G c limit : ℝ}
    (hg : ∀ m, 0 ≤ g m) (hgG : ∀ m, g m ≤ G)
    (hlo : ∀ (j m : ℕ), (m : ℝ) ≤ (q^[j] m : ℝ) / Real.exp j)
    (hhi : ∀ (j m : ℕ), (q^[j] m : ℝ) / Real.exp j ≤ m + A) {J₀ : ℕ} (hclimit : c < limit)
    (hlimit : ∀ j ≥ J₀, Tendsto
      (fun M : ℕ => (∑ m ∈ Icc 1 M, width q j m * g m) / M) atTop (𝓝 limit)) :
    ∃ J M₀ : ℕ, ∀ j ≥ J, ∀ M ≥ M₀,
      c * M ≤ ∑ m ∈ Icc 1 M, width q j m * g m := by
  let δ := (limit - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hnear : Tendsto (fun j : ℕ => G * A / Real.exp j) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hnear.eventually_lt_const hδ |>.and (eventually_ge_atTop J₀))
  have hJ₀ := (hJ J le_rfl).2
  have hround : G * A / Real.exp J ≤ δ := (hJ J le_rfl).1.le
  have hclose (j : ℕ) (hj : J ≤ j) (m : ℕ) :
      width q J m * g m ≤ width q j m * g m + δ := by
    have hw := (abs_le.mp (width_close hqmono hlo hhi hj m)).1
    have hA : 0 ≤ A := by simpa using (hlo 0 0).trans (hhi 0 0)
    calc
      width q J m * g m ≤ (width q j m + A / Real.exp J) * g m := by
        apply mul_le_mul_of_nonneg_right _ (hg m)
        linarith
      _ = width q j m * g m + g m * A / Real.exp J := by ring
      _ ≤ width q j m * g m + G * A / Real.exp J := by
        gcongr
        exact hgG m
      _ ≤ _ := add_le_add_right hround _
  have hmid : c + δ < limit := by dsimp only [δ]; linarith
  have havg := (hlimit J hJ₀).eventually_const_lt hmid
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (havg.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨J, M₀, fun j hj M hM => ?_⟩
  obtain ⟨hMmean, hMpos⟩ := hM₀ M hM
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hmean := (lt_div_iff₀ hMp).mp hMmean
  have hs := sum_le_sum (s := Icc 1 M) (fun m _ => hclose j hj m)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
  linarith


/-- Iterating a map with affine bounds keeps its normalized value in a fixed interval. -/
theorem iterate_growth (hlo : ∀ m : ℕ, Real.exp 1 * m ≤ (q m : ℝ))
    (hhi : ∀ m : ℕ, (q m : ℝ) ≤ Real.exp 1 * m + 2) :
    ∀ j m : ℕ, (m : ℝ) ≤ (q^[j] m : ℝ) / Real.exp j ∧
      (q^[j] m : ℝ) / Real.exp j ≤ m + 2 / (Real.exp 1 - 1) := by
  let A : ℝ := 2 / (Real.exp 1 - 1)
  have hE : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr one_pos
  have hA : 0 ≤ A := div_nonneg (by norm_num) (sub_nonneg.mpr hE.le)
  have hAE : 2 + A = Real.exp 1 * A := by
    have h := (eq_div_iff (ne_of_gt (sub_pos.mpr hE))).mp (rfl : A = 2 / (Real.exp 1 - 1))
    linarith
  have aux (j m : ℕ) : Real.exp j * m ≤ (q^[j] m : ℝ) ∧
      (q^[j] m : ℝ) + A ≤ Real.exp j * ((m : ℝ) + A) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, Real.exp_add]
      constructor
      · calc
          (Real.exp j * Real.exp 1) * m = Real.exp 1 * (Real.exp j * m) := by ring
          _ ≤ Real.exp 1 * (q^[j] m : ℝ) := mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos _).le
          _ ≤ _ := hlo _
      · calc
          (q (q^[j] m) : ℝ) + A ≤ Real.exp 1 * (q^[j] m : ℝ) + 2 + A :=
            add_le_add_left (hhi _) _
          _ = Real.exp 1 * ((q^[j] m : ℝ) + A) := by rw [add_assoc, hAE]; ring
          _ ≤ Real.exp 1 * (Real.exp j * ((m : ℝ) + A)) := mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
          _ = _ := by ring
  intro j m
  have hj : 0 < Real.exp (j : ℝ) := Real.exp_pos _
  refine ⟨(le_div_iff₀' hj).mpr (aux j m).1, (div_le_iff₀' hj).mpr ?_⟩
  exact (le_add_of_nonneg_right hA).trans (aux j m).2

/-- A lower bound on the normalized sum rules out any smaller asymptotic constant. -/
theorem contradict_asymptotic (hit : ℕ → ℝ) {C D : ℝ} (hC : 0 < C) (hCD : C < D)
    (hlower : ∀ᶠ N : ℕ in atTop, D * ((N : ℝ) * Real.log N) ≤ ∑ n ∈ Icc 1 N, hit n) :
    ¬ Asymptotics.IsEquivalent atTop (fun N : ℕ => ∑ n ∈ Icc 1 N, hit n)
      (fun N : ℕ => C * ((N : ℝ) * Real.log N)) := by
  intro hequiv
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) * Real.log N := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact mul_pos (by linarith) (Real.log_pos hn')
  have hne : ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) * Real.log N) ≠ 0 := by
    filter_upwards [hpos] with n hn using (mul_pos hC hn).ne'
  have hone : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, hit n) /
      (C * ((N : ℝ) * Real.log N))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hequiv
  have hratio : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, hit n) / ((N : ℝ) * Real.log N)) atTop (𝓝 C) := by
    have hl : Tendsto (fun N : ℕ => ((∑ n ∈ Icc 1 N, hit n) /
        (C * ((N : ℝ) * Real.log N))) * C) atTop (𝓝 C) := by simpa only [one_mul] using hone.mul_const C
    refine hl.congr' ?_
    filter_upwards [hpos] with n hn
    field_simp [hC.ne', hn.ne']
  have he := (hratio.eventually_lt_const hCD).and (hlower.and hpos)
  obtain ⟨n, hn, hn', hnpos⟩ := he.exists
  exact (not_lt_of_ge ((le_div_iff₀ hnpos).mpr hn')) hn

/-- The fixed-depth averages needed for A073369 suffice to refute a constant below three. -/
theorem no_constant_under_three (hpq : ∀ m n, q m ≤ n ↔ m ≤ p n)
    (hqlo : ∀ m : ℕ, Real.exp 1 * m ≤ (q m : ℝ))
    (hqhi : ∀ m : ℕ, (q m : ℝ) ≤ Real.exp 1 * m + 2)
    (hg : ∀ m, 0 ≤ g m) (hg₉ : ∀ m, g m ≤ 9) (hit : ℕ → ℝ)
    (hhit : ∀ n J K, (∑ j ∈ Icc J K, g (p^[j] n)) ≤ hit n)
    {limit C : ℝ} (hlimit_lb : 12429 / 4096 ≤ limit) (hC : 0 < C) (hC₃ : C < 3)
    (hlimit : ∀ j ≥ (3 : ℕ), Tendsto
      (fun M : ℕ => (∑ m ∈ Icc 1 M, width q j m * g m) / M) atTop (𝓝 limit)) :
    ¬ Asymptotics.IsEquivalent atTop (fun N : ℕ => ∑ n ∈ Icc 1 N, hit n)
      (fun N : ℕ => C * (N : ℝ) * Real.log N) := by
  have hmono : Monotone q := by
    intro m₁ m₂ hm
    apply (hpq m₁ (q m₂)).mpr
    exact hm.trans ((hpq m₂ (q m₂)).mp le_rfl)
  have hlo (j m : ℕ) := (iterate_growth hqlo hqhi j m).1
  have hhi (j m : ℕ) := (iterate_growth hqlo hqhi j m).2
  have hge (j m : ℕ) : m ≤ q^[j] m := by
    have he : 1 ≤ Real.exp (j : ℝ) := Real.one_le_exp_iff.mpr (by positivity)
    have h := (le_div_iff₀' (Real.exp_pos (j : ℝ))).mp (hlo j m)
    exact_mod_cast (show (m : ℝ) ≤ (q^[j] m : ℝ) by
      calc
        (m : ℝ) = 1 * (m : ℝ) := by simp
        _ ≤ Real.exp j * (m : ℝ) := mul_le_mul_of_nonneg_right he (by positivity)
        _ ≤ _ := h)
  have hupper (j m : ℕ) : (q^[j] m : ℝ) ≤ Real.exp j * ((m : ℝ) + 2 / (Real.exp 1 - 1)) :=
    (div_le_iff₀' (Real.exp_pos _)).mp (hhi j m)
  have hc : (303 / 100 : ℝ) < limit := by linarith
  obtain ⟨J, M₀, havg⟩ := uniform_mean hmono hg hg₉ hlo hhi hc hlimit
  have hsum := eventually_lower hpq hge hg hit hhit
    (c := 303 / 100) (ρ := 997 / 1000) (γ := 997 / 1000) (β := 999 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hupper havg
  have hCD : C < (997 / 1000) * (997 / 1000) * (303 / 100) :=
    hC₃.trans (by norm_num)
  simpa only [mul_assoc] using contradict_asymptotic hit hC hCD hsum

end A073369Depth

end

section

open Filter Finset Polynomial Topology
open scoped BigOperators

namespace A073369Exp

/-- The Hermite approximation rules out an integer linear relation among integer
exponentials whenever its constant term is nonzero. -/
private theorem exp_relation_nonzero_constant (d : ℕ) (a : ℕ → ℤ) (ha : a 0 ≠ 0) :
    (a 0 : ℂ) + ∑ i ∈ range d, (a (i + 1) : ℂ) * Complex.exp (i + 1) ≠ 0 := by
  intro hrelation
  let f : ℤ[X] := ∏ i ∈ range d, (X - C ((i : ℤ) + 1))
  have hf : f.eval 0 ≠ 0 := by
    dsimp only [f]
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro i _
    simp only [eval_sub, eval_X, eval_C]
    omega
  have hroot (i : ℕ) (hi : i ∈ range d) : (i + 1 : ℂ) ∈ f.aroots ℂ := by
    apply mem_aroots.mpr
    refine ⟨fun h => hf (by simp [h]), ?_⟩
    dsimp only [f]
    rw [map_prod]
    apply Finset.prod_eq_zero hi
    simp
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  let B : ℝ := ∑ i ∈ range d, ‖(a (i + 1) : ℂ)‖
  have ht : Tendsto (fun p : ℕ => B * (c ^ p / ((p - 1).factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_div_assoc] using FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop B c 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (zero_lt_one' ℝ))
  obtain ⟨p, hpLarge, hp⟩ := Nat.exists_infinite_primes (max N (max (f.eval 0).natAbs (a 0).natAbs + 1))
  have hpN : N ≤ p := le_trans (le_max_left _ _) hpLarge
  have hfp : (f.eval 0).natAbs < p := by omega
  have hap : (a 0).natAbs < p := by omega
  obtain ⟨n, hn, gp, _, happrox⟩ := hc p hfp hp
  let v (i : ℕ) := gp.eval ((i : ℤ) + 1)
  have hv (i : ℕ) : aeval (i + 1 : ℂ) gp = (v i : ℂ) := by
    simpa [v, map_add] using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) ((i : ℤ) + 1) gp
  have happrox' (i : ℕ) (hi : i ∈ range d) :
      ‖(n : ℂ) * Complex.exp (i + 1) - (p : ℂ) * (v i : ℂ)‖ ≤
        c ^ p / ((p - 1).factorial : ℝ) := by
    simpa only [zsmul_eq_mul, nsmul_eq_mul, hv] using happrox (hroot i hi)
  let z : ℤ := n * a 0 + p * ∑ i ∈ range d, a (i + 1) * v i
  have hz : z ≠ 0 := by
    intro hzero
    have hdiv : (p : ℤ) ∣ n * a 0 + (p : ℤ) * ∑ i ∈ range d, a (i + 1) * v i := by
      change (p : ℤ) ∣ z
      rw [hzero]
      exact dvd_zero _
    have hdiv' : (p : ℤ) ∣ n * a 0 := by
      exact (dvd_add_left (dvd_mul_right _ _)).mp hdiv
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdiv' with h | h
    · exact hn h
    · have h' : p ∣ (a 0).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
      exact (not_le_of_gt hap) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h')
  have hzmag : 1 ≤ ‖(z : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (Int.natAbs_pos.mpr hz : 1 ≤ z.natAbs)
  have hzeq : (z : ℂ) =
      -(∑ i ∈ range d, (a (i + 1) : ℂ) * ((n : ℂ) * Complex.exp (i + 1) - p * (v i : ℂ))) := by
    have hsum : (∑ i ∈ range d, (a (i + 1) : ℂ) * Complex.exp (i + 1)) = -(a 0 : ℂ) :=
      eq_neg_of_add_eq_zero_right hrelation
    dsimp only [z]
    push_cast
    simp only [mul_sub, sum_sub_distrib]
    have h₁ : (∑ i ∈ range d, (a (i + 1) : ℂ) * ((n : ℂ) * Complex.exp (i + 1))) =
        n * ∑ i ∈ range d, (a (i + 1) : ℂ) * Complex.exp (i + 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    have h₂ : (∑ i ∈ range d, (a (i + 1) : ℂ) * ((p : ℂ) * (v i : ℂ))) =
        p * ∑ i ∈ range d, (a (i + 1) : ℂ) * (v i : ℂ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [h₁, h₂, hsum]
    ring
  have hbound : ‖(z : ℂ)‖ ≤ B * (c ^ p / ((p - 1).factorial : ℝ)) := by
    rw [hzeq, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [B]
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (happrox' i hi) (norm_nonneg _)
  exact (not_lt_of_ge (hzmag.trans hbound)) (hN p hpN)

/-- Integer linear independence of the exponentials at distinct nonnegative integers. -/
theorem exp_range_independent (d : ℕ) (a : ℕ → ℤ)
    (h : (∑ i ∈ range (d + 1), (a i : ℂ) * Complex.exp i) = 0) :
    ∀ i < d + 1, a i = 0 := by
  induction d generalizing a with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using h
  | succ d ih =>
    rw [sum_range_succ'] at h
    simp only [Nat.cast_zero, Complex.exp_zero, mul_one, Nat.cast_succ] at h
    have ha : a 0 = 0 := by
      by_contra hz
      exact (exp_relation_nonzero_constant (d + 1) a hz) (by simpa only [add_comm] using h)
    have hshift : (∑ i ∈ range (d + 1), (a (i + 1) : ℂ) * Complex.exp i) = 0 := by
      rw [ha, Int.cast_zero, add_zero] at h
      simp_rw [Complex.exp_add, ← mul_assoc] at h
      rw [← sum_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
    intro i hi
    cases i with
    | zero => exact ha
    | succ i => exact ih (fun k => a (k + 1)) hshift i (by omega)


/-- A nontrivial integer combination of `exp 1, ..., exp d` cannot be an integer. -/
theorem exp_combination_not_integer {d : ℕ} (h : Fin d → ℤ) (hne : h ≠ 0) (z : ℤ) :
    ∑ i : Fin d, (h i : ℝ) * Real.exp ((i.val : ℝ) + 1) ≠ (z : ℝ) := by
  intro hz
  let a (i : ℕ) : ℤ := if i = 0 then -z
    else if hi : i - 1 < d then h ⟨i - 1, hi⟩ else 0
  have ha (i : Fin d) : a (i.val + 1) = h i := by simp [a]
  have hreal : ∑ i : Fin d, (a (i.val + 1) : ℝ) * Real.exp ((i.val : ℝ) + 1) = (z : ℝ) := by
    simpa only [ha] using hz
  have hrealRange := (Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (a (i + 1) : ℝ) * Real.exp ((i : ℝ) + 1)) d).symm.trans hreal
  have hcomplex := congrArg Complex.ofReal hrealRange
  push_cast at hcomplex
  have hcomplex' : (∑ i ∈ range (d + 1), (a i : ℂ) * Complex.exp i) = 0 := by
    rw [sum_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, Complex.exp_zero, mul_one]
    rw [hcomplex]
    simp [a]
  apply hne
  funext i
  rw [← ha]
  exact exp_range_independent d a hcomplex' (i.val + 1) (by omega)

end A073369Exp

end

section

open scoped BigOperators ENNReal Real
open Filter Finset MeasureTheory Topology UnitAddTorus

namespace A073369Weyl

noncomputable section

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  infer_instance

variable {d : Type*} [Fintype d]

private theorem char_add (h : d → ℤ) (x y : UnitAddTorus d) :
    mFourier h (x + y) = mFourier h x * mFourier h y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, prod_mul_distrib]

private theorem char_zero (h : d → ℤ) : mFourier h (0 : UnitAddTorus d) = 1 := by
  simp [mFourier]

private theorem char_nsmul (h : d → ℤ) (x : UnitAddTorus d) (n : ℕ) :
    mFourier h (n • x) = mFourier h x ^ n := by
  induction n with
  | zero => simp [char_zero]
  | succ n ih => rw [succ_nsmul, char_add, ih, pow_succ]

private theorem char_norm (h : d → ℤ) (x : UnitAddTorus d) : ‖mFourier h x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

private theorem integral_char_eq_zero {h : d → ℤ} {a : UnitAddTorus d} (ha : mFourier h a ≠ 1) :
    ∫ x, mFourier h x = 0 := by
  have hshift := integral_add_left_eq_self a (μ := (volume : Measure (UnitAddTorus d)))
    (f := fun x => mFourier h x)
  simp_rw [char_add] at hshift
  rw [integral_const_mul] at hshift
  have heq : (mFourier h a - 1) * (∫ x, mFourier h x) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr ha)

noncomputable def orbit (a b : UnitAddTorus d) (n : ℕ) : UnitAddTorus d := b + n • a

noncomputable def orbitMean (a b : UnitAddTorus d) (f : C(UnitAddTorus d, ℂ)) (N : ℕ) : ℂ :=
  (∑ n ∈ range N, f (orbit a b n)) / (N : ℂ)

private theorem orbitMean_char {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d) (h : d → ℤ) :
    Tendsto (orbitMean a b (mFourier h)) atTop (𝓝 (∫ x, mFourier h x)) := by
  by_cases hz : h = 0
  · subst h
    simp only [mFourier_zero, ContinuousMap.one_apply, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [orbitMean, hne]
  · let r := mFourier h a
    have hr : r ≠ 1 := ha h hz
    rw [integral_char_eq_zero hr]
    have hformula (N : ℕ) : orbitMean a b (mFourier h) N =
        (mFourier h b * ((r ^ N - 1) / (r - 1))) / N := by
      simp only [orbitMean, orbit, char_add, char_nsmul, ← mul_sum, geom_sum_eq hr, r]
    have hbound (N : ℕ) : ‖orbitMean a b (mFourier h) N‖ ≤ (2 / ‖r - 1‖) / (N : ℝ) := by
      rw [hformula, norm_div, norm_mul, char_norm, one_mul, norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
      have h := norm_sub_le (r ^ N) 1
      simpa [norm_pow, r, char_norm, one_add_one_eq_two] using h
    exact squeeze_zero_norm hbound (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

omit [Fintype d] in
private theorem norm_orbitMean_le (a b : UnitAddTorus d) (f : C(UnitAddTorus d, ℂ)) (N : ℕ) :
    ‖orbitMean a b f N‖ ≤ ‖f‖ := by
  by_cases hN : N = 0
  · simp [hN, orbitMean]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  rw [orbitMean, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  calc
    ‖∑ i ∈ range N, f (orbit a b i)‖ ≤ ∑ i ∈ range N, ‖f (orbit a b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range N, ‖f‖ := sum_le_sum (fun i _ => f.norm_coe_le_norm _)
    _ = ‖f‖ * N := by simp [nsmul_eq_mul, mul_comm]

omit [Fintype d] in
private theorem mean_sub (a b : UnitAddTorus d) (f k : C(UnitAddTorus d, ℂ)) (N : ℕ) :
    orbitMean a b (f - k) N = orbitMean a b f N - orbitMean a b k N := by
  simp [orbitMean, sum_sub_distrib, sub_div]

/-- A rotation with no trivial nonzero character is equidistributed for continuous functions. -/
theorem continuous_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    (f : C(UnitAddTorus d, ℂ)) :
    Tendsto (orbitMean a b f) atTop (𝓝 (∫ x, f x)) := by
  let s := Submodule.span ℂ (Set.range (mFourier (d := d)))
  have hspan (k : C(UnitAddTorus d, ℂ)) (hk : k ∈ s) :
      Tendsto (orbitMean a b k) atTop (𝓝 (∫ x, k x)) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hk
    · rintro _ ⟨n, rfl⟩
      exact orbitMean_char ha b n
    · have hzero : orbitMean a b (0 : C(UnitAddTorus d, ℂ)) = fun _ => 0 := by
        funext N
        simp [orbitMean]
      simpa only [ContinuousMap.zero_apply, integral_zero, hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · intro f₁ f₂ _ _ h₁ h₂
      have heq : (∫ x, (f₁ + f₂) x) = (∫ x, f₁ x) + (∫ x, f₂ x) :=
        integral_add (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hadd : orbitMean a b (f₁ + f₂) = fun N => orbitMean a b f₁ N + orbitMean a b f₂ N := by
        funext N
        simp [orbitMean, sum_add_distrib, add_div]
      rw [hadd, heq]
      exact h₁.add h₂
    · intro c k _ h
      have hmul : orbitMean a b (c • k) = fun N => c * orbitMean a b k N := by
        funext N
        simp only [orbitMean, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]
      rw [hmul]
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using h.const_mul c
  have hclose : f ∈ closure (s : Set C(UnitAddTorus d, ℂ)) := by
    change f ∈ s.topologicalClosure
    rw [show s.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk, hfk⟩ := Metric.mem_closure_iff.mp hclose (ε / 3) (by positivity)
  have hd : ‖f - k‖ < ε / 3 := by simpa [dist_eq_norm] using hfk
  have hint : ‖(∫ x, f x) - (∫ x, k x)‖ ≤ ‖f - k‖ := by
    rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
      (f := fun x => f x - k x) (Filter.Eventually.of_forall (fun x => (f - k).norm_coe_le_norm x))
  filter_upwards [Metric.tendsto_nhds.mp (hspan k hk) (ε / 3) (by positivity)] with N hN
  have hmid : ‖orbitMean a b k N - (∫ x, k x)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN
  have hleft : ‖orbitMean a b f N - orbitMean a b k N‖ ≤ ‖f - k‖ := by
    rw [← mean_sub]
    exact norm_orbitMean_le _ _ _ _
  rw [dist_eq_norm]
  calc
    ‖orbitMean a b f N - (∫ x, f x)‖ ≤
        ‖orbitMean a b f N - orbitMean a b k N‖ +
        ‖orbitMean a b k N - (∫ x, k x)‖ + ‖(∫ x, f x) - (∫ x, k x)‖ := by
      have h := dist_triangle4 (orbitMean a b f N) (orbitMean a b k N) (∫ x, k x) (∫ x, f x)
      rw [dist_comm (∫ x, k x) (∫ x, f x)] at h
      simpa only [dist_eq_norm] using h
    _ < ε := by linarith


/-- The uniform distribution on the first `N+1` points of an orbit. -/
def empirical (a b : UnitAddTorus d) (N : ℕ) : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ n ∈ range (N + 1), Measure.dirac (orbit a b n), ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp [ENNReal.inv_mul_cancel]
  ⟩⟩

private theorem integral_empirical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : UnitAddTorus d) (N : ℕ) (f : UnitAddTorus d → E) :
    ∫ x, f x ∂(empirical a b N : Measure (UnitAddTorus d)) =
      ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ n ∈ range (N + 1), f (orbit a b n) := by
  change (∫ x, f x ∂(((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ n ∈ range (N + 1),
    Measure.dirac (orbit a b n))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  exact sum_congr rfl (fun i _ => integral_dirac f (orbit a b i))

/-- The limiting measure of a nonresonant orbit is Haar probability measure. -/
theorem empirical_tendsto {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d) :
    Tendsto (empirical a b) atTop
      (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus d))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have hm := (continuous_mean ha b f.toContinuousMap).comp (tendsto_add_atTop_nat 1)
  have heq (N : ℕ) : (∫ x, f x ∂(empirical a b N : Measure (UnitAddTorus d))) =
      orbitMean a b f.toContinuousMap (N + 1) := by
    rw [integral_empirical]
    simp [orbitMean, Complex.real_smul, div_eq_inv_mul]
  change Tendsto (fun N : ℕ => ∫ x, f x ∂(empirical a b N : Measure _)) atTop
    (𝓝 (∫ x, f.toContinuousMap x))
  simpa only [Function.comp_def, ← heq] using hm

/-- Ordinary means converge for an indicator whose boundary has Haar measure zero. -/
theorem indicator_mean {a : UnitAddTorus d} (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1)
    (b : UnitAddTorus d) {S : Set (UnitAddTorus d)} (hS : MeasurableSet S)
    (hboundary : volume (frontier S) = 0) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), S.indicator (fun _ => (1 : ℝ)) (orbit a b n)) /
      ((N + 1 : ℕ) : ℝ)) atTop (𝓝 (volume.real S)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (empirical_tendsto ha b) hboundary
  have hlim := (ENNReal.continuousAt_toReal (measure_ne_top (volume : Measure (UnitAddTorus d)) S)).tendsto.comp ht
  have hmean (N : ℕ) : ((empirical a b N : Measure (UnitAddTorus d)) S).toReal =
      (∑ n ∈ range (N + 1), S.indicator (fun _ => (1 : ℝ)) (orbit a b n)) / ((N + 1 : ℕ) : ℝ) := by
    have h := integral_empirical a b N (S.indicator (fun _ => (1 : ℝ)))
    change (∫ x, S.indicator (1 : UnitAddTorus d → ℝ) x ∂(empirical a b N : Measure _)) = _ at h
    rw [integral_indicator_one hS] at h
    simpa [measureReal_def, smul_eq_mul, div_eq_inv_mul] using h
  simpa only [Function.comp_def, hmean, measureReal_def] using hlim


/-- The indicator version also applies to any finite linear combination of continuity sets. -/
theorem finite_indicator_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    {ι : Type*} (s : Finset ι) (S : ι → Set (UnitAddTorus d)) (c : ι → ℝ)
    (hS : ∀ i ∈ s, MeasurableSet (S i)) (hboundary : ∀ i ∈ s, volume (frontier (S i)) = 0)
    {f : UnitAddTorus d → ℝ} (hf : ∀ x, f x = ∑ i ∈ s, c i * (S i).indicator (fun _ => 1) x) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x)) := by
  have hl := tendsto_finsetSum s (fun i hi =>
    (indicator_mean ha b (hS i hi) (hboundary i hi)).const_mul (c i))
  have hintegral : (∫ x, f x) = ∑ i ∈ s, c i * volume.real (S i) := by
    simp_rw [hf]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i hi
      rw [integral_const_mul]
      congr 1
      exact integral_indicator_one (hS i hi)
    · intro i hi
      apply Integrable.const_mul
      exact (integrable_const 1).indicator (hS i hi)
  rw [hintegral]
  refine hl.congr ?_
  intro N
  change (∑ i ∈ s, c i * ((∑ n ∈ range (N + 1), (S i).indicator (fun _ => (1 : ℝ))
      (orbit a b n)) / ((N + 1 : ℕ) : ℝ))) =
      (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ)
  rw [show (∑ n ∈ range (N + 1), f (orbit a b n)) =
      ∑ n ∈ range (N + 1), ∑ i ∈ s, c i * (S i).indicator (fun _ => (1 : ℝ)) (orbit a b n) from
    sum_congr rfl (fun n _ => hf _), sum_comm, sum_div]
  exact sum_congr rfl (fun i _ => by rw [← mul_div_assoc, mul_sum])

/-- A measurable finite-range function may be averaged if its level sets have null frontiers. -/
theorem finite_range_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    (s : Finset ℝ) {f : UnitAddTorus d → ℝ} (hf : Measurable f) (hrange : ∀ x, f x ∈ s)
    (hboundary : ∀ c ∈ s, volume (frontier {x | f x = c}) = 0) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x)) := by
  classical
  refine finite_indicator_mean ha b s (fun c => {x | f x = c}) id
    (fun c _ => measurableSet_eq_fun hf measurable_const) hboundary ?_
  intro x
  rw [sum_eq_single (f x)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · exact fun hx => (hx (hrange x)).elim


/-- For a finite-range function, almost-everywhere continuity implies that every level set
has a null frontier. -/
theorem finite_range_ae_continuous_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    (s : Finset ℝ) {f : UnitAddTorus d → ℝ} (hf : Measurable f) (hrange : ∀ x, f x ∈ s)
    (hcontinuous : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), ContinuousAt f x) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x)) := by
  classical
  apply finite_range_mean ha b s hf hrange
  intro c _
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hcontinuous] with x hx
  have hopen := (s.erase (f x)).isClosed.isOpen_compl
  have hnear : ((s.erase (f x) : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 (f x) :=
    hopen.mem_nhds (by simp)
  have hEq : ∀ᶠ y in 𝓝 x, f y = f x := by
    filter_upwards [hx.eventually hnear] with y hy
    by_contra hne
    exact hy (mem_erase.mpr ⟨hne, hrange y⟩)
  let U : Set (UnitAddTorus d) := {y | f y = c}
  change x ∉ frontier U
  by_cases hc : f x = c
  · have hmem : x ∈ interior U := mem_interior_iff_mem_nhds.mpr
      (hEq.mono (fun y hy => hy.trans hc))
    exact fun h => h.2 hmem
  · rw [← frontier_compl U]
    have hmem : x ∈ interior Uᶜ := mem_interior_iff_mem_nhds.mpr
      (hEq.mono (fun y hy hy' => hc (hy.symm.trans hy')))
    exact fun h => h.2 hmem

/-- The rotation for the powers of `exp 1` is nonresonant. -/
def expRotation (k : ℕ) : UnitAddTorus (Fin k) :=
  fun i => (Real.exp ((i.val : ℝ) + 1) : UnitAddCircle)

theorem expRotation_nonresonant {k : ℕ} (h : Fin k → ℤ) (hne : h ≠ 0) :
    mFourier h (expRotation k) ≠ 1 := by
  let s : ℝ := ∑ i : Fin k, (h i : ℝ) * Real.exp ((i.val : ℝ) + 1)
  have hchar : mFourier h (expRotation k) = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * s) := by
    simp only [mFourier, ContinuousMap.coe_mk, expRotation, fourier_coe_apply, Complex.ofReal_one,
      div_one, ← Complex.exp_sum]
    congr 1
    rw [show (s : ℂ) = ∑ i : Fin k, (h i : ℂ) * (Real.exp ((i.val : ℝ) + 1) : ℂ) by
      dsimp only [s]
      push_cast
      rfl, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  intro heq
  rw [hchar] at heq
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp heq
  have hfactor : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hs : (s : ℂ) = (z : ℂ) := by
    rw [mul_comm (z : ℂ)] at hz
    exact mul_left_cancel₀ hfactor hz
  have hreal : s = (z : ℝ) := by exact_mod_cast hs
  exact A073369Exp.exp_combination_not_integer h hne z hreal

end

end A073369Weyl

end

section

open Filter Finset Topology

namespace A073369Weyl

noncomputable def discreteMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, f n) / N

private theorem range_split_parity (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, f n =
      (∑ n ∈ range ((N + 1) / 2), f (2 * n)) + ∑ n ∈ range (N / 2), f (2 * n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases h : N % 2 = 0
    · have h₁ : (N + 1) / 2 = N / 2 := by omega
      have h₂ : (N + 1 + 1) / 2 = N / 2 + 1 := by omega
      have h₃ : N = 2 * (N / 2) := by omega
      rw [h₁, h₂, sum_range_succ]
      rw [show f N = f (2 * (N / 2)) from congrArg f h₃]
      ring
    · have h₁ : (N + 1) / 2 = N / 2 + 1 := by omega
      have h₂ : (N + 1 + 1) / 2 = N / 2 + 1 := by omega
      have h₃ : f N = f (2 * (N / 2) + 1) := congrArg f (by omega)
      rw [h₁, h₂, h₃, sum_range_succ (fun n => f (2 * n + 1))]
      ring

private theorem double_half_limit (g : ℕ → ℕ)
    (h : ∀ n, n ≤ 2 * g n + 1 ∧ 2 * g n ≤ n + 1) :
    Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hε] with n hn hsmall
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₁ : (n : ℝ) ≤ 2 * (g n : ℝ) + 1 := by exact_mod_cast (h n).1
  have h₂ : 2 * (g n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (h n).2
  have hr : |2 * (g n : ℝ) - n| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, show (g n : ℝ) / n - 1 / 2 = (2 * (g n : ℝ) - n) / (2 * n) by
    field_simp [hn'.ne'], abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) * n)]
  calc
    _ ≤ (1 : ℝ) / (2 * n) := div_le_div_of_nonneg_right hr (by positivity)
    _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hn' (by linarith)
    _ < ε := hsmall

private theorem large_half : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
  refine tendsto_atTop.mpr (fun m => ?_)
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  omega

private theorem large_half_succ : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
  large_half.comp (tendsto_add_atTop_nat 1)

/-- The ordinary mean is the mean of the limits on the two parity classes. -/
theorem mean_from_parities {f : ℕ → ℝ} {u v : ℝ}
    (heven : Tendsto (discreteMean (fun n => f (2 * n))) atTop (𝓝 u))
    (hodd : Tendsto (discreteMean (fun n => f (2 * n + 1))) atTop (𝓝 v)) :
    Tendsto (discreteMean f) atTop (𝓝 ((u + v) / 2)) := by
  have hu := (double_half_limit (fun n => (n + 1) / 2) (fun n => by omega)).mul
    (heven.comp large_half_succ)
  have hv := (double_half_limit (fun n => n / 2) (fun n => by omega)).mul
    (hodd.comp large_half)
  have hlim := hu.add hv
  rw [show 1 / 2 * u + 1 / 2 * v = (u + v) / 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hK : (0 : ℝ) < ↑(N / 2) := by exact_mod_cast (by omega : 0 < N / 2)
  have hL : (0 : ℝ) < ↑((N + 1) / 2) := by exact_mod_cast (by omega : 0 < (N + 1) / 2)
  simp only [Function.comp_def, discreteMean]
  rw [range_split_parity f N]
  field_simp [hK.ne', hL.ne']


/-- Altering finitely many terms cannot change a limit of arithmetic means. -/
theorem discreteMean_congr_eventually {f g : ℕ → ℝ} {u : ℝ} (hEq : f =ᶠ[atTop] g)
    (hlimit : Tendsto (discreteMean g) atTop (𝓝 u)) :
    Tendsto (discreteMean f) atTop (𝓝 u) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hEq
  let c := ∑ i ∈ range K, (f i - g i)
  have hdiff : Tendsto (fun N : ℕ => discreteMean f N - discreteMean g N) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat c).congr' ?_
    filter_upwards [eventually_ge_atTop K] with N hN
    simp only [discreteMean, ← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_subset (range_mono hN)
    intro i _ hi
    have h : K ≤ i := by simpa only [mem_range, not_lt] using hi
    rw [hK i h, sub_self]
  convert hdiff.add hlimit using 1
  · funext N
    exact (sub_add_cancel _ _).symm
  · simp

/-- Deleting the zero-th term and including the endpoint does not change the limit. -/
theorem positive_mean_of_discrete {f : ℕ → ℝ} {u : ℝ} (h : Tendsto (discreteMean f) atTop (𝓝 u)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / N) atTop (𝓝 u) := by
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
    have hsum := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add
      (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [add_div, div_self hpos.ne']
  have hu := ((h.comp (tendsto_add_atTop_nat 1)).mul ht).sub
    (tendsto_const_div_atTop_nhds_zero_nat (f 0))
  rw [mul_one, sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsplit : (∑ n ∈ range (N + 1), f n) = f 0 + ∑ n ∈ Icc 1 N, f n := by
    have heq : range (N + 1) = insert 0 (Icc 1 N) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [heq, sum_insert (by simp)]
  simp only [discreteMean, Function.comp_def, hsplit, Nat.cast_succ]
  field_simp [hpos.ne']
  ring

end A073369Weyl

end

section

open Filter Finset MeasureTheory Topology UnitAddTorus

namespace A073369

open A073369Weyl

theorem rawPhases_on_parity (J n : ℕ) (r : ℝ) :
    rawPhases (Real.exp 1) J (2 * (n : ℝ) + r) =
      orbit (expRotation J) (rawPhases (Real.exp 1) J r) n := by
  funext i
  let x : ℝ := (Real.exp 1) ^ (i.val + 1)
  have hx : Real.exp ((i.val : ℝ) + 1) = x := by
    simpa [x] using Real.exp_nat_mul 1 (i.val + 1)
  change ((x * (2 * (n : ℝ) + r) / 2 : ℝ) : UnitAddCircle) =
    ((x * r / 2 : ℝ) : UnitAddCircle) + n • (Real.exp ((i.val : ℝ) + 1) : UnitAddCircle)
  rw [hx, ← AddCircle.coe_nsmul, ← AddCircle.coe_add]
  congr 1
  rw [nsmul_eq_mul]
  ring

/-- Means of a finite-range test function in either parity class are Haar integrals. -/
theorem raw_parity_class_mean (J : ℕ) (r : ℝ) (s : Finset ℝ) {f : PhaseVector J → ℝ}
    (hf : Measurable f) (hrange : ∀ x, f x ∈ s)
    (hcontinuous : ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt f x) :
    Tendsto (discreteMean (fun n => f (rawPhases (Real.exp 1) J (2 * (n : ℝ) + r))))
      atTop (𝓝 (∫ x, f x)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := finite_range_ae_continuous_mean expRotation_nonresonant
    (rawPhases (Real.exp 1) J r) s hf hrange hcontinuous
  simpa only [discreteMean, rawPhases_on_parity] using h

/-- Combine the parity-class means, allowing the two exceptional initial values. -/
theorem raw_weighted_mean (J : ℕ) (F : ℕ → ℝ) {f₀ f₁ : PhaseVector J → ℝ}
    (s₀ s₁ : Finset ℝ) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hvals₀ : ∀ x, f₀ x ∈ s₀) (hvals₁ : ∀ x, f₁ x ∈ s₁)
    (hc₀ : ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt f₀ x)
    (hc₁ : ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt f₁ x)
    (h₀ : ∀ n : ℕ, 1 ≤ n → F (2 * n) = f₀ (rawPhases (Real.exp 1) J (2 * (n : ℝ))))
    (h₁ : ∀ n : ℕ, 1 ≤ n → F (2 * n + 1) = f₁ (rawPhases (Real.exp 1) J (2 * (n : ℝ) + 1))) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, F n) / (N : ℝ)) atTop
      (𝓝 (((∫ x, f₀ x) + (∫ x, f₁ x)) / 2)) := by
  apply positive_mean_of_discrete
  apply mean_from_parities
  · refine discreteMean_congr_eventually ?_ (raw_parity_class_mean J 0 s₀ hf₀ hvals₀ hc₀)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simpa only [add_zero] using h₀ n hn
  · refine discreteMean_congr_eventually ?_ (raw_parity_class_mean J 1 s₁ hf₁ hvals₁ hc₁)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact h₁ n hn

end A073369

end

section

open MeasureTheory Finset Function

namespace A073369

noncomputable def modelCost (J : ℕ) (startOdd : Bool) (x : PhaseVector J) : ℝ :=
  if startOdd then 1+2*(∑ k ∈ range 4, oddPrefix J k x) else 1

noncomputable def observable (α : ℝ) (J : ℕ) (startOdd : Bool) (x : PhaseVector J) : ℝ :=
  finalGap α J x 1 0 * modelCost J startOdd x / α^J

noncomputable def rawObservable (α : ℝ) (J : ℕ) (startOdd : Bool) (x : PhaseVector J) : ℝ :=
  observable α J startOdd (develop α J 0 x)

@[simp] theorem oddPrefix_zero (J : ℕ) (x : PhaseVector J) :
    oddPrefix J 0 x = 1 := by cases J <;> rfl

private theorem batchCost_eq_modelCost {α : ℝ} (hα : 0 ≤ α)
    {J n : ℕ} (hJ : 3 ≤ J) (hn : 2 ≤ n) :
    (batchCost α n : ℝ) =
      modelCost J (decide (Odd n)) (orbitPhases α J n) := by
  classical
  rw [batchCost, if_neg (not_lt_of_ge hn)]
  push_cast
  have hc :
      (((range 4).filter (fun j => ∀ i ≤ j, Odd ((ascend α)^[i] n))).card : ℝ) =
        ∑ k ∈ range 4, if ∀ i ≤ k, Odd ((ascend α)^[i] n) then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  rw [hc]
  by_cases ho : Odd n
  · simp only [modelCost, ho, decide_true, if_true]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    have hkJ : k ≤ J := by have hh := mem_range.mp hk; omega
    rw [oddPrefix_eq_ite J k hkJ]
    have hPred : (∀ i ≤ k, Odd ((ascend α)^[i] n)) ↔
        ∀ i : Fin J, i.val < k → phaseParity (orbitPhases α J n i) = 1 := by
      constructor
      · intro hh i hi
        exact (phaseParity_orbit_iff hα J n i).2 (hh (i.val+1) (by omega))
      · intro hh i hi
        cases i with
        | zero => exact ho
        | succ i =>
            let j : Fin J := ⟨i, by omega⟩
            exact (phaseParity_orbit_iff hα J n j).1 (hh j (by dsimp [j]; omega))
    simp only [hPred]
  · have he : ∀ k : ℕ, ¬ (∀ i ≤ k, Odd ((ascend α)^[i] n)) :=
      fun k h => ho (h 0 (Nat.zero_le k))
    simp [modelCost, ho, he]

theorem rawObservable_at_nat {α : ℝ} (hα : 0 ≤ α) {J n : ℕ}
    (hJ : 3 ≤ J) (hn : 2 ≤ n) :
    rawObservable α J (decide (Odd n)) (rawPhases α J n) =
      (((inverseParent α)^[J] (n+1) : ℝ) - ((inverseParent α)^[J] n : ℝ)) *
        batchCost α n / α^J := by
  have hd := develop_on_rawPhases hα J n (n : ℝ)
  rw [sub_self] at hd
  unfold rawObservable observable
  rw [hd, finalGap_on_orbit hα, ← batchCost_eq_modelCost hα hJ hn]

private theorem modelCost_bounds (J : ℕ) (startOdd : Bool) (x : PhaseVector J) :
    0 ≤ modelCost J startOdd x ∧ modelCost J startOdd x ≤ 9 := by
  cases startOdd with
  | false => norm_num [modelCost]
  | true =>
      have hlo : 0 ≤ ∑ k ∈ range 4, oddPrefix J k x :=
        sum_nonneg fun k _ => (oddPrefix_bounds J k x).1
      have hhi : (∑ k ∈ range 4, oddPrefix J k x) ≤ 4 := by
        calc
          _ ≤ ∑ _k ∈ range 4, (1 : ℝ) := sum_le_sum fun k _ => (oddPrefix_bounds J k x).2
          _ = 4 := by norm_num
      simp only [modelCost, if_true]
      constructor <;> linarith

private theorem phaseOffset_int (α : ℝ) (x : UnitAddCircle) (d : ℝ) :
    ∃ k : ℤ, (k : ℝ) = phaseOffset α x d := by
  refine ⟨2*⌈(phaseValue x+α*d)/2⌉ - phaseParity x, ?_⟩
  push_cast
  rfl

private theorem finalOffset_int (α : ℝ) (J : ℕ) (x : PhaseVector J) {d : ℝ}
    (hd : ∃ k : ℤ, (k : ℝ) = d) :
    ∃ k : ℤ, (k : ℝ) = finalOffset α J x d := by
  induction J generalizing d with
  | zero => exact hd
  | succ J ih => exact ih (Fin.tail x) (phaseOffset_int α (x 0) d)

private theorem finalGap_int (α : ℝ) (J : ℕ) (x : PhaseVector J) :
    ∃ k : ℤ, (k : ℝ) = finalGap α J x 1 0 := by
  obtain ⟨u, hu⟩ := finalOffset_int α J x (d := 1) ⟨1, by norm_num⟩
  obtain ⟨l, hl⟩ := finalOffset_int α J x (d := 0) ⟨0, by norm_num⟩
  exact ⟨u-l, by simp only [Int.cast_sub, hu, hl, finalGap]⟩

private theorem modelCost_int {J : ℕ} (hJ : 3 ≤ J) (startOdd : Bool) (x : PhaseVector J) :
    ∃ k : ℤ, (k : ℝ) = modelCost J startOdd x := by
  cases startOdd with
  | false => exact ⟨1, by norm_num [modelCost]⟩
  | true =>
      refine ⟨1+2*(∑ k ∈ range 4, ⌊oddPrefix J k x⌋), ?_⟩
      push_cast
      simp only [modelCost, if_true]
      congr 2
      refine sum_congr rfl fun k hk => ?_
      have hkJ : k ≤ J := by have := mem_range.mp hk; omega
      rw [oddPrefix_eq_ite J k hkJ]
      split <;> simp

noncomputable def observableRange (α : ℝ) (J : ℕ) : Finset ℝ :=
  let b := ⌈27*(|α|+4)^J⌉₊
  ((Icc (-(b : ℤ)) (b : ℤ)).image (fun k : ℤ => (k : ℝ)/α^J))

theorem observable_in_range {J : ℕ} (hJ : 3 ≤ J) (α : ℝ)
    (startOdd : Bool) (x : PhaseVector J) :
    observable α J startOdd x ∈ observableRange α J := by
  let b := ⌈27*(|α|+4)^J⌉₊
  obtain ⟨u, hu⟩ := finalGap_int α J x
  obtain ⟨v, hv⟩ := modelCost_int hJ startOdd x
  have hB := finalGap_bound α J x 1 0
  norm_num at hB
  have hm := modelCost_bounds J startOdd x
  have hAbs : |((u*v : ℤ) : ℝ)| ≤ (b : ℝ) := by
    calc
      _ = |finalGap α J x 1 0| * modelCost J startOdd x := by
        rw [Int.cast_mul, hu, hv, abs_mul, abs_of_nonneg hm.1]
      _ ≤ ((|α|+4)^J*3) * 9 := mul_le_mul hB hm.2 hm.1 (by positivity)
      _ = 27*(|α|+4)^J := by ring
      _ ≤ _ := Nat.le_ceil _
  change observable α J startOdd x ∈ (Icc (-(b : ℤ)) (b : ℤ)).image _
  refine mem_image.mpr ⟨u*v, ?_, ?_⟩
  · have hk := abs_le.mp hAbs
    exact mem_Icc.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  · unfold observable
    rw [Int.cast_mul, hu, hv]

theorem measurable_observable (α : ℝ) (J : ℕ) (b : Bool) : Measurable (observable α J b) := by
  have hc : Measurable (modelCost J b) := by
    cases b with
    | false => exact measurable_const
    | true =>
        exact measurable_const.add
          (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => measurable_oddPrefix J k))
  exact ((measurable_finalGap α J 1 0).mul hc).div_const _

theorem measurable_rawObservable (α : ℝ) (J : ℕ) (b : Bool) : Measurable (rawObservable α J b) :=
  (measurable_observable α J b).comp
    ((measurable_develop α J).comp (measurable_const.prodMk measurable_id))

theorem integral_observable_even {α : ℝ} (hα : α ≠ 0) (J : ℕ) :
    (∫ x, observable α J false x) = 1 := by
  unfold observable
  rw [integral_div]
  have h := gapMean_unconstrained α J 1 0
  unfold gapMean at h
  simp only [oddPrefix_zero, mul_one, sub_zero] at h
  simp only [modelCost, Bool.false_eq_true, if_false, mul_one, h, div_self (pow_ne_zero J hα)]

theorem integral_observable_odd {α : ℝ} (hα : α ≠ 0) {J : ℕ} (hJ : 3 ≤ J) :
    (∫ x, observable α J true x) = 2 * weightedMean α - 1 := by
  let G := fun x : PhaseVector J => finalGap α J x 1 0
  let F := fun k (x : PhaseVector J) => 2 * (G x * oddPrefix J k x)
  have hIntG : Integrable G := by
    simpa only [oddPrefix_zero, mul_one, G] using integrable_weightedGap α J 0 1 0
  have hIntF (k : ℕ) : Integrable (F k) := (integrable_weightedGap α J k 1 0).const_mul 2
  have hFn (x : PhaseVector J) : observable α J true x =
      (G x + ∑ k ∈ range 4, F k x)/α^J := by
    unfold observable modelCost
    simp only [if_true]
    change G x * (1 + 2*(∑ k ∈ range 4, oddPrefix J k x)) / α^J = _
    rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
    congr 2
    exact sum_congr rfl fun k _ => by dsimp [F]; ring
  simp_rw [hFn]
  rw [integral_div, integral_add hIntG (integrable_finsetSum _ fun k _ => hIntF k),
    integral_finsetSum _ (fun k _ => hIntF k)]
  have h0 := gapMean_unconstrained α J 1 0
  unfold gapMean at h0
  simp only [oddPrefix_zero, mul_one, sub_zero] at h0
  change (∫ x, G x) = α^J at h0
  have hEval (k : ℕ) : (∫ x, F k x) = 2*gapMean α J k 1 0 := by
    change (∫ x : PhaseVector J, 2*(G x*oddPrefix J k x)) = _
    rw [integral_const_mul]
    rfl
  rw [h0]
  simp_rw [hEval, add_div, Finset.sum_div, div_self (pow_ne_zero J hα)]
  have hscaled (k : ℕ) (hk : k ∈ range 4) :
      2*gapMean α J k 1 0 / α^J = 2*(gapMean α k k 1 0 / α^k) := by
    have hkJ : k ≤ J := by have := mem_range.mp hk; omega
    have h := gapMean_initial α (J-k) k 1 0
    rw [Nat.sub_add_cancel hkJ] at h
    rw [h, ← show α^(J-k)*α^k = α^J by rw [← pow_add, Nat.sub_add_cancel hkJ]]
    field_simp [pow_ne_zero _ hα]
  rw [sum_congr rfl hscaled, ← mul_sum]
  unfold weightedMean
  ring

end A073369

end

section

open MeasureTheory Set Filter Finset Function Topology

namespace A073369

theorem ae_continuousAt_observable (α : ℝ) (J : ℕ) (b : Bool) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (observable α J b) x := by
  have hh : ∀ᵐ x ∂(volume : Measure (PhaseVector J)),
      ∀ k : ℕ, ContinuousAt (oddPrefix J k) x :=
    ae_all_iff.2 (ae_continuousAt_oddPrefix J)
  filter_upwards [ae_continuousAt_finalGap α J 1 0, hh] with x hx hc
  have hcost : ContinuousAt (modelCost J b) x := by
    cases b with
    | false => exact continuousAt_const
    | true =>
        have hSum : ContinuousAt (fun y : PhaseVector J =>
            ∑ k ∈ range 4, oddPrefix J k y) x := by
          simp only [sum_range_succ, sum_range_zero, zero_add]
          exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
        exact continuousAt_const.add (continuousAt_const.mul hSum)
  exact (hx.mul hcost).div_const _

theorem ae_continuousAt_rawObservable (α : ℝ) (J : ℕ) (b : Bool) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (rawObservable α J b) x := by
  have hp := (measurePreserving_develop α J 0).quasiMeasurePreserving.ae
    (ae_continuousAt_observable α J b)
  filter_upwards [hp, ae_continuousAt_develop α J 0] with x hx hy
  exact hx.comp hy

theorem normalized_cost_mean {J : ℕ} (hJ : 3 ≤ J) :
    let α := Real.exp 1
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N,
        (((inverseParent α)^[J] (n+1) : ℝ) - ((inverseParent α)^[J] n : ℝ)) *
          batchCost α n / α^J) / N)
      atTop (𝓝 (weightedMean α)) := by
  dsimp only
  let α := Real.exp 1
  have ha : 0 < α := Real.exp_pos _
  let s := observableRange α J
  let f₀ := rawObservable α J false
  let f₁ := rawObservable α J true
  have hs (b : Bool) (x : PhaseVector J) : rawObservable α J b x ∈ s :=
    observable_in_range hJ α b _
  have hev (n : ℕ) (hn : 1 ≤ n) :
      (((inverseParent α)^[J] (2*n+1) : ℝ) - ((inverseParent α)^[J] (2*n) : ℝ)) *
          batchCost α (2*n) / α^J =
        f₀ (rawPhases α J (2*(n : ℝ))) := by
    have hh := (rawObservable_at_nat ha.le hJ (n := 2*n) (by omega)).symm
    have hOdd : ¬ Odd (2*n) := by rw [Nat.odd_iff]; omega
    simpa [f₀, hOdd] using hh
  have hod (n : ℕ) (hn : 1 ≤ n) :
      (((inverseParent α)^[J] ((2*n+1)+1) : ℝ) - ((inverseParent α)^[J] (2*n+1) : ℝ)) *
          batchCost α (2*n+1) / α^J =
        f₁ (rawPhases α J (2*(n : ℝ)+1)) := by
    have hh := (rawObservable_at_nat ha.le hJ (n := 2*n+1) (by omega)).symm
    have hOdd : Odd (2*n+1) := ⟨n, by omega⟩
    simpa [f₁, hOdd] using hh
  have h := raw_weighted_mean J
    (fun n => (((inverseParent α)^[J] (n+1) : ℝ) - ((inverseParent α)^[J] n : ℝ)) *
      batchCost α n / α^J) s s
    (measurable_rawObservable α J false) (measurable_rawObservable α J true)
    (hs false) (hs true) (ae_continuousAt_rawObservable α J false)
    (ae_continuousAt_rawObservable α J true) hev hod
  have hInt (b : Bool) :
      (∫ x, rawObservable α J b x) = ∫ x, observable α J b x := by
    have hp := measurePreserving_develop α J 0
    unfold rawObservable
    rw [← integral_map hp.measurable.aemeasurable
      (measurable_observable α J b).aestronglyMeasurable, hp.map_eq]
  change Tendsto _ atTop (𝓝 (((∫ x, rawObservable α J false x) +
    (∫ x, rawObservable α J true x)) / 2)) at h
  rw [hInt false, hInt true, integral_observable_even ha.ne' J,
    integral_observable_odd ha.ne' hJ] at h
  have hEq : (1 + (2*weightedMean α-1))/2 = weightedMean α := by ring
  simpa only [hEq] using h

end A073369

end

section

open Filter Finset Function Topology

namespace A073369

open OMA.S_oeis_a073369 A073369Depth

theorem inverseParent_exp_bounds (m : ℕ) :
    Real.exp 1 * m ≤ (inverseParent (Real.exp 1) m : ℝ) ∧
      (inverseParent (Real.exp 1) m : ℝ) ≤ Real.exp 1 * m + 2 := by
  have hm : 0 ≤ Real.exp 1 * (m : ℝ) / 2 := by positivity
  have h₁ := Nat.le_ceil (Real.exp 1 * (m : ℝ) / 2)
  have h₂ := Nat.ceil_lt_add_one hm
  unfold inverseParent
  push_cast
  constructor <;> linarith

private theorem dynamics_exp_eq_step : dynamics (Real.exp 1) = step := rfl

private theorem stoppingTime_le_a
    (hterm : ∀ n : ℕ, 0 < n → ∃ k, (dynamics (Real.exp 1))^[k] n = 0) (n : ℕ) :
    stoppingTime (Real.exp 1) n ≤ a n := by
  by_cases hn : n = 0
  · subst n
    have hz : stoppingTime (Real.exp 1) 0 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le rfl)
    simp [hz]
  · obtain ⟨k, hk⟩ := hterm n (Nat.pos_of_ne_zero hn)
    have hm : k + 1 ∈ {k : ℕ | 1 ≤ k ∧ step^[k - 1] n = 0} := by
      refine ⟨by omega, ?_⟩
      simpa [dynamics_exp_eq_step] using hk
    have ha : 1 ≤ a n ∧ step^[a n - 1] n = 0 := Nat.sInf_mem ⟨_, hm⟩
    have ht : (dynamics (Real.exp 1))^[a n - 1] n = 0 := by
      simpa only [dynamics_exp_eq_step] using ha.2
    have hs : stoppingTime (Real.exp 1) n ≤ a n - 1 := by
      apply Nat.sInf_le (s := {k | (dynamics (Real.exp 1))^[k] n = 0})
      exact ht
    exact hs.trans (Nat.sub_le _ _)

private theorem depth_cast_le_a
    (hterm : ∀ n : ℕ, 0 < n → ∃ k, (dynamics (Real.exp 1))^[k] n = 0) (n J K : ℕ) :
    (∑ j ∈ Icc J K, (batchCost (Real.exp 1) ((parent (Real.exp 1))^[j] n) : ℝ)) ≤ (a n : ℝ) := by
  have hsub : Icc J K ⊆ range (K + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp hj).2)
  have hlo := sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => Nat.zero_le (batchCost (Real.exp 1) ((parent (Real.exp 1))^[j] n)))
  have ht := depth_cost_le_stoppingTime Real.exp_one_gt_two hterm n (K + 1)
  exact_mod_cast (hlo.trans (ht.trans (stoppingTime_le_a hterm n)))

/-- The final step from the depth-weighted means to the negation of the exact OEIS statement. -/
theorem disproof_from_means {limit : ℝ} (hlimit_lb : 12429 / 4096 ≤ limit)
    (hlimit : ∀ j ≥ (3 : ℕ), Tendsto
      (fun M : ℕ => (∑ m ∈ Icc 1 M, width (inverseParent (Real.exp 1)) j m *
        (batchCost (Real.exp 1) m : ℝ)) / M) atTop (𝓝 limit)) :
    ¬ type_of% @OMA.S_oeis_a073369.main := by
  rintro ⟨hterm, C, hC29, hC3, hequiv⟩
  have hterm' : ∀ n : ℕ, 0 < n → ∃ k, (dynamics (Real.exp 1))^[k] n = 0 := by
    simpa only [dynamics_exp_eq_step, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hterm
  have hC : 0 < C := by linarith
  have he := no_constant_under_three (inverseParent_le_iff (Real.exp_pos 1))
    (fun m => (inverseParent_exp_bounds m).1) (fun m => (inverseParent_exp_bounds m).2)
    (fun m => Nat.cast_nonneg (batchCost (Real.exp 1) m))
    (fun m => by exact_mod_cast batchCost_le_nine (Real.exp 1) m) (fun n => (a n : ℝ))
    (depth_cast_le_a hterm') hlimit_lb hC hC3 hlimit
  apply he
  simpa only [Nat.cast_sum] using hequiv

end A073369

end

section

open Filter Finset Function Topology

namespace A073369

theorem disproof_exact : ¬ type_of% @OMA.S_oeis_a073369.main := by
  have ha : 0 < Real.exp 1 := Real.exp_pos 1
  apply disproof_from_means (limit := weightedMean (Real.exp 1))
    (weightedMean_lower (by linarith [Real.exp_one_gt_d9]) Real.exp_one_lt_three)
  intro J hJ
  have hn := normalized_cost_mean hJ
  have hQ : Monotone (inverseParent (Real.exp 1)) := by
    intro n m hnm
    unfold inverseParent
    apply Nat.mul_le_mul_left
    apply Nat.ceil_mono
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnm' ha.le) (by norm_num)
  have hexp : Real.exp (J : ℝ) = (Real.exp 1)^J := by
    simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) J
  have hEq (m : ℕ) :
      A073369Depth.width (inverseParent (Real.exp 1)) J m *
          (batchCost (Real.exp 1) m : ℝ) =
        (((inverseParent (Real.exp 1))^[J] (m+1) : ℝ) -
          ((inverseParent (Real.exp 1))^[J] m : ℝ)) * batchCost (Real.exp 1) m /
          (Real.exp 1)^J := by
    unfold A073369Depth.width
    rw [Nat.cast_sub ((hQ.iterate J) (by omega)), hexp, div_mul_eq_mul_div]
  simpa only [hEq] using hn

end A073369

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073369.main) :=
  A073369.disproof_exact
