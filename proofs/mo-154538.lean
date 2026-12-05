import OMAStatements.S_mo_154538
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal ENNReal

namespace OMA.S_mo_154538

section Rates

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem changeRate_nonneg (M : Model V) (s t : Finset V) :
    0 ≤ changeRate M s t := by
  classical
  unfold changeRate
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ => by split <;> positivity)
  · exact Finset.sum_nonneg (fun j _ => by
      split
      · exact Finset.sum_nonneg (fun i _ => by split <;> positivity)
      · exact le_rfl)

private theorem exitRate_nonneg (M : Model V) (s : Finset V) :
    0 ≤ exitRate M s :=
  Finset.sum_nonneg (fun t _ => changeRate_nonneg M s t)

private theorem clockRate_pos (M : Model V) : 0 < clockRate M := by
  unfold clockRate
  have : 0 ≤ ∑ s, exitRate M s := Finset.sum_nonneg (fun s _ => exitRate_nonneg M s)
  linarith

private theorem exitRate_le_clockRate (M : Model V) (s : Finset V) :
    exitRate M s ≤ clockRate M := by
  have h : exitRate M s ≤ ∑ t, exitRate M t :=
    Finset.single_le_sum (fun t _ => exitRate_nonneg M t) (Finset.mem_univ s)
  unfold clockRate
  linarith

private theorem transition_nonneg (M : Model V) (s t : Finset V) :
    0 ≤ transition M s t := by
  unfold transition
  apply div_nonneg (add_nonneg (changeRate_nonneg M s t) ?_) (clockRate_pos M).le
  split
  · exact sub_nonneg.mpr (exitRate_le_clockRate M s)
  · exact le_rfl

private theorem transition_sum (M : Model V) (s : Finset V) :
    ∑ t, transition M s t = 1 := by
  classical
  simp only [transition, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ s), ← exitRate]
  have h : exitRate M s + (clockRate M - exitRate M s) = clockRate M := by ring
  rw [h, mul_inv_cancel₀ (clockRate_pos M).ne']

end Rates

section FiniteKernels

variable {S : Type*} [Fintype S]

omit [Fintype S] in
private theorem stopped_nonneg {P : S → S → ℝ} (hP : ∀ s t, 0 ≤ P s t)
    (active : S → Prop) (s t : S) : 0 ≤ stopped P active s t := by
  classical
  by_cases h : active s
  · simpa [stopped, h] using hP s t
  · simp [stopped, h]

private theorem step_mono {K : S → S → ℝ} (hK : ∀ s t, 0 ≤ K s t)
    {f g : S → ℝ} (hfg : ∀ s, f s ≤ g s) (s : S) :
    step K f s ≤ step K g s :=
  Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hfg t) (hK s t))

private theorem step_nonneg {K : S → S → ℝ} (hK : ∀ s t, 0 ≤ K s t)
    {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (s : S) : 0 ≤ step K f s :=
  Finset.sum_nonneg (fun t _ => mul_nonneg (hK s t) (hf t))

/-- A supersolution of the homogeneous stopped system is nonnegative.
A negative minimum would propagate along positive edges to a stopped row. -/
private theorem supersolution_nonneg {P : S → S → ℝ} {active : S → Prop}
    (hP : ∀ s t, 0 ≤ P s t) (hrow : ∀ s, ∑ t, P s t = 1)
    (hstop : ∀ s, ∃ t, Reach P s t ∧ ¬ active t)
    {f : S → ℝ} (hf : ∀ s, step (stopped P active) f s ≤ f s) :
    ∀ s, 0 ≤ f s := by
  classical
  intro s
  by_contra! hs
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f
    ⟨s, Finset.mem_univ s⟩
  have hmin (x : S) : f m ≤ f x := hm x (Finset.mem_univ x)
  have hmneg : f m < 0 := (hmin s).trans_lt hs
  have hboundary (x : S) (hx : ¬ active x) : 0 ≤ f x := by
    simpa [step, stopped, hx] using hf x
  have propagate (x y : S) (hxy : 0 < P x y) (hx : f x = f m) :
      f y = f m := by
    have hactive : active x := by
      by_contra h
      exact (not_lt_of_ge (hboundary x h)) (hx ▸ hmneg)
    have hd (z : S) : 0 ≤ P x z * (f z - f m) :=
      mul_nonneg (hP x z) (sub_nonneg.mpr (hmin z))
    have hsum : ∑ z, P x z * (f z - f m) ≤ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow x, one_mul]
      have hstep : step P f x ≤ f x := by
        simpa [step, stopped, hactive] using hf x
      change step P f x - f m ≤ 0
      linarith
    have hy : P x y * (f y - f m) ≤ 0 :=
      (Finset.single_le_sum (fun z _ => hd z) (Finset.mem_univ y)).trans hsum
    have hy' : f y - f m ≤ 0 := nonpos_of_mul_nonpos_right hy hxy
    exact le_antisymm (sub_nonpos.mp hy') (hmin y)
  obtain ⟨t, hpath, ht⟩ := hstop m
  have heq : f t = f m := by
    clear ht
    induction hpath with
    | refl => rfl
    | tail _ hedge ih => exact propagate _ _ hedge ih
  exact (not_lt_of_ge (hboundary t ht)) (heq ▸ hmneg)

private theorem balance_solve {P : S → S → ℝ} {active : S → Prop}
    (hP : ∀ s t, 0 ≤ P s t) (hrow : ∀ s, ∑ t, P s t = 1)
    (hstop : ∀ s, ∃ t, Reach P s t ∧ ¬ active t)
    (r : S → ℝ) :
    ∃! f : S → ℝ, ∀ s, f s = r s + step (stopped P active) f s := by
  let K := stopped P active
  let L : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.id - Matrix.mulVecLin (Matrix.of K)
  have hL (f : S → ℝ) (s : S) : L f s = f s - step K f s := rfl
  have hcompare (f g : S → ℝ) (h : L f = L g) (s : S) : g s ≤ f s := by
    have hsub (t : S) : L (f - g) t = 0 := by
      simp only [map_sub, h, sub_self, Pi.zero_apply]
    have hsup (t : S) : step K (f - g) t ≤ (f - g) t := by
      have heq := hsub t
      rw [hL] at heq
      exact sub_nonneg.mp (heq.ge)
    exact sub_nonneg.mp (supersolution_nonneg hP hrow hstop hsup s)
  have hinj : Function.Injective L := fun f g h => by
    funext s
    exact le_antisymm (hcompare g f h.symm s) (hcompare f g h s)
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.mp hinj) r
  refine ⟨f, fun s => ?_, fun g hg => hinj ?_⟩
  · have heq := congrFun hf s
    rw [hL] at heq
    linarith
  · rw [hf]
    funext s
    rw [hL]
    linarith [hg s]

private theorem tickReward_nonneg {K : S → S → ℝ} (hK : ∀ s t, 0 ≤ K s t)
    {r : S → ℝ} (hr : ∀ s, 0 ≤ r s) (n : ℕ) (s : S) :
    0 ≤ tickReward K r n s := by
  induction n generalizing s with
  | zero => exact hr s
  | succ n ih => exact step_nonneg hK ih s

private theorem step_sum {ι : Type*} (K : S → S → ℝ) (a : Finset ι)
    (f : ι → S → ℝ) (s : S) :
    step K (fun t => ∑ n ∈ a, f n t) s = ∑ n ∈ a, step K (f n) s := by
  simp only [step, Finset.mul_sum]
  exact Finset.sum_comm

private theorem step_tsum (K : S → S → ℝ) {f : ℕ → S → ℝ}
    (hf : ∀ s, Summable (fun n => f n s)) (s : S) :
    Summable (fun n => step K (f n) s) ∧
      (∑' n, step K (f n) s) = step K (fun t => ∑' n, f n t) s := by
  have h (t : S) : Summable (fun n => K s t * f n t) := (hf t).mul_left _
  constructor
  · exact (hasSum_sum (fun t (_ : t ∈ Finset.univ) => (h t).hasSum)).summable
  · unfold step
    rw [Summable.tsum_finsetSum (fun t _ => h t)]
    exact Finset.sum_congr rfl (fun t _ => (hf t).tsum_mul_left _)

private theorem tick_series {K : S → S → ℝ} {r f : S → ℝ}
    (hK : ∀ s t, 0 ≤ K s t) (hr : ∀ s, 0 ≤ r s) (hf : ∀ s, 0 ≤ f s)
    (heq : ∀ s, f s = r s + step K f s) :
    (∀ s, Summable (fun n => tickReward K r n s)) ∧
      (∀ s, (∑' n, tickReward K r n s) =
        r s + step K (fun t => ∑' n, tickReward K r n t) s) := by
  have hbound (n : ℕ) (s : S) : ∑ j ∈ Finset.range n, tickReward K r j s ≤ f s := by
    induction n generalizing s with
    | zero => simpa using hf s
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [tickReward, ← step_sum]
      rw [add_comm]
      exact (add_le_add_right (step_mono hK ih s) (r s)).trans_eq (heq s).symm
  have hsum (s : S) : Summable (fun n => tickReward K r n s) :=
    summable_of_sum_range_le (fun n => tickReward_nonneg hK hr n s) (fun n => hbound n s)
  refine ⟨hsum, fun s => ?_⟩
  exact (hsum s).tsum_eq_zero_add.trans (congrArg (r s + ·) (step_tsum K hsum s).2)


private theorem moment_series {K : S → S → ℝ} {r h m : S → ℝ} {c : ℝ}
    (hK : ∀ s t, 0 ≤ K s t) (hr : ∀ s, 0 ≤ r s) (hc : 0 ≤ c)
    (hh : ∀ s, Summable (fun n => tickReward K r n s))
    (hhval : ∀ s, (∑' n, tickReward K r n s) = h s)
    (hm : ∀ s, 0 ≤ m s)
    (hmeq : ∀ s, m s = c * step K h s + step K m s) :
    (∀ s, Summable (fun n : ℕ => (n : ℝ) * c * tickReward K r n s)) ∧
      (∀ s, (∑' n : ℕ, (n : ℝ) * c * tickReward K r n s) =
        c * step K h s + step K (fun t => ∑' n : ℕ, (n : ℝ) * c * tickReward K r n t) s) := by
  let p := tickReward K r
  let q := fun (n : ℕ) (s : S) => (n : ℝ) * c * p n s
  have hqzero (s : S) : q 0 s = 0 := by simp [q]
  have hqs (n : ℕ) (s : S) :
      q (n + 1) s = c * step K (p n) s + step K (q n) s := by
    simp only [q, p, tickReward, Nat.cast_succ, step, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hpsum (n : ℕ) (s : S) : ∑ j ∈ Finset.range n, p j s ≤ h s := by
    rw [← hhval s]
    exact (hh s).sum_le_tsum _ (fun j _ => tickReward_nonneg hK hr j s)
  have hqsum (n : ℕ) (s : S) : ∑ j ∈ Finset.range n, q j s ≤ m s := by
    induction n generalizing s with
    | zero => simpa using hm s
    | succ n ih =>
      rw [Finset.sum_range_succ', hqzero, add_zero]
      simp_rw [hqs]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← step_sum, ← step_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left (step_mono hK (hpsum n) s) hc)
        (step_mono hK ih s)).trans_eq (hmeq s).symm
  have hq (s : S) : Summable (fun n => q n s) :=
    summable_of_sum_range_le (fun n => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg n) hc) (tickReward_nonneg hK hr n s)) (fun n => hqsum n s)
  refine ⟨hq, fun s => ?_⟩
  change (∑' n, q n s) = c * step K h s + step K (fun t => ∑' n, q n t) s
  have h1 := step_tsum K hh s
  have h2 := step_tsum K hq s
  rw [(hq s).tsum_eq_zero_add, hqzero, zero_add]
  simp_rw [hqs]
  rw [(h1.1.mul_left c).tsum_add h2.1, h1.1.tsum_mul_left, h1.2, h2.2]
  rw [funext hhval]

end FiniteKernels

section SIS

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem live_stops (M : Model V) {initial : Finset V} (he : Extinction M initial)
    {active : Finset V → Prop} (ha : ∀ s, active s → live M initial s) (s : Finset V) :
    ∃ t, Reach (transition M) s t ∧ ¬ active t := by
  by_cases hs : active s
  · exact ⟨∅, he s (ha s hs).1, fun h => (ha ∅ h).2 rfl⟩
  · exact ⟨s, Relation.ReflTransGen.refl, hs⟩

omit [Fintype V] in
private theorem infected_nonneg (i : V) (s : Finset V) : 0 ≤ infected i s := by
  unfold infected
  split <;> positivity

private theorem hit_supersolution (M : Model V) (initial : Finset V) (i : V) (s : Finset V) :
    infected i s + step (hittingKernel M initial i) (fun _ => 1) s ≤ 1 := by
  classical
  by_cases hs : live M initial s ∧ i ∉ s
  · simp [hittingKernel, stopped, hs, infected, step, transition_sum]
  · have hzero (t : Finset V) : hittingKernel M initial i s t = 0 := by
      unfold hittingKernel stopped
      exact if_neg hs
    by_cases hi : i ∈ s <;> simp [infected, hi, step, hzero]

end SIS

end OMA.S_mo_154538

open OMA.S_mo_154538

theorem OMA.solution : type_of% @OMA.S_mo_154538.main := by
  intro V _ _ M initial _ he i
  let A := live M initial
  let B := fun s => live M initial s ∧ i ∉ s
  let K := occupationKernel M initial
  let H := hittingKernel M initial i
  let c := (clockRate M)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (clockRate_pos M).le
  have hsA := live_stops M he (active := A) (fun _ h => h)
  have hsB := live_stops M he (active := B) (fun _ h => h.1)
  have hK : ∀ s t, 0 ≤ K s t := stopped_nonneg (transition_nonneg M) A
  have hH : ∀ s t, 0 ≤ H s t := stopped_nonneg (transition_nonneg M) B
  obtain ⟨u, hu, hu_unique⟩ :=
    balance_solve (transition_nonneg M) (transition_sum M) hsA (occupationReward M i)
  obtain ⟨h, hh, hh_unique⟩ :=
    balance_solve (transition_nonneg M) (transition_sum M) hsB (infected i)
  change ∀ s, u s = occupationReward M i s + step K u s at hu
  change ∀ s, h s = infected i s + step H h s at hh
  have hru (s : Finset V) : 0 ≤ occupationReward M i s :=
    mul_nonneg hc (infected_nonneg i s)
  have hun : ∀ s, 0 ≤ u s :=
    supersolution_nonneg (transition_nonneg M) (transition_sum M) hsA (fun s => by
      change step K u s ≤ u s
      linarith [hu s, hru s])
  have hhn : ∀ s, 0 ≤ h s :=
    supersolution_nonneg (transition_nonneg M) (transition_sum M) hsB (fun s => by
      change step H h s ≤ h s
      linarith [hh s, infected_nonneg i s])
  let r := fun s => c * step H h s
  obtain ⟨m, hm, hm_unique⟩ :=
    balance_solve (transition_nonneg M) (transition_sum M) hsB r
  change ∀ s, m s = c * step H h s + step H m s at hm
  have hmn : ∀ s, 0 ≤ m s :=
    supersolution_nonneg (transition_nonneg M) (transition_sum M) hsB (fun s => by
      change step H m s ≤ m s
      linarith [hm s, mul_nonneg hc (step_nonneg hH hhn s)])
  have hhu : ∀ s, h s ≤ 1 := by
    have hle (s : Finset V) : step H (fun t => 1 - h t) s ≤ 1 - h s := by
      have hbound := hit_supersolution M initial i s
      change infected i s + step H (fun _ => 1) s ≤ 1 at hbound
      have hs : step H (fun t => 1 - h t) s = step H (fun _ => 1) s - step H h s := by
        simp only [step, mul_sub, Finset.sum_sub_distrib]
      linarith [hh s]
    intro s
    exact sub_nonneg.mp (supersolution_nonneg (transition_nonneg M) (transition_sum M) hsB hle s)
  obtain ⟨u_sum, u_eq⟩ := tick_series hK hru hun hu
  obtain ⟨h_sum, h_eq⟩ := tick_series hH (infected_nonneg i) hhn hh
  have u_val := hu_unique _ u_eq
  have h_val := hh_unique _ h_eq
  obtain ⟨m_sum, m_eq⟩ := moment_series hH (infected_nonneg i) hc h_sum (congrFun h_val) hmn hm
  have m_val := hm_unique _ m_eq
  refine ⟨(u, h, m), ⟨hu, hh, hm⟩, ?_, u_sum initial, h_sum initial, m_sum initial,
    hhn initial, hhu initial, (congrFun u_val initial).symm, (congrFun h_val initial).symm,
    (congrFun m_val initial).symm, ?_⟩
  · rintro ⟨u', h', m'⟩ ⟨hu', hh', hm'⟩
    have hu'val := hu_unique u' hu'
    have hh'val := hh_unique h' hh'
    subst u'
    subst h'
    exact congrArg (fun f => (u, h, f)) (hm_unique m' hm')
  · unfold expectedFirstHit everInfected firstHitMoment
    rw [show (∑' n, firstHitAt M initial i n initial) = h initial from congrFun h_val initial,
      show (∑' n : ℕ, (n : ℝ) * (clockRate M)⁻¹ * firstHitAt M initial i n initial) =
        m initial from congrFun m_val initial]
