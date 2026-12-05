import OMAStatements.S_mo_417290
import Mathlib
open OMA.S_mo_417290 MeasureTheory Set
private def event {d : ℕ} (n : ℕ) (r : ℝ) (A : Set (S d)) : Set (Fin n → S d) :=
  {x | (∀ i, x i ∈ A) ∧ ∀ i j, dist (x i) (x j) ≤ r}
private theorem recur (d n : ℕ) (r : ℝ) (hr : 0 < r) (A : Set (S d)) (hA : MeasurableSet A) :
  (Measure.pi fun _ : Fin n => uniform d) (event n r A) = capIntegral r n A := by
  classical
  let μ := uniform d
  haveI : IsFiniteMeasure μ := by unfold μ uniform; infer_instance
  induction n generalizing A with
  | zero => simp [event, capIntegral]
  | succ n ih =>
    let B : Set (S d × (Fin n → S d)) := {p | p.1 ∈ A ∧ ((∀ i, p.2 i ∈ A ∧ dist (p.2 i) p.1 ≤ r) ∧ ∀ i j, dist (p.2 i) (p.2 j) ≤ r)}
    have hB : MeasurableSet B := by
      dsimp only [B]; simp only [setOf_and, setOf_forall]
      apply MeasurableSet.inter (measurable_fst hA)
      apply MeasurableSet.inter
      · apply MeasurableSet.iInter; intro i
        apply MeasurableSet.inter (((measurable_pi_apply i).comp measurable_snd) hA)
        apply measurableSet_le <;> fun_prop
      · apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
        apply measurableSet_le <;> fun_prop
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => S d) 0
    have eqn : event (n+1) r A = e ⁻¹' B := by
      ext x
      change ((∀ i, x i ∈ A) ∧ ∀ i j, dist (x i) (x j) ≤ r) ↔ x 0 ∈ A ∧ ( (∀ i : Fin n, x (Fin.succAbove 0 i) ∈ A ∧ dist (x (Fin.succAbove 0 i)) (x 0) ≤ r) ∧ ∀ i j : Fin n, dist (x (Fin.succAbove 0 i)) (x (Fin.succAbove 0 j)) ≤ r)
      simp only [Fin.zero_succAbove, Fin.forall_fin_succ, dist_self, hr.le, true_and, forall_and, dist_comm]
      tauto
    rw [eqn, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).measure_preimage_emb e.measurableEmbedding, Measure.prod_apply hB, capIntegral, ← lintegral_indicator hA]
    apply lintegral_congr; intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← ih _ (hA.inter Metric.isClosed_closedBall.measurableSet)]
      congr 1; ext y; simp [B,event,hx,Metric.mem_closedBall]
    · simp [B,hx]
theorem OMA.solution : type_of% @OMA.S_mo_417290.main := by
  intro d n hn r hr
  simpa [event] using recur d n r hr Set.univ MeasurableSet.univ
