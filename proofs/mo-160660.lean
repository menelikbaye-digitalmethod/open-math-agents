import OMAStatements.S_mo_160660

open OMA.S_mo_160660

private theorem oneStep {n : ℕ} (H : History n) (p : Fin (n+1)) :
    profile (labels (n+1) (H,p)) = grow (profile (labels n H)) (labels n H p) := by
  rw [profile, Fin.sum_univ_castSucc]
  simp only [profile, grow, labels, Fin.lastCases_last, Fin.lastCases_castSucc]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  simp only [add_tsub_cancel_right]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]

private theorem countHist (n : ℕ) : Fintype.card (History n) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Fintype.card_prod (History n) (Fin (n+1))).trans (by simp [ih, Nat.factorial_succ, mul_comm])

private theorem sumHist (n : ℕ) (F : Profile → ℚ) :
    (∑ H : History n, F (profile (labels n H))) = tally n F := by
  induction n generalizing F with
  | zero => simp [profile, tally, labels, countHist]
  | succ n ih =>
    change (∑ H : History n × Fin (n+1), F (profile (labels (n+1) H))) = _
    rw [Fintype.sum_prod_type, tally, ← ih]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp_rw [oneStep]
    let f (v : Kind) (c : ℕ) : ℚ := c * F (grow (profile (labels n H)) v)
    change _ = (∑ i, Finsupp.single (labels n H i) (1 : ℕ)).sum f
    rw [← Finsupp.sum_finsetSum_index (h := f) (by simp [f]) (by simp [f, add_mul])]
    simp [Finsupp.sum_single_index, f]

theorem OMA.solution : type_of% @OMA.S_mo_160660.main := fun n F => ⟨countHist n, by rw [sumHist]⟩
