import OMAStatements.S_arxiv_1906_06192

open OMA.S_arxiv_1906_06192

private theorem completeDegree {n : ℕ} (μ : ℕ) (v : Fin n) :
    degree (complete n μ) v = μ * (n-1) := by
  classical
  unfold degree complete
  rw [Finset.sum_ite]
  simp [Finset.filter_ne', Nat.mul_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06192.main := by
  classical
  intro n μ a G _
  constructor
  · apply congrArg ordered
    funext v
    change (∑ w, (complete n μ v w + copies G a v w)) = _
    rw [Finset.sum_add_distrib, ← degree, completeDegree]
    rfl
  · intro available
    apply congrArg ordered
    funext v
    change (∑ w, (complete n μ v w - copies G a v w)) = _
    rw [Finset.sum_tsub_distrib Finset.univ (fun w _ => available v w), ← degree, completeDegree]
    rfl
