import Mathlib

/-! # Finding the maximal component of a vector in sublinear time
Source: https://mathoverflow.net/questions/335819 -/

namespace OMA.S_mo_335819

inductive Query (n : ℕ) where
  | component (i : Fin n)
  | entry (i j : Fin n)
  | rowSupport (i : Fin n)

def Answer {n : ℕ} : Query n → Type
  | .component _ => ℝ
  | .entry _ _ => ℝ
  | .rowSupport _ => Finset (Fin n)

noncomputable def reply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (q : Query n) : Answer q := by
  classical
  exact match q with
  | .component i => u i
  | .entry i j => M i j
  | .rowSupport i => Finset.univ.filter (fun j => M i j ≠ 0)

/-- A deterministic adaptive algorithm with a worst-case query budget.
Its choices may use all previous answers and any free parameters. -/
inductive Program (n : ℕ) : ℕ → Type where
  | stop {k : ℕ} (value : ℝ) : Program n k
  | ask {k : ℕ} (q : Query n) (next : Answer q → Program n k) : Program n (k+1)

noncomputable def Program.run {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    {k : ℕ} : Program n k → ℝ
  | .stop v => v
  | .ask q next => (next (reply M u q)).run M u

/-- At most n-m queries do not suffice in the worst case, even for the known
 eigenvalue 1 and symmetric matrices with at most one nonzero per row. This rules
 out sublinear worst-case time for sublinear multiplicities m of at least 2. -/
theorem main : ∀ (n m : ℕ), 2 ≤ m → m ≤ n →
    ∀ p : Program n (n-m),
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ),
      M.IsSymm ∧
      (∀ i, (Finset.univ.filter (fun j => M i j ≠ 0)).card ≤ 1) ∧
      u ≠ 0 ∧ Matrix.mulVec M u = u ∧
      Module.finrank ℝ (Module.End.eigenspace M.toLin' 1) = m ∧
      ¬ IsGreatest (Set.range u) (p.run M u) := by
  sorry

end OMA.S_mo_335819
