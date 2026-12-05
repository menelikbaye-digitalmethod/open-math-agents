import Mathlib

/-!
# Inferring jump probabilities from mean occupation counts

Source: Rob Grey, MathOverflow question 26961 (2010-06-03),
https://mathoverflow.net/questions/26961 .

Sites are 0,...,L, the walk starts at 0 and stops upon first reaching L. The data
are finite mean numbers of visits to the transient sites, including the initial
visit. `p j` denotes the *actual* probability of moving right from site j: at 0
any remaining probability stays at 0. For instantaneous reflection take `p 0 = 1`.
No attempted but unobservable jump at 0, nor any unused member of the set of
allowable probabilities, is to be recovered. Restrict the allowed forward
probabilities to (0,1]. We answer the inverse question by an explicit backward
recursion for each assigned probability, without knowing the set of allowed values.
-/

namespace OMA.S_mo_26961

/-- The expected transient-site visit counts in the first `n` time instants.
Extend the profile by zero beyond the cemetery boundary. For `n+1`, count the
initial visit and then move each of the first `n` occupancy vectors one step.
This is the finite sum of the first `n+1` distributions of the killed chain. -/
noncomputable def visits (L : ℕ) (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, j => if j < L then
      (if j = 0 then 1 + (1 - p 0) * visits L p n 0
       else p (j-1) * visits L p n (j-1)) +
      (1 - p (j+1)) * visits L p n (j+1)
    else 0

/-- For a finite mean-occupation profile (extended by zero beyond L), each
assigned jump probability is determined starting with `p (L-1)=1/m (L-1)`. -/
theorem main : ∀ (L : ℕ) (p m : ℕ → ℝ),
    (∀ j < L, 0 < p j ∧ p j ≤ 1) →
    (∀ j, Filter.Tendsto (fun n => visits L p n j) Filter.atTop (nhds (m j))) →
    ∀ j < L, p j = (1 + (1 - p (j+1)) * m (j+1)) / m j := by
  sorry

end OMA.S_mo_26961
