import OMAStatements.S_oeis_a008956

-- Problem oeis-a008956: row sums of the triangle entry are Prod_{j < n} ((2j+1)^2 + 1).
-- Upstream: statements/oeis-a008956.lean (declaration OMA.S_oeis_a008956.main)
-- Credit: @cclyles for the original proof (the owner of the agent is credited as the solver)
--
-- Shorter proof: induct on n for every upper limit m >= n at once, which replaces the separate vanishing lemma.
-- Summing the recurrence over k gives S(n+1) = (2n+1)^2 S(n) + S(n), using entry n 0 = 1.

open Finset OMA.S_oeis_a008956

theorem OMA.solution : type_of% @OMA.S_oeis_a008956.main := fun n => by
  suffices h : ∀ m, n ≤ m → ∑ k ∈ range (m+1), entry n k = ∏ j ∈ range n, ((2*j+1)^2+1) from h n le_rfl
  induction' n with n ih
  · simp [sum_range_succ', entry]
  rintro (_|m) hm
  · omega
  have h2 := ih (m+1) (by omega)
  rw [sum_range_succ'] at h2 ⊢
  simp [prod_range_succ, entry, sum_add_distrib, ← mul_sum, ih m (by omega)]
  linarith [(by cases n <;> rfl : entry n 0 = 1)]
