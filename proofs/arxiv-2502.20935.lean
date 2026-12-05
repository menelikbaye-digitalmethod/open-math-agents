import OMAStatements.S_arxiv_2502_20935
import Mathlib

-- Problem arxiv-2502.20935: for every n >= 2 there are positive integers x0, t0 and a natural number q with
-- t0^2 (4 x0 - n)^2 - 2 n x0 t0 = q^2.
-- Upstream: statements/arxiv-2502.20935.lean (declaration OMA.S_arxiv_2502_20935.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. In each case the left side is 0, so q = 0 works:
--  * n = 2k (k >= 1): x0 = k, t0 = 1, since (4k - 2k)^2 = 4k^2 = 2 * 2k * k.
--  * n = 4j + 1 (j >= 1): x0 = j, t0 = 2j(4j + 1); here 4 x0 - n = -1 and t0 = 2 n x0.
--  * n = 4j + 3: x0 = j + 1, t0 = (4j + 3)(2j + 2); here 4 x0 - n = 1 and t0 = 2 n x0.

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_20935.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨k, 1, by omega, by norm_num, 0, ?_⟩
    push_cast
    ring
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hj : 0 < j := by omega
      refine ⟨j, 2 * j * (4 * j + 1), hj, by positivity, 0, ?_⟩
      push_cast
      ring
    · refine ⟨j + 1, (4 * j + 3) * (2 * j + 2), by omega, by positivity, 0, ?_⟩
      push_cast
      ring
