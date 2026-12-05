import OMAStatements.S_mo_286370
import Mathlib

/-!
Every difference below has the form `(p - 1/2) * c` with `c > 0`, so one lemma `key` covers all five comparisons.
The polynomial identities are those of the earlier proof in this file.
-/

open OMA.S_mo_286370

theorem OMA.solution : type_of% @OMA.S_mo_286370.main := by
  intro p h1 h2
  have hq : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < 1 - 4 * (p * (1 - p)) := by nlinarith
  have key {a b : ℝ} (c : ℝ) (hc : 0 < c) (e : a - b = (p - 1 / 2) * c) : b < a := by
    nlinarith
  refine ⟨⟨key (16 * (p * (1 - p)) ^ 4) ?_ ?_,
    key ((p * (1 - p)) ^ 6 * (384 + 192 * (p * (1 - p)))) ?_ ?_,
    key ((p * (1 - p)) ^ 6 * (324 + 432 * (p * (1 - p)))) ?_ ?_⟩, ⟨?_, ?_⟩,
    key (60 * (p * (1 - p)) ^ 6 * (1 - 4 * (p * (1 - p)))) ?_ ?_,
    key (1680 * (p * (1 - p)) ^ 8 * (1 - 4 * (p * (1 - p))) * (1 + 2 * (p * (1 - p)))) ?_ ?_⟩ <;>
  first | positivity | (simp only [P, W]; ring)
