import OMAStatements.S_oeis_a323210
import Mathlib

open OMA.S_oeis_a323210

def jw (k : ℕ) (a : PairState) : ℕ := if a = 2 then jacobsthal (k + 1) else jacobsthal k

lemma st (m : ℕ) (p : PairState) :
    ∑ a : PairState, (if pairOK p a = true then 3 * jw (m + 1) a else 0) = 3 * jw (m + 2) p := by
  fin_cases p <;> simp [Fin.sum_univ_three, pairOK, jw, jacobsthal] <;> ring

lemma cl (m : ℕ) (p : Column) : completions (m + 1) p = 3 * jw (m + 1) p.1 * (3 * jw (m + 1) p.2) := by
  induction m generalizing p with
  | zero => obtain ⟨a, b⟩ := p; fin_cases a <;> fin_cases b <;> simp [completions, jw, jacobsthal]
  | succ m ih =>
    obtain ⟨p1, p2⟩ := p
    rw [← st, ← st, Finset.sum_mul_sum, completions]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ih]
    cases pairOK p1 a <;> cases pairOK p2 b <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a323210.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [arrays, cl]
  simp [jw]
  ring
