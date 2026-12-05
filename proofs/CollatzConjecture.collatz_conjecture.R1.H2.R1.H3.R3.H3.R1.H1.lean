import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1

namespace OMABoundedDescent
open CollatzConjecture

def nx (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma nx_it (n : ℕ) : ∃ k, collatzStep^[k] n = nx n := by
  by_cases h : n % 2 = 0
  · exact ⟨1, by simp [nx, h, collatzStep, Nat.even_iff]⟩
  · exact ⟨2, by simp [nx, h, show (3 * n + 1) % 2 = 0 by omega, collatzStep, Nat.even_iff, Function.iterate_succ_apply]⟩

def dr : ℕ → ℕ → ℕ → Bool
  | 0, x, n => decide (x < n)
  | k + 1, x, n => decide (x < n) || dr k (nx x) n

lemma dr_ok (k x n : ℕ) (h : dr k x n = true) : ∃ i, collatzStep^[i] x < n := by
  induction k generalizing x with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ k ih =>
    simp only [dr, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := nx_it x
      obtain ⟨i, hi⟩ := ih (nx x) h
      exact ⟨i + j, by rwa [Function.iterate_add_apply, hj]⟩

lemma go {L : List ℕ}
    (hc : (List.range' 97 245).all (fun q => L.all fun r => dr 164 (1024 * q + r) (1024 * q + r)) = true)
    {n : ℕ} (h1 : 100000 ≤ n) (h2 : n < 350000) (hr : n % 1024 ∈ L) :
    ∃ i, collatzStep^[i] n < n := by
  have hq := List.all_eq_true.mp hc (n / 1024) (List.mem_range'.mpr ⟨n / 1024 - 97, by omega, by omega⟩)
  have hd := List.all_eq_true.mp hq (n % 1024) hr
  rw [Nat.div_add_mod] at hd
  exact dr_ok 164 n n hd

end OMABoundedDescent

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1.H1 :=
  fun _ h1 h2 hr => OMABoundedDescent.go (by decide +kernel) h1 h2 hr
