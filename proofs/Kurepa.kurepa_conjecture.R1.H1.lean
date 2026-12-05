import OMAReductions.R_Kurepa_kurepa_conjecture_R1

-- Step Kurepa.kurepa_conjecture.R1.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.R1

/-! A single pass `i = 3, 4, …, 50000` carrying the exact values `f = i!` and `s = !i`
(binary naturals, so the kernel uses its accelerated arithmetic) and testing `s % i` at each
step. The loop is proved correct against `Kurepa.left_factorial` and then evaluated by the
kernel. -/

namespace OMA.KurepaFiniteCheckH1

open Kurepa

/-- `loop k i f s`: with `f = i!` and `s = !i`, checks `!j % j ≠ 0` for `i ≤ j < i + k`. -/
def loop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, f, s => !(s % i).beq 0 && loop k (i + 1) (f * (i + 1)) (s + f)

lemma loop_spec (k : ℕ) : ∀ i, loop k i i.factorial (left_factorial i) →
    ∀ n, i ≤ n → n < i + k → left_factorial n % n ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro i h n h1 h2
    simp [loop] at h
    rcases h1.eq_or_lt with rfl | h3
    · exact Nat.ne_of_beq_eq_false h.1
    · exact ih _ (by simpa [left_factorial, Finset.sum_range_succ, Nat.factorial_succ,
        mul_comm] using h.2) n h3 (by omega)

lemma run : loop 49998 3 6 4 := by decide +kernel

end OMA.KurepaFiniteCheckH1

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R1.H1 := fun n h1 _ =>
  OMA.KurepaFiniteCheckH1.loop_spec 49998 3 (by
    rw [show Nat.factorial 3 = 6 by decide, show Kurepa.left_factorial 3 = 4 by decide]
    exact OMA.KurepaFiniteCheckH1.run) n h1 (by omega)
