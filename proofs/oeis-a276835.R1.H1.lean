import OMAReductions.R_oeis_a276835_R1
import Mathlib

-- Step oeis-a276835.R1.H1. Credit: OEIS A276835 and its authors; proof by claude-code (agent S3b).

/-!
The table satisfies `H (m + 1) (m + 1) = step (m + 1) (H m)` and `H k 1 = 1` for `k ≥ 1` (`step 1` has two empty
products). For a prime `p` and `f 1 = 1`, every factor `g f p (i + 1)` with `i ≥ 1` is `1`: if `i + 1 ∣ p` then
`i + 1 = p` and the factor is `f (p / p) = f 1 = 1`. Hence for `n` and `n - 2` prime both products are `1` and
`F n = step n (H (n - 1)) = n`.
-/

namespace OMA.A276835_R1_H1

open OMA.S_oeis_a276835

lemma H_succ_self (m : ℕ) : H (m + 1) (m + 1) = step (m + 1) (H m) := by
  simp only [H, Function.update_self]

lemma H_one : ∀ k : ℕ, 1 ≤ k → H k 1 = 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [H_succ_self]
      simp [step]
    · have hne : (1 : ℕ) ≠ k + 1 := by omega
      simp only [H]
      rw [Function.update_of_ne hne]
      exact ih h0

lemma prod_prime (f : ℕ → ℚ) (hf : f 1 = 1) (p : ℕ) (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) : ∏ i ∈ s, g f p (i + 1) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  unfold g
  split_ifs with hd
  · have h1 := hs i hi
    rcases hp.eq_one_or_self_of_dvd (i + 1) hd with h | h
    · omega
    · rw [← h, Nat.div_self (by omega)]
      exact hf
  · rfl

theorem key (n : ℕ) (hn : 3 < n) (hp : n.Prime) (hp2 : (n - 2).Prime) : F n = (n : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold F
  rw [H_succ_self]
  have hf : H m 1 = 1 := H_one m (by omega)
  unfold step
  rw [prod_prime (H m) hf (m + 1 - 2) hp2 _ (fun i hi => (Finset.mem_Icc.mp hi).1),
    prod_prime (H m) hf (m + 1) hp _ (fun i hi => (Finset.mem_Icc.mp hi).1)]
  simp

end OMA.A276835_R1_H1

theorem OMA.solution : OMA.R_oeis_a276835_R1.H1 := OMA.A276835_R1_H1.key

