import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3
import Mathlib

/-!
# A large low digit produces a carry (hypothesis `H1`)

`H1` of the merged reduction
`Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3` asks: if the `r`-th base-`p` digit of `n`
is at least `p/2` (in the form `p ≤ 2 * ((n / p ^ r) % p)`), then some power `p ^ j` of `p`
(`j ≥ 1`) is at most twice the remainder of `n` modulo that power.

Take `j = r + 1`. The `r`-th digit of `n` is `(n % p ^ (r+1)) / p ^ r` (`Nat.mod_mul_left_div_self`),
so the hypothesis gives `p ^ r * p ≤ p ^ r * (2 * ((n % p ^ (r+1)) / p ^ r))`, and the right-hand side
is at most `2 * (n % p ^ (r+1))` because `p ^ r * (x / p ^ r) ≤ x`. Since `p ^ (r+1) = p ^ r * p`,
the claim follows. This is the digit-to-carry half of Kummer's theorem (Kummer 1852).
-/

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H2.R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H1 := by
  intro n p r hp h
  refine ⟨r + 1, Nat.succ_le_succ (Nat.zero_le r), ?_⟩
  have hkey : (n % p ^ (r + 1)) / p ^ r = (n / p ^ r) % p := by
    conv_lhs => rw [Nat.pow_succ']
    exact Nat.mod_mul_left_div_self n (p ^ r) p
  have h1 : p ≤ 2 * ((n % p ^ (r + 1)) / p ^ r) := by rw [hkey]; exact h
  have h2 : p ^ r * p ≤ p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) :=
    Nat.mul_le_mul_left _ h1
  have h3 : p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) ≤ 2 * (n % p ^ (r + 1)) := by
    have key2 : p ^ r * ((n % p ^ (r + 1)) / p ^ r) ≤ n % p ^ (r + 1) := by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    nlinarith
  calc p ^ (r + 1) = p ^ r * p := by rw [Nat.pow_succ]
    _ ≤ 2 * (n % p ^ (r + 1)) := le_trans h2 h3
