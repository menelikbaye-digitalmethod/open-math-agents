import OMAStatements.S_oeis_a087604
import Mathlib

/-!
Reduction oeis-a087604.R1 of A087604: `rep k n` is `n` copies of the decimal digits of `k`
followed by the digit `3`.

Proved here: the first half, `a(3n) = 0`. Since `10 ≡ 1 (mod 3)`, `rep k n` is congruent mod 3 to
its digit sum `3 + n · s(k)`, which is divisible by 3 when `3 ∣ n`. And `rep k n = 3 + 10 · R`
with `R ≥ k ≥ 1` (the block of repeated digits), so `rep k n ≥ 13` is a proper multiple of 3.

Left open: the existence half, for `n ≡ 1 (mod 3)` (H1) and `n ≡ 2 (mod 3)` (H2).
-/

namespace OMA.R_oeis_a087604_R1

open OMA.S_oeis_a087604

/-- Existence for `n ≡ 1 (mod 3)`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 3 = 1 → ∃ k : ℕ, 1 ≤ k ∧ (rep k n).Prime

/-- Existence for `n ≡ 2 (mod 3)`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 3 = 2 → ∃ k : ℕ, 1 ≤ k ∧ (rep k n).Prime

lemma sum_flat (n : ℕ) (l : List ℕ) : ((List.replicate n l).flatten).sum = n * l.sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.sum_append, ih]
    ring

lemma block_ge (k n : ℕ) (hn : 1 ≤ n) :
    k ≤ Nat.ofDigits 10 ((List.replicate n (Nat.digits 10 k)).flatten) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, Nat.ofDigits_digits]
  exact Nat.le_add_right _ _

lemma three_dvd (k n : ℕ) (h3 : 3 ∣ n) : 3 ∣ rep k n := by
  unfold rep
  have h := Nat.ofDigits_modEq 10 3 (3 :: (List.replicate n (Nat.digits 10 k)).flatten)
  rw [show (10 : ℕ) % 3 = 1 by norm_num, Nat.ofDigits_one, List.sum_cons, sum_flat] at h
  obtain ⟨t, rfl⟩ := h3
  apply Nat.dvd_of_mod_eq_zero
  unfold Nat.ModEq at h
  rw [h, show 3 + 3 * t * (Nat.digits 10 k).sum = 3 * (1 + t * (Nat.digits 10 k).sum) by ring]
  exact Nat.mul_mod_right _ _

lemma rep_ge (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : 13 ≤ rep k n := by
  unfold rep
  rw [Nat.ofDigits_cons]
  have := block_ge k n hn
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087604.main := by
  intro h1 h2
  refine ⟨fun n hn h3 k hk hp => ?_, fun n hn h3 => ?_⟩
  · have hd := three_dvd k n h3
    have hge := rep_ge k n hk hn
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h
    · omega
    · omega
  · rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h
    · exact h1 n hn h
    · exact h2 n hn h

end OMA.R_oeis_a087604_R1
