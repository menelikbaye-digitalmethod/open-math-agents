import OMAStatements.S_mo_212611
import Mathlib

/-!
MathOverflow 212611: the block algorithm for `∑ N mod k`. For `b ≥ 1` put `q = ⌊N/b⌋` and
`a = ⌊N/(q+1)⌋`. Then `a < b` and `⌊N/k⌋ = q` for every `a < k ≤ b`, so on that block
`N mod k = N - q k` and `2 ∑_{k=a+1}^{b} (N - q k) = 2N(b - a) - q(b(b+1) - a(a+1))`. By induction on
the fuel `f`, `twiceRemainders N f b = 2 ∑_{k<b} N mod (k+1)` whenever `b ≤ f`; take `f = b = i`.
-/

namespace OMA.MO212611

open OMA.S_mo_212611 Finset

lemma block (N a q : ℕ) : ∀ c, a ≤ c →
    2 * ∑ k ∈ Ico a c, ((N : ℤ) - q * ((k : ℤ) + 1)) =
      2 * N * ((c : ℤ) - a) - q * ((c : ℤ) * (c + 1) - (a : ℤ) * (a + 1)) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    rw [sum_Ico_succ_top hc, mul_add, ih]
    push_cast
    ring

lemma key (N : ℕ) : ∀ f b, b ≤ f →
    twiceRemainders N f b = 2 * ∑ k ∈ range b, ((N % (k + 1) : ℕ) : ℤ) := by
  intro f
  induction f with
  | zero =>
    intro b hb
    obtain rfl : b = 0 := by omega
    simp [twiceRemainders]
  | succ f ih =>
    intro b hb
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · simp [twiceRemainders]
    · obtain ⟨q, hq⟩ : ∃ q, q = N / b := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a = N / (q + 1) := ⟨_, rfl⟩
      have hab : a < b := by
        rw [ha, Nat.div_lt_iff_lt_mul (by omega)]
        have := Nat.lt_mul_div_succ N hbpos
        rw [← hq] at this
        linarith
      have hT : twiceRemainders N (f + 1) b =
          twiceRemainders N f a + 2 * N * ((b : ℤ) - a) -
            q * ((b : ℤ) * (b + 1) - (a : ℤ) * (a + 1)) := by
        simp only [twiceRemainders, show b ≠ 0 by omega, if_false]
        rw [← hq, ← ha]
      have hsplit := sum_range_add_sum_Ico (fun k => ((N % (k + 1) : ℕ) : ℤ)) hab.le
      have hcongr : ∑ k ∈ Ico a b, ((N % (k + 1) : ℕ) : ℤ) =
          ∑ k ∈ Ico a b, ((N : ℤ) - q * ((k : ℤ) + 1)) := by
        refine sum_congr rfl (fun k hk => ?_)
        rw [mem_Ico] at hk
        have hdiv : N / (k + 1) = q := Nat.div_eq_of_lt_le
          ((Nat.mul_le_mul_left _ (show k + 1 ≤ b by omega)).trans (by rw [hq]; exact Nat.div_mul_le_self N b))
          ((show N < (q + 1) * (a + 1) by rw [ha]; exact Nat.lt_mul_div_succ N (by omega)).trans_le
            (Nat.mul_le_mul_left _ (by omega)))
        have h2 : ((N % (k + 1) : ℕ) : ℤ) + ((k : ℤ) + 1) * q = N := by
          exact_mod_cast hdiv ▸ Nat.mod_add_div N (k + 1)
        linarith
      rw [hT, ih a (show a ≤ f by omega), ← hsplit, hcongr]
      linear_combination (-1 : ℤ) * block N a q b hab.le

end OMA.MO212611

open OMA.S_mo_212611 OMA.MO212611 in
theorem OMA.solution : type_of% @OMA.S_mo_212611.main := by
  exact fun N i _ _ => key N i i le_rfl
