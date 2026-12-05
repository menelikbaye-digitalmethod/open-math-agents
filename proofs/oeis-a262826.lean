import OMAStatements.S_oeis_a262826
import Mathlib
/-!
# A262826: the 2-adic valuation of Hanna's divisor sum

Write n = 2^v m with m odd. The term d = n of the divisor sum is −(−1)^n 2^n n = ∓2^(n+v) m.
Every proper divisor d of n has n²/d = n·(n/d) ≥ 2n ≥ n + v + 1 (since v < 2^v ≤ n), so the
remaining terms are divisible by 2^(n+v+1). Hence a(n) = 2^v 2^n (∓m + 2K) with ∓m + 2K odd.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a262826.main := by
  intro n hn
  obtain ⟨m, hnm⟩ := pow_padicValNat_dvd (p := 2) (n := n)
  have hm : ¬ 2 ∣ m := fun ⟨c, hc⟩ => pow_succ_padicValNat_not_dvd (p := 2) (n := n) (by omega)
    ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← hnm]⟩
  have := Nat.le_of_dvd hn ⟨m, hnm⟩
  have := (padicValNat 2 n).lt_two_pow_self
  obtain ⟨K, hK⟩ : (2 : ℤ) ^ (n + padicValNat 2 n + 1) ∣
      ∑ d ∈ n.properDivisors, -(-1 : ℤ) ^ d * 2 ^ (n ^ 2 / d) * d :=
    Finset.dvd_sum fun d hd => ((pow_dvd_pow 2 (by
      rw [sq, Nat.mul_div_assoc _ (Nat.mem_properDivisors.1 hd).1]
      nlinarith [Nat.one_lt_div_of_mem_properDivisors hd])).mul_left _).mul_right _
  refine ⟨-(-1 : ℤ) ^ n * m + 2 * K, ((Odd.pow (by decide)).neg.mul
    (Int.odd_coe_nat _ |>.2 (Nat.odd_iff.2 (by omega)))).add_even (even_two_mul K), ?_⟩
  unfold OMA.S_oeis_a262826.a
  rw [← Nat.insert_self_properDivisors (by omega), Finset.sum_insert Nat.self_notMem_properDivisors, hK,
    show n ^ 2 / n = n by rw [sq, Nat.mul_div_cancel _ (by omega)]]
  grind
