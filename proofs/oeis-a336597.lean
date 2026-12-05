import OMAStatements.S_oeis_a336597
import Mathlib

private def mp336 (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | k + 1, m => (b * mp336 b k m) % m

private def cr336 (p : ℕ → Bool) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cr336 p base n + if p (base + n) then 1 else 0

private def cb336 (p : ℕ → Bool) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | rows + 1 => cb336 p B rows + cr336 p (rows * B) B

open OMA.S_oeis_a336597 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336597.main) := by
  have mpeq (b k m : ℕ) : mp336 b k m = b ^ k % m := by
    induction k with | zero => rfl | succ k ih => rw [mp336, ih, pow_succ', Nat.mul_mod_mod]
  have cbeq (p : ℕ → Bool) (B rows : ℕ) : cb336 p B rows = cr336 p 0 (rows * B) := by
    have cra (base a b : ℕ) : cr336 p base (a + b) = cr336 p base a + cr336 p (base + a) b := by
      induction b with | zero => simp [cr336] | succ b ih => rw [← Nat.add_assoc, cr336, ih, cr336, Nat.add_assoc base a b, Nat.add_assoc]
    induction rows with | zero => simp [cb336, cr336] | succ rows ih => rw [cb336, ih, Nat.succ_mul, cra, Nat.zero_add]
  have cfr (p : ℕ → Bool) (n : ℕ) : ((Finset.range n).filter fun m => p m = true).card = cr336 p 0 n := by
    induction n with
    | zero => simp [cr336]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, cr336, Nat.zero_add]
      by_cases h : p n = true <;> simp [h, ih]
  have peq (k : ℕ) : positiveCount 441 k = cb336 (fun m => decide (mp336 m k 441 = m)) 21 21 := by
    rw [cbeq]; change positiveCount 441 k = cr336 _ 0 441; rw [positiveCount, ← cfr]; congr 1
    refine Finset.filter_congr fun m hm => ?_
    rw [decide_eq_true_eq, mpeq, Int.ModEq, ← Int.natCast_pow, ← Int.natCast_mod, ← Int.natCast_mod, Int.natCast_inj, Nat.mod_eq_of_lt (Finset.mem_range.1 hm)]
  have neq (k : ℕ) : negativeCount 441 k = cb336 (fun m => decide ((mp336 m k 441 + m) % 441 = 0)) 21 21 := by
    rw [cbeq]; change negativeCount 441 k = cr336 _ 0 441; rw [negativeCount, ← cfr]; congr 1
    refine Finset.filter_congr fun m _ => ?_
    rw [decide_eq_true_eq, mpeq, Nat.mod_add_mod, ← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast, Int.modEq_iff_dvd,
      show (m : ℤ) - -((m : ℤ) ^ k) = ((m ^ k + m : ℕ) : ℤ) by push_cast; ring]
  have mp49 (m : ℕ) : mp336 m 49 441 = mp336 (mp336 m 7 441) 7 441 := by rw [mpeq, mpeq, mpeq, ← Nat.pow_mod, ← pow_mul]
  have p9 : positiveCount 441 9 = 9 := by rw [peq]; decide
  have n9 : negativeCount 441 9 = 1 := by rw [neq]; decide
  have p49 : positiveCount 441 49 = 49 := by
    rw [peq, show (fun m => decide (mp336 m 49 441 = m)) = fun m => decide (mp336 (mp336 m 7 441) 7 441 = m) by funext m; simp [mp49]]; decide
  have n49 : negativeCount 441 49 = 1 := by
    rw [neq, show (fun m => decide ((mp336 m 49 441 + m) % 441 = 0)) = fun m => decide ((mp336 (mp336 m 7 441) 7 441 + m) % 441 = 0) by funext m; simp [mp49]]; decide
  intro h
  have h9 : Qualifies 441 9 := ⟨by norm_num, by norm_num, by rw [n9]; norm_num, by rw [p9, n9]⟩
  have h49 : Qualifies 441 49 := ⟨by norm_num, by norm_num, by rw [n49]; norm_num, by rw [p49, n49]⟩
  rcases h 441 (by norm_num) with ⟨k, _, hu⟩ | hno
  · have := hu 9 h9; have := hu 49 h49; omega
  · exact hno ⟨9, h9⟩
