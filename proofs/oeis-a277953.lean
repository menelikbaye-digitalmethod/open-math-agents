import OMAStatements.S_oeis_a277953

namespace OMA

open S_oeis_a277953 Finset

def U (c r l u d : Bool) : Bool :=
  Nat.testBit 14 (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat))

theorem F (t i j) : cell 14 t i j → i + j ≤ t ∧ j - i ≤ t := by
  induction t generalizing i j with
  | zero => simp [cell]; omega
  | succ t ih =>
    intro h
    rcases (by decide : ∀ c r l u d, U c r l u d → c ∨ r ∨ l ∨ u ∨ d) _ _ _ _ _ h with
      h|h|h|h|h <;> have := ih _ _ h <;> omega

theorem R (t i j) : cell 14 t i (-j) = cell 14 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, ih, show -j + 1 = -(j-1) by ring, show -j - 1 = -(j+1) by ring]; ac_rfl

def A (t : ℕ) (i : ℤ) : Prop := -t ≤ i ∧ i ≤ t ∧ (i % 2 = 1 ∨ t ≤ i+1 ∨ t ≤ 1-i)

def D (t : ℕ) (i : ℤ) : Prop := -t < i ∧ i < t ∧ i % 2 = 0

theorem P {t i} {c r l s : Bool}
    (_ : c ↔ A t i) (_ : r ↔ A t (i+1)) (_ : l ↔ A t (i-1)) (_ : s ↔ D t i) :
    U c r l s s ↔ A (t+1) i := by
  cases c <;> cases r <;> cases l <;> cases s <;> simp_all [U, A, D, Nat.testBit] <;> omega

set_option maxHeartbeats 0 in
theorem Q {t i} {c r l u d : Bool}
    (_ : c ↔ D t i) (_ : r ↔ D t (i+1)) (_ : l ↔ D t (i-1)) (_ : d ↔ A t i)
    (_ : u → i+2 ≤ t ∧ 2-i ≤ t) : U c r l u d ↔ D (t+1) i := by
  cases c <;> cases r <;> cases l <;> cases u <;> cases d <;> simp_all [U, A, D, Nat.testBit] <;> omega

theorem T (t) : (∀ i, cell 14 t i 0 ↔ A t i) ∧ ∀ i, cell 14 t i 1 ↔ D t i := by
  induction t with
  | zero => constructor <;> intro <;> simp [cell, A, D] <;> omega
  | succ t ih =>
    exact ⟨fun i => by simp only [cell, zero_sub, R]; exact P (ih.1 _) (ih.1 _) (ih.1 _) (ih.2 _),
      fun i => Q (ih.2 _) (ih.2 _) (ih.2 _) (ih.1 _) (F t i 2)⟩

theorem W (t k : ℕ) : cell 14 t k 0 ↔ k ≤ t ∧ (k % 2 = 1 ∨ t ≤ k+1) := by
  rw [(T t).1, A]; omega

theorem E (n) : a (n+2) = 10 * a (n+1) - 49 - 50 * (-1)^n := by
  have h : ∀ k ∈ range n, (if cell 14 (n+2) k 0 then (10:ℤ)^(n+2-k) else 0) =
      10 * if cell 14 (n+1) k 0 then 10^(n+1-k) else 0 := by
    intro k hk
    simp at hk
    simp only [W, show n+2-k = n+1-k+1 by omega, pow_succ]
    split_ifs <;> omega
  simp only [a, sum_range_succ]
  rw [sum_congr rfl h, ← mul_sum, neg_one_pow_eq_pow_mod_two]
  simp only [W]
  obtain h|h := n.mod_two_eq_zero_or_one <;> simp [h] <;> ring

theorem K : ∀ n, (a n : ℚ) = (539 - 450 * (-1) ^ n + 10 ^ (1 + n)) / 99
  | 0 | 1 => by norm_num [show a 0 = 1 ∧ a 1 = 11 by decide]
  | n+2 => by rw [E]; push_cast [K (n+1)]; ring

end OMA

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a277953.main :=
  ⟨by ext n; rcases n with _|_|_|n <;> simp [mul_sub, mul_add, ← mul_assoc, K, coeff_X, ← map_ofNat C] <;> ring, fun n hn => by obtain _|_|_|n := n <;> simp_all [K]; ring, K⟩
