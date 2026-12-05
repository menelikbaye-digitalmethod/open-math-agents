import OMAStatements.S_oeis_a096121

/-!
Mikhail Kurkov's rook-walk conjecture: https://oeis.org/A096121
Paul D. Hanna's binomial sum: https://oeis.org/A102038
Formal statement by @KoaOkano. Proof by @grp06.
-/

open scoped BigOperators
open OMA.S_oeis_a096121
lemma Z1 (slots stars : ℕ) :
    Fintype.card (StarPositions slots stars) = slots.choose stars := by
  simpa using Fintype.card_finset_len (α := Fin slots) stars

def Z2 (a b k : ℕ) : ℕ :=
  k.factorial * a.choose k * b.choose k

lemma Z3 (a b k : ℕ) (ha : k ≤ a) (hb : k ≤ b) :
    Z2 (a + 1) (b + 1) (k + 1) =
      Z2 a b (k + 1) + (a + b - k + 1) * Z2 a b k := by
  have w2 : a + b - k + 1 = (a - k) + (b - k) + (k + 1) := by omega
  unfold Z2
  calc
    _ = (k + 1).factorial * a.choose (k + 1) * b.choose (k + 1) +
        (a.choose (k + 1) * (k + 1)) * k.factorial * b.choose k +
        (b.choose (k + 1) * (k + 1)) * k.factorial * a.choose k +
        (k + 1) * (k.factorial * a.choose k * b.choose k) := by
          rw [Nat.choose_succ_succ' a k, Nat.choose_succ_succ' b k, Nat.factorial_succ k]
          ring
    _ = _ := by
      rw [Nat.choose_succ_right_eq a k, Nat.choose_succ_right_eq b k, w2]
      ring

def Z4 (m k : ℕ) : ℕ :=
  Z2 ((m + k + 1) / 2) ((m + k) / 2) k

def Z5 (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), Z4 m k

lemma Z6 (m : ℕ) :
    Fintype.card (RookWalk m) = (2 * (m + 1).factorial) * Z5 m := by
  classical
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin,
    Z1]
  calc
    _ = ∑ k : Fin (m + 1), (2 * (m + 1).factorial) * Z4 m k.val := by
      apply Finset.sum_congr rfl
      intro k _
      unfold Z4 Z2
      ring
    _ = (2 * (m + 1).factorial) * Z5 m := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (Z4 m) (m + 1)] <;> rfl

lemma Z7 (m : ℕ) : Z4 m 0 = 1 := by
  simp [Z4, Z2]

lemma Z8 (m k : ℕ) (h : m < k) : Z4 m k = 0 := by
  have hlt : (m + k) / 2 < k := by omega
  simp [Z4, Z2, Nat.choose_eq_zero_of_lt hlt]

lemma Z9 (m k : ℕ) (hk : k ≤ m + 1) :
    Z4 (m + 2) (k + 1) = Z4 m (k + 1) + (m + 2) * Z4 (m + 1) k := by
  let a := (m + 1 + k + 1) / 2
  let b := (m + 1 + k) / 2
  have ha : k ≤ a := by dsimp [a]; omega
  have hb : k ≤ b := by dsimp [b]; omega
  have w3 : a + b = m + 1 + k := by dsimp [a, b]; omega
  have w2 : a + b - k + 1 = m + 2 := by omega
  have w4 : (m + 2 + (k + 1) + 1) / 2 = a + 1 := by dsimp [a]; omega
  have w5 : (m + 2 + (k + 1)) / 2 = b + 1 := by dsimp [b]; omega
  have w6 : (m + (k + 1) + 1) / 2 = a := by dsimp [a]; omega
  have w7 : (m + (k + 1)) / 2 = b := by dsimp [b]; omega
  unfold Z4
  rw [w4, w5, w6, w7, Z3 a b k ha hb, w2]

lemma Z10 (m : ℕ) :
    Z5 (m + 2) = (m + 2) * Z5 (m + 1) + Z5 m := by
  have w3 :
      (∑ k ∈ Finset.range (m + 2), Z4 (m + 2) (k + 1)) =
        ∑ k ∈ Finset.range (m + 2), (Z4 m (k + 1) + (m + 2) * Z4 (m + 1) k) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Z9 m k (by have := Finset.mem_range.mp hk; omega)
  have w8 : (∑ k ∈ Finset.range (m + 2), Z4 m (k + 1)) + 1 = Z5 m := by
    rw [Finset.sum_range_succ (fun k => Z4 m (k + 1)) (m + 1),
      Z8 m (m + 1 + 1) (by omega), add_zero,
      Finset.sum_range_succ (fun k => Z4 m (k + 1)) m,
      Z8 m (m + 1) (by omega), add_zero]
    simpa only [Z5, Z7] using (Finset.sum_range_succ' (Z4 m) m).symm
  calc
    Z5 (m + 2) = (∑ k ∈ Finset.range (m + 2), Z4 (m + 2) (k + 1)) + 1 := by
      simpa only [Z5, Z7] using (Finset.sum_range_succ' (Z4 (m + 2)) (m + 2))
    _ = (m + 2) * Z5 (m + 1) +
          ((∑ k ∈ Finset.range (m + 2), Z4 m (k + 1)) + 1) := by
      rw [w3, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold Z5
      ac_rfl
    _ = _ := by rw [w8]

lemma Z11 : ∀ m : ℕ, Z5 m = continuant (m + 1)
  | 0 | 1 => by first | rfl | norm_num [Z5, Finset.sum_range_succ, Z4, Z2, continuant, Nat.choose]
  | m + 2 => by
    rw [Z10, Z11 (m + 1), Z11 m] <;>
      simp only [continuant]
theorem OMA.solution : type_of% @OMA.S_oeis_a096121.main := by
  intro m
  rw [Z6, Z11]
