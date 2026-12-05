import OMAStatements.S_arxiv_2212_12451
import Mathlib

open OMA.S_arxiv_2212_12451

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M hM k hk
  have hc : ∀ (m : ℕ) (x : R), (-1 : R) ^ m * x = x * (-1 : R) ^ m :=
    fun m x => ((Commute.neg_one_left x).pow_left m).eq
  have h1 : ∀ i j, i ≠ j → ∀ m : ℕ, M i * M j ^ m = (-1) ^ m * (M j ^ m * M i) := by
    intro i j hij m
    induction m with
    | zero => simp
    | succ m ih =>
      calc M i * M j ^ (m + 1) = (M i * M j ^ m) * M j := by rw [pow_succ, mul_assoc]
        _ = (-1) ^ m * (M j ^ m * (M i * M j)) := by rw [ih]; simp only [mul_assoc]
        _ = (-1) ^ (m + 1) * (M j ^ (m + 1) * M i) := by
          rw [hM i j hij, pow_succ, pow_succ]; simp only [mul_assoc, mul_neg, neg_mul, mul_one]
  have h2 : ∀ i j, i ≠ j → ∀ a m : ℕ, M i ^ a * M j ^ m = (-1) ^ (a * m) * (M j ^ m * M i ^ a) := by
    intro i j hij a m
    induction a with
    | zero => simp
    | succ a ih =>
      calc M i ^ (a + 1) * M j ^ m = M i ^ a * (M i * M j ^ m) := by rw [pow_succ, mul_assoc]
        _ = M i ^ a * ((-1) ^ m * (M j ^ m * M i)) := by rw [h1 i j hij]
        _ = (-1) ^ m * ((M i ^ a * M j ^ m) * M i) := by
          rw [← mul_assoc, ← hc]; simp only [mul_assoc]
        _ = (-1) ^ m * ((-1) ^ (a * m) * (M j ^ m * M i ^ a) * M i) := by rw [ih]
        _ = (-1) ^ ((a + 1) * m) * (M j ^ m * M i ^ (a + 1)) := by
          rw [add_mul, one_mul, pow_add, pow_succ]; simp only [mul_assoc]
          simp only [← mul_assoc, ← pow_add, Nat.add_comm m (a * m)]
  have hodd : (-1 : R) ^ (k * k) = -1 := (hk.mul hk).neg_one_pow
  have h3 : ∀ i j, i ≠ j → M i ^ k * M j ^ k = -(M j ^ k * M i ^ k) := by
    intro i j hij; rw [h2 i j hij, hodd, neg_one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Fin n → R, a = fun i => M i ^ k := ⟨_, rfl⟩
  have h3' : ∀ i j, i ≠ j → a i * a j = -(a j * a i) := by
    intro i j hij; rw [ha]; exact h3 i j hij
  have hdiag : ∀ i, (M i ^ 2) ^ k = a i * a i := by
    intro i; rw [ha, ← pow_mul, ← pow_add, two_mul]
  have hsum : (∑ i, M i ^ k) = ∑ i, a i := by rw [ha]
  simp only [hdiag]
  rw [hsum]
  have hsplit : ∀ i j : Fin n, a i * a j =
      (if i < j then a i * a j else 0) + (if j < i then a i * a j else 0) +
        (if i = j then a i * a j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))]
  simp only [Finset.sum_add_distrib]
  have hswap : ∑ i, ∑ j, (if j < i then a i * a j else 0) =
      ∑ i, ∑ j, (if i < j then a j * a i else 0) := Finset.sum_comm
  have hcancel : ∑ i, ∑ j, (if i < j then a i * a j else 0) +
      ∑ i, ∑ j, (if i < j then a j * a i else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    by_cases h : i < j
    · simp only [h, if_true]; rw [h3' i j h.ne]; abel
    · simp [h]
  rw [hswap, hcancel, zero_add]
  simp
