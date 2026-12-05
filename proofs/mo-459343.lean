import OMAStatements.S_mo_459343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459343.main := by
  intro a b c ha hb hc hab k
  have hbez : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at hbez
  set x1 : ℤ := c * Nat.gcdA a b
  set y1 : ℤ := -(c * Nat.gcdB a b)
  have hsol : (a : ℤ) * x1 - b * y1 = c := by
    have : (c : ℤ) = c * (a * Nat.gcdA a b + b * Nat.gcdB a b) := by rw [← hbez, mul_one]
    rw [this]; simp only [x1, y1]; ring
  set m : ℤ := |x1| + |y1| + 1
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have haz : (1 : ℤ) ≤ a := by exact_mod_cast ha
  let X : ℕ → ℤ := fun j => x1 + b * (m + j)
  let Y : ℕ → ℤ := fun j => y1 + a * (m + j)
  have hm : 1 ≤ m := by have := abs_nonneg x1; have := abs_nonneg y1; omega
  have hX : ∀ j : ℕ, 1 ≤ X j := by
    intro j
    have h1 : m + j ≤ b * (m + j) := by nlinarith
    have := neg_abs_le x1
    have := abs_nonneg x1
    have := abs_nonneg y1
    simp only [X]; omega
  have hY : ∀ j : ℕ, 1 ≤ Y j := by
    intro j
    have h1 : m + j ≤ a * (m + j) := by nlinarith
    have := neg_abs_le y1
    have := abs_nonneg x1
    have := abs_nonneg y1
    simp only [Y]; omega
  have hXY : ∀ j : ℕ, (a : ℤ) * X j - b * Y j = c := by
    intro j; simp only [X, Y]; linear_combination hsol
  set N : ℕ := ∏ j ∈ Finset.range k, ((X j).toNat * (Y j).toNat) with hN
  have hNpos : 0 < N := by
    apply Finset.prod_pos
    intro j _
    have := hX j; have := hY j
    apply Nat.mul_pos <;> omega
  refine ⟨N, hNpos, ?_⟩
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range k)
    (t := (N.divisors ×ˢ N.divisors).filter
        (fun p : ℕ × ℕ => (a : ℤ) * p.1 - b * p.2 = c))
    (fun j => ((X j).toNat, (Y j).toNat)) ?_ ?_
  · simpa using hcard
  · intro j hj
    have hj' := Finset.mem_coe.1 hj
    have hdvd : (X j).toNat * (Y j).toNat ∣ N := Finset.dvd_prod_of_mem _ hj'
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Nat.mem_divisors]
    refine ⟨⟨⟨dvd_trans (dvd_mul_right _ _) hdvd, hNpos.ne'⟩,
      ⟨dvd_trans (dvd_mul_left _ _) hdvd, hNpos.ne'⟩⟩, ?_⟩
    have e1 : (((X j).toNat : ℕ) : ℤ) = X j := Int.toNat_of_nonneg (by linarith [hX j])
    have e2 : (((Y j).toNat : ℕ) : ℤ) = Y j := Int.toNat_of_nonneg (by linarith [hY j])
    simp only [e1, e2]
    exact hXY j
  · intro i _ j _ hij
    simp only [Prod.mk.injEq] at hij
    have h1 := hij.1
    have hi := hX i
    have hj := hX j
    have : X i = X j := by omega
    simp only [X] at this
    have : (b : ℤ) * (i - j) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · omega
    · omega
