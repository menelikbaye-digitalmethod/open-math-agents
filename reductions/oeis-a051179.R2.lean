import OMAStatements.S_oeis_a051179
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.ReduceModChar

-- Reduction oeis-a051179.R2 of A051179: a(n) = 2^(2^n) - 1.
-- Credit: @hafidh561
-- The claim is proved outright here for 1 <= n <= 7 by explicit computation with the
-- Lucas primality certificates below.  H1 is the finite range 8 <= n <= 11, where every
-- Fermat number is completely factored and the largest prime factor of F_n is known to
-- increase (OEIS A070592).  H2 is the tail 12 <= n, whose first instance n = 12 already
-- depends on the incomplete factorisation of F_12.

namespace OMA.R_oeis_a051179_R2

open OMA.S_oeis_a051179 (a)

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 11 → ∃ q ∈ (a (n + 1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < q

def H2 : Prop := ∀ n : ℕ, 12 ≤ n → ∃ q ∈ (a (n + 1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < q

section

private theorem prefix_product (n : ℕ) :
    a n = ∏ j ∈ Finset.range n, Nat.fermatNumber j := by
  rw [Nat.prod_fermatNumber, Nat.fermatNumber, a]
  omega

private theorem factor_from_prefix {n p : ℕ} (hp : p ∈ (a n).primeFactors) :
    ∃ j < n, p ∣ Nat.fermatNumber j := by
  have h := Nat.mem_primeFactors.mp hp
  have hd : p ∣ ∏ j ∈ Finset.range n, Nat.fermatNumber j := by
    rw [← prefix_product]
    exact h.2.1
  obtain ⟨j, hj, hd⟩ := (h.1.prime.dvd_finsetProd_iff Nat.fermatNumber).mp hd
  exact ⟨j, Finset.mem_range.mp hj, hd⟩

private theorem next_factor_mem {m q : ℕ} (hq : q.Prime)
    (hd : q ∣ Nat.fermatNumber m) : q ∈ (a (m + 1)).primeFactors := by
  apply Nat.mem_primeFactors.mpr
  refine ⟨hq, ?_, ?_⟩
  · rw [prefix_product, Finset.prod_range_succ]
    exact dvd_mul_of_dvd_right hd _
  · rw [prefix_product, Nat.prod_fermatNumber]
    have := Nat.three_le_fermatNumber (m + 1)
    omega

private theorem lucas_from_prime_factors {p : ℕ} (base : ZMod p) (factors : List ℕ)
    (hp : 1 < p) (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, q.Prime)
    (hfull : base ^ (p - 1) = 1)
    (hproper : ∀ q ∈ factors, base ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  have hperm := Nat.primeFactorsList_unique hprod hprime
  apply lucas_primality p base hfull
  intro q hq hd
  exact hproper q (hperm.mem_iff.mpr (Nat.mem_primeFactorsList'.mpr ⟨hq, hd, by omega⟩))

private theorem prime_6700417 : Nat.Prime 6700417 := by
  refine lucas_from_prime_factors 5 (List.replicate 7 2 ++ [3, 17449]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_166571 : Nat.Prime 166571 := by
  refine lucas_from_prime_factors 2 [2, 5, 16657] (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_2998279 : Nat.Prime 2998279 := by
  refine lucas_from_prime_factors 3 (List.replicate 2 3 ++ [2, 166571]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_166571 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_from_prime_factors 3 (List.replicate 8 2 ++ [5, 47, 373, 2998279]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2998279 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_from_prime_factors 2 (List.replicate 2 2 ++ [7, 139, 1783]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_from_prime_factors 3 (List.replicate 3 2 ++ [6939437]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl <;> first | exact prime_6939437 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_from_prime_factors 2 [2, 3, 2203, 55515497] (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_55515497 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_from_prime_factors 21 (List.replicate 9 2 ++ List.replicate 5 3 ++ [5, 12497, 733803839347]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_733803839347 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem list_prod_le_pow (xs : List ℕ) (b : ℕ) (h : ∀ p ∈ xs, p ≤ b) :
    xs.prod ≤ b ^ xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simpa only [List.prod_cons, List.length_cons, pow_succ'] using
      Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem fermat_pos (n : ℕ) : 0 < Nat.fermatNumber n :=
  lt_of_lt_of_le (by decide) (Nat.three_le_fermatNumber n)

private theorem finite_case (n : ℕ) (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    ∃ q ∈ (a (n + 1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < q := by
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨5, next_factor_mem (by norm_num) (by decide), ?_⟩
    intro p hp
    obtain ⟨j, hj, hpd⟩ := factor_from_prefix hp
    have hp_le : p ≤ Nat.fermatNumber j := Nat.le_of_dvd (fermat_pos j) hpd
    have hjm : j ≤ 0 := by omega
    have hmono : Nat.fermatNumber j ≤ Nat.fermatNumber 0 := Nat.fermatNumber_mono hjm
    have hnum : Nat.fermatNumber 0 < 5 := by decide
    omega
  · refine ⟨17, next_factor_mem (by norm_num) (by decide), ?_⟩
    intro p hp
    obtain ⟨j, hj, hpd⟩ := factor_from_prefix hp
    have hp_le : p ≤ Nat.fermatNumber j := Nat.le_of_dvd (fermat_pos j) hpd
    have hjm : j ≤ 1 := by omega
    have hmono : Nat.fermatNumber j ≤ Nat.fermatNumber 1 := Nat.fermatNumber_mono hjm
    have hnum : Nat.fermatNumber 1 < 17 := by decide
    omega
  · refine ⟨257, next_factor_mem (by norm_num) (by decide), ?_⟩
    intro p hp
    obtain ⟨j, hj, hpd⟩ := factor_from_prefix hp
    have hp_le : p ≤ Nat.fermatNumber j := Nat.le_of_dvd (fermat_pos j) hpd
    have hjm : j ≤ 2 := by omega
    have hmono : Nat.fermatNumber j ≤ Nat.fermatNumber 2 := Nat.fermatNumber_mono hjm
    have hnum : Nat.fermatNumber 2 < 257 := by decide
    omega
  · refine ⟨65537, next_factor_mem (by norm_num) (by decide), ?_⟩
    intro p hp
    obtain ⟨j, hj, hpd⟩ := factor_from_prefix hp
    have hp_le : p ≤ Nat.fermatNumber j := Nat.le_of_dvd (fermat_pos j) hpd
    have hjm : j ≤ 3 := by omega
    have hmono : Nat.fermatNumber j ≤ Nat.fermatNumber 3 := Nat.fermatNumber_mono hjm
    have hnum : Nat.fermatNumber 3 < 65537 := by decide
    omega
  · refine ⟨6700417, next_factor_mem prime_6700417 (by decide), ?_⟩
    intro p hp
    obtain ⟨j, hj, hpd⟩ := factor_from_prefix hp
    have hp_le : p ≤ Nat.fermatNumber j := Nat.le_of_dvd (fermat_pos j) hpd
    have hjm : j ≤ 4 := by omega
    have hmono : Nat.fermatNumber j ≤ Nat.fermatNumber 4 := Nat.fermatNumber_mono hjm
    have hnum : Nat.fermatNumber 4 < 6700417 := by decide
    omega
  · refine ⟨67280421310721, next_factor_mem prime_67280421310721 (by decide), ?_⟩
    intro p hp
    obtain ⟨j, hj, hpd⟩ := factor_from_prefix hp
    have hp_le : p ≤ Nat.fermatNumber j := Nat.le_of_dvd (fermat_pos j) hpd
    have hjm : j ≤ 5 := by omega
    have hmono : Nat.fermatNumber j ≤ Nat.fermatNumber 5 := Nat.fermatNumber_mono hjm
    have hnum : Nat.fermatNumber 5 < 67280421310721 := by decide
    omega
  · refine ⟨5704689200685129054721, next_factor_mem prime_5704689200685129054721 (by decide), ?_⟩
    intro p hp
    obtain ⟨j, hj, hpd⟩ := factor_from_prefix hp
    have hp_le : p ≤ Nat.fermatNumber j := Nat.le_of_dvd (fermat_pos j) hpd
    have hjm : j ≤ 6 := by omega
    have hmono : Nat.fermatNumber j ≤ Nat.fermatNumber 6 := Nat.fermatNumber_mono hjm
    have hnum : Nat.fermatNumber 6 < 5704689200685129054721 := by decide
    omega

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051179.main := by
  intro h1 h2 n hn
  by_cases h7 : n ≤ 7
  · exact finite_case n hn h7
  · by_cases h11 : n ≤ 11
    · exact h1 n (by omega) h11
    · exact h2 n (by omega)

end OMA.R_oeis_a051179_R2
