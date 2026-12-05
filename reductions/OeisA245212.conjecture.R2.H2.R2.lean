import OMAReductions.R_OeisA245212_conjecture_R2
import Mathlib

/-! Recover the only possible dyadic exponent directly from the odd core. -/

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA245212_conjecture_R2_H2_R2

private abbrev W : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta

private abbrev properWeight (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d * d.divisors.card

private lemma w_mul : W.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

private lemma w_apply (m : ℕ) : W m = ∑ d ∈ m.divisors, d * d.divisors.card := by
  rw [W, mul_zeta_apply]
  simp only [pmul_apply, id_apply, sigma_zero_apply]

private lemma w_split {m : ℕ} (hm : m ≠ 0) : W m = m * σ 0 m + properWeight m := by
  rw [w_apply, ← Nat.insert_self_properDivisors hm,
    sum_insert Nat.self_notMem_properDivisors, sigma_zero_apply, properWeight]

private lemma w_two (a : ℕ) : W (2^a) = a * 2^(a+1) + 1 := by
  rw [w_apply, Nat.sum_divisors_prime_pow Nat.prime_two]
  simp only [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range]
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [sum_range_succ, ih, pow_succ (2 : ℕ) (a+1)]
    ring

private lemma sigma_two (a : ℕ) : σ 1 (2^a) = 2^(a+1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have h : (∑ j ∈ range (a+1), 2^j : ℕ) + 1 = 2^(a+1) := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [sum_range_succ, pow_succ (2 : ℕ) (a+1)]
      omega
  omega

private lemma balance {n : ℕ} (hn : n ≠ 0) (he : OeisA245212.a n = (σ 1 n : ℤ)) :
    W n + σ 1 n = 2*n*(σ 0 n) := by
  have hw := w_split hn
  unfold OeisA245212.a at he
  simp only [sigma_zero_apply] at hw ⊢
  zify at hw ⊢
  simpa [properWeight] using (show (W n : ℤ) + (σ 1 n : ℤ) =
    2 * (n : ℤ) * (n.divisors.card : ℤ) by
      linarith)

private lemma pow_lower (a : ℕ) : a+2 ≤ (2 : ℕ)^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

private lemma recover {a B C : ℕ} (hC : 0 < C)
    (h : (2^(a+1)-1)*B = (a*2^(a+1)+1)*C) : a = (B-1)/C := by
  let P : ℕ := 2^(a+1)
  have hP : a+2 ≤ P := pow_lower a
  change (P-1)*B = (a*P+1)*C at h
  have h0 : (P-1)*a < a*P+1 := by
    rw [Nat.sub_mul, one_mul, mul_comm P a]
    omega
  have h1 : a*P+1 ≤ (P-1)*(a+1) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one, mul_comm P a]
    omega
  have hlo : a*C < B := by
    have hlt := Nat.mul_lt_mul_of_pos_right h0 hC
    rw [← h, mul_assoc] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hhi : B ≤ (a+1)*C := by
    have hh := Nat.mul_le_mul_right C h1
    rw [← h, mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm

/-- For a fixed odd part greater than one, compute the sole candidate exponent. -/
theorem exponent_formula {a m : ℕ} (hm : 1 < m) (hodd : Odd m)
    (he : OeisA245212.a (2^a*m) = (σ 1 (2^a*m) : ℤ)) :
    a = (m * σ 0 m - σ 1 m - 1) / properWeight m := by
  have hm0 : m ≠ 0 := by omega
  have hp : (2^a).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).pow_left _
  have hC : 0 < properWeight m := by
    unfold properWeight
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.mem_properDivisors.mpr ⟨one_dvd _, hm⟩, by simp⟩
  have hs : σ 1 m ≤ m * σ 0 m := by
    rw [sigma_one_apply, sigma_zero_apply]
    calc
      _ ≤ ∑ _d ∈ m.divisors, m := sum_le_sum fun d hd =>
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
      _ = _ := by simp [mul_comm]
  have ht : σ 0 (2^a) = a+1 := by
    rw [sigma_zero_apply, Nat.divisors_prime_pow Nat.prime_two, card_map, card_range]
  have hb := balance (mul_ne_zero (by positivity) hm0) he
  rw [w_mul.map_mul_of_coprime hp, isMultiplicative_sigma.map_mul_of_coprime hp,
    isMultiplicative_sigma.map_mul_of_coprime hp, w_two, sigma_two, ht, w_split hm0] at hb
  let P : ℕ := 2^(a+1)
  let N : ℕ := m * σ 0 m
  let B : ℕ := N - σ 1 m
  have hsB : B + σ 1 m = N := Nat.sub_add_cancel hs
  have hP : 1 ≤ P := (by exact (show 1 ≤ a+2 by omega).trans (pow_lower a))
  have hbal : (a*P+1)*(N+properWeight m)+(P-1)*(σ 1 m) = P*(a+1)*N := by
    calc
      _ = 2 * (2^a*m) * ((a+1)*σ 0 m) := hb
      _ = _ := by simp only [P, N, pow_succ]; ring
  rw [← hsB] at hbal
  apply recover hC
  change (P-1)*B = (a*P+1)*properWeight m
  zify [hP] at hbal ⊢
  linear_combination -hbal

/-- The one dyadic exponent that can satisfy the balance for this odd core. -/
private abbrev candidate (m : ℕ) : ℕ := (m * σ 0 m - σ 1 m - 1) / properWeight m

/-- Recover the only candidate exponent for every nontrivial odd core. -/
def H1 : Prop := ∀ a m : ℕ, Odd m → 1 < m →
    OeisA245212.a (2^a*m) = (σ 1 (2^a*m) : ℤ) → a = candidate m

/-- Test one candidate per odd core within the accepted divisor-count bounds. -/
def H2 : Prop := ∀ t m : ℕ, Odd m → 1 < m → m.divisors.card = t →
    let a := candidate m
    a < t*(2*Nat.log 2 (8*t^3)+2) →
    m ≤ ((2^(a+1)-1)*(a+2)*t^2)^(t-1) →
    OeisA245212.a (2^a*m) ≠ (σ 1 (2^a*m) : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2.H2 := by
  intro recoverExponent finiteCheck t a ha m hm hodd hnontrivial hcount eqn
  have he := recoverExponent a m hodd hnontrivial eqn
  subst a
  exact finiteCheck t m hodd hnontrivial hcount ha hm eqn

end OMA.R_OeisA245212_conjecture_R2_H2_R2
