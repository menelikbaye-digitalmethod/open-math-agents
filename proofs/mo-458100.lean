import OMAStatements.S_mo_458100
import Mathlib

/-!
Proof of questions 1) and 2) of mo-458100.
Credit: @t1c1
Author: Thomas Ciszek

For real `x`, `exp(2πix)` equals its conjugate `exp(-2πix)` exactly when `2x` is an integer, so
`d ∈ C(n)` means `2 K_n(d, e) ∈ ℤ` for every divisor `e` of `n`. For a divisor `a` of `n` the sum
in `K_n(a, b)` may run over all primes of `n`. At a prime power, `K(p^i, p^j) = ij/(a+1)`; taking
`j = 1` forces `i = 0` or `2i = a + 1`, and conversely `2i = a + 1` gives `2K = j`. For `n = d d₂`
with `gcd(d, d₂) = 1`, `K_n(xy, e₁e₂) = K_d(x, e₁) + K_d₂(y, e₂)` when `x, e₁ ∣ d` and
`y, e₂ ∣ d₂`, and `K` vanishes when one argument is `1`, so the condition splits over the factors.
-/

namespace OMA.P_mo_458100
open OMA.S_mo_458100
open ComplexConjugate
open scoped Pointwise

/-- `exp(2πix)` is self-conjugate exactly when `2x` is an integer. -/
theorem exp_conj_iff (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      conj (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) ↔ ∃ m : ℤ, 2 * x = m := by
  rw [← Complex.exp_conj, Complex.exp_eq_exp_iff_exists_int]
  have hc : conj (2 * Real.pi * Complex.I * (x : ℂ)) = -(2 * Real.pi * Complex.I * (x : ℂ)) := by
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hc]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2x : (2 * x : ℂ) = m := by
      have h2 : (2 * Real.pi * Complex.I) * (2 * x - m) = 0 := by linear_combination hm
      rcases mul_eq_zero.1 h2 with h | h
      · simp [Complex.I_ne_zero, hpi] at h
      · linear_combination h
    exact_mod_cast h2x
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2x : (2 * x : ℂ) = m := by exact_mod_cast hm
    linear_combination (2 * Real.pi * Complex.I) * h2x

/-- Membership in `C n` as an integrality condition on `2 K`. -/
theorem mem_C (n d : ℕ) : d ∈ C n ↔ d ∣ n ∧ ∀ e, e ∣ n → ∃ m : ℤ, 2 * K n d e = m :=
  and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => exp_conj_iff _

/-- For `a ∣ n`, the sum defining `K n a b` may run over all prime factors of `n`. -/
theorem K_eq (n a b : ℕ) (hn : n ≠ 0) (ha : a ∣ n) :
    K n a b = ∑ p ∈ n.primeFactors,
      (padicValNat p a * padicValNat p b : ℝ) / (padicValNat p n + 1) := by
  unfold K
  have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hn ha
  apply Finset.sum_subset (Nat.primeFactors_mono ((Nat.gcd_dvd_left a b).trans ha) hn)
  intro p hp hpg
  have hpp : p.Prime := (Nat.mem_primeFactors.1 hp).1
  have hg : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)).ne'
  have hnd : ¬ p ∣ Nat.gcd a b := fun h => hpg (Nat.mem_primeFactors.2 ⟨hpp, h, hg⟩)
  have hor : ¬ p ∣ a ∨ ¬ p ∣ b := by
    by_contra h
    exact hnd (Nat.dvd_gcd (not_not.1 (not_or.1 h).1) (not_not.1 (not_or.1 h).2))
  have := Fact.mk hpp
  rcases hor with h | h <;> simp [padicValNat.eq_zero_of_not_dvd h]

theorem K_one_right (n a : ℕ) : K n a 1 = 0 := by simp [K]

/-- At a prime power, `K (p ^ a) (p ^ i) (p ^ j) = i * j / (a + 1)`. -/
theorem K_pow (p a i j : ℕ) (hp : p.Prime) (hi : i ≤ a) (hj : j ≤ a) :
    K (p ^ a) (p ^ i) (p ^ j) = (i * j : ℝ) / (a + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp [K]
  have := Fact.mk hp
  rw [K_eq _ _ _ (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow p hi),
    Nat.primeFactors_prime_pow ha.ne' hp, Finset.sum_singleton]
  simp

/-- The arithmetic core of question 2). -/
theorem arith (a i : ℕ) (hi : i ≤ a) :
    (∀ j ≤ a, ∃ m : ℤ, 2 * ((i * j : ℝ) / (a + 1)) = m) ↔ (i = 0 ∨ 2 * i = a + 1) := by
  have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · exact Or.inl h0
    right
    obtain ⟨m, hm⟩ := h 1 (by omega)
    rw [Nat.cast_one, mul_one, mul_div_assoc', div_eq_iff ha1] at hm
    have hz : (2 * i : ℤ) = m * (a + 1) := by exact_mod_cast hm
    have hi' : (i : ℤ) ≤ a := by exact_mod_cast hi
    have hp' : (1 : ℤ) ≤ i := by exact_mod_cast hpos
    have h0 : (0 : ℤ) ≤ a := by positivity
    have hm1 : m = 1 := by
      have : 0 < m := by nlinarith
      have : m < 2 := by nlinarith
      omega
    subst hm1
    omega
  · rintro (h0 | h2) j _
    · exact ⟨0, by simp [h0]⟩
    · refine ⟨j, ?_⟩
      have h2' : (2 * i : ℝ) = a + 1 := by exact_mod_cast h2
      rw [mul_div_assoc', div_eq_iff ha1]
      linear_combination (j : ℝ) * h2'

/-- Question 2). -/
theorem C_pow (p a : ℕ) (hp : p.Prime) :
    C (p ^ a) = if Even a then {1} else {1, p ^ ((a + 1) / 2)} := by
  have key : ∀ i ≤ a, p ^ i ∈ C (p ^ a) ↔ (i = 0 ∨ 2 * i = a + 1) := by
    intro i hi
    rw [mem_C, ← arith a i hi]
    constructor
    · rintro ⟨_, h⟩ j hj
      have := h (p ^ j) (pow_dvd_pow p hj)
      rwa [K_pow p a i j hp hi hj] at this
    · intro h
      refine ⟨pow_dvd_pow p hi, fun e he => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 he
      rw [K_pow p a i j hp hi hj]
      exact h j hj
  have one_mem : 1 ∈ C (p ^ a) := by
    simpa using (key 0 (Nat.zero_le _)).2 (Or.inl rfl)
  ext d
  constructor
  · intro hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd.1
    rcases (key i hi).1 hd with h0 | h2
    · subst h0
      split_ifs <;> simp
    · have hodd : ¬ Even a := by
        rintro ⟨k, rfl⟩
        omega
      rw [if_neg hodd]
      obtain rfl : i = (a + 1) / 2 := by omega
      simp
  · intro hd
    split_ifs at hd with he
    · rw [Set.mem_singleton_iff] at hd
      subst hd
      exact one_mem
    · rcases hd with rfl | hd
      · exact one_mem
      · rw [Set.mem_singleton_iff] at hd
        subst hd
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
        apply (key _ (by omega)).2
        right
        omega

/-- Over coprime factors `d, d₂`, `K` splits as a sum. -/
theorem K_mul (d d₂ x y e₁ e₂ : ℕ) (hd : d ≠ 0) (hd₂ : d₂ ≠ 0) (hc : Nat.Coprime d d₂)
    (hx : x ∣ d) (hy : y ∣ d₂) (he₁ : e₁ ∣ d) (he₂ : e₂ ∣ d₂) :
    K (d * d₂) (x * y) (e₁ * e₂) = K d x e₁ + K d₂ y e₂ := by
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero hd hx
  have hy0 : y ≠ 0 := ne_zero_of_dvd_ne_zero hd₂ hy
  have he₁0 : e₁ ≠ 0 := ne_zero_of_dvd_ne_zero hd he₁
  have he₂0 : e₂ ≠ 0 := ne_zero_of_dvd_ne_zero hd₂ he₂
  rw [K_eq _ _ _ (mul_ne_zero hd hd₂) (mul_dvd_mul hx hy),
    K_eq _ _ _ hd hx, K_eq _ _ _ hd₂ hy, hc.primeFactors_mul,
    Finset.sum_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    have := Fact.mk hpp
    have hpd₂ : ¬ p ∣ d₂ := fun h => by
      have := Nat.dvd_gcd hpd h
      rw [hc.gcd_eq_one] at this
      exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
    rw [padicValNat.mul hx0 hy0, padicValNat.mul he₁0 he₂0, padicValNat.mul hd hd₂,
      padicValNat.eq_zero_of_not_dvd (fun h => hpd₂ (h.trans hy)),
      padicValNat.eq_zero_of_not_dvd (fun h => hpd₂ (h.trans he₂)),
      padicValNat.eq_zero_of_not_dvd hpd₂]
    simp
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpp, hpd₂, -⟩ := Nat.mem_primeFactors.1 hp
    have := Fact.mk hpp
    have hpd : ¬ p ∣ d := fun h => by
      have := Nat.dvd_gcd h hpd₂
      rw [hc.gcd_eq_one] at this
      exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
    rw [padicValNat.mul hx0 hy0, padicValNat.mul he₁0 he₂0, padicValNat.mul hd hd₂,
      padicValNat.eq_zero_of_not_dvd (fun h => hpd (h.trans hx)),
      padicValNat.eq_zero_of_not_dvd (fun h => hpd (h.trans he₁)),
      padicValNat.eq_zero_of_not_dvd hpd]
    simp

/-- Question 1). -/
theorem C_mul (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : d ∈ U n) : C d * C (n / d) = C n := by
  obtain ⟨⟨d₂, rfl⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hn
  have hd₂0 : d₂ ≠ 0 := by
    rintro rfl
    simp at hn
  rw [Nat.mul_div_cancel_left d₂ (Nat.pos_of_ne_zero hd0)] at hc ⊢
  ext z
  rw [Set.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_C] at hx hy ⊢
    refine ⟨mul_dvd_mul hx.1 hy.1, fun e he => ?_⟩
    obtain ⟨e₁, e₂, he₁, he₂, rfl⟩ := Nat.dvd_mul.1 he
    obtain ⟨m₁, hm₁⟩ := hx.2 e₁ he₁
    obtain ⟨m₂, hm₂⟩ := hy.2 e₂ he₂
    refine ⟨m₁ + m₂, ?_⟩
    rw [K_mul d d₂ x y e₁ e₂ hd0 hd₂0 hc hx.1 hy.1 he₁ he₂]
    push_cast
    linarith
  · intro hz
    rw [mem_C] at hz
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.1 hz.1
    refine ⟨x, ?_, y, ?_, rfl⟩
    · rw [mem_C]
      refine ⟨hx, fun e he => ?_⟩
      obtain ⟨m, hm⟩ := hz.2 (e * 1) (mul_dvd_mul he (one_dvd _))
      rw [K_mul d d₂ x y e 1 hd0 hd₂0 hc hx hy he (one_dvd _), K_one_right, add_zero] at hm
      exact ⟨m, hm⟩
    · rw [mem_C]
      refine ⟨hy, fun e he => ?_⟩
      obtain ⟨m, hm⟩ := hz.2 (1 * e) (mul_dvd_mul (one_dvd _) he)
      rw [K_mul d d₂ x y 1 e hd0 hd₂0 hc hx hy (one_dvd _) he, K_one_right, zero_add] at hm
      exact ⟨m, hm⟩

theorem main : type_of% @OMA.S_mo_458100.main := ⟨C_mul, fun p a hp => C_pow p a hp⟩

end OMA.P_mo_458100

theorem OMA.solution : type_of% @OMA.S_mo_458100.main := OMA.P_mo_458100.main
