import OMAStatements.S_oeis_a322202
import Mathlib

/-!
Proof of the A322202 conjecture (Euler transform of A123611).

Both sides satisfy the same recurrence once the weights agree:
* `c_closed`: A322201(n) = Sum_{d|n} n/d * binomial(2d, d), by extracting the coefficient of
  x^n*y^n in (x^m + y^m)^j with the binomial theorem;
* `euler_weight`: Sum_{d|n} d*A123611(d) = A322201(n), by Sum_{m|N} phi(m) = N (Dirichlet
  convolution, associativity);
* `a_succ`: the chain rule for exp(L) gives (n+1)*a(n+1) = Sum_k A322201(k+1)*a(n-k).
-/

namespace A322202P

open OMA.S_oeis_a322202 Finset

private lemma coeff_pow (m j n : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 n + Finsupp.single 1 n)
      ((MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) ℚ) ^ j)
    = ∑ i ∈ range (j + 1),
        if m * i = n ∧ m * (j - i) = n then (Nat.choose j i : ℚ) else 0 := by
  rw [add_pow, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((MvPolynomial.X 0 ^ m) ^ i * (MvPolynomial.X 1 ^ m) ^ (j - i) *
      (Nat.choose j i : MvPolynomial (Fin 2) ℚ))
      = MvPolynomial.monomial (Finsupp.single 0 (m * i) + Finsupp.single 1 (m * (j - i)))
          (Nat.choose j i : ℚ) := by
    rw [← pow_mul, ← pow_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      show (Nat.choose j i : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (Nat.choose j i : ℚ) by simp,
      MvPolynomial.C_apply, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
    simp
  rw [h, MvPolynomial.coeff_monomial]
  have hc : (Finsupp.single (0 : Fin 2) (m * i) + Finsupp.single (1 : Fin 2) (m * (j - i))
      = Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) n)
      ↔ (m * i = n ∧ m * (j - i) = n) := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  simp only [hc]

private lemma inner (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 (2 * n), (1 / (j : ℚ)) * ∑ i ∈ range (j + 1),
        (if m * i = n ∧ m * (j - i) = n then (Nat.choose j i : ℚ) else 0)
    = if m ∣ n then (1 / ((2 * (n / m) : ℕ) : ℚ)) * (Nat.choose (2 * (n / m)) (n / m) : ℚ)
      else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; simp at hn
      · exact h0
    have hmq : m * q / m = q := Nat.mul_div_cancel_left q (by omega)
    rw [hmq]
    rw [Finset.sum_eq_single (2 * q)]
    · rw [Finset.sum_eq_single q]
      · have : 2 * q - q = q := by omega
        simp [this]
      · intro i _ hi
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hi (Nat.eq_of_mul_eq_mul_left (by omega) h1)
      · intro hh
        exact absurd (Finset.mem_range.mpr (by omega)) hh
    · intro j _ hj
      rw [Finset.sum_eq_zero, mul_zero]
      intro i hi
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have e1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h1
      have e2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h2
      omega
    · intro hh
      refine absurd (Finset.mem_Icc.mpr ⟨by omega, ?_⟩) hh
      have : q ≤ m * q := Nat.le_mul_of_pos_left q (by omega)
      omega
  · apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact h ⟨i, h1.symm⟩

private lemma c_closed (n : ℕ) (hn : 1 ≤ n) :
    c n = ∑ d ∈ n.divisors, (n : ℚ) / d * (Nat.choose (2 * d) d : ℚ) := by
  unfold c
  have h1 : ∀ m ∈ Icc 1 n, (∑ j ∈ Icc 1 (2 * n),
      (1 / (j : ℚ)) * MvPolynomial.coeff (Finsupp.single 0 n + Finsupp.single 1 n)
        ((MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) ℚ) ^ j))
      = if m ∣ n then (1 / ((2 * (n / m) : ℕ) : ℚ)) * (Nat.choose (2 * (n / m)) (n / m) : ℚ)
        else 0 := by
    intro m hm
    rw [← inner m n (Finset.mem_Icc.mp hm).1 hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_pow]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h2 : (Icc 1 n).filter (fun m => m ∣ n) = n.divisors := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
  rw [h2, Nat.sum_div_divisors n
    (fun d => (1 / ((2 * d : ℕ) : ℚ)) * (Nat.choose (2 * d) d : ℚ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  push_cast
  field_simp

/-- Euler's totient as an arithmetic function. -/
private def phiA : ArithmeticFunction ℕ := ⟨Nat.totient, by simp⟩

/-- Central binomial coefficients as an arithmetic function. -/
private def cbA : ArithmeticFunction ℕ := ⟨fun e => if e = 0 then 0 else Nat.choose (2 * e) e, by simp⟩

private lemma phi_zeta (k : ℕ) : (phiA * ArithmeticFunction.zeta) k = k := by
  rw [ArithmeticFunction.mul_zeta_apply]
  exact Nat.sum_totient k

private lemma nat_identity (n : ℕ) :
    ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, Nat.choose (2 * e) e * Nat.totient (d / e)
      = ∑ e ∈ n.divisors, Nat.choose (2 * e) e * (n / e) := by
  have key : ((cbA * phiA) * ArithmeticFunction.zeta) n
      = (cbA * (phiA * ArithmeticFunction.zeta)) n := by rw [mul_assoc]
  rw [ArithmeticFunction.mul_zeta_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => cbA x * (phiA * ArithmeticFunction.zeta) y)] at key
  have hL : ∀ d ∈ n.divisors, (cbA * phiA) d
      = ∑ e ∈ d.divisors, Nat.choose (2 * e) e * Nat.totient (d / e) := by
    intro d _
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => cbA x * phiA y)]
    refine Finset.sum_congr rfl fun e he => ?_
    have h0 : e ≠ 0 := Nat.pos_of_mem_divisors he |>.ne'
    have hp : phiA (d / e) = Nat.totient (d / e) := rfl
    have hcb : cbA e = Nat.choose (2 * e) e := by
      show (if e = 0 then 0 else Nat.choose (2 * e) e) = _
      rw [if_neg h0]
    rw [hp, hcb]
  rw [← Finset.sum_congr rfl hL, key]
  refine Finset.sum_congr rfl fun e he => ?_
  have : e ≠ 0 := Nat.pos_of_mem_divisors he |>.ne'
  rw [phi_zeta]
  simp [cbA, this]

private lemma euler_weight (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℚ) * A123611 d = c n := by
  rw [c_closed n hn]
  have h1 : ∀ d ∈ n.divisors, (d : ℚ) * A123611 d
      = ((∑ e ∈ d.divisors, Nat.choose (2 * e) e * Nat.totient (d / e) : ℕ) : ℚ) := by
    intro d hd
    have hd0 : d ≠ 0 := Nat.pos_of_mem_divisors hd |>.ne'
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    unfold A123611
    rw [if_neg hd0]
    push_cast
    rw [Finset.sum_congr rfl fun e _ => mul_comm _ _]
    field_simp
  rw [Finset.sum_congr rfl h1, ← Nat.cast_sum, nat_identity]
  push_cast
  refine Finset.sum_congr rfl fun e he => ?_
  have hdv : e ∣ n := Nat.dvd_of_mem_divisors he
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  rw [Nat.cast_div hdv he0]
  ring

open PowerSeries in
private lemma a_zero : a 0 = 1 := by
  unfold a
  have hL : HasSubst (PowerSeries.mk fun k => c k / k : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_zero_eq_constantCoeff_apply]
  erw [constantCoeff_subst hL]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : constantCoeff (PowerSeries.mk fun k => c k / k : ℚ⟦X⟧) = 0 := by simp
    simp [hd]
    exact Or.inr h0

open PowerSeries in
private lemma a_succ (n : ℕ) :
    a (n + 1) * (n + 1) = ∑ k ∈ range (n + 1), c (k + 1) * a (n - k) := by
  have hL : HasSubst (PowerSeries.mk fun k => c k / k : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hd := derivative_subst (f := exp ℚ) hL
  rw [derivative_exp, mul_comm] at hd
  have hc := congrArg (coeff n) hd
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (d⁄dX ℚ (PowerSeries.mk fun k => c k / k : ℚ⟦X⟧)) *
      coeff j ((exp ℚ).subst (PowerSeries.mk fun k => c k / k : ℚ⟦X⟧)))] at hc
  unfold a
  rw [hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_derivative, coeff_mk]
  have : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp

theorem all (n : ℕ) : a n = eulerTransform A123611 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [a_zero, eulerTransform]
    · rw [eulerTransform, eq_div_iff (by positivity), a_succ,
        Fin.sum_univ_eq_sum_range (fun k => (∑ d ∈ (k + 1).divisors, (d : ℚ) * A123611 d) *
          eulerTransform A123611 (n - k)) (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [euler_weight (k + 1) (by omega), ih (n - k) (by omega)]

end A322202P

theorem OMA.solution : type_of% @OMA.S_oeis_a322202.main := A322202P.all
