import OMAStatements.S_oeis_a179874
import Mathlib

namespace OMA.A179874Proof

open Finset ArithmeticFunction
open OMA.S_oeis_a179874

/-- Sum of the Moebius function over the divisors. -/
theorem sum_mu (n : ℕ) (_hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at h
  rw [h, one_apply]

/-- Reindexing the multiples of d up to h. -/
theorem sum_multiples (f : ℕ → ℤ) (h d : ℕ) (hd : 0 < d) :
    ∑ k ∈ (Icc 1 h).filter (fun k => d ∣ k), f k = ∑ j ∈ Icc 1 (h / d), f (d * j) := by
  symm
  apply Finset.sum_bij (fun j _ => d * j)
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hd (by omega), ?_⟩, dvd_mul_right d j⟩
    calc d * j ≤ d * (h / d) := Nat.mul_le_mul_left d hj.2
      _ ≤ h := Nat.mul_div_le h d
  · intro j _ j' _ hjj
    exact Nat.eq_of_mul_eq_mul_left hd hjj
  · intro k hk
    rw [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, j, rfl⟩ := hk
    refine ⟨j, ?_, rfl⟩
    rw [mem_Icc]
    refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hk1), ?_⟩
    rw [Nat.le_div_iff_mul_le hd]
    linarith
  · intro j _
    rfl

/-- Moebius sieve for sums over the residues coprime to h. -/
theorem sieve (f : ℕ → ℤ) (h : ℕ) (hh : 0 < h) :
    ∑ k ∈ (Icc 1 h).filter (fun k => Nat.gcd k h = 1), f k
      = ∑ d ∈ h.divisors, (moebius d : ℤ) * ∑ j ∈ Icc 1 (h / d), f (d * j) := by
  have e1 : ∀ k ∈ Icc 1 h, (if Nat.gcd k h = 1 then f k else 0)
      = ∑ d ∈ h.divisors, if d ∣ k then (moebius d : ℤ) * f k else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    have hg : Nat.gcd k h ≠ 0 := by
      intro h0
      rw [Nat.gcd_eq_zero_iff] at h0
      omega
    have hdiv : h.divisors.filter (fun d => d ∣ k) = (Nat.gcd k h).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨⟨h2, h1⟩, hg⟩
      · rintro ⟨⟨h2, h1⟩, _⟩
        exact ⟨⟨h1, by omega⟩, h2⟩
    rw [← Finset.sum_filter, hdiv, ← Finset.sum_mul, sum_mu _ hg]
    split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl e1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_multiples f h d hd0]

theorem sum_id (e : ℕ) : 2 * ∑ j ∈ Icc 1 e, (j : ℤ) = e * (e + 1) := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

theorem sum_sq (e : ℕ) : 6 * ∑ j ∈ Icc 1 e, (j : ℤ) ^ 2 = e * (e + 1) * (2 * e + 1) := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- The sum of mu(d) * d over the divisors. -/
def P (h : ℕ) : ℤ := ∑ d ∈ h.divisors, (moebius d : ℤ) * (d : ℤ)

/-- The sum of mu(d) * (h/d) over the divisors, which is the totient. -/
theorem sum_mu_div (h : ℕ) (hh : 0 < h) :
    ∑ d ∈ h.divisors, (moebius d : ℤ) * ((h / d : ℕ) : ℤ) = (Nat.totient h : ℤ) := by
  have key := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (Nat.totient n : ℤ))
    (g := fun n => (n : ℤ))).1 (by
      intro n _
      have := Nat.sum_totient n
      exact_mod_cast this) h hh
  rw [← key]
  exact (Nat.sum_divisorsAntidiagonal (fun i j => (moebius i : ℤ) * (j : ℤ))).symm

theorem S1_formula (h : ℕ) (hh : 2 ≤ h) : 2 * (S1 h : ℤ) = h * Nat.totient h := by
  have e : (S1 h : ℤ) = ∑ k ∈ (Icc 1 h).filter (fun k => Nat.gcd k h = 1), (k : ℤ) := by
    unfold S1
    push_cast
    rfl
  rw [e, sieve (fun k => (k : ℤ)) h (by omega), Finset.mul_sum, ← sum_mu_div h (by omega),
    Finset.mul_sum]
  have h0 : ∑ d ∈ h.divisors, (moebius d : ℤ) = 0 := by
    rw [sum_mu h (by omega), if_neg (by omega)]
  have : ∀ d ∈ h.divisors, 2 * ((moebius d : ℤ) * ∑ j ∈ Icc 1 (h / d), ((d * j : ℕ) : ℤ))
      = (h : ℤ) * ((moebius d : ℤ) * ((h / d : ℕ) : ℤ)) + (h : ℤ) * (moebius d : ℤ) := by
    intro d hd
    have hdv : d ∣ h := Nat.dvd_of_mem_divisors hd
    have hde : (d : ℤ) * ((h / d : ℕ) : ℤ) = h := by
      exact_mod_cast Nat.mul_div_cancel' hdv
    have s := sum_id (h / d)
    generalize ((h / d : ℕ) : ℤ) = E at *
    push_cast
    rw [← Finset.mul_sum]
    generalize ∑ j ∈ Icc 1 (h / d), (j : ℤ) = T at *
    rw [← hde]
    linear_combination (moebius d : ℤ) * (d : ℤ) * s
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0]
  ring

theorem S2_formula (h : ℕ) (hh : 2 ≤ h) :
    6 * (S2 h : ℤ) = 2 * h ^ 2 * Nat.totient h + h * P h := by
  have e : (S2 h : ℤ) = ∑ k ∈ (Icc 1 h).filter (fun k => Nat.gcd k h = 1), (k : ℤ) ^ 2 := by
    unfold S2
    push_cast
    rfl
  rw [e, sieve (fun k => (k : ℤ) ^ 2) h (by omega), Finset.mul_sum, ← sum_mu_div h (by omega),
    P, Finset.mul_sum, Finset.mul_sum]
  have h0 : ∑ d ∈ h.divisors, (moebius d : ℤ) = 0 := by
    rw [sum_mu h (by omega), if_neg (by omega)]
  have : ∀ d ∈ h.divisors, 6 * ((moebius d : ℤ) * ∑ j ∈ Icc 1 (h / d), ((d * j : ℕ) : ℤ) ^ 2)
      = 2 * (h : ℤ) ^ 2 * ((moebius d : ℤ) * ((h / d : ℕ) : ℤ))
        + (h : ℤ) * ((moebius d : ℤ) * (d : ℤ)) + 3 * (h : ℤ) ^ 2 * (moebius d : ℤ) := by
    intro d hd
    have hdv : d ∣ h := Nat.dvd_of_mem_divisors hd
    have hde : (d : ℤ) * ((h / d : ℕ) : ℤ) = h := by
      exact_mod_cast Nat.mul_div_cancel' hdv
    have s := sum_sq (h / d)
    generalize ((h / d : ℕ) : ℤ) = E at *
    push_cast
    simp only [mul_pow]
    rw [← Finset.mul_sum]
    generalize ∑ j ∈ Icc 1 (h / d), (j : ℤ) ^ 2 = T at *
    rw [← hde]
    linear_combination (moebius d : ℤ) * (d : ℤ) ^ 2 * s
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h0]
  ring

/-- P(h) = product over the prime factors of (1 - p). -/
theorem P_eq (h : ℕ) (hh : 0 < h) : P h = ∏ p ∈ h.primeFactors, (1 - (p : ℤ)) := by
  set r : ℕ := ∏ p ∈ h.primeFactors, p with hr
  have hrdvd : r ∣ h := Nat.prod_primeFactors_dvd h
  have hrsq : Squarefree r := by
    rw [hr, ← Nat.radical_eq_prod_primeFactors]
    exact UniqueFactorizationMonoid.squarefree_radical
  have hrpf : r.primeFactors = h.primeFactors :=
    Nat.primeFactors_prod_primeFactors h
  have key := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
    (R := ℤ) ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
    (isMultiplicative_id.natCast) hrsq
  simp only [natCoe_apply, id_apply] at key
  rw [hrpf] at key
  rw [key, P]
  symm
  apply Finset.sum_subset (Nat.divisors_subset_of_dvd hh.ne' hrdvd)
  intro d hd hd'
  have hdh : d ∣ h := Nat.dvd_of_mem_divisors hd
  have hnsq : ¬ Squarefree d := by
    intro hsq
    apply hd'
    rw [Nat.mem_divisors]
    refine ⟨?_, hrsq.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hr]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdh hh.ne')
  rw [moebius_eq_zero_of_not_squarefree hnsq]
  simp

theorem odd_of_mem (v : ℕ) (hv : v ∈ V) : Odd v := by
  obtain ⟨h, hh, hv⟩ := hv
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by omega
    subst this
    have a1 : S1 1 = 1 := by decide
    have a2 : S2 1 = 1 := by decide
    rw [a1, a2] at hv
    have : v = 1 := by omega
    rw [this]
    exact odd_one
  · have f1 := S1_formula h h2
    have f2 := S2_formula h h2
    have hvz : (v : ℤ) * (S1 h : ℤ) = (S2 h : ℤ) := by exact_mod_cast hv
    rw [P_eq h (by omega)] at f2
    set Q : ℕ := ∏ p ∈ h.primeFactors, (p - 1) with hQ
    set m : ℕ := h / ∏ p ∈ h.primeFactors, p with hm
    have hphi : Nat.totient h = m * Q := Nat.totient_eq_div_primeFactors_mul h
    have hQpos : 0 < Q := by
      apply Finset.prod_pos
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    have hprod : ∏ p ∈ h.primeFactors, (1 - (p : ℤ)) = (-1) ^ h.primeFactors.card * (Q : ℤ) := by
      rw [hQ, Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).one_le
      push_cast [this]
      ring
    rw [hprod, hphi] at f2
    rw [hphi] at f1
    push_cast at f1 f2
    have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have hQ0 : (Q : ℤ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have key : (m : ℤ) * (3 * v - 2 * h) = (-1) ^ h.primeFactors.card := by
      apply mul_left_cancel₀ hQ0
      apply mul_left_cancel₀ hh0
      linear_combination -(3 * (v : ℤ)) * f1 + f2 + 6 * hvz
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    have hev : Even ((m : ℤ) * (3 * v - 2 * h)) := by
      apply Even.mul_left
      apply Even.sub
      · exact Even.mul_left (by exact_mod_cast hodd) _
      · exact even_two_mul _
    rw [key] at hev
    have : Odd ((-1 : ℤ) ^ h.primeFactors.card) := Odd.pow (by decide)
    exact (Int.not_even_iff_odd.2 this) hev

theorem V_infinite : V.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (3 * N + 3) (q := 3) (a := 2)
    (by norm_num) (by norm_num)
  have hp3 : p % 3 = 2 := hmod
  refine ⟨(2 * p - 1) / 3, ⟨p, hp.one_le, ?_⟩, by omega⟩
  have hv3 : 3 * (((2 * p - 1) / 3 : ℕ) : ℤ) = 2 * p - 1 := by
    have : 3 * ((2 * p - 1) / 3) + 1 = 2 * p := by omega
    have : (3 : ℤ) * ((2 * p - 1) / 3 : ℕ) + 1 = 2 * p := by exact_mod_cast this
    linarith
  generalize (2 * p - 1) / 3 = v at hv3
  have f1 := S1_formula p hp.two_le
  have f2 := S2_formula p hp.two_le
  rw [P_eq p hp.pos, hp.primeFactors, Finset.prod_singleton] at f2
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le] at f1 f2
  push_cast at f1 f2
  have : (6 : ℤ) * ((v : ℤ) * (S1 p : ℤ)) = 6 * (S2 p : ℤ) := by
    linear_combination (3 * (v : ℤ)) * f1 - f2 + (p : ℤ) * ((p : ℤ) - 1) * hv3
  have : (v : ℤ) * (S1 p : ℤ) = (S2 p : ℤ) := by linarith
  exact_mod_cast this

end OMA.A179874Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179874.main := by
  intro n _
  exact OMA.A179874Proof.odd_of_mem _ (Nat.nth_mem_of_infinite OMA.A179874Proof.V_infinite (n - 1))
