import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Hypothesis-elimination lemma `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H1`
(prime-power case; *not* progress on A056777 itself)

Step `H1` of the merged reduction `reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.lean`
(credit: @galkatz373) is the elimination of the shape `u + 6 = p ^ e` (`p % 8 = 5`, `e % 8 = 3`) under
the two jump conditions `φ (u+6) = φ u + 12` and `σ 1 (u+6) = σ 1 u + 4` and the hypothesis that `u`
has at least three prime factors with odd exponent.

The informal statement overlaps Choudhury–Wei, *Prime Quadruplets and Jump Conditions on Arithmetic
Functions*, arXiv:2606.10331v4, Theorem 3.1 ("no prime power `n = p^k`, `k ≥ 2`, is a solution").
Credit to that paper for the auxiliary quantity `Q m = m^2 - φ m * σ 1 m` and for the per-prime
estimate `q^(a+1) * (m^2 - σ 1 m * φ m) ≥ m^2` (used in steps 2-3 below): both are taken from
Choudhury–Wei, not claimed as new here. What this file contributes is the Lean-side assembly of the
elimination under the two jump hypotheses, in elementary divisor-sum arithmetic.

Reused with credit: `A56777SigPhi.sigma_mul_totient_le_sq` (`σ 1 n * φ n ≤ n * n`), originally
kernel-checked in `scratch_a56777_sigphi.lean` of this repository.

Proof outline. Write `u + 6 = p^e`. The two hypotheses become the exact identities
`σ 1 u = u + S + 2` and `u - φ u = p^(e-1) + 6`, where `S = 1 + p + … + p^(e-1)`.
1. For every prime `q ∣ u`: `q * (p^(e-1) + 6) ≥ u`, hence `q ≥ p + 2` (using `p ∤ u`).
2. Multiplicativity of `σ`, `φ` plus `σ (q^a) φ (q^a) = q^(a-1)(q^(a+1)-1)` and `σ m φ m ≤ m²`
   give, for every prime `q ∣ u` with `a = u.factorization q`,
   `q^(a+1) * (u^2 - σ u φ u) ≥ u^2`.
3. Multiplying over three prime divisors (there are three, with odd exponent) yields
   `N^3 ≥ u^4` for `N = u^2 - σ u φ u`, because the product of the three `q^(a+1)` divides `u^2`.
4. The exact identities give `N = 4 p^e + 12 S - 3 p^(e-1) - 12 ≤ (4p+12) p^(e-1)`.
5. `e % 8 = 3` forces `e = 3` or `e ≥ 11`. For `e = 3`, the three primes `≥ p+2` give
   `u ≥ (p+2)^3 > p^3 - 6 = u`. For `e ≥ 11`, `(p^e - 6)^4 > ((4p+12) p^(e-1))^3` by a wide margin,
   contradicting `u^4 ≤ N^3 ≤ ((4p+12)p^(e-1))^3`.
-/

namespace W1H1

open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### 0. `σ n * φ n ≤ n * n` (reused with credit from `A56777SigPhi`, `scratch_a56777_sigphi.lean`) -/

theorem geom_sum_mul_pred (p : ℕ) (hp : 2 ≤ p) :
    ∀ m : ℕ, (p - 1) * ∑ k ∈ Finset.range m, p ^ k + 1 = p ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, pow_succ]
    have hp1 : 1 ≤ p := by omega
    have hx : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    have hP : 1 ≤ p ^ j := Nat.one_le_pow j p hp1
    nlinarith [ih, hx, hP]

theorem prime_pow_lt (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    σ 1 (p ^ n) * (p ^ n).totient < p ^ n * p ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hgeom : (p - 1) * σ 1 (p ^ (m + 1)) + 1 = p ^ (m + 2) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    exact geom_sum_mul_pred p hp2 (m + 2)
  have hphi : (p ^ (m + 1)).totient = p ^ m * (p - 1) := Nat.totient_prime_pow_succ hp m
  have hpowb : p ^ (m + 1) * p ^ (m + 1) = p ^ (m + 2) * p ^ m := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hP : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  rw [hphi]
  nlinarith [hgeom, hpowb, hP]

theorem sigma_mul_totient_le_sq (n : ℕ) : σ 1 n * n.totient ≤ n * n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p a hp ha => exact le_of_lt (prime_pow_lt p a hp ha)
  | coprime a b _ _ hab iha ihb =>
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    have h1 : σ 1 a * σ 1 b * (a.totient * b.totient) =
        (σ 1 a * a.totient) * (σ 1 b * b.totient) := by ring
    have h2 : (σ 1 a * a.totient) * (σ 1 b * b.totient) ≤ (a * a) * (b * b) :=
      Nat.mul_le_mul iha ihb
    have h3 : (a * a) * (b * b) = a * b * (a * b) := by ring
    rw [h1]
    exact le_trans h2 (le_of_eq h3)

/-! ### 1. `u ≤ q * (u - φ u)` for a prime `q ∣ u` -/

theorem totient_per_prime (u q : ℕ) (hu0 : u ≠ 0) (hq : q.Prime) (hdvd : q ∣ u) :
    u ≤ q * (u - u.totient) := by
  have hqmem : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hu0⟩
  have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
  have hinv : (q : ℚ) * (q : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq0)
  have hqge2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
  have hq1 : (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := by nlinarith [hinv, hq0, hqge2]
  have key : ∀ x ∈ u.primeFactors, (0 : ℚ) ≤ 1 - (x : ℚ)⁻¹ ∧ (1 : ℚ) - (x : ℚ)⁻¹ ≤ 1 := by
    intro x _hx
    have hx0 : (0 : ℚ) < (x : ℚ) := by
      have := Nat.pos_of_mem_primeFactors ‹x ∈ u.primeFactors›
      exact_mod_cast this
    have hx1 : (1 : ℚ) ≤ (x : ℚ) := by
      have := Nat.pos_of_mem_primeFactors ‹x ∈ u.primeFactors›
      exact_mod_cast this
    have hxi : (x : ℚ) * (x : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hx0)
    constructor
    · nlinarith [hxi, hx0, hx1]
    · have : (0 : ℚ) ≤ (x : ℚ)⁻¹ := by positivity
      linarith
  have hprod : ∏ p ∈ u.primeFactors, (1 - (p : ℚ)⁻¹) ≤ 1 - (q : ℚ)⁻¹ := by
    rw [← Finset.mul_prod_erase u.primeFactors (fun p => (1 - (p : ℚ)⁻¹)) hqmem]
    have hle : ∏ x ∈ u.primeFactors.erase q, (1 - (x : ℚ)⁻¹) ≤ 1 := by
      refine Finset.prod_le_one ?_ ?_
      · intro x hx
        exact (key x (Finset.mem_of_mem_erase hx)).1
      · intro x hx
        exact (key x (Finset.mem_of_mem_erase hx)).2
    calc (1 - (q : ℚ)⁻¹) * ∏ x ∈ u.primeFactors.erase q, (1 - (x : ℚ)⁻¹)
        ≤ (1 - (q : ℚ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hle hq1
      _ = 1 - (q : ℚ)⁻¹ := by ring
  have hstep : (u.totient : ℚ) ≤ (u : ℚ) * (1 - (q : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors u]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  have hmul : (u : ℚ) * (1 - (q : ℚ)⁻¹) * (q : ℚ) = (u : ℚ) * ((q : ℚ) - 1) := by
    field_simp
  have hcast1 : ((u * (q - 1) : ℕ) : ℚ) = (u : ℚ) * ((q : ℚ) - 1) := by
    push_cast
    rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  have hstep2 : ((u.totient * q : ℕ) : ℚ) ≤ ((u * (q - 1) : ℕ) : ℚ) := by
    rw [hcast1]
    push_cast
    calc (u.totient : ℚ) * (q : ℚ) ≤ ((u : ℚ) * (1 - (q : ℚ)⁻¹)) * (q : ℚ) :=
          mul_le_mul_of_nonneg_right hstep (le_of_lt hq0)
      _ = (u : ℚ) * ((q : ℚ) - 1) := hmul
  have hnat : u.totient * q ≤ u * (q - 1) := by exact_mod_cast hstep2
  have hnat2 : q * u.totient ≤ (q - 1) * u := by
    rw [Nat.mul_comm q u.totient, Nat.mul_comm (q - 1) u]
    exact hnat
  have hA : (q - 1) * u = q * u - u := by
    rw [Nat.sub_mul, one_mul]
  have hB : q * (u - u.totient) = q * u - q * u.totient :=
    Nat.mul_sub_left_distrib q u u.totient
  have hC : q * u.totient ≤ q * u - u := by
    rw [← hA]
    exact hnat2
  rw [hB]
  have hqu : u ≤ q * u := by
    have hq1' : 1 ≤ q := hq.one_lt.le
    nlinarith
  calc u = q * u - (q * u - u) := (Nat.sub_sub_self hqu).symm
    _ ≤ q * u - q * u.totient := Nat.sub_le_sub_left hC (q * u)

/-! ### 2. Every prime divisor of `u` is at least `p + 2` -/

theorem q_ge_p_plus_two {u p e q : ℕ} (hu_odd : Odd u) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he3 : 3 ≤ e) (he : u + 6 = p ^ e) (hI2 : u - u.totient = p ^ (e - 1) + 6)
    (hq : q.Prime) (hdvd : q ∣ u) : p + 2 ≤ q := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu_odd
  have hkey : u ≤ q * (p ^ (e - 1) + 6) := by
    have h := totient_per_prime u q hu0 hq hdvd
    rwa [hI2] at h
  set P := p ^ (e - 1) with hP
  have hPe : p ^ e = p * P := by
    rw [hP, ← pow_succ']
    congr 1
    omega
  have hPsq : p * p ≤ P := by
    rw [hP]
    have h2 : 2 ≤ e - 1 := by omega
    simpa [pow_two] using Nat.pow_le_pow_right (by omega : 0 < p) h2
  have hZ : (u : ℤ) ≤ (q : ℤ) * ((P : ℤ) + 6) := by exact_mod_cast hkey
  have huZ : (u : ℤ) + 6 = (p : ℤ) * (P : ℤ) := by
    have h := he
    rw [hPe] at h
    exact_mod_cast h
  have hpZ : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hPsqZ : (p : ℤ) * (p : ℤ) ≤ (P : ℤ) := by exact_mod_cast hPsq
  have hqge : (p : ℤ) - 1 ≤ (q : ℤ) := by
    by_contra hc
    push_neg at hc
    have h1 : (q : ℤ) * ((P : ℤ) + 6) ≤ ((p : ℤ) - 2) * ((P : ℤ) + 6) := by
      have h2 : (q : ℤ) ≤ (p : ℤ) - 2 := by linarith
      have hpos : (0 : ℤ) ≤ (P : ℤ) + 6 := by positivity
      nlinarith
    nlinarith [hZ, huZ, h1, hPsqZ, hpZ]
  have hq1 : p - 1 ≤ q := by
    have h2 : ((p - 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
      push_cast [show 1 ≤ p by omega]
      exact hqge
    exact_mod_cast h2
  have hpdu : ¬ p ∣ u := by
    intro h
    have hu6 : p ∣ u + 6 := by
      rw [he]
      exact ⟨P, hPe⟩
    have h6 : p ∣ (u + 6) - u := Nat.dvd_sub hu6 h
    have h6' : p ∣ 6 := by simpa using h6
    have hple : p ≤ 6 := Nat.le_of_dvd (by decide) h6'
    interval_cases p
    · norm_num at h6'
    · norm_num at hp
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd with h | h
    · exfalso
      rw [h] at hdvd
      exact hu_odd.not_two_dvd_nat hdvd
    · exact Nat.odd_iff.mpr h
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  have hqne : q ≠ p := by
    rintro rfl
    exact hpdu hdvd
  obtain ⟨k, hk⟩ := hqodd
  obtain ⟨j, hj⟩ := hpodd
  omega

/-! ### 3. The per-prime bound `q^(a+1) * (u^2 - σ u * φ u) ≥ u^2` -/

theorem per_prime_bound (u q : ℕ) (hu0 : u ≠ 0) (hq : q.Prime) (hdvd : q ∣ u) :
    u ^ 2 ≤ q ^ (u.factorization q + 1) * (u ^ 2 - σ 1 u * u.totient) := by
  -- `a = u.factorization q ≥ 1`, write `a = a' + 1`.
  have ha1 : 1 ≤ u.factorization q := (hq.dvd_iff_one_le_factorization hu0).mp hdvd
  obtain ⟨a, ha⟩ : ∃ a, u.factorization q = a + 1 := ⟨u.factorization q - 1, by omega⟩
  rw [ha]
  -- Split `u = q ^ (a+1) * m`.
  set m : ℕ := u / q ^ (a + 1) with hmdef
  have hqa : q ^ (a + 1) ∣ u := (hq.pow_dvd_iff_le_factorization hu0).mpr (by omega)
  have hm : q ^ (a + 1) * m = u := by
    rw [hmdef]
    exact Nat.mul_div_cancel' hqa
  -- `q ∤ m`
  have hqm : ¬ q ∣ m := by
    intro hdiv
    have hdvd2 : q ^ (a + 1 + 1) ∣ u := by
      rw [pow_succ, ← hm]
      exact mul_dvd_mul_left _ hdiv
    have hle2 := (hq.pow_dvd_iff_le_factorization hu0).mp hdvd2
    omega
  have hcop : (q ^ (a + 1)).Coprime m :=
    Nat.Coprime.pow_left (a + 1) ((hq.coprime_iff_not_dvd).mpr hqm)
  -- Multiplicativity of `σ` and `φ`.
  have hsig : σ 1 u = σ 1 (q ^ (a + 1)) * σ 1 m := by
    rw [← hm]
    exact ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_sigma hcop
  have hphi : u.totient = (q ^ (a + 1)).totient * m.totient := by
    rw [← hm]
    exact Nat.totient_mul hcop
  -- The reused global bound, applied to `u` and to `m`.
  have hle : σ 1 u * u.totient ≤ u ^ 2 := by
    simpa [pow_two] using sigma_mul_totient_le_sq u
  have hP : σ 1 m * m.totient ≤ m * m := sigma_mul_totient_le_sq m
  -- Closed forms for the prime-power pieces.
  have hgeom : (q - 1) * σ 1 (q ^ (a + 1)) + 1 = q ^ (a + 2) := by
    have e : a + 1 + 1 = a + 2 := by omega
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, e]
    exact geom_sum_mul_pred q hq.two_le (a + 2)
  have hqm1 : (q - 1) * σ 1 (q ^ (a + 1)) = q ^ (a + 2) - 1 := Nat.eq_sub_of_add_eq hgeom
  have hphiq : (q ^ (a + 1)).totient = q ^ a * (q - 1) := Nat.totient_prime_pow_succ hq a
  -- `σ(q^(a+1)) * φ(q^(a+1)) + q^a = q^(a+2) * q^a`
  have hS : σ 1 (q ^ (a + 1)) * (q ^ (a + 1)).totient + q ^ a = q ^ (a + 2) * q ^ a := by
    have h1 : σ 1 (q ^ (a + 1)) * (q ^ a * (q - 1))
        = q ^ a * ((q - 1) * σ 1 (q ^ (a + 1))) := by ring
    have h2 : q ^ a * (q ^ (a + 2) - 1) = q ^ a * q ^ (a + 2) - q ^ a := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hphiq, h1, hqm1, h2,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (pow_pos hq.pos (a + 2)))]
    exact Nat.mul_comm _ _
  -- Additive form of the `σ u * φ u` identity (no truncated subtraction).
  have hSP : σ 1 u * u.totient + q ^ a * (σ 1 m * m.totient)
      = q ^ (a + 2) * q ^ a * (σ 1 m * m.totient) := by
    have h1 : σ 1 u * u.totient
        = (σ 1 (q ^ (a + 1)) * (q ^ (a + 1)).totient) * (σ 1 m * m.totient) := by
      rw [hsig, hphi]
      ring
    rw [h1, ← Nat.add_mul, hS]
  -- `u ^ 2` in the same shape.
  have hU : u ^ 2 = q ^ (a + 2) * (q ^ a * (m * m)) := by
    rw [← hm, mul_pow]
    have e1 : (q ^ (a + 1)) ^ 2 = q ^ (a + 2) * q ^ a := by
      rw [pow_two, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [e1]
    ring
  -- Cast everything to `ℤ` and finish with nonlinear arithmetic.
  have hSPi : ((σ 1 u * u.totient : ℕ) : ℤ) + ((q ^ a : ℕ) : ℤ) * ((σ 1 m * m.totient : ℕ) : ℤ)
      = ((q ^ (a + 2) : ℕ) : ℤ) * ((q ^ a : ℕ) : ℤ) * ((σ 1 m * m.totient : ℕ) : ℤ) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) hSP
    push_cast at h
    exact h
  have hPi : ((σ 1 m * m.totient : ℕ) : ℤ) ≤ ((m * m : ℕ) : ℤ) := by
    exact_mod_cast hP
  have hUi : ((u ^ 2 : ℕ) : ℤ) = ((q ^ (a + 2) : ℕ) : ℤ) * (((q ^ a : ℕ) : ℤ) * ((m * m : ℕ) : ℤ)) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) hU
    push_cast at h
    exact h
  have hSi : ((σ 1 u * u.totient : ℕ) : ℤ) ≤ ((u ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hle
  have hAi : (0 : ℤ) ≤ ((q ^ a : ℕ) : ℤ) := by positivity
  have hBi : (1 : ℤ) ≤ ((q ^ (a + 2) : ℕ) : ℤ) := by
    have h1 : (1 : ℕ) ≤ q ^ (a + 2) := Nat.one_le_pow (a + 2) q hq.pos
    exact_mod_cast h1
  have hkey : ((u ^ 2 : ℕ) : ℤ)
      ≤ ((q ^ (a + 2) : ℕ) : ℤ) * (((u ^ 2 : ℕ) : ℤ) - ((σ 1 u * u.totient : ℕ) : ℤ)) := by
    nlinarith [mul_nonneg (mul_nonneg hAi (by linarith : (0 : ℤ) ≤ ((q ^ (a + 2) : ℕ) : ℤ) - 1))
      (by linarith : (0 : ℤ) ≤ ((m * m : ℕ) : ℤ) - ((σ 1 m * m.totient : ℕ) : ℤ))]
  have hcast : ((u ^ 2 - σ 1 u * u.totient : ℕ) : ℤ)
      = ((u ^ 2 : ℕ) : ℤ) - ((σ 1 u * u.totient : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]
  have hgoal : ((u ^ 2 : ℕ) : ℤ)
      ≤ ((q ^ (a + 2) * (u ^ 2 - σ 1 u * u.totient) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hcast]
    exact hkey
  exact_mod_cast hgoal


/-! ### 4. Three distinct prime divisors, product bounds (helper lemmas, kernel-checked) -/

-- (1) three distinct elements of a finset of cardinality at least three
theorem exists_three {α : Type*} [DecidableEq α] (S : Finset α) (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  Finset.two_lt_card.mp (by omega)

theorem three_primes_prod_le (u q1 q2 q3 : ℕ) (hu0 : u ≠ 0)
    (h1 : q1.Prime) (h2 : q2.Prime) (h3 : q3.Prime)
    (hd1 : q1 ∣ u) (hd2 : q2 ∣ u) (hd3 : q3 ∣ u)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) :
    q1 * q2 * q3 ≤ u := by
  have hc12 : q1.Coprime q2 := (Nat.coprime_primes h1 h2).mpr h12
  have hc13 : q1.Coprime q3 := (Nat.coprime_primes h1 h3).mpr h13
  have hc23 : q2.Coprime q3 := (Nat.coprime_primes h2 h3).mpr h23
  have hdvd : q1 * q2 * q3 ∣ u := by
    have h12' : q1 * q2 ∣ u := hc12.mul_dvd_of_dvd_of_dvd hd1 hd2
    exact (hc13.mul_left hc23).mul_dvd_of_dvd_of_dvd h12' hd3
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd

theorem pow_factorization_dvd (u q : ℕ) : q ^ u.factorization q ∣ u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · by_cases hq : q.Prime
    · exact (hq.pow_dvd_iff_le_factorization hu0).mpr le_rfl
    · rw [Nat.factorization_eq_zero_of_not_prime u hq, pow_zero]
      exact one_dvd u

theorem three_pow_prod_le (u q1 q2 q3 : ℕ) (hu0 : u ≠ 0)
    (h1 : q1.Prime) (h2 : q2.Prime) (h3 : q3.Prime)
    (hd1 : q1 ∣ u) (hd2 : q2 ∣ u) (hd3 : q3 ∣ u)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) :
    q1 ^ u.factorization q1 * q2 ^ u.factorization q2 * q3 ^ u.factorization q3 ≤ u := by
  have hc12 : q1.Coprime q2 := (Nat.coprime_primes h1 h2).mpr h12
  have hc13 : q1.Coprime q3 := (Nat.coprime_primes h1 h3).mpr h13
  have hc23 : q2.Coprime q3 := (Nat.coprime_primes h2 h3).mpr h23
  have hp1 : q1 ^ u.factorization q1 ∣ u := pow_factorization_dvd u q1
  have hp2 : q2 ^ u.factorization q2 ∣ u := pow_factorization_dvd u q2
  have hp3 : q3 ^ u.factorization q3 ∣ u := pow_factorization_dvd u q3
  have hdvd :
      q1 ^ u.factorization q1 * q2 ^ u.factorization q2 * q3 ^ u.factorization q3 ∣ u := by
    have h12' : q1 ^ u.factorization q1 * q2 ^ u.factorization q2 ∣ u :=
      (hc12.pow _ _).mul_dvd_of_dvd_of_dvd hp1 hp2
    exact ((hc13.pow _ _).mul_left (hc23.pow _ _)).mul_dvd_of_dvd_of_dvd h12' hp3
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd

/-! ### 5. Arithmetic margin for `e ≥ 11` (helper, kernel-checked) -/

theorem huge_e (p e : ℕ) (hp : 5 ≤ p) (he : 11 ≤ e) :
    ((4 * p + 12) * p ^ (e - 1)) ^ 3 < (p ^ e - 6) ^ 4 := by
  have he1 : 1 ≤ e := by omega
  have hp1 : 1 ≤ p := by omega
  have hpe : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e-1)+1 from (Nat.sub_add_cancel he1).symm]
    rw [pow_succ]
  have hpA : p * p ^ (e - 1) = p ^ e := by rw [mul_comm]; exact hpe.symm
  have hbig : 48828125 ≤ p ^ e := by
    have h1 : (5:ℕ)^11 ≤ p^11 := by gcongr
    have h2 : p^11 ≤ p^e := by gcongr
    have h3 : (5:ℕ)^11 = 48828125 := by norm_num
    omega
  have hmarg : 5488 < p ^ e := by omega
  have hlin : 4*p + 12 ≤ 7*p := by omega
  have hsq : p ^ e ≤ 2*(p ^ e - 6) := by omega
  have h4 : (p ^ e)^4 ≤ 16*(p ^ e - 6)^4 := by
    have h := Nat.pow_le_pow_left hsq 4
    have h16 : (2*(p ^ e - 6))^4 = 16*(p ^ e - 6)^4 := by
      rw [mul_pow]; norm_num
    linarith
  have hlhs : ((4 * p + 12) * p ^ (e - 1))^3 ≤ 343 * (p ^ e)^3 := by
    have hcube : (4*p + 12)^3 ≤ (7*p)^3 := Nat.pow_le_pow_left hlin 3
    have hstep1 : ((4 * p + 12) * p ^ (e-1))^3 = (4*p + 12)^3 * (p ^ (e-1))^3 := by
      rw [mul_pow]
    have hstep2 : (4*p + 12)^3 * (p ^ (e-1))^3 ≤ (7*p)^3 * (p ^ (e-1))^3 :=
      Nat.mul_le_mul_right _ hcube
    have hstep3 : (7*p)^3 * (p ^ (e-1))^3 = 343 * (p ^ e)^3 := by
      rw [← mul_pow, show (7*p) * p ^ (e-1) = 7 * p ^ e by rw [mul_assoc, hpA], mul_pow]
      norm_num
    linarith
  have key : 16 * ((4 * p + 12) * p ^ (e - 1))^3 < 16 * (p ^ e - 6)^4 := by
    have h5 : 16 * ((4 * p + 12) * p ^ (e - 1))^3 ≤ 16 * (343 * (p ^ e)^3) := by gcongr
    have h6 : 16 * (343 * (p ^ e)^3) = 5488 * (p ^ e)^3 := by ring
    have h7 : 5488 * (p ^ e)^3 < (p ^ e) * (p ^ e)^3 :=
      Nat.mul_lt_mul_of_pos_right hmarg (by positivity)
    have h8 : (p ^ e) * (p ^ e)^3 = (p ^ e)^4 := by ring
    linarith
  exact Nat.lt_of_mul_lt_mul_left key

/-! ### 5. Final arithmetic: `e = 3` and `e ≥ 11` -/

/-! ### 6. The elimination -/

theorem main : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H1 := by
  intro u p e hu_odd hu1 hp hp8 he8 heq hφ hσ hcard
  have hp5 : 5 ≤ p := by
    have ht := hp.two_le
    have h2 : (2 : ℕ) % 8 = 2 := by norm_num
    have h3 : (3 : ℕ) % 8 = 3 := by norm_num
    omega
  have he3 : 3 ≤ e := by omega
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu_odd
  set S : ℕ := ∑ k ∈ Finset.range e, p ^ k with hS
  set P : ℕ := p ^ (e - 1) with hP
  set T : ℕ := p ^ e with hT
  have hSp : (p - 1) * S + 1 = T := by
    rw [hS, hT]
    exact geom_sum_mul_pred p (by omega) e
  have hTP : T = P * p := by
    rw [hT, hP, ← pow_succ]
    congr 1
    omega
  have hT6 : u + 6 = T := by rw [hT]; exact heq
  have hpm : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
  have hP1 : 1 ≤ P := by
    rw [hP]; exact Nat.one_le_pow _ p (by omega)
  -- (I1)
  have hI1 : σ 1 u = u + S + 2 := by
    have h := hσ
    rw [heq, ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at h
    omega
  -- (I2)
  have hI2 : u.totient + P + 6 = u := by
    have h := hφ
    rw [heq, Nat.totient_prime_pow hp (by omega : 0 < e), ← hP] at h
    have hPe : P * (p - 1) = P * p - P := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hPT : P ≤ T := by
      rw [hTP]; exact Nat.le_mul_of_pos_right P (by omega)
    rw [hPe, ← hTP, ← hT6] at h
    omega
  have hI2' : u - u.totient = P + 6 := by omega
  -- three distinct prime divisors
  obtain ⟨q1, hq1S, q2, hq2S, q3, hq3S, h12, h13, h23⟩ :=
    exists_three (u.primeFactors.filter fun q => Odd (u.factorization q)) hcard
  have hq1p : q1.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq1S).1).1
  have hq1d : q1 ∣ u := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq1S).1).2.1
  have hq2p : q2.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq2S).1).1
  have hq2d : q2 ∣ u := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq2S).1).2.1
  have hq3p : q3.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq3S).1).1
  have hq3d : q3 ∣ u := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq3S).1).2.1
  -- per prime bound
  have hb1 : u ^ 2 ≤ q1 ^ (u.factorization q1 + 1) * (u ^ 2 - σ 1 u * u.totient) :=
    per_prime_bound u q1 hu0 hq1p hq1d
  have hb2 : u ^ 2 ≤ q2 ^ (u.factorization q2 + 1) * (u ^ 2 - σ 1 u * u.totient) :=
    per_prime_bound u q2 hu0 hq2p hq2d
  have hb3 : u ^ 2 ≤ q3 ^ (u.factorization q3 + 1) * (u ^ 2 - σ 1 u * u.totient) :=
    per_prime_bound u q3 hu0 hq3p hq3d
  set N : ℕ := u ^ 2 - σ 1 u * u.totient with hN
  have hsig : σ 1 u * u.totient ≤ u ^ 2 := by
    have h := sigma_mul_totient_le_sq u
    linarith
  have hNd : N + σ 1 u * u.totient = u ^ 2 := by
    rw [hN]
    exact Nat.sub_add_cancel hsig
  -- product bound Y1 Y2 Y3 ≤ u^2
  have hYle : q1 ^ (u.factorization q1 + 1) * q2 ^ (u.factorization q2 + 1)
      * q3 ^ (u.factorization q3 + 1) ≤ u ^ 2 := by
    have ha := three_pow_prod_le u q1 q2 q3 hu0 hq1p hq2p hq3p hq1d hq2d hq3d h12 h13 h23
    have hb := three_primes_prod_le u q1 q2 q3 hu0 hq1p hq2p hq3p hq1d hq2d hq3d h12 h13 h23
    have he1 : q1 ^ (u.factorization q1 + 1) * q2 ^ (u.factorization q2 + 1)
        * q3 ^ (u.factorization q3 + 1)
        = (q1 ^ u.factorization q1 * q2 ^ u.factorization q2 * q3 ^ u.factorization q3)
          * (q1 * q2 * q3) := by
      rw [pow_succ q1, pow_succ q2, pow_succ q3]
      ring
    rw [he1]
    calc _ ≤ u * u := Nat.mul_le_mul ha hb
      _ = u ^ 2 := by ring
  -- N^3 ≥ u^4
  have hb1' : u ^ 2 ≤ q1 ^ (u.factorization q1 + 1) * N := by rw [hN]; exact hb1
  have hb2' : u ^ 2 ≤ q2 ^ (u.factorization q2 + 1) * N := by rw [hN]; exact hb2
  have hb3' : u ^ 2 ≤ q3 ^ (u.factorization q3 + 1) * N := by rw [hN]; exact hb3
  have hmul3 : (u ^ 2) ^ 3 ≤ (q1 ^ (u.factorization q1 + 1) * q2 ^ (u.factorization q2 + 1)
      * q3 ^ (u.factorization q3 + 1)) * N ^ 3 := by
    have h1 : u ^ 2 * u ^ 2 * u ^ 2 ≤ (q1 ^ (u.factorization q1 + 1) * N)
        * (q2 ^ (u.factorization q2 + 1) * N) * (q3 ^ (u.factorization q3 + 1) * N) :=
      Nat.mul_le_mul (Nat.mul_le_mul hb1' hb2') hb3'
    calc (u ^ 2) ^ 3 = u ^ 2 * u ^ 2 * u ^ 2 := by ring
      _ ≤ _ := h1
      _ = (q1 ^ (u.factorization q1 + 1) * q2 ^ (u.factorization q2 + 1)
            * q3 ^ (u.factorization q3 + 1)) * N ^ 3 := by ring
  have hN3 : u ^ 4 ≤ N ^ 3 := by
    have h1 : (u ^ 2) ^ 3 ≤ u ^ 2 * N ^ 3 := le_trans hmul3 (Nat.mul_le_mul_right _ hYle)
    have h2 : (u ^ 2) ^ 3 = u ^ 4 * u ^ 2 := by ring
    have h3 : u ^ 2 * N ^ 3 = N ^ 3 * u ^ 2 := by ring
    rw [h2, h3] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  -- N ≤ (4p+12) P
  obtain ⟨a, ha⟩ : ∃ a, a + P + 6 = u := ⟨u - (P + 6), Nat.sub_add_cancel (by omega : P + 6 ≤ u)⟩
  have hNa : N + (S + 2) * a = u * (P + 6) := by
    have hNd' : N + (u + S + 2) * a = u ^ 2 := by
      have h1 : u.totient = a := by omega
      rw [← h1, ← hI1]
      exact hNd
    have hdist : (u + S + 2) * a = u * a + (S + 2) * a := by ring
    have hu : u ^ 2 = u * a + u * (P + 6) := by
      have h1 : u = a + (P + 6) := by omega
      rw [h1]
      ring
    linarith [hNd', hdist, hu]
  have hmul : (p - 1) * (S + 2) = P * p + 2 * p - 3 := by
    have h1 : (p - 1) * (S + 2) = (p - 1) * S + (p - 1) * 2 := by ring
    have h3 : (p - 1) * 2 = 2 * p - 2 := by
      rw [Nat.sub_mul]
      ring
    omega
  have hkey : (p - 1) * N + (P * p + 2 * p - 3) * a = (p - 1) * (u * (P + 6)) := by
    have h1 : (p - 1) * (N + (S + 2) * a) = (p - 1) * (u * (P + 6)) := by rw [hNa]
    have h2 : (p - 1) * (N + (S + 2) * a) = (p - 1) * N + (p - 1) * (S + 2) * a := by ring
    rw [h2, hmul] at h1
    exact h1
  have hp1 : 1 ≤ p := by omega
  have hsub1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hsub2 : ((P * p + 2 * p - 3 : ℕ) : ℤ) = (P : ℤ) * (p : ℤ) + 2 * (p : ℤ) - 3 := by
    have h3 : 3 ≤ P * p + 2 * p := by nlinarith [hP1, hp5]
    rw [Nat.cast_sub h3]
    push_cast
    ring
  have hkeyZ : (N : ℤ) * ((p : ℤ) - 1) + ((P : ℤ) * (p : ℤ) + 2 * (p : ℤ) - 3) * (a : ℤ)
      = ((p : ℤ) - 1) * ((u : ℤ) * ((P : ℤ) + 6)) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hkey
    push_cast at h
    rw [← hsub1, ← hsub2]
    simpa [Nat.cast_mul, mul_comm] using h
  have huZ : (u : ℤ) + 6 = (P : ℤ) * (p : ℤ) := by
    have h : u + 6 = P * p := by rw [hT6, hTP]
    exact_mod_cast h
  have haZ : (a : ℤ) + (P : ℤ) + 6 = (u : ℤ) := by exact_mod_cast ha
  have haP : (a : ℤ) + 12 = (P : ℤ) * ((p : ℤ) - 1) := by nlinarith only [haZ, huZ, hsub1]
  have hid : (N : ℤ) * ((p : ℤ) - 1)
      = (4 * (p : ℤ) ^ 2 + 5 * (p : ℤ) + 3) * (P : ℤ) - 12 * (p : ℤ) := by
    nlinarith only [hkeyZ, haZ, haP, hsub1]
  have hpZ : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hPZ : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP1
  have hle : (4 * (p : ℤ) ^ 2 + 5 * (p : ℤ) + 3) * (P : ℤ) - 12 * (p : ℤ)
      ≤ ((p : ℤ) - 1) * ((4 * (p : ℤ) + 12) * (P : ℤ)) := by
    nlinarith only [hpZ, hPZ]
  have hfinalZ : (N : ℤ) * ((p : ℤ) - 1) ≤ ((p : ℤ) - 1) * ((4 * (p : ℤ) + 12) * (P : ℤ)) := by
    linarith only [hid, hle]
  have hNbZ : (N : ℤ) ≤ (4 * (p : ℤ) + 12) * (P : ℤ) := by
    have hp1Z : (0 : ℤ) < (p : ℤ) - 1 := by linarith only [hpZ]
    nlinarith only [hfinalZ, hp1Z]
  have hNb : N ≤ (4 * p + 12) * P := by
    have h : ((N : ℕ) : ℤ) ≤ ((↑((4 * p + 12) * P) : ℤ)) := by
      push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      exact hNbZ
    exact Int.ofNat_le.mp h
  -- case split on e
  by_cases heq3 : e = 3
  · have hu3 : u = p ^ 3 - 6 := by rw [heq3] at hT; omega
    have h1 := q_ge_p_plus_two hu_odd hp hp5 he3 heq hI2' hq1p hq1d
    have h2 := q_ge_p_plus_two hu_odd hp hp5 he3 heq hI2' hq2p hq2d
    have h3 := q_ge_p_plus_two hu_odd hp hp5 he3 heq hI2' hq3p hq3d
    have hprod := three_primes_prod_le u q1 q2 q3 hu0 hq1p hq2p hq3p hq1d hq2d hq3d h12 h13 h23
    have h12 : (p + 2) * (p + 2) ≤ q1 * q2 := Nat.mul_le_mul h1 h2
    have h3ge : (p + 2) ^ 3 ≤ q1 * q2 * q3 := by
      calc (p + 2) ^ 3 = (p + 2) * (p + 2) * (p + 2) := by ring
        _ ≤ q1 * q2 * (p + 2) := Nat.mul_le_mul_right _ h12
        _ ≤ q1 * q2 * q3 := Nat.mul_le_mul_left _ h3
    have hle : (p + 2) ^ 3 ≤ u := le_trans h3ge hprod
    have hgt : p ^ 3 - 6 < (p + 2) ^ 3 := by
      have h6 : p ^ 3 - 6 ≤ p ^ 3 := Nat.sub_le _ _
      have hp3 : p ^ 3 < (p + 2) ^ 3 :=
        Nat.pow_lt_pow_left (by omega : p < p + 2) (by omega : 3 ≠ 0)
      omega
    omega
  · have he11 : 11 ≤ e := by omega
    have hbig := huge_e p e hp5 he11
    have hT6' : u + 6 = p ^ e := heq
    have hmono : N ^ 3 ≤ ((4 * p + 12) * P) ^ 3 := Nat.pow_le_pow_left hNb 3
    have hpe : p ^ e - 6 = u := by rw [← hT6', Nat.add_sub_cancel]
    have hlt : u ^ 4 < u ^ 4 := by
      calc u ^ 4 ≤ N ^ 3 := hN3
        _ ≤ ((4 * p + 12) * P) ^ 3 := hmono
        _ < (p ^ e - 6) ^ 4 := hbig
        _ = u ^ 4 := by rw [hpe]
    exact (lt_irrefl (u ^ 4)) hlt

end W1H1

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H1 := W1H1.main
