import OMAReductions.R_Erdos1052_erdos_1052_R4
import Mathlib

/-!
# Rational Reciprocal-Sum Conservation and 2-Adic Valuation Cap for Repeated Odd Prime Factors

Reduces `Erdos1052.erdos_1052.R4.H2` (uniform bound on the number of repeated odd prime
factors `p ^ e ∥ n` with `e ≥ 2` in a unitary perfect number `n`) via exact rational
product conservation and 2-adic valuation counting, completely independent of the
even-vs-odd exponent parity split (`R4.H2.R1`):

1. **Unconditional evenness (`unitary_perfect_even`)**: Every unitary perfect number `n`
   satisfies `2 ∈ n.primeFactors` and `1 ≤ n.factorization 2`.
2. **Exact 2-adic valuation cap (`repeated_card_le_two_val_add_one`)**: Every odd prime
   factor `p ∈ R_2(n) = {p ∈ n.primeFactors | p ≠ 2 ∧ 2 ≤ n.factorization p}` contributes
   at least one factor of `2` to `∏ (1 + p^{v_p(n)}) = 2 * n`, forcing
   `R_2(n).card ≤ n.factorization 2 + 1`.
3. **Exact repeated-power lower bound (`nine_le_repeated_ppow`)**: Every `p ∈ R_2(n)` has
   `p ≥ 3` and `n.factorization p ≥ 2`, hence `9 ≤ p ^ n.factorization p`.
4. **Exact rational product deficit (`repeated_rational_prod_cap`)**: Separating the `2`-part
   from `∏_{p ∈ n.primeFactors} (1 + 1 / p^{v_p(n)}) = 2` yields
   `(1 + (1 : ℚ) / (2 ^ n.factorization 2 : ℚ)) * ∏ p ∈ R_2(n), (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ)) ≤ 2`.

This splits `Erdos1052.erdos_1052.R4.H2` cleanly into:
- `H1`: The rational Bernoulli product inequality `1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x)`
  for nonnegative rational weights `f`, together with the derived reciprocal-sum cap
  `∑ p ∈ R_2(n), (1 : ℚ) / (p ^ n.factorization p : ℚ) ≤ ((2 ^ a : ℚ) - 1) / ((2 ^ a : ℚ) + 1)`.
- `H2`: Uniform bound on `R_2(n).card` among even unitary perfect numbers equipped with
  `R_2(n).card ≤ n.factorization 2 + 1`, `∀ p ∈ R_2(n), 9 ≤ p ^ n.factorization p`, and
  the exact reciprocal-sum cap `∑ p ∈ R_2(n), 1 / p^{v_p(n)} ≤ (2^a - 1) / (2^a + 1)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq prod_ppow_eq one_le_prod_aux)

/-- Rational Bernoulli product inequality and reciprocal-sum deficit bound:
for every finite set `S : Finset ℕ` and nonnegative rational weights `f : ℕ → ℚ`,
`1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x)`; consequently, whenever `1 ≤ a` and
`(1 + (1 : ℚ) / (2 ^ a : ℚ)) * ∏ x ∈ S, (1 + f x) ≤ 2`, we have
`∑ x ∈ S, f x ≤ ((2 : ℚ) ^ a - 1) / ((2 : ℚ) ^ a + 1)`. -/
def H1 : Prop :=
  (∀ (S : Finset ℕ) (f : ℕ → ℚ), (∀ x ∈ S, 0 ≤ f x) →
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x)) ∧
  (∀ (a : ℕ) (S : Finset ℕ) (f : ℕ → ℚ), 1 ≤ a → (∀ x ∈ S, 0 ≤ f x) →
    (1 + (1 : ℚ) / ((2 : ℚ) ^ a)) * ∏ x ∈ S, (1 + f x) ≤ 2 →
    ∑ x ∈ S, f x ≤ ((2 : ℚ) ^ a - 1) / ((2 : ℚ) ^ a + 1))

/-- Uniform bound on repeated odd prime factors `R_2(n)` among even unitary perfect numbers
carrying their 2-adic valuation cap `|R_2(n)| ≤ n.factorization 2 + 1`, repeated-power lower
bound `9 ≤ p ^ n.factorization p`, and rational reciprocal-sum deficit bound. -/
def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let R2 := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
    let a := n.factorization 2
    1 ≤ a → R2.card ≤ a + 1 →
    (∀ p ∈ R2, 9 ≤ p ^ n.factorization p) →
    ∑ p ∈ R2, (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) ≤
      ((2 : ℚ) ^ a - 1) / ((2 : ℚ) ^ a + 1) →
    R2.card ≤ K₂

/-- Every unitary perfect number `n` is even (`2 ∈ n.primeFactors` and `1 ≤ n.factorization 2`). -/
theorem unitary_perfect_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors ∧ 1 ≤ n.factorization 2 := by
  have hpos : 0 < n := hn.2
  have hbal := balance_eq hn
  have h2dvd : 2 ∣ n := by
    by_contra h2ndvd
    have hall_even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
      obtain ⟨t, ht⟩ := (hpP.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact ⟨t + 1, by omega⟩
    have h2pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hbal]
      calc
        2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
        _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
              Finset.prod_dvd_prod_of_dvd _ _ hall_even
    have hcard_le1 : n.primeFactors.card ≤ 1 := by
      by_contra hge2
      have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans h2pow
      obtain ⟨k, hk⟩ := h4
      exact h2ndvd ⟨k, by omega⟩
    interval_cases hc : n.primeFactors.card
    · have hEmpty : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc
      rw [hEmpty, Finset.prod_empty] at hbal
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
      have hpmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hpP : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
      have h2le : 2 ≤ n := hpP.two_le.trans (Nat.le_of_dvd hpos (Nat.mem_primeFactors.mp hpmem).2.1)
      have hpe_le : p ^ n.factorization p ≤ n := Nat.le_of_dvd hpos (Nat.ordProj_dvd n p)
      rw [hp_eq, Finset.prod_singleton] at hbal
      omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have h2pos : 1 ≤ n.factorization 2 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ h2mem))
  exact ⟨h2mem, h2pos⟩

/-- Exact 2-adic valuation cap: `R_2(n).card ≤ n.factorization 2 + 1`. -/
theorem repeated_card_le_two_val_add_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card ≤
      n.factorization 2 + 1 := by
  let R2 := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  have hpos : 0 < n := hn.2
  have hbal := balance_eq hn
  have heven : ∀ p ∈ R2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp_pf, hp2, _⟩ := Finset.mem_filter.mp hp
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
    obtain ⟨t, ht⟩ := (hpP.odd_of_ne_two hp2).pow (n := n.factorization p)
    exact ⟨t + 1, by omega⟩
  have h2pow_R2 : 2 ^ R2.card ∣ ∏ p ∈ R2, (1 + p ^ n.factorization p) := by
    calc
      2 ^ R2.card = ∏ _p ∈ R2, 2 := by rw [Finset.prod_const]
      _ ∣ ∏ p ∈ R2, (1 + p ^ n.factorization p) := Finset.prod_dvd_prod_of_dvd _ _ heven
  have hprod_dvd : ∏ p ∈ R2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ n.primeFactors)
  have h2pow_2n : 2 ^ R2.card ∣ 2 * n := h2pow_R2.trans hprod_dvd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h2pow_2n
  rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hle
  dsimp only [R2] at hle
  omega

/-- Every repeated odd prime power satisfies `9 ≤ p ^ n.factorization p`. -/
lemma nine_le_repeated_ppow {n p : ℕ}
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)) :
    9 ≤ p ^ n.factorization p := by
  obtain ⟨hp_pf, hp2, he2⟩ := Finset.mem_filter.mp hp
  have hpP : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
  have hp3 : 3 ≤ p := by
    have := hpP.two_le
    omega
  calc
    9 = 3 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he2

/-- Exact rational Euler product cap for repeated odd prime factors:
`(1 + 1 / 2^a) * ∏_{p ∈ R_2(n)} (1 + 1 / p^{v_p(n)}) ≤ 2`. -/
theorem repeated_rational_prod_cap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1 + (1 : ℚ) / ((2 : ℚ) ^ n.factorization 2)) *
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
        (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) ≤ 2 := by
  have hpos : 0 < n := hn.2
  have hbal := balance_eq hn
  have hppow := prod_ppow_eq hpos.ne'
  have hfull : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
    have hq_pos : ∀ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      intro p hp
      have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
      exact_mod_cast (pow_pos hpP.pos (n.factorization p)).ne'
    have hprod_ne : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hq_pos
    have hmul :
        (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) *
          (∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) =
        2 * (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      have hterm :
          ∏ p ∈ n.primeFactors,
            ((p ^ n.factorization p : ℕ) : ℚ) * (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) =
          ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hne := hq_pos p hp
        push_cast
        field_simp [hne]
        ring
      rw [hterm]
      have hL : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = (2 * n : ℚ) := by
        exact_mod_cast hbal
      have hR : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
        exact_mod_cast hppow
      rw [hL, hR]
    exact mul_left_cancel₀ hprod_ne (by linarith)
  have h2mem := (unitary_perfect_even hn).1
  let R2 := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  have h2notR2 : 2 ∉ R2 := by simp [R2]
  have hsub : insert 2 R2 ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpR2
    · exact h2mem
    · exact (Finset.mem_filter.mp hpR2).1
  have hsplit :
      ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) =
        (∏ p ∈ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) *
        (∏ p ∈ n.primeFactors \ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hge1 : 1 ≤ ∏ p ∈ n.primeFactors \ insert 2 R2,
      (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) := by
    refine Finset.one_le_prod fun p _ => ?_
    have : (0 : ℚ) ≤ (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by positivity
    linarith
  have hnonneg : 0 ≤ ∏ p ∈ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) := by
    refine Finset.prod_nonneg fun p _ => by positivity
  have hle : ∏ p ∈ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) ≤ 2 := by
    calc
      ∏ p ∈ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))
          = (∏ p ∈ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) * 1 :=
            (mul_one _).symm
      _ ≤ (∏ p ∈ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) *
          (∏ p ∈ n.primeFactors \ insert 2 R2, (1 + (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) :=
            mul_le_mul_of_nonneg_left hge1 hnonneg
      _ = 2 := by rw [← hsplit, hfull]
  rw [Finset.prod_insert h2notR2] at hle
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle

/-- Main reduction: the rational Bernoulli reciprocal-sum cap (`H1`) and constrained
repeated-prime finiteness (`H2`) imply `OMA.R_Erdos1052_erdos_1052_R4.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4.H2 := by
  intro h1 h2
  obtain ⟨K₂, hK₂⟩ := h2
  refine ⟨K₂, fun n hn => ?_⟩
  have ha1 := (unitary_perfect_even hn).2
  have hcap := repeated_card_le_two_val_add_one hn
  have hprod := repeated_rational_prod_cap hn
  have hrec := h1.2 (n.factorization 2)
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p))
    (fun p => (1 : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))
    ha1 (fun p _ => by positivity) hprod
  exact hK₂ n hn ha1 hcap (fun p hp => nine_le_repeated_ppow hp) hrec

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2
