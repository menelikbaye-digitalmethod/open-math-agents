import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

/-!
# A 3-adic restriction on the fixed core and the exponent of two

Credit: @pRizz

Each odd prime power p^e in the fixed core with p = 2 modulo 3 and e odd
uses at least 1 + v₃(e) of the numerator's 3-adic budget. The total
budget is at most max(v₃(c), 1), since 3 can occur in the simple support
only when absent from the fixed core. For odd a, the factor 1 + 2^a
uses at least 1 + v₃(a) more. The hypotheses below retain only admissible
cores, and the odd branch retains only admissible exponents.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R4

open Finset

private lemma factorization_prod_at {α : Type*} {S : Finset α} {g : α → ℕ}
    (hnz : ∀ x ∈ S, g x ≠ 0) (q : ℕ) :
    (∏ x ∈ S, g x).factorization q = ∑ x ∈ S, (g x).factorization q := by
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]

private lemma prime_product_valuation {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [factorization_prod_at (fun p hp => (hS p hp).ne_zero)]
  calc
    _ = ∑ p ∈ S, if p = q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hS p hp).factorization]
      simp [Finsupp.single_apply, eq_comm]
    _ = _ := by simp

/-- Prime-by-prime valuation identity for the entire balance. -/
theorem balance_valuation {b u : ℕ} {S : Finset ℕ}
    (hb : b ≠ 0) (hu : u ≠ 0) (hS : ∀ p ∈ S, p.Prime) (q : ℕ)
    (hbalance : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)) :
    u.factorization q + (∑ p ∈ S, (1 + p).factorization q) =
      (2 * b).factorization q + (if q ∈ S then 1 else 0) := by
  have hU : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hP : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have hv := congrArg (fun m : ℕ => m.factorization q) hbalance
  rw [Nat.factorization_mul hu hU, Nat.factorization_mul (mul_ne_zero (by decide) hb) hP,
    Finsupp.add_apply, Finsupp.add_apply,
    factorization_prod_at (fun p _ => by omega), prime_product_valuation hS] at hv
  exact hv

private lemma numerator_pos (b : ℕ) : 0 < (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)) := by
  exact Finset.prod_pos (fun p _ => by omega)

theorem split_numerator {a c : ℕ} (ha : a ≠ 0) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) = (1 + 2 ^ a) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hc0 : c ≠ 0 := by
    obtain ⟨d, hd⟩ := hc
    omega
  have hcn : ¬ 2 ∣ c := by
    rintro ⟨d, hd⟩
    obtain ⟨e, he⟩ := hc
    omega
  have hnot : 2 ∉ c.primeFactors := fun h => hcn (Nat.dvd_of_mem_primeFactors h)
  have hpow : 2 ^ a ≠ 0 := by positivity
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hcn, add_zero]
  have hpval {p : ℕ} (hp : p ∈ c.primeFactors) :
      (2 ^ a * c).factorization p = c.factorization p := by
    have hne : p ≠ 2 := fun h => hnot (h ▸ hp)
    have hd : ¬ p ∣ 2 ^ a := by
      intro h
      exact hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp
        ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow h))
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
  rw [Nat.primeFactors_mul hpow hc0, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hnot, h2]
  congr 1
  exact Finset.prod_congr rfl (fun p hp => by rw [hpval hp])

private lemma three_dvd_odd_power_add_one {r d : ℕ} (hr : r % 3 = 2) (hd : Odd d) :
    3 ∣ 1 + r ^ d := by
  have hmod : r ≡ 2 [MOD 3] := by exact hr
  have hdmod : 2 ^ d ≡ 2 [MOD 3] := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_succ, pow_mul]
    simpa using ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k).mul (Nat.ModEq.refl 2)
  have hsum : 1 + r ^ d ≡ 0 [MOD 3] :=
    ((Nat.ModEq.refl 1).add ((hmod.pow d).trans hdmod)).trans (by decide)
  exact Nat.modEq_zero_iff_dvd.mp hsum

private lemma cube_add_one_step {x : ℕ} (hx : 3 ∣ 1 + x) :
    3 * (1 + x) ∣ 1 + x ^ 3 := by
  have hx0 := Nat.dvd_iff_mod_eq_zero.mp hx
  let k := x / 3
  have heq : x = 3 * k + 2 := by dsimp [k]; omega
  refine ⟨3 * k^2 + 3 * k + 1, ?_⟩
  rw [heq]
  ring

/-- Iterating the cube factor gives an explicit 3-adic cost. -/
theorem three_pow_dvd {r d : ℕ} (hr : r % 3 = 2) (hd : Odd d) (k : ℕ) :
    3 ^ (k + 1) ∣ 1 + r ^ (3 ^ k * d) := by
  induction k with
  | zero => simpa using three_dvd_odd_power_add_one hr hd
  | succ k ih =>
    have hx : 3 ∣ 1 + r ^ (3 ^ k * d) := (dvd_pow_self 3 (by omega)).trans ih
    have he : 3 ^ (k + 1) * d = (3 ^ k * d) * 3 := by rw [pow_succ]; ring
    rw [pow_succ' 3 (k + 1), he, pow_mul]
    exact (Nat.mul_dvd_mul_left 3 ih).trans (cube_add_one_step hx)

theorem three_exponent_cost {r e : ℕ} (hr : r % 3 = 2) (he : Odd e) :
    e.factorization 3 + 1 ≤ (1 + r ^ e).factorization 3 := by
  have hf := Nat.ordProj_mul_ordCompl_eq_self e 3
  have hod : Odd (ordCompl[3] e) := (Nat.odd_mul.mp (hf ▸ he)).2
  have hdiv := three_pow_dvd hr hod (e.factorization 3)
  rw [hf] at hdiv
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hdiv

theorem three_core_budget {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbalance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ((∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p))).factorization 3 ≤ max (c.factorization 3) 1 := by
  have hc0 : c ≠ 0 := by
    obtain ⟨d, hd⟩ := hc
    omega
  have hb : 2 ^ a * c ≠ 0 := mul_ne_zero (by positivity) hc0
  have hn3 : ¬ 3 ∣ 2 ^ a := by
    intro hd
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)
  have hn3' : ¬ 3 ∣ 2 := by decide
  have hv := balance_valuation hb (numerator_pos _).ne' (fun p hp => (hS p hp).1) 3 hbalance
  have hvalue : (2 * (2 ^ a * c)).factorization 3 = c.factorization 3 := by
    rw [Nat.factorization_mul (by decide) hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn3', zero_add,
      Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn3, zero_add]
  rw [hvalue] at hv
  by_cases h3S : 3 ∈ S
  · have h3c : ¬ 3 ∣ c := fun h => (hS 3 h3S).2 (h.trans (dvd_mul_left _ _))
    rw [Nat.factorization_eq_zero_of_not_dvd h3c, if_pos h3S, zero_add] at hv
    exact (Nat.le_add_right _ _ |>.trans_eq hv).trans (le_max_right _ _)
  · rw [if_neg h3S, add_zero] at hv
    exact (Nat.le_add_right _ _ |>.trans_eq hv).trans (le_max_left _ _)

/-- The fixed numerator and an odd exponent of two share the same 3-adic
budget. A factor of three already spent by the fixed core is unavailable
to the odd exponent. -/
theorem odd_exponent_budget {a c : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbalance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))).factorization 3 + a.factorization 3 + 1 ≤ max (c.factorization 3) 1 := by
  have ha0 : a ≠ 0 := by obtain ⟨d, hd⟩ := ha; omega
  have hv := three_core_budget hc hS hbalance
  rw [split_numerator ha0 hc, Nat.factorization_mul (by positivity) (numerator_pos _).ne',
    Finsupp.add_apply] at hv
  have hlow := three_exponent_cost (r := 2) (by decide) ha
  omega

theorem fixed_cost_le (c : ℕ) : (∑ p ∈ c.primeFactors,
      if p % 3 = 2 ∧ Odd (c.factorization p) then (c.factorization p).factorization 3 + 1 else 0) ≤ ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))).factorization 3 := by
  rw [factorization_prod_at (fun p _ => by omega)]
  apply Finset.sum_le_sum
  intro p _
  split
  next h => exact three_exponent_cost h.1 h.2
  next => exact Nat.zero_le _

/-- An effective budget depending on c alone. When a is odd, its exponent
of three adds an extra term, independently of which simple primes occur. -/
theorem weighted_core_budget {a c : ℕ} {S : Finset ℕ}
    (ha : a ≠ 0) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbalance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∑ p ∈ c.primeFactors,
      if p % 3 = 2 ∧ Odd (c.factorization p) then (c.factorization p).factorization 3 + 1 else 0) ≤ max (c.factorization 3) 1 ∧
      (Odd a → (∑ p ∈ c.primeFactors,
      if p % 3 = 2 ∧ Odd (c.factorization p) then (c.factorization p).factorization 3 + 1 else 0) + a.factorization 3 + 1 ≤ max (c.factorization 3) 1) := by
  have hcost := fixed_cost_le c
  have htot := three_core_budget hc hS hbalance
  rw [split_numerator ha hc, Nat.factorization_mul (by positivity) (numerator_pos _).ne',
    Finsupp.add_apply] at htot
  refine ⟨by omega, fun hodd => ?_⟩
  have ho := odd_exponent_budget hodd hc hS hbalance
  omega

/-- Even exponents, with a fixed core whose 3-adic cost fits the budget. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∑ p ∈ c.primeFactors,
      if p % 3 = 2 ∧ Odd (c.factorization p) then (c.factorization p).factorization 3 + 1 else 0)
      ≤ max (c.factorization 3) 1 →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Even a →
      ∀ p ∈ S,
        ((S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).image
          (fun q => orderOf (2 : ZMod q))).card ≤ L

/-- Odd exponents, with room for their own 3-adic cost as well. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∑ p ∈ c.primeFactors,
      if p % 3 = 2 ∧ Odd (c.factorization p) then (c.factorization p).factorization 3 + 1 else 0)
      ≤ max (c.factorization 3) 1 →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Odd a →
      (∑ p ∈ c.primeFactors,
        if p % 3 = 2 ∧ Odd (c.factorization p) then (c.factorization p).factorization 3 + 1 else 0)
        + a.factorization 3 + 1 ≤ max (c.factorization 3) 1 →
      ∀ p ∈ S,
        ((S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).image
          (fun q => orderOf (2 : ZMod q))).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H2 := by
  classical
  intro h1 h2 c hc hpowerful
  let cost := ∑ p ∈ c.primeFactors,
    if p % 3 = 2 ∧ Odd (c.factorization p) then (c.factorization p).factorization 3 + 1 else 0
  by_cases hcost : cost ≤ max (c.factorization 3) 1
  · obtain ⟨L1, hL1⟩ := h1 c hc hpowerful hcost
    obtain ⟨L2, hL2⟩ := h2 c hc hpowerful hcost
    refine ⟨max L1 L2, ?_⟩
    intro a S b u ha hsize hrange hS hbal p hp
    rcases Nat.even_or_odd a with he | ho
    · exact (hL1 a S ha hsize hrange hS hbal he p hp).trans (le_max_left _ _)
    · have hbudget := weighted_core_budget (a := a) (c := c) (S := S) (by omega) hc hS hbal
      exact (hL2 a S ha hsize hrange hS hbal ho (hbudget.2 ho) p hp).trans (le_max_right _ _)
  · refine ⟨0, ?_⟩
    intro a S b u ha _ _ hS hbal _ _
    have hbudget := weighted_core_budget (a := a) (c := c) (S := S) (by omega) hc hS hbal
    exact (hcost hbudget.1).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R4
