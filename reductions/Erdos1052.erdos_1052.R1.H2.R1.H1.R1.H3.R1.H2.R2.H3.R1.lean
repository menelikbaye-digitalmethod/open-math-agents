import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2
import Mathlib.FieldTheory.Finite.Basic

/-! Every prime power dividing the odd exponent occurs as the order of -2 at a prime of the two-component. The repeated and simple prime divisors give independent order bounds. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1

-- Orders at repeated odd primes in the two-component.
def H1 : Prop := 
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card → (∃ z ∈ S, z < 526 * S.card * (S.card + 3)) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ Even (n.factorization r) ∧
        orderOf (2 : ZMod r) = 2 * d ∧ 2 * d + 1 ≤ r ∧ r ∣ 2 ^ d + 1) →
    ((padicValNat 2 n).primeFactors.filter (fun d => d % 3 = 2)).card ≤
      (S.filter (fun r => r % 3 = 2)).card →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ r ∈ S, r ∣ 2 ^ padicValNat 2 n + 1 → ∀ d j : ℕ, d.Prime →
      orderOf (-2 : ZMod r) = d ^ (j + 1) → d ^ (j + 1) ≤ A

-- Simple primes only have to cover layers with base congruent to one modulo three.
def H2 : Prop := 
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card → (∃ z ∈ S, z < 526 * S.card * (S.card + 3)) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ Even (n.factorization r) ∧
        orderOf (2 : ZMod r) = 2 * d ∧ 2 * d + 1 ≤ r ∧ r ∣ 2 ^ d + 1) →
    ((padicValNat 2 n).primeFactors.filter (fun d => d % 3 = 2)).card ≤
      (S.filter (fun r => r % 3 = 2)).card →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ r ∈ n.primeFactors, r ∉ S → r ∣ 2 ^ padicValNat 2 n + 1 → ∀ d j : ℕ, d.Prime →
      d % 3 = 1 → orderOf (-2 : ZMod r) = d ^ (j + 1) → d ^ (j + 1) ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_quot_mod three_dvd_two_pow_add_one exists_prime_mod3)

/-- A prime divisor from the new quotient has an order which identifies its layer. -/
theorem prime_layer {d : ℕ} (hd : d.Prime) (ho : Odd d) (hd3 : d ≠ 3) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ (d % 3 = 2 → r % 3 = 2) ∧ r ∣ 2 ^ (d ^ (j + 1)) + 1 ∧
      orderOf (-2 : ZMod r) = d ^ (j + 1) := by
  let : Fact d.Prime := ⟨hd⟩
  obtain ⟨Q, hQ, hmod⟩ := exists_quot_mod (z := 2 ^ (d ^ j)) ho
  have hthree := three_dvd_two_pow_add_one (Nat.odd_iff.mp (ho.pow (n := j)))
  have hex : ∃ r : ℕ, r.Prime ∧ r ∣ Q ∧ (d % 3 = 2 → r % 3 = 2) := by
    by_cases hm : d % 3 = 2
    · obtain ⟨r, hr, hrQ, hr3⟩ := exists_prime_mod3 Q
        (Eq.trans (Nat.ModEq.of_dvd hthree hmod) hm)
      exact ⟨r, hr, hrQ, fun _ => hr3⟩
    · have hb : 1 < 2 ^ (d ^ j) := one_lt_pow₀ (by decide) (pow_ne_zero _ hd.ne_zero)
      have hg : 2 ^ (d ^ j) < (2 ^ (d ^ j)) ^ d := by
        simpa using (pow_lt_pow_right₀ hb hd.one_lt : (2 ^ (d ^ j)) ^ 1 < _)
      have hQ1 : Q ≠ 1 := by rintro rfl; simp at hQ; omega
      exact ⟨Q.minFac, Nat.minFac_prime hQ1, Nat.minFac_dvd _, fun h => (hm h).elim⟩
  obtain ⟨r, hr, hrQ, hr3⟩ := hex
  have hnew : r ∣ 2 ^ (d ^ (j + 1)) + 1 := by
    rw [pow_succ d, pow_mul, add_comm, hQ]
    exact hrQ.mul_left _
  have hold : ¬ r ∣ 2 ^ (d ^ j) + 1 := by
    intro h
    have hQd := Nat.ModEq.of_dvd h hmod
    have hrd : r ∣ d := Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm hQd) (Nat.mod_eq_zero_of_dvd hrQ))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hd).mp hrd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at hz
    rw [ZMod.pow_card_pow] at hz
    have hdiv : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 (by push_cast; linear_combination hz)
    exact hd3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdiv)
  have hiff (k : ℕ) : (-2 : ZMod r) ^ (d ^ k) = 1 ↔ r ∣ 2 ^ (d ^ k) + 1 := by
    rw [Odd.neg_pow (ho.pow (n := k)), ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  exact ⟨r, hr, hr3, hnew, orderOf_eq_prime_pow (fun h => hold ((hiff j).1 h))
    ((hiff (j + 1)).2 hnew)⟩

theorem divisor_of_two_component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hdiv : r ∣ 2 ^ padicValNat 2 n + 1) : r ∈ n.primeFactors := by
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,
      hn.2.ne'⟩
  have hh := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) htwo
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    Nat.factorization_def n Nat.prime_two, add_comm] at hh
  have h := hr.dvd_mul.mp (hdiv.trans hh)
  exact Nat.mem_primeFactors.mpr ⟨hr, h.elim
    (fun h2 => ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2) ▸
      Nat.dvd_of_mem_primeFactors htwo) id, hn.2.ne'⟩

theorem component_of_layer {a t : ℕ} (ha : Odd a) (ht : t ∣ a) :
    2 ^ t + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨b, rfl⟩ := ht
  have hb := (Nat.odd_mul.mp ha).2
  simpa [pow_mul] using hb.nat_add_dvd_pow_add_pow (2 ^ t) 1



theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨(max B C).factorial, ?_⟩
  intro n hn S hS hc hsmall hadm hthree hodd hnd hsrc hcard hs heven hledger
  let a := padicValNat 2 n
  have hao : Odd a := Nat.odd_iff.mpr hodd
  have h₁ := hB n hn S hS hc hsmall hadm hthree hodd hnd hsrc hcard hs heven hledger
  have h₂ := hC n hn S hS hc hsmall hadm hthree hodd hnd hsrc hcard hs heven hledger
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ a).2
  intro d k hd hdk
  cases k with
  | zero => simp
  | succ j =>
    have hda : d ∣ a := (dvd_pow_self d (Nat.succ_ne_zero j)).trans hdk
    have hd3 : d ≠ 3 := fun h => hnd (h ▸ hda)
    obtain ⟨r, hr, hmod, hrl, hord⟩ := prime_layer hd (hao.of_dvd_nat hda) hd3 j
    have hrseed := hrl.trans (component_of_layer hao hdk)
    have hrn := divisor_of_two_component hn hr hrseed
    apply Nat.dvd_factorial (pow_pos hd.pos _)
    by_cases hrS : r ∈ S
    · exact (h₁ r hrS hrseed d j hd hord).trans (le_max_left _ _)
    · have hne2 : r ≠ 2 := by
        rintro rfl
        have ha0 : a ≠ 0 := by change padicValNat 2 n ≠ 0; omega
        have := dvd_pow_self 2 ha0
        omega
      have hm0 : d % 3 ≠ 0 := by
        intro h
        exact hd3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp
          (Nat.dvd_of_mod_eq_zero h)).symm
      have hm2 : d % 3 ≠ 2 := by
        intro h
        have hr3 := hmod h
        have := hs r hrn hne2 (by omega) hrS
        omega
      exact (h₂ r hrn hrS hrseed d j hd (by omega) hord).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1