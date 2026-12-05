import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H2
-- Credit: @UlteriorAI
/-! We count the copies of 41761 contributed by each prime-power component
in @heavydawson's four-modulo-eight branch. We use @adammcarter's formalization
of the Subbarao–Warren unitary product identity and adapt @CataP97's 17-adic
balance from the sibling reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_one pmod_two_even)

private theorem prime41761 : Nat.Prime 41761 := by norm_num

/-- If raising to an odd power kills the relevant subgroup, it cannot contain -1. -/
private theorem not_source_of_period {p k e : ℕ}
    (hperiod : (p : ZMod 41761) ^ (k * 1305) = 1) (hke : k ∣ e) :
    ¬ 41761 ∣ 1 + p ^ e := by
  obtain ⟨m, rfl⟩ := hke
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + p ^ (k * m)) 41761).2 hd
  push_cast at hz
  have hneg : (p : ZMod 41761) ^ (k * m) = -1 := by linear_combination hz
  have h := congrArg (fun x : ZMod 41761 => x ^ 1305) hneg
  change ((p : ZMod 41761) ^ (k * m)) ^ 1305 = (-1 : ZMod 41761) ^ 1305 at h
  rw [← pow_mul, show k * m * 1305 = (k * 1305) * m by ring,
    pow_mul, hperiod, one_pow] at h
  rw [(by decide : Odd 1305).neg_one_pow] at h
  exact (by decide : (1 : ZMod 41761) ≠ -1) h

theorem binary_not_source {a : ℕ} (ha : 4 ∣ a) : ¬ 41761 ∣ 1 + 2 ^ a := by
  apply not_source_of_period (p := 2) (k := 4) _ ha
  change (2 : ZMod 41761) ^ 5220 = 1
  reduce_mod_char

/-- The entire contribution from the component at 17, including all lifts. -/
theorem valuation_from_seventeen {e : ℕ} (he : e % 8 = 4) :
    (1 + 17 ^ e).factorization 41761 = 1 + padicValNat 41761 e := by
  letI : Fact (Nat.Prime 41761) := ⟨prime41761⟩
  obtain ⟨m, hm⟩ : 4 ∣ e := by omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm0 : m ≠ 0 := hmOdd.pos.ne'
  have hv := padicValNat.pow_add_pow (p := 41761) (x := 83521) (y := 1)
    (by decide) (by decide) (by decide) hmOdd
  have hfirst : padicValNat 41761 (83521 + 1) = 1 := by
    change padicValNat 41761 (41761 * 2) = 1
    rw [padicValNat.mul (by decide) (by decide), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 41761 ∣ 2), add_zero]
  rw [Nat.factorization_def _ prime41761, add_comm 1, hm, pow_mul,
    show (17 : ℕ) ^ 4 = 83521 by decide, padicValNat.mul (by decide) hm0,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 41761 ∣ 4), zero_add]
  simpa only [one_pow, hfirst] using hv

/-- Externally supplied copies are the excess over the exact contribution from 17. -/
theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h17 : 17 ∈ n.primeFactors)
    (ha : padicValNat 2 n % 8 = 4) (he : n.factorization 17 % 8 = 4) :
    n.factorization 41761 = 1 + padicValNat 41761 (n.factorization 17) +
      ∑ q ∈ (n.primeFactors.erase 2).erase 17, (1 + q ^ n.factorization q).factorization 41761 := by
  have h2m : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have h17m : 17 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide, h17⟩
  have h2 : (2 : ℕ).factorization 41761 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hbin : (1 + 2 ^ n.factorization 2).factorization 41761 = 0 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.factorization_eq_zero_of_not_dvd (binary_not_source (by omega))
  have hnz : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ≠ 0 :=
    fun _ _ => by omega
  calc
    n.factorization 41761 = (2 * n).factorization 41761 := by
      rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.coe_add, Pi.add_apply, h2, zero_add]
    _ = _ := by
      rw [← prod_eq_two_mul hn, Nat.factorization_prod hnz,
        Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ h2m, hbin, zero_add,
        ← Finset.add_sum_erase _ _ h17m, valuation_from_seventeen he]

private theorem one_mod_six {x : ℕ} (h₂ : x % 2 = 1) (h₃ : x % 3 = 1) : x % 6 = 1 := by
  have h2 : x % 6 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
  have h3 : x % 6 % 3 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
  have hlt := Nat.mod_lt x (by decide : 0 < 6)
  generalize x % 6 = r at h2 h3 hlt ⊢
  interval_cases r <;> omega

private theorem progression_factors (i : Fin 10) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 334087 + 250566 * (i : ℕ) ∧
      ¬ r ^ 2 ∣ 334087 + 250566 * (i : ℕ) ∧ r < 334087 + 250566 * (i : ℕ) := by
  let d : Fin 10 → ℕ := ![13,131,7,5,47,107,73,79,5,7]
  refine ⟨d i, ?_⟩
  revert i
  decide +kernel

/-- The possible odd prime powers below 2839747 in the supplier residue class
are exhausted by 17^4. The ten following residues fail the prime-power test. -/
theorem external_component_gap {q e : ℕ} (hq : q.Prime) (hq17 : q ≠ 17)
    (he : 0 < e) (hodd : Odd (q ^ e)) (h3 : q ^ e % 3 = 1)
    (hd : 41761 ∣ 1 + q ^ e) :
    q ^ e % 250566 = 83521 ∧ 2839747 ≤ q ^ e := by
  obtain ⟨k, hk⟩ := hd
  have h6 := one_mod_six (Nat.odd_iff.mp hodd) h3
  have hk6 : k % 6 = 2 := by
    have h := congrArg (fun x : ℕ => x % 6) hk
    change (1 + q ^ e) % 6 = (41761 * k) % 6 at h
    rw [Nat.add_mod, h6, Nat.mul_mod, show 41761 % 6 = 1 by decide, one_mul, Nat.mod_mod] at h
    exact h.symm
  have hk' : k = 2 + 6 * (k / 6) := by simpa only [hk6] using (Nat.mod_add_div k 6).symm
  have hv : q ^ e = 83521 + 250566 * (k / 6) := by
    apply Nat.add_left_cancel (n := 1)
    calc
      1 + q ^ e = 41761 * k := hk
      _ = 41761 * (2 + 6 * (k / 6)) := congrArg (41761 * ·) hk'
      _ = 1 + (83521 + 250566 * (k / 6)) := by ring
  refine ⟨by rw [hv, Nat.add_mul_mod_self_left], ?_⟩
  cases hj : k / 6 with
  | zero =>
    simp only [hj, Nat.mul_zero, add_zero] at hv
    have hd17 : 17 ∣ q ^ e := by rw [hv]; decide
    exfalso
    exact hq17 (Nat.prime_eq_prime_of_dvd_pow (by decide : Nat.Prime 17) hq hd17).symm
  | succ j =>
    have hval : q ^ e = 334087 + 250566 * j := by
      rw [hv, hj, Nat.mul_succ]
      ring
    by_cases hhi : 10 ≤ j
    · rw [hval]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 250566 hhi) 334087
    exfalso
    obtain ⟨r, hr, hdiv, hsq, hlt⟩ := progression_factors ⟨j, Nat.lt_of_not_ge hhi⟩
    change r ∣ 334087 + 250566 * j at hdiv
    change ¬ r ^ 2 ∣ 334087 + 250566 * j at hsq
    change r < 334087 + 250566 * j at hlt
    rw [← hval] at hdiv hsq hlt
    have hrq := Nat.prime_eq_prime_of_dvd_pow hr hq hdiv
    subst r
    by_cases he1 : e = 1
    · simp [he1] at hlt
    · have htwo : 1 < e := lt_of_le_of_ne (show 1 ≤ e from he) (fun h => he1 h.symm)
      exact hsq (pow_dvd_pow q htwo)

private theorem external_exponent {q e : ℕ} (hq : q.Prime) (hqb : q ≠ 41761)
    (hd : 41761 ∣ 1 + q ^ e) : ¬ 32 ∣ e := by
  letI : Fact (Nat.Prime 41761) := ⟨prime41761⟩
  have hnz : (q : ZMod 41761) ≠ 0 := by
    intro h
    exact hqb ((Nat.prime_dvd_prime_iff_eq prime41761 hq).mp
      ((ZMod.natCast_eq_zero_iff q 41761).mp h)).symm
  exact fun he => not_source_of_period (k := 32) (ZMod.pow_card_sub_one_eq_one hnz) he hd

private theorem supplier_constraints {n q : ℕ} (hn3 : ¬ 3 ∣ n)
    (heven : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq17 : q ≠ 17)
    (hd : 41761 ∣ 1 + q ^ n.factorization q) :
    q ≠ 41761 ∧ ¬ 32 ∣ n.factorization q ∧
      q ^ n.factorization q % 250566 = 83521 ∧ 2839747 ≤ q ^ n.factorization q := by
  obtain ⟨hp, hqn, hn0⟩ := Nat.mem_primeFactors.mp hq
  have hpos := hp.factorization_pos_of_dvd hn0 hqn
  have hqb : q ≠ 41761 := by
    rintro rfl
    have hdq : 41761 ∣ (41761 : ℕ) ^ n.factorization 41761 := dvd_pow_self _ hpos.ne'
    exact (by decide : ¬ 41761 ∣ 1) ((Nat.dvd_add_iff_left hdq).mpr hd)
  have hprimePower : q ^ n.factorization q % 3 = 1 := by
    by_cases h : q % 3 = 2
    · exact pmod_two_even h (heven q hq h)
    · have h3 : ¬ 3 ∣ q := fun hq3 => hn3 (hq3.trans hqn)
      exact pmod_one (by omega)
  exact ⟨hqb, external_exponent hp hqb hd,
    external_component_gap hp hq17 hpos (hp.odd_of_ne_two hq2).pow hprimePower hd⟩

/-- The component at 17 supplies all copies of 41761. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 17 → ¬ 41761 ∣ 1 + q ^ n.factorization q) →
    n.factorization 41761 = 1 + padicValNat 41761 (n.factorization 17) →
    (41761 ∈ S → 41761 ∣ n.factorization 17 ∧ 167044 ≤ n.factorization 17) →
    padicValNat 2 n ≤ A

/-- An external prime of multiplicity one supplies a copy of 41761. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
    41761 ∈ S → 2 + padicValNat 41761 (n.factorization 17) ≤ n.factorization 41761 →
    (∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ q % 250566 = 83521 ∧ 2839747 ≤ q) →
    padicValNat 2 n ≤ A

/-- Every external supplier is repeated, and at least one such supplier occurs. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
    41761 ∈ S → 2 + padicValNat 41761 (n.factorization 17) ≤ n.factorization 41761 →
    (¬ ∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ n.factorization t = 1 ∧ 41761 ∣ 1 + t) →
    3 ≤ S.card →
    (∃ q ∈ S, q ≠ 17 ∧ q ≠ 41761 ∧ 41761 ∣ 1 + q ^ n.factorization q ∧
      ¬ 32 ∣ n.factorization q ∧ q ^ n.factorization q % 250566 = 83521 ∧
      2839747 ≤ q ^ n.factorization q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hc hna h3 he2 h125 hsimple heven hz hpar hsrc ha h17 hqr hqr24 h3a h11a he hb
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans ((hS 17).mp h17).2.2
  have h17p := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17), h17n, hn.2.ne'⟩
  have hbal := balance hn h17p ha he
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization 41761
  let T := (n.primeFactors.erase 2).erase 17
  change n.factorization 41761 = 1 + padicValNat 41761 (n.factorization 17) + ∑ q ∈ T, f q at hbal
  by_cases hnone : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 17 → ¬ 41761 ∣ 1 + q ^ n.factorization q
  · have hzero : ∑ q ∈ T, f q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hq17, hr⟩
      rcases Finset.mem_erase.mp hr with ⟨hq2, hqn⟩
      exact Nat.factorization_eq_zero_of_not_dvd (hnone q hqn hq2 hq17)
    have hval : n.factorization 41761 = 1 + padicValNat 41761 (n.factorization 17) := by
      simpa only [hzero, add_zero] using hbal
    have hlift : 41761 ∈ S → 41761 ∣ n.factorization 17 ∧ 167044 ≤ n.factorization 17 := by
      intro hrep
      have hlarge := (prime41761.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 41761).mp hrep).2.2
      have hdiv : 41761 ∣ n.factorization 17 := by
        by_contra h
        have hzeroVal := padicValNat.eq_zero_of_not_dvd h
        omega
      have hfour : 4 ∣ n.factorization 17 := by omega
      have hboth := (by decide : Nat.Coprime 4 41761).mul_dvd_of_dvd_of_dvd hfour hdiv
      exact ⟨hdiv, Nat.le_of_dvd (by omega) hboth⟩
    exact (hA n hn S hS hc hna h3 he2 h125 hsimple heven hz hpar hsrc ha h17 hqr hqr24
      h3a h11a he hb hnone hval hlift).trans (le_max_left _ _)
  · push Not at hnone
    obtain ⟨q, hq, hq2, hq17, hd⟩ := hnone
    have hqT : q ∈ T := Finset.mem_erase.mpr ⟨hq17, Finset.mem_erase.mpr ⟨hq2, hq⟩⟩
    have hpos : 0 < f q := prime41761.factorization_pos_of_dvd
      (show 1 + q ^ n.factorization q ≠ 0 by omega) hd
    have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hqT
    have hexcess : 2 + padicValNat 41761 (n.factorization 17) ≤ n.factorization 41761 := by omega
    have hbS : 41761 ∈ S := (hS 41761).mpr ⟨prime41761, by decide,
      (prime41761.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    by_cases hthin : ∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ n.factorization t = 1 ∧ 41761 ∣ 1 + t
    · obtain ⟨t, ht, ht2, ht17, het, hdt⟩ := hthin
      have hd' : 41761 ∣ 1 + t ^ n.factorization t := by simpa only [het, pow_one] using hdt
      obtain ⟨_, _, hm, hg⟩ := supplier_constraints h3 heven ht ht2 ht17 hd'
      rw [het, pow_one] at hm hg
      exact (hB n hn S hS hc hna h3 he2 h125 hsimple heven hz hpar hsrc ha h17 hqr hqr24
        h3a h11a he hb hbS hexcess ⟨t, ht, het, hm, hg⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨hqb, h32, hm, hg⟩ := supplier_constraints h3 heven hq hq2 hq17 hd
      have hqe : n.factorization q ≠ 1 := by
        intro h1
        exact hthin ⟨q, hq, hq2, hq17, h1, by simpa only [h1, pow_one] using hd⟩
      obtain ⟨hp, hqn, hn0⟩ := Nat.mem_primeFactors.mp hq
      have hqp := hp.factorization_pos_of_dvd hn0 hqn
      have hqS : q ∈ S := (hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
      have hsub : ({q, 17, 41761} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hc3 : 3 ≤ S.card := by
        simpa [hq17, hqb, Finset.card_insert_of_notMem] using Finset.card_le_card hsub
      exact (hC n hn S hS hc hna h3 he2 h125 hsimple heven hz hpar hsrc ha h17 hqr hqr24
        h3a h11a he hb hbS hexcess hthin hc3 ⟨q, hqS, hq17, hqb, hd, h32, hm, hg⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R1
