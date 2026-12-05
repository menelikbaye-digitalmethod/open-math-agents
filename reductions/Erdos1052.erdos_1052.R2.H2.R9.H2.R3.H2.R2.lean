import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity

/-!
For a fixed odd powerful core coprime to 3, the binary seed uses the entire
allowance at 3. The exponent is coprime to 3, and every simple prime other
than 3 is 1 modulo 3. A shift with even 2-adic valuation then has an odd
prime factor congruent to 2 modulo 3. Such factors, with their multiplicities,
come from the fixed core, which bounds the number of exceptional shifts.
-/

open scoped BigOperators ArithmeticFunction.Omega

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H2_R2

lemma factorization_mul_apply {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply]

lemma seed_factorization_three {a : ℕ} (ha : Odd a) :
    (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (x := 2) (y := 1) (p := 3) (by decide)
    (by decide) (by decide) ha
  have h3 : padicValNat 3 3 = 1 := by
    rw [← Nat.factorization_def _ Nat.prime_three, Nat.prime_three.factorization_self]
  simpa only [one_pow, show 2 + 1 = 3 by decide, h3,
    Nat.factorization_def _ Nat.prime_three] using h

lemma simple_product_factorization_three {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization 3 = if 3 ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  calc
    (∑ p ∈ S, p.factorization 3) = ∑ p ∈ S, if p = 3 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hS p hp).factorization, Finsupp.single_apply]
    _ = (if 3 ∈ S then 1 else 0) := by simp

/-- The exact 3-adic constraint on any odd-exponent fixed-core balance. -/
theorem three_adic_balance {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    1 + a.factorization 3 + (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 3) +
      (∑ p ∈ S, (1 + p).factorization 3) = c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  rw [Core42255027.sigma_power_two_times ha.pos hc hc.pos.ne'] at hbal
  let core := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let shifts := ∏ p ∈ S, (1 + p)
  let support := ∏ p ∈ S, p
  change (2 ^ a + 1) * core * shifts = 2 * (2 ^ a * c) * support at hbal
  have hcore : core ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hshifts : shifts ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hsupport : support ≠ 0 := (Finset.prod_pos (fun p hp => (hS p hp).pos)).ne'
  have hseed : (2 : ℕ) ^ a + 1 ≠ 0 := by positivity
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a two_ne_zero
  have hb := mul_ne_zero hpow hc.pos.ne'
  have htwo3 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hpow3 : ((2 : ℕ) ^ a).factorization 3 = 0 := by simp [Nat.factorization_pow, htwo3]
  have hcore3 : core.factorization 3 =
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 3 :=
    Nat.factorization_prod_apply (fun _ _ => by positivity)
  have hshifts3 : shifts.factorization 3 = ∑ p ∈ S, (1 + p).factorization 3 :=
    Nat.factorization_prod_apply (fun _ _ => by positivity)
  calc
    _ = ((2 ^ a + 1) * core * shifts).factorization 3 := by
      rw [factorization_mul_apply (mul_ne_zero hseed hcore) hshifts,
        factorization_mul_apply hseed hcore, seed_factorization_three ha, hcore3, hshifts3]
    _ = (2 * (2 ^ a * c) * support).factorization 3 :=
      congrArg (fun n : ℕ => n.factorization 3) hbal
    _ = _ := by
      rw [factorization_mul_apply (mul_ne_zero two_ne_zero hb) hsupport,
        factorization_mul_apply two_ne_zero hb, factorization_mul_apply hpow hc.pos.ne',
        htwo3, hpow3, zero_add, zero_add, simple_product_factorization_three hS]

/-- The odd seed leaves no factor of 3 for the core or the simple shifts. -/
lemma no_three_left {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hc3 : ¬ 3 ∣ c) (h3S : 3 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    ¬ 3 ∣ a ∧ ∀ p ∈ S, p ≠ 3 → p % 3 = 1 := by
  have h := three_adic_balance ha hc hS hbal
  rw [Nat.factorization_eq_zero_of_not_dvd hc3, if_pos h3S] at h
  have hshifts : (∑ p ∈ S, (1 + p).factorization 3) = 0 := by omega
  refine ⟨fun hd => ?_, fun p hp hp3 => ?_⟩
  · have := (Nat.prime_three.dvd_iff_one_le_factorization ha.pos.ne').mp hd
    omega
  · have hv := Finset.single_le_sum (f := fun p => (1 + p).factorization 3)
      (fun p _ => Nat.zero_le _) hp
    have hn : ¬ 3 ∣ 1 + p := fun hd => by
      have := (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp hd
      omega
    have hpnd : ¬ 3 ∣ p := fun hd =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp)).mp hd).symm
    omega

/-- A natural number congruent to 2 modulo 3 has a prime factor of that class. -/
private lemma exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r ∈ n.primeFactors, r % 3 = 2 := by
  by_contra! h
  have hne : n ≠ 0 := by omega
  have hmod : n ≡ 1 [MOD 3] := by
    rw [← Nat.prod_factorization_pow_eq_self hne]
    apply Nat.ModEq.prod_one
    intro r hr
    have hdiv := Nat.dvd_of_mem_primeFactors hr
    have hnot : ¬ 3 ∣ r := fun hd => by
      have := Nat.mod_eq_zero_of_dvd (hd.trans hdiv)
      omega
    have hbase : r ≡ 1 [MOD 3] := by
      have := h r hr
      change r % 3 = 1
      omega
    simpa using hbase.pow (n.factorization r)
  change n % 3 = 1 at hmod
  omega

/-- An even valuation of the shift contributes a prime congruent to 2 modulo 3. -/
private lemma even_shift_factor {p : ℕ} (hp : p % 3 = 1)
    (he : Even ((1 + p).factorization 2)) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 1 + p := by
  let m := ordCompl[2] (1 + p)
  have heq : 2 ^ (1 + p).factorization 2 * m = 1 + p :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hpowmod : (2 ^ (1 + p).factorization 2 : ℕ) % 3 = 1 := by
    obtain ⟨k, hk⟩ := he
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have hm : m % 3 = 2 := by
    have h := congrArg (fun n : ℕ => n % 3) heq
    rw [Nat.mul_mod, hpowmod, one_mul, Nat.mod_mod] at h
    omega
  obtain ⟨r, hr, hr3⟩ := exists_prime_two_mod_three hm
  have hd := Nat.dvd_of_mem_primeFactors hr
  refine ⟨r, Nat.prime_of_mem_primeFactors hr, ?_, hr3, ?_⟩
  · rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hd
  · rw [← heq]
    exact dvd_mul_of_dvd_right hd _

private lemma count_prime_product {T : Finset ℕ} {r : ℕ → ℕ}
    (hr : ∀ p ∈ T, (r p).Prime) : Ω (∏ p ∈ T, r p) = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hprime := hr p (Finset.mem_insert_self _ _)
    have hT : ∀ q ∈ T, (r q).Prime := fun q hq => hr q (Finset.mem_insert_of_mem hq)
    have hpos := Finset.prod_ne_zero_iff.mpr fun q hq => (hT q hq).ne_zero
    rw [Finset.prod_insert hp, ArithmeticFunction.cardFactors_mul hprime.ne_zero hpos,
      ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hprime, ih hT,
      Finset.card_insert_of_notMem hp, add_comm]

/-- The exceptional shifts use at most Ω(c) prime factors, counted with multiplicity. -/
lemma even_shift_bound {a c : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hs : ∀ p ∈ S, p.Prime)
    (hres : ∀ p ∈ S, p ≠ 3 → p % 3 = 1)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    ((S.erase 3).filter (fun p => Even ((1 + p).factorization 2))).card ≤ Ω c := by
  classical
  let T := (S.erase 3).filter (fun p => Even ((1 + p).factorization 2))
  have chooseFactor (p : ℕ) (hp : p ∈ T) :
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 1 + p := by
    have ⟨hp', he⟩ := Finset.mem_filter.mp hp
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    exact even_shift_factor (hres p hmem hne) he
  choose! r hprime htwo hresidue hdiv using chooseFactor
  let d := ∏ p ∈ T, r p
  have hds : d ∣ ∏ p ∈ S, (1 + p) := by
    exact (Finset.prod_dvd_prod_of_dvd r (fun p => 1 + p) hdiv).trans
      (Finset.prod_dvd_prod_of_subset T S _ ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))
  have hd : d ∣ 2 * (2 ^ a * c) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hds _
  have hc2 : d.Coprime 2 := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (hprime p hp).coprime_iff_not_dvd.mpr fun h =>
      htwo p hp ((Nat.prime_dvd_prime_iff_eq (hprime p hp) Nat.prime_two).mp h)
  have hcs : d.Coprime (∏ q ∈ S, q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (hprime p hp).coprime_iff_not_dvd.mpr
    intro hdvd
    have h := (Nat.prime_dvd_prime_iff_eq (hprime p hp) (hs q hq)).mp hdvd
    have hr := hresidue p hp
    by_cases hq3 : q = 3
    · omega
    · have := hres q hq hq3
      omega
  have hdcore : d ∣ c := by
    have hd' : d ∣ c * (2 * (2 ^ a) * (∏ p ∈ S, p)) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hd
    exact ((hc2.mul_right (hc2.pow_right a)).mul_right hcs).dvd_of_dvd_mul_right hd'
  obtain ⟨k, hk⟩ := hdcore
  have hne := mul_ne_zero_iff.mp (hk ▸ hc)
  have hcount := count_prime_product hprime
  change T.card ≤ Ω c
  rw [hk, ArithmeticFunction.cardFactors_mul hne.1 hne.2, hcount]
  omega

/-- The shifts of all simple primes other than 3 have odd 2-adic valuation. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ¬ 3 ∣ c →
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      Odd a ∧ 5 ≤ a ∧ ¬ 3 ∣ a ∧ ∃ S : Finset ℕ,
        4 ≤ S.card ∧ 3 ∈ S ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
        (∀ p ∈ S, p ≠ 3 → p % 3 = 1 ∧ Odd ((1 + p).factorization 2))}.Finite

/-- At least one simple prime other than 3 has an even shift valuation.
Their number is bounded by the total prime multiplicity of the fixed core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ¬ 3 ∣ c →
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let E (S : Finset ℕ) := (S.erase 3).filter (fun p => Even ((1 + p).factorization 2))
      Odd a ∧ 5 ≤ a ∧ ¬ 3 ∣ a ∧ ∃ S : Finset ℕ,
        4 ≤ S.card ∧ 3 ∈ S ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
        (∀ p ∈ S, p ≠ 3 → p % 3 = 1) ∧ (E S).Nonempty ∧ (E S).card ≤ Ω c}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3.H2 := by
  intro h₁ h₂ c hc hpower hc3
  apply ((h₁ c hc hpower hc3).union (h₂ c hc hpower hc3)).subset
  rintro a ⟨ha, hlarge, S, hcard, h3S, hsub, hs, hbal⟩
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hs p hp).1
  obtain ⟨ha3, hres⟩ := no_three_left ha hc hc3 h3S hprime hbal
  by_cases h : ((S.erase 3).filter (fun p => Even ((1 + p).factorization 2))).Nonempty
  · exact Or.inr ⟨ha, hlarge, ha3, S, hcard, h3S, hsub, hs, hbal, hres, h,
      even_shift_bound hc.pos.ne' hprime hres hbal⟩
  · refine Or.inl ⟨ha, hlarge, ha3, S, hcard, h3S, hsub, hs, hbal, fun p hp hne => ?_⟩
    refine ⟨hres p hp hne, Nat.not_even_iff_odd.mp fun he => ?_⟩
    exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hp⟩, he⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H2_R2
