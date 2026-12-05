import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-power odd prime factors of a unitary perfect number

Write `a` for the exponent of two, and `T` for the odd primes of exponent one.
When `a ≥ 10` and `T` has at most four elements, it is exactly {3,5,7,13}.
Their contribution to the odd abundancy product is 128/65.

Suppose those four primes occur exactly once and `a` is two modulo four.
The components 5 + 1, 2ᵃ + 1, and 13 + 1 exhaust the factors 3, 5, and 7.
For each other prime with exponent at least two, bound its factor using the
smallest exponent compatible with these exclusions. If any of 29, 31, and
41 fails to have exponent two, the resulting upper bound is already too
small for the repeated prime powers to supply the full residual product.
Otherwise 31² + 1 supplies the only 13, and 41² + 1 supplies both factors
of 29. The two extra exclusions yield a strict upper bound again.

The finite products below use integer rounding upwards. Their tails use the
telescoping bound for odd integers in `FourSupport.tail_aux`. At large `a`,
any additional first-power primes must supply the remaining positive gap.
When there are at most four such primes and `a` is two modulo four, only
`a = 2` and `a = 6` survive. Subbarao and Warren, Theorem 2(3) and (7),
identify those exponents with 60 and 87360, respectively.

For `a ≥ 24`, discard the repeated component whose successor is divisible
by five, if one exists. Its uniqueness follows from the single factor of
five in the number. The same sieve bounds the remaining product. If the discarded
prime power is at least 4000000, its contribution is at most 1 + 1/4000000,
so the extra first-power primes must have product greater than 1 + 1/2000000.

The earlier reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R4 also uses
first-power gains and a four-prime table.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

namespace FourSupport

lemma envelope_antitone {x y : ℚ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (2 * y - 2) / (2 * y - 3) ≤ (2 * x - 2) / (2 * x - 3) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma envelope_step {x : ℚ} (hx : 2 ≤ x) :
    (1 + (x ^ 2)⁻¹) * ((2 * (x + 2) - 2) / (2 * (x + 2) - 3)) ≤
      (2 * x - 2) / (2 * x - 3) := by
  have hxp : 0 < x := by linarith
  have h1 : 0 < 2 * (x + 2) - 3 := by linarith
  have h2 : 0 < 2 * x - 3 := by linarith
  rw [show 1 + (x ^ 2)⁻¹ = (x ^ 2 + 1) / x ^ 2 by field_simp,
    div_mul_div_comm, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hxp) h1) h2]
  nlinarith

/-- Upper bound for the square-exponent product on a finite set of odd integers. -/
theorem tail_aux (k : ℕ) : ∀ (s : Finset ℕ), s.card = k → ∀ (a : ℕ),
    2 ≤ a → (∀ p ∈ s, a ≤ p ∧ Odd p) →
    (∏ p ∈ s, (1 + ((p : ℚ) ^ 2)⁻¹)) ≤ (2 * (a : ℚ) - 2) / (2 * a - 3) := by
  let envelope (x : ℚ) : ℚ := (2 * x - 2) / (2 * x - 3)
  induction k with
  | zero =>
    intro s hk a ha _
    rw [Finset.card_eq_zero.mp hk, Finset.prod_empty]
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    apply (le_div_iff₀ (by linarith)).2
    linarith
  | succ k ih =>
    intro s hk a ha h
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let p := s.min' hne
    have hp : p ∈ s := Finset.min'_mem s hne
    obtain ⟨hap, hpodd⟩ := h p hp
    have htail : ∀ q ∈ s.erase p, p + 2 ≤ q ∧ Odd q := by
      intro q hq
      obtain ⟨hne', hqs⟩ := Finset.mem_erase.mp hq
      obtain ⟨_, hqodd⟩ := h q hqs
      have hle : p ≤ q := Finset.min'_le s q hqs
      refine ⟨?_, hqodd⟩
      obtain ⟨u, hu⟩ := hpodd
      obtain ⟨v, hv⟩ := hqodd
      omega
    have hcard : (s.erase p).card = k := by
      rw [Finset.card_erase_of_mem hp, hk]
      omega
    have hb := ih (s.erase p) hcard (p + 2) (by omega) htail
    rw [← Finset.insert_erase hp, Finset.prod_insert (Finset.notMem_erase _ _)]
    have hap' : (a : ℚ) ≤ p := by exact_mod_cast hap
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    calc
      _ ≤ (1 + ((p : ℚ) ^ 2)⁻¹) * envelope (↑(p + 2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 + ((p : ℚ) ^ 2)⁻¹) * envelope ((p : ℚ) + 2) := by norm_cast
      _ ≤ envelope p := envelope_step (ha'.trans hap')
      _ ≤ envelope a := envelope_antitone ha' hap'

set_option maxRecDepth 8192 in
lemma small_primes_complete :
    ∀ p : Fin 97, (p : ℕ).Prime → (p : ℕ) ≠ 2 → (p : ℕ) ∈
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  decide

/-- Bound the product for odd primes by computing the factors below 97 and estimating the tail. -/
lemma baseline_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ s, (1 + ((p : ℚ) ^ 2)⁻¹)) ≤ 61 / 50 := by
  classical
  let smallPrimes : Finset ℕ :=
    {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
      43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89}
  let sqFactor (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ 2)⁻¹
  let envelope (x : ℚ) : ℚ := (2 * x - 2) / (2 * x - 3)
  let lo := s.filter (fun p => p ∈ smallPrimes)
  let hi := s.filter (fun p => p ∉ smallPrimes)
  have hlo : ∏ p ∈ lo, sqFactor p ≤ ∏ p ∈ smallPrimes, sqFactor p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ => by unfold sqFactor; positivity)
      (fun _ _ _ => by unfold sqFactor; exact le_add_of_nonneg_right (by positivity))
  have hhi : ∏ p ∈ hi, sqFactor p ≤ envelope 97 := by
    apply tail_aux hi.card hi rfl 97 (by decide)
    intro p hp
    obtain ⟨hps, hpm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hn⟩ := hs p hps
    refine ⟨?_, hpr.odd_of_ne_two hn⟩
    by_contra! hlt
    exact hpm (small_primes_complete ⟨p, hlt⟩ hpr hn)
  calc
    _ = (∏ p ∈ lo, sqFactor p) * (∏ p ∈ hi, sqFactor p) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ (∏ p ∈ smallPrimes, sqFactor p) * envelope 97 :=
      mul_le_mul hlo hhi (Finset.prod_nonneg (fun _ _ => by unfold sqFactor; positivity))
        (Finset.prod_nonneg (fun _ _ => by unfold sqFactor; positivity))
    _ ≤ _ := by norm_num [smallPrimes, sqFactor, envelope, Finset.prod_insert]

lemma one_le_boost (p : ℕ) (h : 1 ≤ p) :
    1 ≤ (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1) := by
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma boost_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
    (q : ℚ) * (q + 1 : ℚ) / ((q : ℚ) ^ 2 + 1) ≤
      (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1) := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hd : 0 ≤ (p : ℚ) * q - p - q - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℚ) - 2 by linarith)
                          (show 0 ≤ (q : ℚ) - 2 by linarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hq') hd]

lemma factor_bound (p e : ℕ) (hp : 1 ≤ p) (he : 0 < e) :
    1 + ((p : ℚ) ^ e)⁻¹ ≤
      (1 + ((p : ℚ) ^ 2)⁻¹) *
        (if e = 1 then (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1) else 1) := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  by_cases h : e = 1
  · subst e
    simp only [if_true, pow_one]
    have hp0 : (0 : ℚ) < p := by linarith
    field_simp
    nlinarith
  · simp only [if_neg h, mul_one]
    have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ e := pow_le_pow_right₀ hp' (by omega)
    exact add_le_add_right (inv_anti₀ (by positivity) hpow) 1

lemma prod_gain_cap (T head : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
    (hc : T.card ≤ 4) (hhead : ∀ p ∈ head, 3 ≤ p ∧ p ≤ m)
    (hout : ∀ p ∈ T, p ∉ head → m ≤ p) :
    let boost (p : ℕ) : ℚ := (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1)
    (∏ p ∈ T, boost p) ≤ (∏ p ∈ head, boost p / boost m) * boost m ^ 4 := by
  classical
  intro boost
  let f := fun p => if p ∈ head then boost p / boost m else 1
  have hm1 := one_le_boost m (by omega)
  have hm0 : 0 < boost m := by linarith
  have hf1 (p : ℕ) (hp : p ∈ head) : 1 ≤ boost p / boost m := by
    rw [le_div_iff₀ hm0, one_mul]
    exact boost_antitone (hhead p hp).1 (hhead p hp).2
  have hl : (∏ p ∈ T, f p) ≤ ∏ p ∈ head, boost p / boost m := by
    change (∏ p ∈ T, if p ∈ head then boost p / boost m else 1) ≤ _
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => zero_le_one.trans (hf1 p ((Finset.mem_filter.mp hp).2)))
      (fun p hp _ => hf1 p hp)
  have hpow : boost m ^ T.card ≤ boost m ^ 4 := pow_le_pow_right₀ hm1 hc
  calc
    _ ≤ ∏ p ∈ T, (f p * boost m) := by
      apply Finset.prod_le_prod
      · intro p hp
        unfold boost
        positivity
      · intro p hp
        by_cases h : p ∈ head
        · simp [f, h, hm0.ne']
        · simpa [f, h] using boost_antitone hm (hout p hp h)
    _ = (∏ p ∈ T, f p) * boost m ^ T.card := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := mul_le_mul hl hpow (pow_nonneg hm0.le _)
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hf1 p hp))

lemma odd_bound (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p) :
    let boost (p : ℕ) : ℚ := (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1)
    ∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹) ≤
      (61 / 50) * ∏ p ∈ s.filter (fun p => e p = 1), boost p := by
  intro boost
  let sqFactor (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ 2)⁻¹
  have hbase := baseline_bound s fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩
  calc
    _ ≤ ∏ p ∈ s, (sqFactor p * (if e p = 1 then boost p else 1)) := by
      apply Finset.prod_le_prod (fun p _ => by positivity)
      intro p hp
      exact factor_bound p (e p) (hs p hp).1.one_le (hs p hp).2.2
    _ = (∏ p ∈ s, sqFactor p) * (∏ p ∈ s.filter (fun p => e p = 1), boost p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbase
      (Finset.prod_nonneg (fun p _ => by unfold boost; positivity))

theorem first_power_support (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (hc : (s.filter (fun p => e p = 1)).card ≤ 4) (ha : 10 ≤ a)
    (hbal : (1 + ((2 : ℚ) ^ a)⁻¹) * (∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹)) = 2) :
    s.filter (fun p => e p = 1) = {3, 5, 7, 11} ∨
    s.filter (fun p => e p = 1) = {3, 5, 7, 13} := by
  classical
  let boost (p : ℕ) : ℚ := (p : ℚ) * (p + 1 : ℚ) / ((p : ℚ) ^ 2 + 1)
  let T := s.filter (fun p => e p = 1)
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := by
    have h := hs p (Finset.mem_filter.mp hp).1
    exact ⟨h.1, h.2.1⟩
  have forbid (head : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
      (hhead : ∀ p ∈ head, 3 ≤ p ∧ p ≤ m)
      (hnum : (1 + ((2 : ℚ) ^ 10)⁻¹) * ((61 / 50) *
        ((∏ p ∈ head, boost p / boost m) * boost m ^ 4)) < 2)
      (hout : ∀ p ∈ T, p ∉ head → m ≤ p) : False := by
    have hg := prod_gain_cap T head m hm hc hhead hout
    have hob := (odd_bound s e hs).trans (mul_le_mul_of_nonneg_left hg (by norm_num))
    have hpow : (2 : ℚ) ^ 10 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have ht2 := add_le_add_right (inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 10) hpow) 1
    have hx := mul_le_mul ht2 hob (Finset.prod_nonneg (fun _ _ => by positivity)) (by norm_num)
    rw [hbal] at hx
    exact (not_le_of_gt hnum) hx
  have hlow (p : ℕ) (hp : p ∈ T) (hlt : p < 17) :
      p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    have hlist : ∀ q : Fin 17, (q : ℕ).Prime → (q : ℕ) ≠ 2 →
        (q : ℕ) = 3 ∨ (q : ℕ) = 5 ∨ (q : ℕ) = 7 ∨ (q : ℕ) = 11 ∨ (q : ℕ) = 13 := by decide
    exact hlist ⟨p,hlt⟩ (ht p hp).1 (ht p hp).2
  have h3 : 3 ∈ T := by
    by_contra h
    apply forbid {5, 7} 11 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> contradiction
  have h5 : 5 ∈ T := by
    by_contra h
    apply forbid {3, 7} 11 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> contradiction
  have h7 : 7 ∈ T := by
    by_contra h
    apply forbid {3, 5} 11 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> contradiction
  have hlast : 11 ∈ T ∨ 13 ∈ T := by
    by_contra! h
    apply forbid {3, 5, 7} 17 (by decide) (by decide) (by norm_num [boost, Finset.prod_insert])
    intro p hp hn
    by_contra! hlt
    have hh := hlow p hp hlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hh with h'|h'|h'|h'|h' <;> subst p <;> tauto
  rcases hlast with h11|h13
  · left
    symm
    apply Finset.eq_of_subset_of_card_le
    · change ({3, 5, 7, 11} : Finset ℕ) ⊆ T
      simp [Finset.insert_subset_iff, h3, h5, h7, h11]
    · exact hc.trans_eq (by decide)
  · right
    symm
    apply Finset.eq_of_subset_of_card_le
    · change ({3, 5, 7, 13} : Finset ℕ) ⊆ T
      simp [Finset.insert_subset_iff, h3, h5, h7, h13]
    · exact hc.trans_eq (by decide)

end FourSupport

namespace Partial1052

theorem only_five_contributes_three {n : ℕ} (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    ¬ 3 ∣ 1 + p ^ n.factorization p := by
  intro hd
  have h5mem : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h5]
    decide
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp h5mem
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair hne, hbalance] at hpair
  have h5factor : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [h5]
    decide
  have hnine : 3 ^ 2 ∣ 2 * n := (Nat.mul_dvd_mul hd h5factor).trans hpair
  have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (n := 2 * n) (by omega)).mp hnine
  have hzero : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by decide) hn.ne', Finsupp.add_apply, hzero, h3] at hle
  omega

theorem even_factorization_of_mod_three_eq_two {n p : ℕ} (hn : 0 < n)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hp : p % 3 = 2) (hne : p ≠ 5) : Even (n.factorization p) := by
  by_contra he
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  apply only_five_contributes_three hn hbalance h3 h5 hmem hne
  have hpow (j : ℕ) : 3 ∣ 1 + 2 ^ (2 * j + 1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
      omega
  have hmod (j : ℕ) : (1 + p ^ j) % 3 = (1 + 2 ^ j) % 3 := by
    rw [Nat.add_mod 1 (p ^ j) 3, Nat.add_mod 1 (2 ^ j) 3, Nat.pow_mod p j 3, hp]
  rw [Nat.dvd_iff_mod_eq_zero, hmod, hk]
  exact Nat.dvd_iff_mod_eq_zero.mp (hpow k)

theorem parity_of_two_and_exclusion_of_eleven (n : ℕ) (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1) :
    Even (n.factorization 2) ∧ n.factorization 11 ≠ 1 := by
  constructor
  · exact even_factorization_of_mod_three_eq_two hn hbalance h3 h5 (by decide) (by decide)
  · obtain ⟨k, hk⟩ := even_factorization_of_mod_three_eq_two (p := 11)
      hn hbalance h3 h5 (by decide) (by decide)
    omega

end Partial1052

namespace Partial1052

theorem seed_dvd_when_six_mod_twelve (a : ℕ) (ha : a % 12 = 6) :
    65 ∣ 1 + 2 ^ a := by
  have h (j : ℕ) : 65 ∣ 1 + 2 ^ (12 * j + 6) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 12 * (j + 1) + 6 = (12 * j + 6) + 12 by omega, pow_add]
      omega
  have he : a = 12 * (a / 12) + 6 := by omega
  exact he ▸ h (a / 12)

theorem no_other_component_dvd_by_seed_prime {n p r : ℕ} (hn : 0 < n)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (h2 : 2 ∈ n.primeFactors) (hp : p ∈ n.primeFactors.erase 2) (hr : r.Prime)
    (hr2 : r ≠ 2) (hr1 : n.factorization r = 1) (hseed : r ∣ 1 + 2 ^ n.factorization 2) :
    ¬ r ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
  have hsub : ({p, 2} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hpmem h2
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair hp2, hbalance] at hpair
  have hsquare : r ^ 2 ∣ 2 * n := by
    simpa only [pow_two] using (Nat.mul_dvd_mul hd hseed).trans hpair
  have hle := (hr.pow_dvd_iff_le_factorization (n := 2 * n) (by omega)).mp hsquare
  have hz : (2 : ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by decide) hn.ne', Finsupp.add_apply, hz, hr1] at hle
  omega

theorem seed_exponent_lower_bound {n p : ℕ} (hn : 0 < n)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hs : ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) =
      ({3, 5, 7, 13} : Finset ℕ))
    (ha : n.factorization 2 % 12 = 6) (hp : p ∈ n.primeFactors.erase 2)
    (hpS : p ∉ ({3, 5, 7, 13} : Finset ℕ)) :
    2 ≤ n.factorization p ∧ ((5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1) → 3 ≤ n.factorization p) := by
  have hsimple {q : ℕ} (hq : q ∈ ({3, 5, 7, 13} : Finset ℕ)) : n.factorization q = 1 := by
    rw [← hs, Finset.mem_filter] at hq
    exact hq.2
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hp0 : n.factorization p ≠ 0 := by
    have hpmem := (Finset.mem_erase.mp hp).2
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hpmem
  have hp1 : n.factorization p ≠ 1 := by
    intro he
    apply hpS
    rw [← hs]
    exact Finset.mem_filter.mpr ⟨hp, he⟩
  refine ⟨by omega, fun hbad => ?_⟩
  by_contra hlt
  have he : n.factorization p = 2 := by omega
  have hseed := seed_dvd_when_six_mod_twelve _ ha
  rcases hbad with h5 | h13
  · apply no_other_component_dvd_by_seed_prime hn hbalance h2 hp (r := 5)
      (by decide) (by decide) (hsimple (by decide)) (dvd_trans (by decide : 5 ∣ 65) hseed)
    simpa only [he, Nat.add_comm 1] using h5
  · apply no_other_component_dvd_by_seed_prime hn hbalance h2 hp (r := 13)
      (by decide) (by decide) (hsimple (by decide)) (dvd_trans (by decide : 13 ∣ 65) hseed)
    simpa only [he, Nat.add_comm 1] using h13

end Partial1052

namespace UnitaryPerfect1052

theorem normalized_odd_balance {n : ℕ} (hn : 0 < n) (h2 : 1 ≤ n.factorization 2)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
      Finset.mul_prod_erase _ (fun (p : ℕ) => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) /
        (p : ℚ) ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpos : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp
      ring
    _ = _ := Finset.prod_div_distrib _ _
    _ = 2 := by
      have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
        exact_mod_cast hbalance
      have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      rw [hnum, hden]
      have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

end UnitaryPerfect1052

namespace Sieve1052

private theorem round_up (v d : ℕ) (hd : 0 < d) :
    ((v : ℚ) / 1000000000) * (1 + (d : ℚ)⁻¹) ≤
    ((v + v / d + 1 : ℕ) : ℚ) / 1000000000 := by
  have h := Nat.div_add_mod v d
  have hm := Nat.mod_lt v hd
  have hn : v ≤ (v / d + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / d) d]
    omega
  have hq : (v : ℚ) ≤ ((v / d : ℕ) + 1 : ℚ) * d := by exact_mod_cast hn
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  push_cast
  field_simp
  linarith

private theorem factor_antitone (p u v : ℕ) (hp : 1 ≤ p) (huv : u ≤ v) :
    1 + ((p : ℚ) ^ v)⁻¹ ≤ 1 + ((p : ℚ) ^ u)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp' huv)) 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem upper_remainder (t : Finset ℕ) (e : ℕ → ℕ)
    (ht : ∀ p ∈ t, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e p ∧
      ((5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1) → 3 ≤ e p)) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) < 4096 / 4033 := by
  classical
  let floorExp := fun p : ℕ => if 5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1 then 3 else 2
  let eligible := fun p : ℕ => 11 ≤ p ∧ p ≠ 13 ∧
    (¬ 2 ∣ p) ∧ (¬ 3 ∣ p) ∧ (¬ 5 ∣ p) ∧ (¬ 7 ∣ p) ∧ (p = 11 ∨ (¬ 11 ∣ p)) ∧ (¬ 13 ∣ p)
  let sievedFactor := fun p : ℕ =>
    if eligible p then 1 + ((p : ℚ) ^ floorExp p)⁻¹ else 1
  let numerator : ℕ → ℕ := Nat.rec 1000000000 (fun p v =>
    if eligible p then v + v / p ^ floorExp p + 1 else v)
  have head_le (k : ℕ) :
      (∏ p ∈ Finset.range k, sievedFactor p) ≤ (Nat.cast (numerator k) : ℚ) / 1000000000 := by
    induction k with
    | zero => norm_num [numerator]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      by_cases hk : eligible k
      · have hk0 : 0 < k := by have _ := hk.1; omega
        have he : numerator (k+1) = numerator k + numerator k / k ^ floorExp k + 1 := by
          change (if eligible k then _ else _) = _
          rw [if_pos hk]
        rw [he, show sievedFactor k = 1 + ((k : ℚ) ^ floorExp k)⁻¹ by simp [sievedFactor,hk]]
        exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans
          (by simpa only [Nat.cast_pow] using round_up (numerator k) (k ^ floorExp k) (pow_pos hk0 _))
      · have he : numerator (k+1) = numerator k := by
          change (if eligible k then _ else _) = _
          rw [if_neg hk]
        simpa [he, sievedFactor, hk] using ih
  have hvalue : numerator 801 = 1014934467 := by
    dsimp only [numerator, eligible, floorExp]
    decide +kernel
  let lo := t.filter (fun p => p < 801)
  let hi := t.filter (fun p => ¬p < 801)
  have h1 (p : ℕ) : 1 ≤ sievedFactor p := by
    unfold sievedFactor
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · rfl
  have hlo : (∏ p ∈ lo, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ (Nat.cast (numerator 801) : ℚ) / 1000000000 := calc
    _ ≤ ∏ p ∈ lo, sievedFactor p := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      obtain ⟨hpr, h11, h13, h2, h3⟩ := ht p (Finset.mem_filter.mp hp).1
      have nd (q : ℕ) (hq : 1 < q) (hne : q ≠ p) : (¬ q ∣ p) := fun hd =>
        hne ((hpr.eq_one_or_self_of_dvd q hd).resolve_left (by omega))
      have hh : eligible p := ⟨h11,h13,nd 2 (by decide) (by omega),
        nd 3 (by decide) (by omega), nd 5 (by decide) (by omega),
        nd 7 (by decide) (by omega), by
          by_cases he : p = 11
          · exact Or.inl he
          · exact Or.inr (nd 11 (by decide) (by omega)),
        nd 13 (by decide) (by omega)⟩
      simp only [sievedFactor, if_pos hh]
      apply factor_antitone p _ _ hpr.one_le
      unfold floorExp
      split_ifs with h
      · exact h3 h
      · exact h2
    _ ≤ ∏ p ∈ Finset.range 801, sievedFactor p :=
      Finset.prod_le_prod_of_subset_of_one_le
        (fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun p _ => zero_le_one.trans (h1 p)) (fun p _ _ => h1 p)
    _ ≤ _ := head_le 801
  have hhi : (∏ p ∈ hi, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ ((2 * (801 : ℚ) - 2) / (2 * (801 : ℚ) - 3)) := calc
    _ ≤ ∏ p ∈ hi, (1 + ((p : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      obtain ⟨hpr, _, _, h2, _⟩ := ht p (Finset.mem_filter.mp hp).1
      exact factor_antitone p _ _ hpr.one_le h2
    _ ≤ ((2 * (801 : ℚ) - 2) / (2 * (801 : ℚ) - 3)) := by
      apply FourSupport.tail_aux hi.card hi rfl 801 (by decide)
      intro p hp
      obtain ⟨hpt, h801⟩ := Finset.mem_filter.mp hp
      exact ⟨by omega, (ht p hpt).1.odd_of_ne_two (by omega)⟩
  calc
    _ = (∏ p ∈ lo, (1 + ((p : ℚ) ^ e p)⁻¹)) *
        (∏ p ∈ hi, (1 + ((p : ℚ) ^ e p)⁻¹)) := (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ ((Nat.cast (numerator 801) : ℚ) / 1000000000) * ((2 * (801 : ℚ) - 2) / (2 * (801 : ℚ) - 3)) :=
      mul_le_mul hlo hhi (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    _ < _ := by rw [hvalue]; norm_num

theorem bound_of_sieve (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (hS : s.filter (fun p => e p = 1) = ({3,5,7,13} : Finset ℕ))
    (hlow : ∀ p ∈ s, p ∉ ({3,5,7,13} : Finset ℕ) →
      2 ≤ e p ∧ ((5 ∣ p ^ 2 + 1 ∨ 13 ∣ p ^ 2 + 1) → 3 ≤ e p))
    (hbal : (1 + ((2 : ℚ) ^ a)⁻¹) * (∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹)) = 2) :
    a < 18 := by
  classical
  let core : Finset ℕ := {3,5,7,13}
  let t := s.filter (fun p => ¬e p = 1)
  have hs1 {p : ℕ} (hp : p ∈ core) : e p = 1 := by
    change p ∈ ({3,5,7,13} : Finset ℕ) at hp
    rw [← hS] at hp
    exact (Finset.mem_filter.mp hp).2
  have hcore : (∏ p ∈ s.filter (fun q => e q = 1), (1 + ((p : ℚ) ^ e p)⁻¹)) = 128 / 65 := by
    rw [hS]
    change (∏ p ∈ core, (1 + ((p : ℚ) ^ e p)⁻¹)) = _
    calc
      _ = ∏ p ∈ core, (1 + (p : ℚ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hs1 hp, pow_one]
      _ = _ := by norm_num [core, Finset.prod_insert]
  have hrem : (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) < 4096 / 4033 := by
    apply upper_remainder
    intro p hp
    obtain ⟨hps, he⟩ := Finset.mem_filter.mp hp
    have hh : p ∉ core := fun hx => he (hs1 hx)
    have hpr := (hs p hps).1
    obtain ⟨he2,he3⟩ := hlow p hps hh
    have h11 : 11 ≤ p := by
      have hne := (hs p hps).2
      by_contra! hlt
      interval_cases p <;> norm_num [core] at *
    exact ⟨hpr,h11,fun hx => hh (by simp [core,hx]),he2,he3⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not s (fun p => e p = 1)
    (fun p => 1 + ((p : ℚ) ^ e p)⁻¹)
  rw [hcore] at hsplit
  by_contra! h18
  have hpow : (2 : ℚ) ^ 18 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h18
  have hle := add_le_add_right (inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 18) hpow) 1
  have hupper := mul_lt_mul_of_pos_left hrem (by norm_num : (0 : ℚ) < 128 / 65)
  change (128 / 65 : ℚ) * (∏ p ∈ s.filter (fun p => ¬e p = 1), _) < _ at hupper
  rw [hsplit] at hupper
  have hn : 0 ≤ ∏ p ∈ s, (1 + ((p : ℚ) ^ e p)⁻¹) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hlt := (mul_le_mul_of_nonneg_right hle hn).trans_lt
    (mul_lt_mul_of_pos_left hupper (by norm_num))
  rw [hbal] at hlt
  norm_num at hlt

end Sieve1052
/-- From exponent ten, at most four first-power odd primes force one support
and exclude the congruence class six modulo twelve. -/
theorem four_prime_restriction {n : ℕ} (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 10 ≤ n.factorization 2)
    (hcard : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card ≤ 4) :
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) = {3, 5, 7, 13} ∧
      Even (n.factorization 2) ∧ n.factorization 2 % 12 ≠ 6 := by
  let s := n.primeFactors.erase 2
  let T := s.filter (fun p => n.factorization p = 1)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
    exact ⟨hprime, hne, hprime.factorization_pos_of_dvd hn.ne' hdvd⟩
  have hrat := UnitaryPerfect1052.normalized_odd_balance hn (by omega) hbalance
  have hsupport := FourSupport.first_power_support s n.factorization (n.factorization 2) hs hcard
    ha hrat
  change T = {3, 5, 7, 11} ∨ T = {3, 5, 7, 13} at hsupport
  have hfirst (p : ℕ) (hp : p ∈ T) : n.factorization p = 1 := (Finset.mem_filter.mp hp).2
  have h3 : n.factorization 3 = 1 := hfirst 3 (by rcases hsupport with h|h <;> rw [h] <;> decide)
  have h5 : n.factorization 5 = 1 := hfirst 5 (by rcases hsupport with h|h <;> rw [h] <;> decide)
  obtain ⟨heven, h11⟩ := Partial1052.parity_of_two_and_exclusion_of_eleven n hn hbalance h3 h5
  rcases hsupport with hexcluded | hcore
  · exact (h11 (hfirst 11 (by rw [hexcluded]; decide))).elim
  have hres : n.factorization 2 % 12 ≠ 6 := by
    intro h6
    have hfloor := fun p hp hps => Partial1052.seed_exponent_lower_bound (p := p)
      hn hbalance hcore h6 hp hps
    have hlt := Sieve1052.bound_of_sieve s n.factorization (n.factorization 2)
      (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩) hcore hfloor hrat
    omega
  exact ⟨hcore, heven, hres⟩

/-- Six is the only exponent congruent to six modulo twelve with at most four
odd primes of exponent one. -/
theorem six_mod_twelve {n : ℕ} (hn : 0 < n)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hcard : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)).card ≤ 4)
    (h6 : n.factorization 2 % 12 = 6) : n.factorization 2 = 6 := by
  by_contra hne
  have ha : 10 ≤ n.factorization 2 := by omega
  exact (four_prime_restriction hn hbalance ha hcard).2.2 h6
/- The mask has bit p set for each prime p up to 512. For larger p, the
product of those primes is the modulus of the coprimality test. Work in
blocks to bound memory when the kernel checks the integer recurrence. -/
namespace BinarySieve

section

variable (step : Nat → Nat → Nat)
    (equation : step = let eligible := fun p : Nat => 11 ≤ p ∧ p ≠ 13 ∧ (if p ≤ 512 then (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1 else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
    let allowed := fun (p t : Nat) => ¬ 3 ∣ p^t + 1 ∧ ¬ 5 ∣ p^t + 1 ∧ ¬ 7 ∣ p^t + 1 ∧
      (true = false ∨ p = 31 ∨ ¬ 13 ∣ p^t + 1) ∧ (true = false ∨ p = 41 ∨ ¬ 29 ∣ p^t + 1)
    let floorExp := fun (p : Nat) => if p ≠ 0 ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
    (fun (p v : Nat) => if eligible p then v + v / p ^ floorExp p + 1 else v))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS4096 (hstep : type_of% equation) :
    Nat.rec 1000000000000 (fun j v => step (0 + j) v) 4096 = 1015611753486 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS8192 (hstep : type_of% equation) :
    Nat.rec 1015611753486 (fun j v => step (4096 + j) v) 4096 = 1015617026486 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS12288 (hstep : type_of% equation) :
    Nat.rec 1015617026486 (fun j v => step (8192 + j) v) 4096 = 1015618778380 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS16384 (hstep : type_of% equation) :
    Nat.rec 1015618778380 (fun j v => step (12288 + j) v) 4096 = 1015619582273 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS20480 (hstep : type_of% equation) :
    Nat.rec 1015619582273 (fun j v => step (16384 + j) v) 4096 = 1015620064168 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS24576 (hstep : type_of% equation) :
    Nat.rec 1015620064168 (fun j v => step (20480 + j) v) 4096 = 1015620398412 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS28672 (hstep : type_of% equation) :
    Nat.rec 1015620398412 (fun j v => step (24576 + j) v) 4096 = 1015620613584 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS32768 (hstep : type_of% equation) :
    Nat.rec 1015620613584 (fun j v => step (28672 + j) v) 4096 = 1015620768790 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS36864 (hstep : type_of% equation) :
    Nat.rec 1015620768790 (fun j v => step (32768 + j) v) 4096 = 1015620898316 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS40960 (hstep : type_of% equation) :
    Nat.rec 1015620898316 (fun j v => step (36864 + j) v) 4096 = 1015620991209 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS45056 (hstep : type_of% equation) :
    Nat.rec 1015620991209 (fun j v => step (40960 + j) v) 4096 = 1015621072778 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS49152 (hstep : type_of% equation) :
    Nat.rec 1015621072778 (fun j v => step (45056 + j) v) 4096 = 1015621143672 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS53248 (hstep : type_of% equation) :
    Nat.rec 1015621143672 (fun j v => step (49152 + j) v) 4096 = 1015621200540 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS57344 (hstep : type_of% equation) :
    Nat.rec 1015621200540 (fun j v => step (53248 + j) v) 4096 = 1015621250007 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS61440 (hstep : type_of% equation) :
    Nat.rec 1015621250007 (fun j v => step (57344 + j) v) 4096 = 1015621289249 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS65536 (hstep : type_of% equation) :
    Nat.rec 1015621289249 (fun j v => step (61440 + j) v) 4096 = 1015621323881 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS69632 (hstep : type_of% equation) :
    Nat.rec 1015621323881 (fun j v => step (65536 + j) v) 4096 = 1015621356060 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS73728 (hstep : type_of% equation) :
    Nat.rec 1015621356060 (fun j v => step (69632 + j) v) 4096 = 1015621387134 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS77824 (hstep : type_of% equation) :
    Nat.rec 1015621387134 (fun j v => step (73728 + j) v) 4096 = 1015621412162 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS81920 (hstep : type_of% equation) :
    Nat.rec 1015621412162 (fun j v => step (77824 + j) v) 4096 = 1015621434558 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS86016 (hstep : type_of% equation) :
    Nat.rec 1015621434558 (fun j v => step (81920 + j) v) 4096 = 1015621455297 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS90112 (hstep : type_of% equation) :
    Nat.rec 1015621455297 (fun j v => step (86016 + j) v) 4096 = 1015621475092 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS94208 (hstep : type_of% equation) :
    Nat.rec 1015621475092 (fun j v => step (90112 + j) v) 4096 = 1015621490417 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS98304 (hstep : type_of% equation) :
    Nat.rec 1015621490417 (fun j v => step (94208 + j) v) 4096 = 1015621506055 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS102400 (hstep : type_of% equation) :
    Nat.rec 1015621506055 (fun j v => step (98304 + j) v) 4096 = 1015621520850 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS106496 (hstep : type_of% equation) :
    Nat.rec 1015621520850 (fun j v => step (102400 + j) v) 4096 = 1015621532677 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS110592 (hstep : type_of% equation) :
    Nat.rec 1015621532677 (fun j v => step (106496 + j) v) 4096 = 1015621544763 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS114688 (hstep : type_of% equation) :
    Nat.rec 1015621544763 (fun j v => step (110592 + j) v) 4096 = 1015621556098 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS118784 (hstep : type_of% equation) :
    Nat.rec 1015621556098 (fun j v => step (114688 + j) v) 4096 = 1015621566221 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS122880 (hstep : type_of% equation) :
    Nat.rec 1015621566221 (fun j v => step (118784 + j) v) 4096 = 1015621576170 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS126976 (hstep : type_of% equation) :
    Nat.rec 1015621576170 (fun j v => step (122880 + j) v) 4096 = 1015621584530 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS131072 (hstep : type_of% equation) :
    Nat.rec 1015621584530 (fun j v => step (126976 + j) v) 4096 = 1015621592988 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS135168 (hstep : type_of% equation) :
    Nat.rec 1015621592988 (fun j v => step (131072 + j) v) 4096 = 1015621601114 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS139264 (hstep : type_of% equation) :
    Nat.rec 1015621601114 (fun j v => step (135168 + j) v) 4096 = 1015621608760 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS143360 (hstep : type_of% equation) :
    Nat.rec 1015621608760 (fun j v => step (139264 + j) v) 4096 = 1015621616117 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS147456 (hstep : type_of% equation) :
    Nat.rec 1015621616117 (fun j v => step (143360 + j) v) 4096 = 1015621622828 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS151552 (hstep : type_of% equation) :
    Nat.rec 1015621622828 (fun j v => step (147456 + j) v) 4096 = 1015621629075 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS155648 (hstep : type_of% equation) :
    Nat.rec 1015621629075 (fun j v => step (151552 + j) v) 4096 = 1015621634832 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS159744 (hstep : type_of% equation) :
    Nat.rec 1015621634832 (fun j v => step (155648 + j) v) 4096 = 1015621640488 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS163840 (hstep : type_of% equation) :
    Nat.rec 1015621640488 (fun j v => step (159744 + j) v) 4096 = 1015621645767 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS167936 (hstep : type_of% equation) :
    Nat.rec 1015621645767 (fun j v => step (163840 + j) v) 4096 = 1015621651129 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS172032 (hstep : type_of% equation) :
    Nat.rec 1015621651129 (fun j v => step (167936 + j) v) 4096 = 1015621655961 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS176128 (hstep : type_of% equation) :
    Nat.rec 1015621655961 (fun j v => step (172032 + j) v) 4096 = 1015621660552 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS180224 (hstep : type_of% equation) :
    Nat.rec 1015621660552 (fun j v => step (176128 + j) v) 4096 = 1015621665218 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS184320 (hstep : type_of% equation) :
    Nat.rec 1015621665218 (fun j v => step (180224 + j) v) 4096 = 1015621669521 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS188416 (hstep : type_of% equation) :
    Nat.rec 1015621669521 (fun j v => step (184320 + j) v) 4096 = 1015621673622 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS192512 (hstep : type_of% equation) :
    Nat.rec 1015621673622 (fun j v => step (188416 + j) v) 4096 = 1015621677448 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS196608 (hstep : type_of% equation) :
    Nat.rec 1015621677448 (fun j v => step (192512 + j) v) 4096 = 1015621681048 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS200704 (hstep : type_of% equation) :
    Nat.rec 1015621681048 (fun j v => step (196608 + j) v) 4096 = 1015621684667 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS204800 (hstep : type_of% equation) :
    Nat.rec 1015621684667 (fun j v => step (200704 + j) v) 4096 = 1015621688142 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS208896 (hstep : type_of% equation) :
    Nat.rec 1015621688142 (fun j v => step (204800 + j) v) 4096 = 1015621691382 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS212992 (hstep : type_of% equation) :
    Nat.rec 1015621691382 (fun j v => step (208896 + j) v) 4096 = 1015621694376 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS217088 (hstep : type_of% equation) :
    Nat.rec 1015621694376 (fun j v => step (212992 + j) v) 4096 = 1015621697410 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS221184 (hstep : type_of% equation) :
    Nat.rec 1015621697410 (fun j v => step (217088 + j) v) 4096 = 1015621700440 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS225280 (hstep : type_of% equation) :
    Nat.rec 1015621700440 (fun j v => step (221184 + j) v) 4096 = 1015621703234 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS229376 (hstep : type_of% equation) :
    Nat.rec 1015621703234 (fun j v => step (225280 + j) v) 4096 = 1015621705985 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS233472 (hstep : type_of% equation) :
    Nat.rec 1015621705985 (fun j v => step (229376 + j) v) 4096 = 1015621708846 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS237568 (hstep : type_of% equation) :
    Nat.rec 1015621708846 (fun j v => step (233472 + j) v) 4096 = 1015621711337 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS241664 (hstep : type_of% equation) :
    Nat.rec 1015621711337 (fun j v => step (237568 + j) v) 4096 = 1015621713867 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS245760 (hstep : type_of% equation) :
    Nat.rec 1015621713867 (fun j v => step (241664 + j) v) 4096 = 1015621716391 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS249856 (hstep : type_of% equation) :
    Nat.rec 1015621716391 (fun j v => step (245760 + j) v) 4096 = 1015621718871 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS253952 (hstep : type_of% equation) :
    Nat.rec 1015621718871 (fun j v => step (249856 + j) v) 4096 = 1015621721076 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS258048 (hstep : type_of% equation) :
    Nat.rec 1015621721076 (fun j v => step (253952 + j) v) 4096 = 1015621723256 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS262144 (hstep : type_of% equation) :
    Nat.rec 1015621723256 (fun j v => step (258048 + j) v) 4096 = 1015621725339 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockS262145 (hstep : type_of% equation) :
    Nat.rec 1015621725339 (fun j v => step (262144 + j) v) 1 = 1015621725339 := by
  subst step
  decide +kernel

end

section

variable (step : Nat → Nat → Nat)
    (equation : step = let eligible := fun p : Nat => 11 ≤ p ∧ p ≠ 13 ∧ (if p ≤ 512 then (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1 else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
    let allowed := fun (p t : Nat) => ¬ 3 ∣ p^t + 1 ∧ ¬ 5 ∣ p^t + 1 ∧ ¬ 7 ∣ p^t + 1 ∧
      (false = false ∨ p = 31 ∨ ¬ 13 ∣ p^t + 1) ∧ (false = false ∨ p = 41 ∨ ¬ 29 ∣ p^t + 1)
    let floorExp := fun (p : Nat) => if p ≠ 29 ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
    (fun (p v : Nat) => if eligible p then v + v / p ^ floorExp p + 1 else v))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockW29_4096 (hstep : type_of% equation) :
    Nat.rec 1000000000000 (fun j v => step (0 + j) v) 4096 = 1014684440000 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockW29_4097 (hstep : type_of% equation) :
    Nat.rec 1014684440000 (fun j v => step (4096 + j) v) 1 = 1014684440000 := by
  subst step
  decide +kernel

end

section

variable (step : Nat → Nat → Nat)
    (equation : step = let eligible := fun p : Nat => 11 ≤ p ∧ p ≠ 13 ∧ (if p ≤ 512 then (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1 else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
    let allowed := fun (p t : Nat) => ¬ 3 ∣ p^t + 1 ∧ ¬ 5 ∣ p^t + 1 ∧ ¬ 7 ∣ p^t + 1 ∧
      (false = false ∨ p = 31 ∨ ¬ 13 ∣ p^t + 1) ∧ (false = false ∨ p = 41 ∨ ¬ 29 ∣ p^t + 1)
    let floorExp := fun (p : Nat) => if p ≠ 31 ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
    (fun (p v : Nat) => if eligible p then v + v / p ^ floorExp p + 1 else v))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockW31_4096 (hstep : type_of% equation) :
    Nat.rec 1000000000000 (fun j v => step (0 + j) v) 4096 = 1014834605660 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockW31_4097 (hstep : type_of% equation) :
    Nat.rec 1014834605660 (fun j v => step (4096 + j) v) 1 = 1014834605660 := by
  subst step
  decide +kernel

end

section

variable (step : Nat → Nat → Nat)
    (equation : step = let eligible := fun p : Nat => 11 ≤ p ∧ p ≠ 13 ∧ (if p ≤ 512 then (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1 else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
    let allowed := fun (p t : Nat) => ¬ 3 ∣ p^t + 1 ∧ ¬ 5 ∣ p^t + 1 ∧ ¬ 7 ∣ p^t + 1 ∧
      (false = false ∨ p = 31 ∨ ¬ 13 ∣ p^t + 1) ∧ (false = false ∨ p = 41 ∨ ¬ 29 ∣ p^t + 1)
    let floorExp := fun (p : Nat) => if p ≠ 41 ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
    (fun (p v : Nat) => if eligible p then v + v / p ^ floorExp p + 1 else v))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockW41_4096 (hstep : type_of% equation) :
    Nat.rec 1000000000000 (fun j v => step (0 + j) v) 4096 = 1015285907169 := by
  subst step
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem blockW41_4097 (hstep : type_of% equation) :
    Nat.rec 1015285907169 (fun j v => step (4096 + j) v) 1 = 1015285907169 := by
  subst step
  decide +kernel

end

end BinarySieve

namespace BinarySieve

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem head_value (strong : Bool) (missing : Nat)
    (hc : (strong = true ∧ missing = 0) ∨
      (strong = false ∧ (missing = 29 ∨ missing = 31 ∨ missing = 41))) :
    let eligible := fun p : Nat => 11 ≤ p ∧ p ≠ 13 ∧ (if p ≤ 512 then (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1 else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
    let allowed := fun (p t : Nat) => ¬ 3 ∣ p^t + 1 ∧ ¬ 5 ∣ p^t + 1 ∧ ¬ 7 ∣ p^t + 1 ∧
      (strong = false ∨ p = 31 ∨ ¬ 13 ∣ p^t + 1) ∧ (strong = false ∨ p = 41 ∨ ¬ 29 ∣ p^t + 1)
    let floorExp := fun (p : Nat) => if p ≠ missing ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
    let numerator : Nat → Nat := Nat.rec 1000000000000 (fun p v => if eligible p then v + v / p ^ floorExp p + 1 else v)
    numerator (if strong then 262145 else 4097) ≤ (if strong then 1015621750000 else 1015340000000) := by
  let eligible := fun p : Nat => 11 ≤ p ∧ p ≠ 13 ∧ (if p ≤ 512 then (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1 else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
  let allowed := fun (p t : Nat) => ¬ 3 ∣ p^t + 1 ∧ ¬ 5 ∣ p^t + 1 ∧ ¬ 7 ∣ p^t + 1 ∧
      (strong = false ∨ p = 31 ∨ ¬ 13 ∣ p^t + 1) ∧ (strong = false ∨ p = 41 ∨ ¬ 29 ∣ p^t + 1)
  let floorExp := fun (p : Nat) => if p ≠ missing ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
  let step := fun (p v : Nat) => if eligible p then v + v / p ^ floorExp p + 1 else v
  let num : Nat → Nat := Nat.rec 1000000000000 step
  have chunk (lo len v w : Nat) (hlo : num lo = v)
      (hval : Nat.rec v (fun j v => step (lo+j) v) len = w) : num (lo+len) = w := by
    have h (k : Nat) : num (lo+k) = Nat.rec v (fun j v => step (lo+j) v) k := by
      induction k with
      | zero => exact hlo
      | succ k ih => exact congrArg (step (lo+k)) ih
    exact (h len).trans hval
  change num (if strong then 262145 else 4097) ≤ _
  rcases hc with ⟨hs,hm⟩ | ⟨hs,hm | hm | hm⟩
  · subst strong
    subst missing
    have h0 : num 0 = 1000000000000 := rfl
    have h4096 : num 4096 = 1015611753486 := chunk 0 4096 _ _ h0 (blockS4096 step rfl)
    have h8192 : num 8192 = 1015617026486 := chunk 4096 4096 _ _ h4096 (blockS8192 step rfl)
    have h12288 : num 12288 = 1015618778380 := chunk 8192 4096 _ _ h8192 (blockS12288 step rfl)
    have h16384 : num 16384 = 1015619582273 := chunk 12288 4096 _ _ h12288 (blockS16384 step rfl)
    have h20480 : num 20480 = 1015620064168 := chunk 16384 4096 _ _ h16384 (blockS20480 step rfl)
    have h24576 : num 24576 = 1015620398412 := chunk 20480 4096 _ _ h20480 (blockS24576 step rfl)
    have h28672 : num 28672 = 1015620613584 := chunk 24576 4096 _ _ h24576 (blockS28672 step rfl)
    have h32768 : num 32768 = 1015620768790 := chunk 28672 4096 _ _ h28672 (blockS32768 step rfl)
    have h36864 : num 36864 = 1015620898316 := chunk 32768 4096 _ _ h32768 (blockS36864 step rfl)
    have h40960 : num 40960 = 1015620991209 := chunk 36864 4096 _ _ h36864 (blockS40960 step rfl)
    have h45056 : num 45056 = 1015621072778 := chunk 40960 4096 _ _ h40960 (blockS45056 step rfl)
    have h49152 : num 49152 = 1015621143672 := chunk 45056 4096 _ _ h45056 (blockS49152 step rfl)
    have h53248 : num 53248 = 1015621200540 := chunk 49152 4096 _ _ h49152 (blockS53248 step rfl)
    have h57344 : num 57344 = 1015621250007 := chunk 53248 4096 _ _ h53248 (blockS57344 step rfl)
    have h61440 : num 61440 = 1015621289249 := chunk 57344 4096 _ _ h57344 (blockS61440 step rfl)
    have h65536 : num 65536 = 1015621323881 := chunk 61440 4096 _ _ h61440 (blockS65536 step rfl)
    have h69632 : num 69632 = 1015621356060 := chunk 65536 4096 _ _ h65536 (blockS69632 step rfl)
    have h73728 : num 73728 = 1015621387134 := chunk 69632 4096 _ _ h69632 (blockS73728 step rfl)
    have h77824 : num 77824 = 1015621412162 := chunk 73728 4096 _ _ h73728 (blockS77824 step rfl)
    have h81920 : num 81920 = 1015621434558 := chunk 77824 4096 _ _ h77824 (blockS81920 step rfl)
    have h86016 : num 86016 = 1015621455297 := chunk 81920 4096 _ _ h81920 (blockS86016 step rfl)
    have h90112 : num 90112 = 1015621475092 := chunk 86016 4096 _ _ h86016 (blockS90112 step rfl)
    have h94208 : num 94208 = 1015621490417 := chunk 90112 4096 _ _ h90112 (blockS94208 step rfl)
    have h98304 : num 98304 = 1015621506055 := chunk 94208 4096 _ _ h94208 (blockS98304 step rfl)
    have h102400 : num 102400 = 1015621520850 := chunk 98304 4096 _ _ h98304 (blockS102400 step rfl)
    have h106496 : num 106496 = 1015621532677 := chunk 102400 4096 _ _ h102400 (blockS106496 step rfl)
    have h110592 : num 110592 = 1015621544763 := chunk 106496 4096 _ _ h106496 (blockS110592 step rfl)
    have h114688 : num 114688 = 1015621556098 := chunk 110592 4096 _ _ h110592 (blockS114688 step rfl)
    have h118784 : num 118784 = 1015621566221 := chunk 114688 4096 _ _ h114688 (blockS118784 step rfl)
    have h122880 : num 122880 = 1015621576170 := chunk 118784 4096 _ _ h118784 (blockS122880 step rfl)
    have h126976 : num 126976 = 1015621584530 := chunk 122880 4096 _ _ h122880 (blockS126976 step rfl)
    have h131072 : num 131072 = 1015621592988 := chunk 126976 4096 _ _ h126976 (blockS131072 step rfl)
    have h135168 : num 135168 = 1015621601114 := chunk 131072 4096 _ _ h131072 (blockS135168 step rfl)
    have h139264 : num 139264 = 1015621608760 := chunk 135168 4096 _ _ h135168 (blockS139264 step rfl)
    have h143360 : num 143360 = 1015621616117 := chunk 139264 4096 _ _ h139264 (blockS143360 step rfl)
    have h147456 : num 147456 = 1015621622828 := chunk 143360 4096 _ _ h143360 (blockS147456 step rfl)
    have h151552 : num 151552 = 1015621629075 := chunk 147456 4096 _ _ h147456 (blockS151552 step rfl)
    have h155648 : num 155648 = 1015621634832 := chunk 151552 4096 _ _ h151552 (blockS155648 step rfl)
    have h159744 : num 159744 = 1015621640488 := chunk 155648 4096 _ _ h155648 (blockS159744 step rfl)
    have h163840 : num 163840 = 1015621645767 := chunk 159744 4096 _ _ h159744 (blockS163840 step rfl)
    have h167936 : num 167936 = 1015621651129 := chunk 163840 4096 _ _ h163840 (blockS167936 step rfl)
    have h172032 : num 172032 = 1015621655961 := chunk 167936 4096 _ _ h167936 (blockS172032 step rfl)
    have h176128 : num 176128 = 1015621660552 := chunk 172032 4096 _ _ h172032 (blockS176128 step rfl)
    have h180224 : num 180224 = 1015621665218 := chunk 176128 4096 _ _ h176128 (blockS180224 step rfl)
    have h184320 : num 184320 = 1015621669521 := chunk 180224 4096 _ _ h180224 (blockS184320 step rfl)
    have h188416 : num 188416 = 1015621673622 := chunk 184320 4096 _ _ h184320 (blockS188416 step rfl)
    have h192512 : num 192512 = 1015621677448 := chunk 188416 4096 _ _ h188416 (blockS192512 step rfl)
    have h196608 : num 196608 = 1015621681048 := chunk 192512 4096 _ _ h192512 (blockS196608 step rfl)
    have h200704 : num 200704 = 1015621684667 := chunk 196608 4096 _ _ h196608 (blockS200704 step rfl)
    have h204800 : num 204800 = 1015621688142 := chunk 200704 4096 _ _ h200704 (blockS204800 step rfl)
    have h208896 : num 208896 = 1015621691382 := chunk 204800 4096 _ _ h204800 (blockS208896 step rfl)
    have h212992 : num 212992 = 1015621694376 := chunk 208896 4096 _ _ h208896 (blockS212992 step rfl)
    have h217088 : num 217088 = 1015621697410 := chunk 212992 4096 _ _ h212992 (blockS217088 step rfl)
    have h221184 : num 221184 = 1015621700440 := chunk 217088 4096 _ _ h217088 (blockS221184 step rfl)
    have h225280 : num 225280 = 1015621703234 := chunk 221184 4096 _ _ h221184 (blockS225280 step rfl)
    have h229376 : num 229376 = 1015621705985 := chunk 225280 4096 _ _ h225280 (blockS229376 step rfl)
    have h233472 : num 233472 = 1015621708846 := chunk 229376 4096 _ _ h229376 (blockS233472 step rfl)
    have h237568 : num 237568 = 1015621711337 := chunk 233472 4096 _ _ h233472 (blockS237568 step rfl)
    have h241664 : num 241664 = 1015621713867 := chunk 237568 4096 _ _ h237568 (blockS241664 step rfl)
    have h245760 : num 245760 = 1015621716391 := chunk 241664 4096 _ _ h241664 (blockS245760 step rfl)
    have h249856 : num 249856 = 1015621718871 := chunk 245760 4096 _ _ h245760 (blockS249856 step rfl)
    have h253952 : num 253952 = 1015621721076 := chunk 249856 4096 _ _ h249856 (blockS253952 step rfl)
    have h258048 : num 258048 = 1015621723256 := chunk 253952 4096 _ _ h253952 (blockS258048 step rfl)
    have h262144 : num 262144 = 1015621725339 := chunk 258048 4096 _ _ h258048 (blockS262144 step rfl)
    have h262145 : num 262145 = 1015621725339 := chunk 262144 1 _ _ h262144 (blockS262145 step rfl)
    exact Nat.le_trans (Nat.le_of_eq h262145) (by decide)
  · subst strong
    subst missing
    have h0 : num 0 = 1000000000000 := rfl
    have h4096 : num 4096 = 1014684440000 := chunk 0 4096 _ _ h0 (blockW29_4096 step rfl)
    have h4097 : num 4097 = 1014684440000 := chunk 4096 1 _ _ h4096 (blockW29_4097 step rfl)
    exact Nat.le_trans (Nat.le_of_eq h4097) (by decide)
  · subst strong
    subst missing
    have h0 : num 0 = 1000000000000 := rfl
    have h4096 : num 4096 = 1014834605660 := chunk 0 4096 _ _ h0 (blockW31_4096 step rfl)
    have h4097 : num 4097 = 1014834605660 := chunk 4096 1 _ _ h4096 (blockW31_4097 step rfl)
    exact Nat.le_trans (Nat.le_of_eq h4097) (by decide)
  · subst strong
    subst missing
    have h0 : num 0 = 1000000000000 := rfl
    have h4096 : num 4096 = 1015285907169 := chunk 0 4096 _ _ h0 (blockW41_4096 step rfl)
    have h4097 : num 4097 = 1015285907169 := chunk 4096 1 _ _ h4096 (blockW41_4097 step rfl)
    exact Nat.le_trans (Nat.le_of_eq h4097) (by decide)

end BinarySieve
namespace BinarySieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem eligible_of_prime (p : Nat) (hp : p.Prime) (h11 : 11 ≤ p) (h13 : p ≠ 13) :
    11 ≤ p ∧ p ≠ 13 ∧ (if p ≤ 512 then (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1 else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030) := by
  refine ⟨h11,h13,?_⟩
  by_cases h : p ≤ 512
  · rw [if_pos h]
    have small : ∀ i : Fin 513, (i : Nat).Prime → (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> (i : Nat)) % 2 = 1 := by decide +kernel
    exact small ⟨p,by omega⟩ hp
  · rw [if_neg h]
    exact (hp.coprime_factorial_of_lt (Nat.lt_of_not_ge h)).coprime_dvd_right
      (show 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030 ∣ Nat.factorial 512 by decide +kernel)

end BinarySieve
namespace FourCycle

private theorem cap_factor_le (p u v : ℕ) (hp : 1 ≤ p) (h : u ≤ v) :
    1 + ((p : ℚ) ^ v)⁻¹ ≤ 1 + ((p : ℚ) ^ u)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp' h)) 1

private theorem cap_split (t : Finset ℕ) (e : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hs : ∀ p ∈ t, p.Prime ∧ p ≠ 2 ∧ 2 ≤ e p)
    (C : ℚ) (hhead : (∏ p ∈ t.filter (fun p => p < M), (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ C) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ C * ((2 * (M : ℚ) - 2) / (2 * M - 3)) := by
  classical
  let hi := t.filter (fun p => ¬ p < M)
  have hhi : (∏ p ∈ hi, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ ((2 * (M : ℚ) - 2) / (2 * M - 3)) := calc
    _ ≤ ∏ p ∈ hi, (1 + ((p : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      obtain ⟨hpr, _, he⟩ := hs p (Finset.mem_filter.mp hp).1
      exact cap_factor_le p _ _ hpr.one_le he
    _ ≤ _ := by
      apply FourSupport.tail_aux hi.card hi rfl M hM
      intro p hp
      obtain ⟨hpt, hcut⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hp2, _⟩ := hs p hpt
      exact ⟨by omega, hpr.odd_of_ne_two hp2⟩
  have hC : 0 ≤ C := (Finset.prod_nonneg (fun _ _ => by positivity)).trans hhead
  rw [← Finset.prod_filter_mul_prod_filter_not t (fun p => p < M)
    (fun p => 1 + ((p : ℚ) ^ e p)⁻¹)]
  exact mul_le_mul hhead hhi (Finset.prod_nonneg (fun _ _ => by positivity)) hC

private theorem cap_round_up (v d : ℕ) (hd : 0 < d) :
    ((v : ℚ) / 1000000000000) * (1 + (d : ℚ)⁻¹) ≤
    ((v + v / d + 1 : ℕ) : ℚ) / 1000000000000 := by
  have h := Nat.div_add_mod v d
  have hm := Nat.mod_lt v hd
  have hn : v ≤ (v / d + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / d) d]
    omega
  have hq : (v : ℚ) ≤ ((v / d : ℕ) + 1 : ℚ) * d := by exact_mod_cast hn
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  push_cast
  field_simp
  linarith

set_option maxHeartbeats 1200000 in
theorem remainder_bound_sharp (t : Finset ℕ) (e : ℕ → ℕ) (strong : Bool) (m : ℕ)
    (hm : (strong = false ∧ m ∈ ({29,31,41} : Finset ℕ)) ∨ (strong = true ∧ m = 0))
    (ht : ∀ p ∈ t, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e p ∧ (p = m → e p ≠ 2) ∧
      ¬ 3 ∣ 1 + p ^ e p ∧ ¬ 5 ∣ 1 + p ^ e p ∧ ¬ 7 ∣ 1 + p ^ e p ∧
      (strong = true → (p ≠ 31 → ¬ 13 ∣ 1 + p ^ e p) ∧ (p ≠ 41 → ¬ 29 ∣ 1 + p ^ e p))) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) < (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ (if strong then 20 else 13 : ℕ))⁻¹) := by
  let eligible := fun p : ℕ => 11 ≤ p ∧ p ≠ 13 ∧
    (if p ≤ 512 then
      (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1
    else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
  let allowed := fun p u : ℕ =>
    ¬ 3 ∣ p ^ u + 1 ∧ ¬ 5 ∣ p ^ u + 1 ∧ ¬ 7 ∣ p ^ u + 1 ∧
    (strong = false ∨ p = 31 ∨ ¬ 13 ∣ p ^ u + 1) ∧
    (strong = false ∨ p = 41 ∨ ¬ 29 ∣ p ^ u + 1)
  let floorExp := fun p : ℕ => if p ≠ m ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
  let numerator : ℕ → ℕ := Nat.rec 1000000000000 (fun p v =>
    if eligible p then v + v / p ^ floorExp p + 1 else v)
  let M : ℕ := if strong then 262145 else 4097
  let V : ℕ := if strong then 1015621750000 else 1015340000000
  have hc : (strong = true ∧ m = 0) ∨
      (strong = false ∧ (m = 29 ∨ m = 31 ∨ m = 41)) := by
    rcases hm with ⟨hf, hm⟩ | ⟨hh, hm⟩
    · exact Or.inr ⟨hf, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm⟩
    · exact Or.inl ⟨hh, hm⟩
  have hval : numerator M ≤ V := BinarySieve.head_value strong m hc
  classical
  let f := fun p : ℕ => if eligible p then 1 + ((p : ℚ) ^ floorExp p)⁻¹ else 1
  have hf1 (p : ℕ) : 1 ≤ f p := by
    unfold f
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · rfl
  have head (k : ℕ) : (∏ p ∈ Finset.range k, f p) ≤ (Nat.cast (numerator k) : ℚ) / 1000000000000 := by
    induction k with
    | zero => norm_num [numerator]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      by_cases hk : eligible k
      · have hk0 : 0 < k := by have _ := hk.1; omega
        have he : numerator (k + 1) = numerator k + numerator k / k ^ floorExp k + 1 := by
          change (if eligible k then _ else _) = _
          rw [if_pos hk]
        rw [he, show f k = 1 + ((k : ℚ) ^ floorExp k)⁻¹ by simp [f,hk]]
        exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by
          simpa only [Nat.cast_pow] using cap_round_up (numerator k) (k ^ floorExp k) (pow_pos hk0 _))
      · have he : numerator (k + 1) = numerator k := by
          change (if eligible k then _ else _) = _
          rw [if_neg hk]
        simpa [he, f, hk] using ih
  have hlocal (p : ℕ) (hp : p ∈ t) : 1 + ((p : ℚ) ^ e p)⁻¹ ≤ f p := by
    obtain ⟨hp', h11, h13, h2, hm', h3', h5', h7', hs⟩ := ht p hp
    have hel : eligible p := BinarySieve.eligible_of_prime p hp' h11 h13
    have hal : allowed p (e p) := by
      simp only [allowed, ← Nat.add_comm 1]
      have hb : strong = false ∨ strong = true := by cases strong <;> simp
      rcases hb with hb | hb
      · exact ⟨h3',h5',h7',Or.inl hb,Or.inl hb⟩
      · obtain ⟨h13',h29'⟩ := hs hb
        refine ⟨h3',h5',h7',Or.inr ?_,Or.inr ?_⟩
        · by_cases hh : p = 31
          · exact Or.inl hh
          · exact Or.inr (h13' hh)
        · by_cases hh : p = 41
          · exact Or.inl hh
          · exact Or.inr (h29' hh)
    have hfloor : floorExp p ≤ e p := by
      unfold floorExp
      split_ifs with hc2 hc3
      · omega
      · by_contra! he
        have he' : e p = 2 := by omega
        rw [he'] at hal
        exact hc2 ⟨fun hh => hm' hh he', hal⟩
      · by_contra! he
        have he' : e p = 2 ∨ e p = 3 := by omega
        rcases he' with he' | he'
        · rw [he'] at hal
          exact hc2 ⟨fun hh => hm' hh he', hal⟩
        · rw [he'] at hal
          exact hc3 hal
    simpa only [f, if_pos hel] using cap_factor_le p _ _ hp'.one_le hfloor
  have hM : 2 ≤ M := by cases strong <;> decide
  have hhead : (∏ p ∈ t.filter (fun p => p < M), (1 + ((p : ℚ) ^ e p)⁻¹)) ≤
      (V : ℚ) / 1000000000000 := calc
    _ ≤ ∏ p ∈ t.filter (fun p => p < M), f p :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => hlocal p (Finset.mem_filter.mp hp).1)
    _ ≤ ∏ p ∈ Finset.range M, f p := Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => zero_le_one.trans (hf1 p)) (fun p _ _ => hf1 p)
    _ ≤ _ := (head M).trans (div_le_div_of_nonneg_right (by exact_mod_cast hval) (by norm_num))
  have hh := cap_split t e M hM (fun p hp => by
    obtain ⟨hpr, h11, _, h2, _⟩ := ht p hp
    exact ⟨hpr, by omega, h2⟩) _ hhead
  apply hh.trans_lt
  cases strong <;> norm_num [M,V]

theorem remainder_bound (t : Finset ℕ) (e : ℕ → ℕ) (strong : Bool) (m : ℕ)
    (hm : (strong = false ∧ m ∈ ({29,31,41} : Finset ℕ)) ∨ (strong = true ∧ m = 0))
    (ht : ∀ p ∈ t, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e p ∧ (p = m → e p ≠ 2) ∧
      ¬ 3 ∣ 1 + p ^ e p ∧ ¬ 5 ∣ 1 + p ^ e p ∧ ¬ 7 ∣ 1 + p ^ e p ∧
      (strong = true → (p ≠ 31 → ¬ 13 ∣ 1 + p ^ e p) ∧ (p ≠ 41 → ¬ 29 ∣ 1 + p ^ e p))) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) < (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 20)⁻¹) := by
  apply (remainder_bound_sharp t e strong m hm ht).trans_le
  cases strong <;> norm_num

end FourCycle
namespace FourCycle

theorem component_exhausts {n s r p k : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hs : s ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hps : p ≠ s)
    (hr : r.Prime) (hr2 : r ≠ 2) (hk : n.factorization r = k)
    (hsource : r ^ k ∣ 1 + s ^ n.factorization s) :
    ¬ r ∣ 1 + p ^ n.factorization p := by
  intro hd
  have hsub : ({s, p} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hs hp
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair hps.symm, hb] at hpair
  have hpow : r ^ (k + 1) ∣ 2 * n := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hsource hd).trans hpair
  have hle := (hr.pow_dvd_iff_le_factorization (n := 2 * n) (by omega)).mp hpow
  have hz : (2 : ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.ne', Finsupp.add_apply, hz, hk] at hle
  omega

theorem five_dvd_seed (a : ℕ) (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  have h (j : ℕ) : 5 ∣ 1 + 2 ^ (4 * j + 2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 4 * (j + 1) + 2 = (4 * j + 2) + 4 by omega, pow_add]
      omega
  have he : a = 4 * (a / 4) + 2 := by omega
  exact he ▸ h (a / 4)

end FourCycle
namespace FourCycle

theorem four_core_conditions {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (ha : n.factorization 2 % 4 = 2) {p : ℕ}
    (hp : p ∈ (n.primeFactors.erase 2).filter (fun q => ¬ n.factorization q = 1)) :
    p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
    (¬ 3 ∣ 1 + p ^ n.factorization p) ∧ (¬ 5 ∣ 1 + p ^ n.factorization p) ∧
    (¬ 7 ∣ 1 + p ^ n.factorization p) := by
  classical
  let s := n.primeFactors.erase 2
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let core : Finset ℕ := {3,5,7,13}
  have hsimple {p : ℕ} (hp : p ∈ core) : p ∈ s ∧ n.factorization p = 1 := by
    change p ∈ ({3,5,7,13} : Finset ℕ) at hp
    exact Finset.mem_filter.mp (hcore hp)
  have hmem {p : ℕ} (he : n.factorization p ≠ 0) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have h2 := hmem (p := 2) (by omega)
  have h5 := hsimple (p := 5) (by decide)
  have h7 := hsimple (p := 7) (by decide)
  have h13 := hsimple (p := 13) (by decide)
  obtain ⟨hps, hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hne2, hpm⟩ := Finset.mem_erase.mp hps
  have hpr := Nat.prime_of_mem_primeFactors hpm
  have hnc : p ∉ core := fun hc => hne (hsimple hc).2
  have h11 : 11 ≤ p := by
    by_contra! hlt
    interval_cases p <;> norm_num [core] at *
  have he := hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpm)
  refine ⟨hpr, h11, fun h => hnc (by simp [h,core]), by omega, ?_, ?_, ?_⟩
  · exact Partial1052.only_five_contributes_three hn hb (hsimple (p := 3) (by decide)).2
      h5.2 hpm (by omega)
  · exact Partial1052.no_other_component_dvd_by_seed_prime hn hb h2 hps
      (by decide) (by decide) h5.2 (five_dvd_seed _ ha)
  · exact component_exhausts hn hb (Finset.mem_of_mem_erase h13.1) hpm
      (fun h => hnc (by simp [h,core])) (by decide) (by decide) h7.2
      (by rw [h13.2]; decide)

theorem four_core_forced {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (ha : n.factorization 2 % 4 = 2)
    (hlo : (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 13)⁻¹) ≤
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun q => ¬ n.factorization q = 1),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) :
    ∀ m ∈ ({29,31,41} : Finset ℕ), n.factorization m = 2 := by
  intro m hm
  by_contra hmissing
  apply not_lt_of_ge hlo
  apply remainder_bound_sharp _ n.factorization false m (Or.inl ⟨rfl,hm⟩)
  intro p hp
  obtain ⟨hpr,h11,h13,he,h3,h5,h7⟩ := four_core_conditions hn hb hcore ha hp
  exact ⟨hpr,h11,h13,he,fun h => h ▸ hmissing,h3,h5,h7,by simp⟩

theorem four_core_repeated_bound {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (ha : n.factorization 2 % 4 = 2) :
    (∏ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1),
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) <
        (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 20)⁻¹) := by
  classical
  by_contra! hreq
  let s := n.primeFactors.erase 2
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let core : Finset ℕ := {3,5,7,13}
  have hsimple {p : ℕ} (hp : p ∈ core) : p ∈ s ∧ n.factorization p = 1 := by
    change p ∈ ({3,5,7,13} : Finset ℕ) at hp
    exact Finset.mem_filter.mp (hcore hp)
  have hmem {p : ℕ} (he : n.factorization p ≠ 0) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have h2 := hmem (p := 2) (by omega)
  have h5 := hsimple (p := 5) (by decide)
  have h7 := hsimple (p := 7) (by decide)
  have h13 := hsimple (p := 13) (by decide)
  have hlo : (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 13)⁻¹) ≤
      (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 20)⁻¹) := by norm_num
  have forced := four_core_forced hn hb hcore ha (hlo.trans hreq)
  have h29 := forced 29 (by decide)
  have h31 := forced 31 (by decide)
  have h41 := forced 41 (by decide)
  apply (not_lt_of_ge hreq)
  apply remainder_bound t n.factorization true 0 (Or.inr ⟨rfl,rfl⟩)
  intro p hp
  obtain ⟨hpr,h11,h13',he,h3',h5',h7'⟩ := four_core_conditions hn hb hcore ha hp
  have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  refine ⟨hpr,h11,h13',he,by omega,h3',h5',h7',fun _ => ⟨?_,?_⟩⟩
  · intro hp31
    exact component_exhausts hn hb (hmem (p := 31) (by omega)) hpm hp31
      (by decide) (by decide) h13.2 (by rw [h31]; decide)
  · intro hp41
    exact component_exhausts hn hb (hmem (p := 41) (by omega)) hpm hp41
      (by decide) (by decide) h29 (by rw [h41]; decide)

theorem four_core_extra_bound {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (ha : n.factorization 2 % 4 = 2) (h22 : 22 ≤ n.factorization 2) :
    (1 + 1 / 2000000 : ℚ) <
      ∏ p ∈ (((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) \
        {3,5,7,13}), (1 + (p : ℚ)⁻¹) := by
  classical
  let s := n.primeFactors.erase 2
  let simple := s.filter (fun p => n.factorization p = 1)
  let core : Finset ℕ := {3,5,7,13}
  let f := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  let P := ∏ p ∈ s.filter (fun p => ¬ n.factorization p = 1), f p
  let E := ∏ p ∈ simple \ core, (1 + (p : ℚ)⁻¹)
  change (1 + 1 / 2000000 : ℚ) < E
  by_contra! hE
  have hP := four_core_repeated_bound hn hb hcore ha
  change P < _ at hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have hE0 : 0 ≤ E := Finset.prod_nonneg (fun p _ => by positivity)
  have hpow : (2 : ℚ) ^ 22 ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) h22
  have h2 := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 22) hpow
  have hsimple : ∏ p ∈ simple, f p = (∏ p ∈ simple, (1 + (p : ℚ)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [f, (Finset.mem_filter.mp hp).2, pow_one]
  have hc : (∏ p ∈ core, (1 + (p : ℚ)⁻¹)) = 128 / 65 := by
    norm_num [core, Finset.prod_insert]
  have hsc : core ⊆ simple := hcore
  have hd := Finset.prod_sdiff (f := fun p : ℕ => 1 + (p : ℚ)⁻¹) hsc
  change E * _ = _ at hd
  rw [hc] at hd
  have hs := Finset.prod_filter_mul_prod_filter_not s (fun p => n.factorization p = 1) f
  change (∏ p ∈ simple, f p) * P = ∏ p ∈ s, f p at hs
  rw [hsimple, ← hd] at hs
  have hbal := UnitaryPerfect1052.normalized_odd_balance hn (by omega) hb
  change (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (∏ p ∈ s, f p) = 2 at hbal
  rw [← hs] at hbal
  have hlim : (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (E * (128 / 65) * P) ≤
      (1 + ((2 : ℚ) ^ 22)⁻¹) * ((1 + 1 / 2000000) * (128 / 65) *
        ((65 / 64) / (1 + ((2 : ℚ) ^ 20)⁻¹))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim

theorem four_core_bound {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) =
      ({3,5,7,13} : Finset ℕ))
    (ha : n.factorization 2 % 4 = 2) : n.factorization 2 < 20 := by
  by_contra! h20
  have h := four_core_extra_bound hn hb hcore.symm.subset ha (by omega)
  rw [hcore] at h
  norm_num at h

end FourCycle
namespace FourCycle

/-- For this four-prime support, the component congruent to two modulo four
is unique. -/
theorem four_core_exact {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) =
      ({3,5,7,13} : Finset ℕ))
    (ha : n.factorization 2 % 4 = 2) : n.factorization 2 = 6 ∧ n = 87360 := by
  classical
  let s := n.primeFactors.erase 2
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let core : Finset ℕ := {3,5,7,13}
  have hsimple {p : ℕ} (hp : p ∈ core) : p ∈ s ∧ n.factorization p = 1 := by
    change p ∈ ({3,5,7,13} : Finset ℕ) at hp
    rwa [← hcore, Finset.mem_filter] at hp
  have hmem {p : ℕ} (he : n.factorization p ≠ 0) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have h2 := hmem (p := 2) (by omega)
  have h5 := hsimple (p := 5) (by decide)
  have h13 := hsimple (p := 13) (by decide)
  have hprodcore :
      (∏ p ∈ s.filter (fun q => n.factorization q = 1),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 128 / 65 := by
    rw [show s.filter (fun q => n.factorization q = 1) = core from hcore]
    calc
      _ = ∏ p ∈ core, (1 + (p : ℚ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [(hsimple hp).2, pow_one]
      _ = _ := by norm_num [core, Finset.prod_insert]
  have hsplit := Finset.prod_filter_mul_prod_filter_not s (fun p => n.factorization p = 1)
    (fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  rw [hprodcore] at hsplit
  have hbal := UnitaryPerfect1052.normalized_odd_balance hn (by omega) hb
  change (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (∏ p ∈ s, _) = 2 at hbal
  rw [← hsplit] at hbal
  let P : ℚ := ∏ p ∈ t, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  change (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (128 / 65 * P) = 2 at hbal
  have hP : 1 ≤ P := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have h20 := four_core_bound hn hb hcore ha
  have h6 : n.factorization 2 = 6 := by
    by_cases hbig : 13 ≤ n.factorization 2
    · have hreq : (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 13)⁻¹) ≤ P := by
        have hpow : (2 : ℚ) ^ 13 ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hbig
        have hle := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 13) hpow
        have hm := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ P)
        norm_num at hm ⊢
        linarith only [hm,hbal]
      have forced := four_core_forced hn hb hcore.symm.subset ha hreq
      have h29 := forced 29 (by decide)
      have h31 := forced 31 (by decide)
      have h41 := forced 41 (by decide)
      have hcases : n.factorization 2 = 14 ∨ n.factorization 2 = 18 := by omega
      exfalso
      rcases hcases with h14 | h18
      · exact component_exhausts hn hb (hmem (p := 41) (by omega)) h2
          (by decide) (by decide) (by decide) h29 (by rw [h41]; decide) (by rw [h14]; decide)
      · exact component_exhausts hn hb (hmem (p := 31) (by omega)) h2
          (by decide) (by decide) (by decide) h13.2 (by rw [h31]; decide) (by rw [h18]; decide)
    · have hcases : n.factorization 2 = 2 ∨ n.factorization 2 = 6 ∨ n.factorization 2 = 10 := by omega
      rcases hcases with htwo | hsix | hten
      · rw [htwo] at hbal
        norm_num at hbal
        linarith
      · exact hsix
      · exfalso
        have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2
        change 1 + 2 ^ n.factorization 2 ∣ _ at hd
        rw [hb,hten] at hd
        have hd' : 5 ^ 2 ∣ 2 * n := dvd_trans (by decide : 5 ^ 2 ∣ 1 + 2 ^ 10) hd
        have hle := (show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization (n := 2 * n) (by omega) |>.mp hd'
        rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.ne', Finsupp.add_apply, h5.2,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)] at hle
        omega
  refine ⟨h6,?_⟩
  rw [h6] at hbal
  norm_num at hbal
  have ht : t = ∅ := by
    by_contra hne
    have hlt : 1 < P := by
      have h := Finset.prod_lt_prod_of_nonempty (s := t)
        (f := fun _ : ℕ => (1 : ℚ)) (g := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹)
        (fun _ _ => zero_lt_one) (fun p hp => by
          have hpp : 0 < p := (Nat.prime_of_mem_primeFactors
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).pos
          have hpq : (0 : ℚ) < p := by exact_mod_cast hpp
          exact lt_add_of_pos_right _ (by positivity)) (Finset.nonempty_iff_ne_empty.mpr hne)
      simpa [P] using h
    linarith
  have hs : s = core := by
    apply Finset.Subset.antisymm _ (fun p hp => (hsimple hp).1)
    intro p hp
    have he : n.factorization p = 1 := by
      by_contra h
      have hin : p ∈ t := Finset.mem_filter.mpr ⟨hp,h⟩
      rw [ht] at hin
      exact Finset.notMem_empty _ hin
    change p ∈ ({3,5,7,13} : Finset ℕ)
    rw [← hcore]
    exact Finset.mem_filter.mpr ⟨hp,he⟩
  have hfac := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [← Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2, h6] at hfac
  change n = 2 ^ 6 * (∏ p ∈ s, p ^ n.factorization p) at hfac
  rw [hs] at hfac
  have hc : (∏ p ∈ core, p ^ n.factorization p) = ∏ p ∈ core, p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(hsimple hp).2, pow_one]
  rw [hc] at hfac
  norm_num [core, Finset.prod_insert] at hfac
  exact hfac

end FourCycle
/-- With at most four first-power odd primes and binary exponent two modulo four,
only exponents two and six occur. Subbarao and Warren, Theorem 2(3) and (7),
identify the corresponding numbers as 60 and 87360. -/
theorem at_most_four_two_mod_four {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcount : ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)).card ≤ 4)
    (ha : n.factorization 2 % 4 = 2) : n.factorization 2 = 2 ∨ n.factorization 2 = 6 := by
  by_cases hlarge : 10 ≤ n.factorization 2
  · have hcore := (four_prime_restriction hn hb hlarge hcount).1
    exact Or.inr (FourCycle.four_core_exact hn hb hcore ha).1
  · omega
namespace FourCycle

theorem five_free_repeated_bound {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1))) :
    (∏ p ∈ (((n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1)).filter
      (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)), (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) <
      (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 20)⁻¹) := by
  classical
  by_contra! hreq
  let s := n.primeFactors.erase 2
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let good := t.filter (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)
  let core : Finset ℕ := {3,5,7,13}
  have hsimple {p : ℕ} (hp : p ∈ core) : p ∈ s ∧ n.factorization p = 1 := by
    change p ∈ ({3,5,7,13} : Finset ℕ) at hp
    exact Finset.mem_filter.mp (hcore hp)
  have hmem {p : ℕ} (he : n.factorization p ≠ 0) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have h5 := hsimple (p := 5) (by decide)
  have h7 := hsimple (p := 7) (by decide)
  have h13 := hsimple (p := 13) (by decide)
  have hexh {p : ℕ} (hp : p ∈ good) :
      p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
        (¬3 ∣ 1 + p ^ n.factorization p) ∧ (¬5 ∣ 1 + p ^ n.factorization p) ∧
        (¬7 ∣ 1 + p ^ n.factorization p) := by
    obtain ⟨hpt,hn5⟩ := Finset.mem_filter.mp hp
    obtain ⟨hps, hne⟩ := Finset.mem_filter.mp hpt
    obtain ⟨hne2, hpm⟩ := Finset.mem_erase.mp hps
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hnc : p ∉ core := fun hc => hne (hsimple hc).2
    have h11 : 11 ≤ p := by
      by_contra! hlt
      interval_cases p <;> norm_num [core] at *
    have he := hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpm)
    refine ⟨hpr, h11, fun h => hnc (by simp [h,core]), by omega, ?_, ?_, ?_⟩
    · exact Partial1052.only_five_contributes_three hn hb (hsimple (p := 3) (by decide)).2
        h5.2 hpm (by omega)
    · exact hn5
    · exact component_exhausts hn hb (Finset.mem_of_mem_erase h13.1) hpm
        (fun h => hnc (by simp [h,core])) (by decide) (by decide) h7.2
        (by rw [h13.2]; decide)
  have forced (m : ℕ) (hm : m ∈ ({29,31,41} : Finset ℕ)) : n.factorization m = 2 := by
    by_contra hmissing
    apply (not_lt_of_ge hreq)
    apply remainder_bound good n.factorization false m (Or.inl ⟨rfl,hm⟩)
    intro p hp
    obtain ⟨hpr,h11,h13',he,h3',h5',h7'⟩ := hexh hp
    exact ⟨hpr,h11,h13',he,fun h => h ▸ hmissing,h3',h5',h7',by simp⟩
  have h29 := forced 29 (by decide)
  have h31 := forced 31 (by decide)
  have h41 := forced 41 (by decide)
  apply (not_lt_of_ge hreq)
  apply remainder_bound good n.factorization true 0 (Or.inr ⟨rfl,rfl⟩)
  intro p hp
  obtain ⟨hpr,h11,h13',he,h3',h5',h7'⟩ := hexh hp
  have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  refine ⟨hpr,h11,h13',he,by omega,h3',h5',h7',fun _ => ⟨?_,?_⟩⟩
  · intro hp31
    exact component_exhausts hn hb (hmem (p := 31) (by omega)) hpm hp31
      (by decide) (by decide) h13.2 (by rw [h31]; decide)
  · intro hp41
    exact component_exhausts hn hb (hmem (p := 41) (by omega)) hpm hp41
      (by decide) (by decide) h29 (by rw [h41]; decide)

theorem extra_or_small_source {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24 ≤ n.factorization 2) :
    (1 + 1 / 2000000 : ℚ) <
      (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) \
        {3,5,7,13}), (1 + (p : ℚ)⁻¹)) ∨
    ∃ p ∈ n.primeFactors.erase 2, 2 ≤ n.factorization p ∧ p ^ n.factorization p < 4000000 ∧
      5 ∣ 1 + p ^ n.factorization p := by
  classical
  let s := n.primeFactors.erase 2
  let simple := s.filter (fun p => n.factorization p = 1)
  let core : Finset ℕ := {3,5,7,13}
  let f := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let good := t.filter (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)
  let bad := t.filter (fun p => 5 ∣ 1 + p ^ n.factorization p)
  let P := ∏ p ∈ good, f p
  let V := ∏ p ∈ bad, f p
  let E := ∏ p ∈ simple \ core, (1 + (p : ℚ)⁻¹)
  change (1 + 1 / 2000000 : ℚ) < E ∨ _
  by_cases hE : (1 + 1 / 2000000 : ℚ) < E
  · exact Or.inl hE
  right
  by_contra hnone
  have hP := five_free_repeated_bound hn hb hcore
  change P < _ at hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have hV0 : 0 ≤ V := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have hE0 : 0 ≤ E := Finset.prod_nonneg (fun p _ => by positivity)
  have h5simple : 5 ∈ simple := hcore (by decide)
  have hfive := (Finset.mem_filter.mp h5simple).2
  have he0 {p : ℕ} (hp : p ∈ t) : 2 ≤ n.factorization p := by
    obtain ⟨hs,hn1⟩ := Finset.mem_filter.mp hp
    have hpm := Finset.mem_of_mem_erase hs
    have hpos := (Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hpm)
    omega
  have hV : V ≤ (1 + 1 / 4000000 : ℚ) := by
    by_cases hne : bad.Nonempty
    · obtain ⟨r,hr⟩ := hne
      obtain ⟨hrt,hr5⟩ := Finset.mem_filter.mp hr
      have hro := (Finset.mem_filter.mp hrt).1
      have hrm := Finset.mem_of_mem_erase hro
      have hre := he0 hrt
      have hrlarge : 4000000 ≤ r ^ n.factorization r := by
        by_contra! hrs
        exact hnone ⟨r,hro,hre,hrs,hr5⟩
      have hsing : bad = {r} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hr,?_⟩
        intro q hq
        by_contra hqr
        obtain ⟨hqt,hq5⟩ := Finset.mem_filter.mp hq
        have hqm := Finset.mem_of_mem_erase (Finset.mem_filter.mp hqt).1
        exact component_exhausts hn hb hrm hqm hqr (by decide : Nat.Prime 5)
          (by decide) hfive (by simpa only [pow_one] using hr5) hq5
      have hrq : (4000000 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast hrlarge
      have hinv := inv_anti₀ (by norm_num : 0 < (4000000 : ℚ)) hrq
      change (∏ p ∈ bad, f p) ≤ _
      rw [hsing,Finset.prod_singleton]
      dsimp only [f]
      norm_num at hinv ⊢
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change (∏ p ∈ bad, f p) ≤ _
      rw [hne,Finset.prod_empty]
      norm_num
  have hpow : (2 : ℚ) ^ 24 ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) h24
  have h2 := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 24) hpow
  have hsplit := Finset.prod_filter_mul_prod_filter_not t
    (fun p => 5 ∣ 1 + p ^ n.factorization p) f
  change V * P = ∏ p ∈ t, f p at hsplit
  have hsimple : ∏ p ∈ simple, f p = (∏ p ∈ simple, (1 + (p : ℚ)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [f, (Finset.mem_filter.mp hp).2, pow_one]
  have hc : (∏ p ∈ core, (1 + (p : ℚ)⁻¹)) = 128 / 65 := by
    norm_num [core, Finset.prod_insert]
  have hsc : core ⊆ simple := hcore
  have hd := Finset.prod_sdiff (f := fun p : ℕ => 1 + (p : ℚ)⁻¹) hsc
  change E * _ = _ at hd
  rw [hc] at hd
  have hs := Finset.prod_filter_mul_prod_filter_not s (fun p => n.factorization p = 1) f
  change (∏ p ∈ simple, f p) * (∏ p ∈ t, f p) = ∏ p ∈ s, f p at hs
  rw [← hsplit] at hs
  rw [hsimple, ← hd] at hs
  have hbal := UnitaryPerfect1052.normalized_odd_balance hn (by omega) hb
  change (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (∏ p ∈ s, f p) = 2 at hbal
  rw [← hs] at hbal
  have hE' : E ≤ 1 + 1 / 2000000 := le_of_not_gt hE
  have hlim : (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (E * (128 / 65) * (V * P)) ≤
      (1 + ((2 : ℚ) ^ 24)⁻¹) * ((1 + 1 / 2000000) * (128 / 65) *
        ((1 + 1 / 4000000) * ((65 / 64) / (1 + ((2 : ℚ) ^ 20)⁻¹)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim

theorem small_five_source {n : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) =
      ({3,5,7,13} : Finset ℕ)) (h24 : 24 ≤ n.factorization 2) :
    ∃ p ∈ n.primeFactors.erase 2, 2 ≤ n.factorization p ∧ p ^ n.factorization p < 4000000 ∧
      5 ∣ 1 + p ^ n.factorization p := by
  rcases extra_or_small_source hn hb hcore.symm.subset h24 with h | h
  · rw [hcore] at h
    norm_num at h
  · exact h

end FourCycle
/-- Five or more first-power odd primes, with at least one of 3, 5, 7, 13 missing
from that set. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n →
    let T := (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)
    5 ≤ T.card → ¬ ({3,5,7,13} : Finset ℕ) ⊆ T → n.factorization 2 ≤ B

/-- When all four specified primes occur exactly once, one remaining case has
binary exponent divisible by four and an odd prime power below four million
whose successor supplies a factor of five. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n →
    ({3,5,7,13} : Finset ℕ) ⊆ (n.primeFactors.erase 2).filter
      (fun q => n.factorization q = 1) → n.factorization 2 % 4 = 0 →
    (∃ p ∈ n.primeFactors.erase 2, 2 ≤ n.factorization p ∧ p ^ n.factorization p < 4000000 ∧
      5 ∣ 1 + p ^ n.factorization p) → n.factorization 2 ≤ B

/-- The additional first-power primes contribute a definite amount to the product. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n →
    let T := (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)
    ({3,5,7,13} : Finset ℕ) ⊆ T →
    (1 + 1 / 2000000 : ℚ) < (∏ p ∈ T \ {3,5,7,13}, (1 + (p : ℚ)⁻¹)) →
    n.factorization 2 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H4 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max 23 (max B (max C D)), ?_⟩
  intro n hn hb
  dsimp only
  intro _ _ _ _
  by_cases hsmall : n.factorization 2 ≤ 23
  · exact hsmall.trans (le_max_left ..)
  let T := (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)
  by_cases hcore : ({3,5,7,13} : Finset ℕ) ⊆ T
  · have hs {p : ℕ} (hp : p ∈ ({3,5,7,13} : Finset ℕ)) : n.factorization p = 1 :=
      (Finset.mem_filter.mp (hcore hp)).2
    have he := (Partial1052.parity_of_two_and_exclusion_of_eleven n hn hb
      (hs (p := 3) (by decide)) (hs (p := 5) (by decide))).1
    obtain ⟨k,hk⟩ := he
    obtain hgap | hsource := FourCycle.extra_or_small_source hn hb hcore (by omega)
    · have := hD n hn hb hcore hgap
      omega
    · by_cases hzero : n.factorization 2 % 4 = 0
      · have := hC n hn hb hcore hzero hsource
        omega
      · have htwo : n.factorization 2 % 4 = 2 := by omega
        have hgap := FourCycle.four_core_extra_bound hn hb hcore htwo (by omega)
        have := hD n hn hb hcore hgap
        omega
  · have hcount : 5 ≤ T.card := by
      by_contra! hsmallT
      have he := (four_prime_restriction hn hb (by omega) (by change T.card ≤ 4; omega)).1
      exact hcore he.symm.subset
    have := hB n hn hb hcount hcore
    omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2
