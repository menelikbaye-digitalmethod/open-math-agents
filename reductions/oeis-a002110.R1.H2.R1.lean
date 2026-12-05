import OMAReductions.R_oeis_a002110_R1
import Mathlib

/-!
# First occurrences on the primorial progression

Credit: @csjune

Alon Kellner's first five witness pairs are listed in OEIS A270592.
The existing root reduction R2 separates short and long competing gaps.
Here the two infinite cases distinguish whether a common prime lies outside
the primorial. In the primorial case the normalized starting point and jump
have no common prime factor outside the primorial.
-/

namespace OMA.R_oeis_a002110_R1_H2_R1

open OMA.S_oeis_a002110

/-- Minimal pairs of the first four sizes have the primorial gap. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 3 → ∃ u v : ℕ, GoodPair n u v ∧
  v - u = primorialFirst n ∧ ∀ p q : ℕ, GoodPair n p q → u ≤ p

/-- Every prime up to the explicit four-factor witness has a prime less than
330 units ahead. This is a finite, ordinary prime-gap certificate. -/
def H2 : Prop := ∀ p : ℕ, p ≤ 1588761719 → p.Prime →
  ∃ r : ℕ, r.Prime ∧ p < r ∧ r < p + 330

/-- On the primorial progression, an oversized jump between consecutive primes
with smooth normalized gcd is preceded by a one-block prime gap. -/
def H3 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ k t : ℕ, 2 ≤ t →
  let P := primorialFirst n
  (k.gcd t).primeFactors ⊆ P.primeFactors →
  (P*k-1).Prime → (P*(k+t)-1).Prime →
  (∀ x, P*k-1 < x → x < P*(k+t)-1 → ¬ x.Prime) →
  ∃ u : ℕ, u < P*k-1 ∧ P ∣ u+1 ∧ u.Prime ∧ (u+P).Prime ∧
    ∀ x, u < x → x < u+P → ¬ x.Prime

/-- A competing pair carrying a prime factor outside the primorial is
preceded by a one-block gap on the primorial progression. -/
def H4 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ p q r : ℕ, GoodPair n p q →
  r.Prime → ¬r ∣ primorialFirst n → r ∣ p+1 → r ∣ q+1 →
  let P := primorialFirst n
  ∃ u : ℕ, u < p ∧ P ∣ u+1 ∧ u.Prime ∧ (u+P).Prime ∧
    ∀ x, u < x → x < u+P → ¬ x.Prime

lemma primorial_data (n : ℕ) :
    (primorialFirst n).primeFactors.card = n ∧
    (∏ r ∈ (primorialFirst n).primeFactors, r) = primorialFirst n ∧
    0 < primorialFirst n := by
  classical
  let s := (Finset.range n).image (Nat.nth Nat.Prime)
  have hs : ∀ r ∈ s, Nat.Prime r := by
    rintro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Nat.prime_nth_prime j
  have product : (∏ r ∈ s, r) = primorialFirst n := by
    unfold primorialFirst
    rw [Finset.prod_image]
    exact fun _ _ _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  have factors : (primorialFirst n).primeFactors = s := by
    rw [← product, Nat.primeFactors_prod hs]
  rw [factors]
  refine ⟨?_, product, product ▸ Finset.prod_pos (fun r hr => (hs r hr).pos)⟩
  rw [show s = _ from rfl, Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective, Finset.card_range]

private lemma one_block {n u : ℕ} (hd : primorialFirst n ∣ u+1) (hp : u.Prime)
    (hq : (u + primorialFirst n).Prime)
    (between : ∀ r, u < r → r < u + primorialFirst n → ¬r.Prime) :
    GoodPair n u (u + primorialFirst n) := by
  obtain ⟨hc, _, hpos⟩ := primorial_data n
  refine ⟨hp, hq, by omega, between, ?_⟩
  rw [← Nat.primeFactors_gcd (by omega : u+1 ≠ 0) (by omega : u+primorialFirst n+1 ≠ 0),
      show u+primorialFirst n+1 = u+1+primorialFirst n by omega,
      Nat.gcd_self_add_right, Nat.gcd_eq_right hd, hc]

private lemma next_unique {p q v : ℕ} (h : p < q) (h' : p < v) (hq : q.Prime) (hv : v.Prime)
    (sq : ∀ x, p < x → x < q → ¬x.Prime) (sv : ∀ x, p < x → x < v → ¬x.Prime) : q = v := by
  rcases lt_trichotomy q v with lt | eq | gt
  · exact (sv q h lt hq).elim
  · exact eq
  · exact (sq v h' gt hv).elim

private lemma prime_2141 : Nat.Prime 2141 := by
  refine lucas_primality 2141 (2 : ZMod 2141) (by reduce_mod_char) (fun r hr hd => ?_)
  have factorization : 2141 - 1 = ([2 ^ 2, 5 ^ 1, 107 ^ 1] : List ℕ).prod := by decide
  rw [factorization] at hd
  obtain ⟨v, member, divides⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have options : r = 2 ∨ r = 5 ∨ r = 107 := by
    rcases member with rfl | rfl | rfl
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides)))
    · exact Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))))
  rcases options with rfl | rfl | rfl
    <;> reduce_mod_char <;> decide

private lemma prime_4283 : Nat.Prime 4283 := by
  refine lucas_primality 4283 (2 : ZMod 4283) (by reduce_mod_char) (fun r hr hd => ?_)
  have factorization : 4283 - 1 = ([2 ^ 1, 2141 ^ 1] : List ℕ).prod := by decide
  rw [factorization] at hd
  obtain ⟨v, member, divides⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have options : r = 2 ∨ r = 2141 := by
    rcases member with rfl | rfl
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))
    · exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr prime_2141).mp (hr.dvd_of_dvd_pow divides)))
  rcases options with rfl | rfl
    <;> reduce_mod_char <;> decide

private lemma prime_1588761719 : Nat.Prime 1588761719 := by
  refine lucas_primality 1588761719 (17 : ZMod 1588761719) (by reduce_mod_char) (fun r hr hd => ?_)
  have factorization : 1588761719 - 1 = ([2 ^ 1, 31 ^ 2, 193 ^ 1, 4283 ^ 1] : List ℕ).prod := by decide
  rw [factorization] at hd
  obtain ⟨v, member, divides⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have options : r = 2 ∨ r = 31 ∨ r = 193 ∨ r = 4283 := by
    rcases member with rfl | rfl | rfl | rfl
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))))
    · exact Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hr prime_4283).mp (hr.dvd_of_dvd_pow divides)))))
  rcases options with rfl | rfl | rfl | rfl
    <;> reduce_mod_char <;> decide

private lemma prime_881 : Nat.Prime 881 := by
  refine lucas_primality 881 (3 : ZMod 881) (by reduce_mod_char) (fun r hr hd => ?_)
  have factorization : 881 - 1 = ([2 ^ 4, 5 ^ 1, 11 ^ 1] : List ℕ).prod := by decide
  rw [factorization] at hd
  obtain ⟨v, member, divides⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have options : r = 2 ∨ r = 5 ∨ r = 11 := by
    rcases member with rfl | rfl | rfl
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides)))
    · exact Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))))
  rcases options with rfl | rfl | rfl
    <;> reduce_mod_char <;> decide

private lemma prime_898621 : Nat.Prime 898621 := by
  refine lucas_primality 898621 (2 : ZMod 898621) (by reduce_mod_char) (fun r hr hd => ?_)
  have factorization : 898621 - 1 = ([2 ^ 2, 3 ^ 1, 5 ^ 1, 17 ^ 1, 881 ^ 1] : List ℕ).prod := by decide
  rw [factorization] at hd
  obtain ⟨v, member, divides⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have options : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 17 ∨ r = 881 := by
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hr prime_881).mp (hr.dvd_of_dvd_pow divides))))))
  rcases options with rfl | rfl | rfl | rfl | rfl
    <;> reduce_mod_char <;> decide

private lemma prime_1588761929 : Nat.Prime 1588761929 := by
  refine lucas_primality 1588761929 (3 : ZMod 1588761929) (by reduce_mod_char) (fun r hr hd => ?_)
  have factorization : 1588761929 - 1 = ([2 ^ 3, 13 ^ 1, 17 ^ 1, 898621 ^ 1] : List ℕ).prod := by decide
  rw [factorization] at hd
  obtain ⟨v, member, divides⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have options : r = 2 ∨ r = 13 ∨ r = 17 ∨ r = 898621 := by
    rcases member with rfl | rfl | rfl | rfl
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow divides))))
    · exact Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hr prime_898621).mp (hr.dvd_of_dvd_pow divides)))))
  rcases options with rfl | rfl | rfl | rfl
    <;> reduce_mod_char <;> decide

private lemma four_witness : GoodPair 4 1588761719 1588761929 := by
  refine ⟨prime_1588761719, prime_1588761929, by decide, ?_, ?_⟩
  · let divisors : List ℕ :=
      [2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 13, 2, 3, 2,
       137, 2, 97, 2, 3, 2, 2203, 2, 5, 2, 3, 2, 31, 2, 151, 2, 3,
       2, 5, 2, 11, 2, 3, 2, 53, 2, 1783, 2, 3, 2, 41, 2, 7, 2,
       3, 2, 31883, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2, 107,
       2, 3, 2, 563, 2, 2089, 2, 3, 2, 7, 2, 139, 2, 3, 2, 1993, 2,
       5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 47,
       2, 11, 2, 3, 2, 19073, 2, 12527, 2, 3, 2, 37, 2, 5, 2, 3, 2,
       7, 2, 20129, 2, 3, 2, 5, 2, 83, 2, 3, 2, 2531, 2, 7, 2, 3,
       2, 197, 2, 12157, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23, 2, 457, 2,
       3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 3137, 2, 3, 2, 521, 2, 11,
       2, 3, 2, 19, 2, 5, 2, 3, 2, 337, 2, 1049, 2, 3, 2, 5, 2,
       37, 2, 3, 2, 11, 2, 19759, 2, 3, 2, 281, 2, 103, 2, 3, 2, 7,
       2, 5, 2, 3, 2]
    let d (i : Fin 209) := divisors.getD i.val 1
    have checks : ∀ i : Fin 209, 2 ≤ d i ∧ d i < 1588761720+i.val ∧
        (1588761720+i.val) % d i = 0 := by decide +kernel
    intro r lo hi
    let i : Fin 209 := ⟨r-1588761720, by omega⟩
    have eq : 1588761720+i.val = r := by dsimp [i]; omega
    obtain ⟨lower, upper, divides⟩ := checks i
    rw [eq] at upper divides
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero divides) lower upper
  · rw [← Nat.primeFactors_gcd (by decide : 1588761719+1 ≠ 0) (by decide : 1588761929+1 ≠ 0)]
    change (Nat.gcd 1588761720 1588761930).primeFactors.card = 4
    rw [show Nat.gcd 1588761720 1588761930 = 210 by decide]
    decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002110_R1.H2 := by
  classical
  intro small four aligned outside n p q pair big
  by_cases low : n ≤ 3
  · obtain ⟨u, v, uv, exactGap, earliest⟩ := small n low
    refine ⟨u, v, uv, lt_of_le_of_ne (earliest p q pair) ?_⟩
    rintro rfl
    have eq := next_unique pair.2.2.1 uv.2.2.1 pair.2.1 uv.2.1 pair.2.2.2.1 uv.2.2.2.1
    omega
  by_cases isFour : n = 4
  · subst n
    refine ⟨_, _, four_witness, ?_⟩
    by_contra! earlier
    obtain ⟨b, prime, hpb, near⟩ := four p earlier pair.1
    have hqb : q ≤ b := le_of_not_gt (fun h => pair.2.2.2.1 b hpb h prime)
    have val : primorialFirst 4 = 210 := by
      simp [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    rw [val] at big
    have upper : q-p < 330 := by omega
    have smallCard : ∀ i : Fin 330, 210 < i.val → i.val.primeFactors.card < 4 := by decide +kernel
    have card := smallCard ⟨q-p, upper⟩ big
    have div : (p+1).gcd (q+1) ∣ q-p := by
      simpa using Nat.dvd_sub (Nat.gcd_dvd_right (p+1) (q+1)) (Nat.gcd_dvd_left (p+1) (q+1))
    have limit := Finset.card_le_card (Nat.primeFactors_mono div (by omega))
    rw [Nat.primeFactors_gcd (by omega : p+1 ≠ 0) (by omega : q+1 ≠ 0), pair.2.2.2.2] at limit
    exact (not_lt_of_ge limit) card
  have hn : 5 ≤ n := by omega
  let P := primorialFirst n
  let g := (p+1).gcd (q+1)
  have hg : g.primeFactors.card = n := by
    simpa [g, Nat.primeFactors_gcd (by omega : p+1 ≠ 0) (by omega : q+1 ≠ 0)] using pair.2.2.2.2
  obtain ⟨hP, product, pos⟩ := primorial_data n
  have early : ∃ u, u < p ∧ P ∣ u+1 ∧ u.Prime ∧ (u+P).Prime ∧
      ∀ x, u < x → x < u+P → ¬ x.Prime := by
    by_cases sub : g.primeFactors ⊆ P.primeFactors
    · have eqset := Finset.eq_of_subset_of_card_le sub (show P.primeFactors.card ≤ g.primeFactors.card by rw [hg, hP])
      have divides : P ∣ g := by
        have h := Nat.prod_primeFactors_dvd g
        rwa [eqset, product] at h
      have start := divides.trans (Nat.gcd_dvd_left (p+1) (q+1))
      have finish := divides.trans (Nat.gcd_dvd_right (p+1) (q+1))
      obtain ⟨k, hk⟩ := start
      obtain ⟨t, ht⟩ : P ∣ q-p := by simpa using Nat.dvd_sub finish (show P ∣ p+1 from ⟨k, hk⟩)
      have jump : 2 ≤ t := by
        by_contra! short
        interval_cases t <;> simp_all [P]
      have hkg : (k.gcd t) ∣ p+1 := hk ▸ (Nat.gcd_dvd_left k t).trans (dvd_mul_left k P)
      have htg : (k.gcd t) ∣ q-p := ht ▸ (Nat.gcd_dvd_right k t).trans (dvd_mul_left t P)
      have hqg : (k.gcd t) ∣ q+1 := by
        rw [show q+1 = (p+1)+(q-p) by have := pair.2.2.1; omega]
        exact dvd_add hkg htg
      have smooth := (Nat.primeFactors_mono (Nat.dvd_gcd hkg hqg)
        (Nat.gcd_ne_zero_left (by omega : p+1 ≠ 0))).trans sub
      have a : P*k-1 = p := by omega
      have b : P*(k+t)-1 = q := by rw [Nat.mul_add, ← hk, ← ht]; have := pair.2.2.1; omega
      have hit := aligned n hn k t jump
      dsimp only at hit
      simp only [show primorialFirst n = P from rfl, a, b] at hit
      exact hit smooth pair.1 pair.2.1 pair.2.2.2.1
    · obtain ⟨r, hr, hnot⟩ := Finset.not_subset.mp sub
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      exact outside n hn p q r pair hrp (fun d => hnot (Nat.mem_primeFactors.mpr ⟨hrp,d,pos.ne'⟩))
        (hrd.trans (Nat.gcd_dvd_left (p+1) (q+1))) (hrd.trans (Nat.gcd_dvd_right (p+1) (q+1)))
  obtain ⟨u, hu, hd, hp, hq, between⟩ := early
  exact ⟨_, _, one_block hd hp hq between, hu⟩

end OMA.R_oeis_a002110_R1_H2_R1
