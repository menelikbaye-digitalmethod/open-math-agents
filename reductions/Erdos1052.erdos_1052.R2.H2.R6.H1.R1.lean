import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6
import Mathlib.Order.WellQuasiOrder

/-!
# Counting simple primes in fixed-core completions

A prime dividing a shift p + 1 uses one copy of that prime on the right
of the balance equation. At three, this bounds the number of simple primes
outside the residue class one. At the other odd primes, it bounds the number
of shifts meeting those exceptional primes or a prime of the fixed core.

The remaining simple primes are Mersenne primes or have a shift divisible by
another simple prime congruent to one modulo three. Bounds on these two counts
bound the length of the entire product. Dickson's lemma then gives finiteness
of the exponents at two.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1

/-- Bound the number of simple Mersenne primes congruent to one modulo three. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2)).card ≤ K

/-- Bound the number of simple primes p congruent to one modulo three for which
another simple prime in that residue class divides p + 1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1)).card ≤ K

/-- Each odd prime r can occur in at most vᵣ(c) + [r ∈ S] of the shifts. -/
lemma shift_count {a c u r : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ p ∈ S, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    (S.filter (fun p => r ∣ p + 1)).card ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  let T := S.filter (fun p => r ∣ p + 1)
  have hd : r ^ T.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p (h : p ∈ T) => by
      simpa only [Nat.add_comm] using (Finset.mem_filter.mp h).2)).trans
      (Finset.prod_dvd_prod_of_subset T S (fun p => 1 + p) (Finset.filter_subset _ _))
  have h := hd.mul_left u
  rw [E, show 2 * (2 ^ a * c) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
    rw [pow_succ]; ac_rfl] at h
  have hS := Finset.prod_ne_zero_iff.mpr (fun p (h : p ∈ S) => (hp p h).ne_zero)
  have hv := (hr.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.two_pow_pos _).ne' (mul_ne_zero hc hS))).mp h
  have h2 : ¬ r ∣ 2 ^ (a + 1) := fun d => hr2
    ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow d))
  rw [Nat.factorization_mul (Nat.two_pow_pos _).ne' (mul_ne_zero hc hS), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, zero_add, Nat.factorization_mul hc hS,
    Finsupp.add_apply, Nat.factorization_prod (fun p h => (hp p h).ne_zero),
    Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p h => by
      rw [(hp p h).factorization, Finsupp.single_apply]), Finset.sum_ite_eq'] at hv
  exact hv

/-- The residue classes other than one, and the shifts meeting those classes or
the core, account for only a bounded number of additional primes. -/
lemma count_all {a c u M J : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p)
    (hm : (S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2)).card ≤ M)
    (hj : (S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1)).card ≤ J) :
    S.card ≤ M + J + (c + 1) + (c.primeFactors.card + (c + 1)) * c := by
  classical
  let B := S.filter (fun p => p % 3 ≠ 1)
  let F := fun r : ℕ => S.filter (fun p => r ∣ p + 1)
  let P := S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2)
  let Q := S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :=
    shift_count hc.pos.ne' (fun p h => (hp p h).1) hr h2 E
  have cap (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) : (F r).card ≤ c := by
    have h := budget r hr h2
    have := Nat.factorization_lt r hc.pos.ne'
    change (S.filter _).card ≤ c
    split_ifs at h <;> omega
  have hB : B.card ≤ c + 1 := by
    have sub : B ⊆ insert 3 (F 3) := by
      intro p h
      obtain ⟨hS, hmod⟩ := Finset.mem_filter.mp h
      by_cases hd : 3 ∣ p
      · exact Finset.mem_insert.mpr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hS).1).mp hd).symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS, by omega⟩)
    exact (Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (by have := cap 3 Nat.prime_three (by decide); omega))
  let R := c.primeFactors ∪ B
  have countF : (R.biUnion F).card ≤ (c.primeFactors.card + (c + 1)) * c := by
    apply (Finset.card_biUnion_le_card_mul R F c ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hB _))
    · intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · apply cap r (Nat.prime_of_mem_primeFactors h)
        rintro rfl
        exact hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
      · have hs := (Finset.mem_filter.mp h).1
        apply cap r (hp r hs).1
        rintro rfl
        exact (hp 2 hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have sub : S ⊆ ((P ∪ Q) ∪ B) ∪ R.biUnion F := by
    intro p hS
    by_cases h1 : p % 3 = 1
    · by_cases hP : p + 1 = 2 ^ (p + 1).log2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, h1, hP⟩)))
      · obtain ⟨k, m, hodd, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p + 1 ≠ 0)
        have hm1 : m ≠ 1 := by
          rintro rfl
          rw [mul_one] at he
          exact hP (by rw [he, Nat.log2_two_pow])
        obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hm1
        have hr2 : r ≠ 2 := fun e => hodd.not_two_dvd_nat (e ▸ hd)
        have hdr : r ∣ p + 1 := he ▸ dvd_mul_of_dvd_right hd _
        have hF : p ∈ F r := Finset.mem_filter.mpr ⟨hS, hdr⟩
        have hsupply : r ∈ c.primeFactors ∨ r ∈ S := by
          by_contra! hn
          have h := budget r hr hr2
          have hnd : ¬ r ∣ c := fun d => hn.1 (Nat.mem_primeFactors.mpr ⟨hr, d, hc.pos.ne'⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hnd, if_neg hn.2] at h
          have hpos := Finset.card_pos.mpr ⟨p, hF⟩
          change 0 < (S.filter _).card at hpos
          omega
        rcases hsupply with h | h
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨r, Finset.mem_union_left _ h, hF⟩)
        · by_cases hr1 : r % 3 = 1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h1, r, h, hr1, hdr⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨r, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hr1⟩), hF⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h1⟩))
  have htotal := Finset.card_le_card sub
  have hPQ := Finset.card_union_le P Q
  have hPQB := Finset.card_union_le (P ∪ Q) B
  have hfull := Finset.card_union_le ((P ∪ Q) ∪ B) (R.biUnion F)
  change P.card ≤ M at hm
  change Q.card ≤ J at hj
  omega

/-- On positive tuples of fixed length, an exact product of abundancy factors
is an antichain in the coordinatewise order. Dickson's lemma makes it finite. -/
lemma finite_product_level (n : ℕ) (t : ℚ) :
    {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + 1 / (x i : ℚ))) = t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hxpos, hxprod⟩ := hx
  obtain ⟨_, hyprod⟩ := hy
  have hstrict : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hstrict
  have hlt : (∏ i, (1 + 1 / (y i : ℚ))) < ∏ i, (1 + 1 / (x i : ℚ)) := by
    apply Finset.prod_lt_prod
    · intro i hi
      positivity
    · intro i hi
      have hpos : 0 < (x i : ℚ) := by exact_mod_cast hxpos i
      have hxy : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hle i
      linarith [one_div_le_one_div_of_le hpos hxy]
    · have hpos : 0 < (x j : ℚ) := by exact_mod_cast hxpos j
      have hxy : (x j : ℚ) < (y j : ℚ) := by exact_mod_cast hj
      exact ⟨j, Finset.mem_univ _, by linarith [one_div_lt_one_div_of_lt hpos hxy]⟩
  rw [hxprod, hyprod] at hlt
  exact lt_irrefl _ hlt

/-- With a bound on the length, include the two-component as the first
coordinate. Its logarithm recovers the exponent from a finite set of tuples. -/
lemma finite_bounded_support (t : ℚ) (K : ℕ) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (1 + 1 / (2 : ℚ)^a) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) = t}.Finite := by
  classical
  let L (n : ℕ) := {x : Fin (n + 1) → ℕ | (∀ i, 0 < x i) ∧
    (∏ i, (1 + 1 / (x i : ℚ))) = t}
  let A (n : ℕ) := (fun x : Fin (n + 1) → ℕ => (x 0).log2) '' L n
  have hA (n : ℕ) : (A n).Finite := (finite_product_level (n+1) t).image _
  apply ((Set.finite_Iic K).biUnion (t := A) (fun n _ => hA n)).subset
  rintro a ⟨S, hK, hp, hE⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨S.card, hK, ?_⟩
  let e := S.equivFin.symm
  let x : Fin (S.card + 1) → ℕ := Fin.cons (2 ^ a) (fun i => (e i).val)
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases (Nat.two_pow_pos _) (fun j => hp _ (e j).property) i
  · rw [Fin.prod_univ_succ]
    change (1 + 1 / ((2 ^ a : ℕ) : ℚ)) * (∏ i, (1 + 1 / ((e i).val : ℚ))) = t
    rw [e.prod_comp (fun p : S => 1 + 1 / (p.val : ℚ)), Finset.prod_coe_sort S (fun p : ℕ => 1 + 1 / (p : ℚ)), Nat.cast_pow,
      Nat.cast_ofNat]
    exact hE
  · exact Nat.log2_two_pow

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6.H1 := by
  intro mersenne internal c hc powerful hthree hmass
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  obtain ⟨M, hM⟩ := mersenne c hc powerful hthree hmass
  obtain ⟨J, hJ⟩ := internal c hc powerful hthree hmass
  let K := M + J + (c + 1) + (c.primeFactors.card + (c + 1)) * c
  apply (finite_bounded_support (2 / ((U : ℚ) / c)) K).subset
  rintro a ⟨ha, S, hcard, _, hp, E⟩
  have ha0 : 0 < a := by omega
  have hb : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using E
  have hsize := count_all hc ha0 hp hb (hM a S ha hcard hp hb) (hJ a S ha hcard hp hb)
  have hpos : ∀ p ∈ S, 0 < p := fun p h => (hp p h).1.pos
  refine ⟨S, hsize, hpos, ?_⟩
  have hu : 0 < U := Finset.prod_pos (fun _ _ => by omega)
  have hratio := FixedCoreAbundancy.balance_ratio hc.pos.ne' hpos hb
  apply (eq_div_iff (div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hc.pos.ne'))).mpr
  calc
    _ = (1 + 1 / (2 : ℚ)^a) * ((U : ℚ) / c) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) := by ring
    _ = 2 := hratio

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1
