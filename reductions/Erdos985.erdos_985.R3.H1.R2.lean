import OMAReductions.R_Erdos985_erdos_985_R3

-- Credit: @sourabhsoni0104

/-!
# Counting prime indices in the even-intersection bound

For each prime below p, let t be the number of distinct prime divisors of
its index in the multiplicative group. Its contribution to twice the
even-intersection count is max 2 (2^t). Splitting off the case of at most
three prime factors of p-1 leaves only pair coincidences in that case.
Both remaining estimates use natural numbers.
-/

open Finset
namespace OMA.R_Erdos985_erdos_985_R3_H1_R2

lemma twice_even_mass (F : Finset ℕ) (w : ℕ → ℚ) :
    2 * (∑ T ∈ F.powerset.filter (fun T => Even T.card), ∏ r ∈ T, w r) =
    (∏ r ∈ F, (1 + w r)) + ∏ r ∈ F, (1 - w r) := by
  classical
  simp_rw [sub_eq_add_neg, Finset.prod_one_add, Finset.prod_neg]
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  by_cases he : Even T.card
  · simp [he, he.neg_one_pow, two_mul]
  · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]

lemma twice_even_count (F : Finset ℕ) :
    2 * ((F.powerset.filter (fun T => Even T.card)).card : ℚ) =
    2 ^ F.card + if F.Nonempty then 0 else 1 := by
  have hw := twice_even_mass F (fun _ => 1)
  by_cases h : F.Nonempty
  · simpa [h, zero_pow (Finset.card_pos.mpr h).ne', two_mul, one_add_one_eq_two] using hw
  · simpa [Finset.not_nonempty_iff_eq_empty.mp h, two_mul] using hw

lemma swap_counts (P F : Finset ℕ) (test : ℕ → ℕ → Prop) [DecidableRel test] :
    (∑ T ∈ F.powerset.filter (fun T => Even T.card),
      (P.filter (fun q => ∀ r ∈ (T : Finset ℕ), test q r)).card) =
    ∑ q ∈ P, ((F.filter (test q)).powerset.filter (fun T => Even T.card)).card := by
  classical
  let ev := F.powerset.filter (fun T => Even T.card)
  change (∑ T ∈ ev, _) = _
  simp_rw [Finset.card_filter (fun q => ∀ r ∈ _, test q r) P]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.card_filter]
  congr 1
  ext T
  simp only [ev, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  aesop

theorem exact_test (P F : Finset ℕ) (test : ℕ → ℕ → Prop) [DecidableRel test] :
    (∑ T ∈ F.powerset.filter (fun T => Even T.card),
        ((P.card : ℚ) * (∏ r ∈ T, (r : ℚ)⁻¹) -
        (P.filter (fun q => ∀ r ∈ T, test q r)).card)) ≤
      (P.card : ℚ) * (∏ r ∈ F, (1 - (r : ℚ)⁻¹)) / 2 ↔
    (P.card : ℚ) * (∏ r ∈ F, (1 + (r : ℚ)⁻¹)) ≤
      ∑ q ∈ P, ((2 : ℚ) ^ (F.filter (test q)).card +
        if (F.filter (test q)).Nonempty then 0 else 1) := by
  classical
  have hs := congrArg (fun n : ℕ => (n : ℚ)) (swap_counts P F test)
  simp only [Nat.cast_sum] at hs
  have hm := congrArg (fun x : ℚ => (P.card : ℚ) * x)
    (twice_even_mass F (fun r => (r : ℚ)⁻¹))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hs]
  simp_rw [← twice_even_count, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith


lemma index_factors (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq_lt : q < p) :
    (p - 1).primeFactors.filter (fun r => (q : ZMod p)^((p - 1) / r) = 1) =
    ((p - 1) / orderOf (q : ZMod p)).primeFactors := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p - 1 := by have := hp.one_lt; omega
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    exact hq_lt.not_ge (Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have ho := ZMod.orderOf_dvd_card_sub_one hq0
  have hd := Nat.div_dvd_of_dvd ho
  have hpos : 0 < (p - 1) / orderOf (q : ZMod p) :=
    Nat.div_pos (Nat.le_of_dvd hn ho) (Nat.pos_of_dvd_of_pos ho hn)
  ext r
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hr, hpow⟩
    obtain ⟨hprime, hrdiv, _⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, hpos.ne'⟩
    rw [Nat.dvd_div_iff_mul_dvd ho, mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hrdiv).mp (orderOf_dvd_of_pow_eq_one hpow)
  · intro hr
    have hr' := Nat.primeFactors_mono hd hn.ne' hr
    refine ⟨hr', orderOf_dvd_iff_pow_eq_one.mp ?_⟩
    rw [Nat.dvd_div_iff_mul_dvd (Nat.mem_primeFactors.mp hr').2.1, mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd ho).mp (Nat.mem_primeFactors.mp hr).2.1

/-- Clearing the positive squarefree denominator gives an integer comparison. -/
lemma clear_mass (P F : Finset ℕ) (positive : ∀ r ∈ F, 0 < r) (total : ℕ) :
    (P.card : ℚ) * (∏ r ∈ F, (1 + (r : ℚ)⁻¹)) ≤ total ↔
    P.card * (∏ r ∈ F, (r + 1)) ≤ total * ∏ r ∈ F, r := by
  have ratio : (∏ r ∈ F, (1 + (r : ℚ)⁻¹)) =
      ((∏ r ∈ F, (r + 1) : ℕ) : ℚ) / ((∏ r ∈ F, r : ℕ) : ℚ) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (positive r hr).ne'
    field_simp
  have hden : (0 : ℚ) < ((∏ r ∈ F, r : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos positive
  rw [ratio, ← mul_div_assoc, div_le_iff₀ hden]
  exact_mod_cast Iff.rfl

lemma integer_weight (D : Finset ℕ) :
    (2 : ℚ)^D.card + (if D.Nonempty then 0 else 1) =
      ((max 2 (2^D.card) : ℕ) : ℚ) := by
  by_cases h : D.Nonempty
  · have htwo : 2 ≤ (2 : ℕ)^D.card := by
      calc 2 = (2 : ℕ)^1 := by simp
           _ ≤ _ := Nat.pow_le_pow_right (by decide) (Finset.card_pos.mpr h)
    simp [h, max_eq_right htwo]
  · norm_num [Finset.not_nonempty_iff_eq_empty.mp h]

lemma weight_small (k : ℕ) (hk : k ≤ 3) :
    max 2 (2^k) = 2 * (1 + k.choose 2) := by
  interval_cases k <;> decide

/-- With at most three prime factors, only unordered pairs of distinct
factors of the index contribute beyond the empty intersection. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2791 < p →
    let F := (p - 1).primeFactors
    let P := (Finset.range p).filter Nat.Prime
    let t := fun q : ℕ => ((p - 1) / orderOf (q : ZMod p)).primeFactors.card
    F.card ≤ 3 →
    P.card * (∏ r ∈ F, (r + 1)) ≤
      (2 * (P.card + ∑ q ∈ P, (t q).choose 2)) * ∏ r ∈ F, r

/-- With four or more factors, group all intersections by the number
of distinct prime divisors of the multiplicative index of each prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2791 < p →
    let F := (p - 1).primeFactors
    let P := (Finset.range p).filter Nat.Prime
    let t := fun q : ℕ => ((p - 1) / orderOf (q : ZMod p)).primeFactors.card
    4 ≤ F.card →
    P.card * (∏ r ∈ F, (r + 1)) ≤
      (∑ q ∈ P, max 2 (2 ^ t q)) * ∏ r ∈ F, r

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R3.H1 := by
  intro hsmall hlarge p hp hbound _
  classical
  let P := (Finset.range p).filter Nat.Prime
  let F := (p - 1).primeFactors
  let t := fun q : ℕ => ((p - 1) / orderOf (q : ZMod p)).primeFactors.card
  let test := fun q r : ℕ => (q : ZMod p)^((p - 1)/r) = 1
  apply (exact_test P F test).mpr
  have hindex (q : ℕ) (hq : q ∈ P) :
      F.filter (test q) = ((p - 1) / orderOf (q : ZMod p)).primeFactors :=
    index_factors p q hp (Finset.mem_filter.mp hq).2
      (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
  have heq : (∑ q ∈ P, ((2 : ℚ) ^ (F.filter (test q)).card +
          if (F.filter (test q)).Nonempty then 0 else 1)) =
      ((∑ q ∈ P, max 2 (2 ^ t q) : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hindex q hq]
    exact integer_weight _
  rw [heq, clear_mass P F (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)]
  by_cases h : F.card ≤ 3
  · have hsum : (∑ q ∈ P, max 2 (2 ^ t q)) = 2 * (P.card + ∑ q ∈ P, (t q).choose 2) := by
      calc
        _ = ∑ q ∈ P, 2 * (1 + (t q).choose 2) := by
          apply Finset.sum_congr rfl
          intro q hq
          apply weight_small
          have hcard := Finset.card_le_card (Finset.filter_subset (test q) F)
          rw [hindex q hq] at hcard
          exact hcard.trans h
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
    rw [hsum]
    exact hsmall p hp hbound h
  · exact hlarge p hp hbound (show 4 ≤ F.card by omega)

end OMA.R_Erdos985_erdos_985_R3_H1_R2
