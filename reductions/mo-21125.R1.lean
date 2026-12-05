import OMAStatements.S_mo_21125

/-!
# Complementary irregular indices and power sums

Write the Bernoulli indices as `d+1` and `e+1`, so `d+e = p-1`.
Faulhaber's formula at `(p+1)/2` turns divisibility into vanishing of the
half-range power sum, with a factor `1 - 2^(d+1)`. When this factor vanishes,
Faulhaber's formula at `p` gives an exact test modulo `p^2`.

At `d=e` the half-sum lifts to an odd sum of signs of absolute value less
than `p`. At `e=3*d` the sum of the two powers on nonsquares vanishes, while
on squares it is twice a sign. There are exactly `d` squares in the positive
lower half, and `d` is odd.

Ohta, *Companion forms and the structure of p-adic Hecke algebras*, Example
3.3.4, gives the midpoint exclusion and poses the complementary-pair question.
https://arxiv.org/pdf/math/0403428#page=25
Hart, Harvey and Ong, *Irregular primes to two billion*, Sections 2 and 7,
give examples of irregular indices for which the multiplier vanishes. https://arxiv.org/abs/1605.02398

Credit: @UlteriorAI.
-/

namespace OMA.R_mo_21125_R1

open Finset

/-- If both doubling powers differ from one, the conjecture reduces to a pair of
half-range sums. The exponents are distinct and the quartic pair has been excluded. -/
def H1 : Prop :=
  ∀ p d e : ℕ, p.Prime → Odd d → Odd e → 3 ≤ d → d < e → d + e + 1 = p →
    e ≠ 3 * d → (2 : ZMod p) ^ (d + 1) ≠ 1 → (2 : ZMod p) ^ (e + 1) ≠ 1 →
    ¬ ((∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ d) = 0 ∧
       (∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ e) = 0)

/-- When the first doubling power is one, its complementary power is four.
Test the first index with a full power sum modulo `p^2`, and the second with
a half-range sum modulo `p`. -/
def H2 : Prop :=
  ∀ p d e : ℕ, p.Prime → Odd d → Odd e → 3 ≤ d → 3 ≤ e → d + e + 1 = p →
    (2 : ZMod p) ^ (d + 1) = 1 → (2 : ZMod p) ^ (e + 1) = 4 →
    p ^ 2 ∣ (∑ a ∈ range p, a ^ (d + 1)) →
    (∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ e) ≠ 0

section BernoulliSums

private theorem scale_mem {m n : ℕ} {x : ℚ} (hmn : m ∣ n)
    (hx : (m : ℚ) * x ∈ (Int.castRingHom ℚ).range) : (n : ℚ) * x ∈ (Int.castRingHom ℚ).range := by
  obtain ⟨a, rfl⟩ := hmn
  have ha : (a : ℚ) ∈ (Int.castRingHom ℚ).range := ⟨(a : ℤ), by simp⟩
  simpa [Nat.cast_mul, mul_left_comm, mul_assoc] using (Int.castRingHom ℚ).range.mul_mem ha hx

/-- The Bernoulli recursion clears all denominators through index `n` with `(n+1)!`. -/
private theorem factorial_bernoulli (n : ℕ) :
    ((n + 1).factorial : ℚ) * bernoulli n ∈ (Int.castRingHom ℚ).range := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    have hsum := sum_bernoulli (n + 1)
    rw [if_neg (by omega), sum_range_succ, Nat.choose_succ_self_right] at hsum
    have hterms : (∑ i ∈ range n,
        (↑((n + 1).choose i) : ℚ) * (n.factorial * bernoulli i)) ∈ (Int.castRingHom ℚ).range := by
      refine (Int.castRingHom ℚ).range.sum_mem fun i hi => (Int.castRingHom ℚ).range.mul_mem ?_ ?_
      · exact ⟨((n + 1).choose i : ℤ), by simp⟩
      · have hlt := mem_range.mp hi
        exact scale_mem (Nat.factorial_dvd_factorial (by omega : i + 1 ≤ n)) (ih i hlt)
    obtain ⟨z, hz⟩ := (Int.castRingHom ℚ).range.neg_mem hterms
    refine ⟨z, hz.trans ?_⟩
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp_rw [mul_left_comm (↑((n + 1).choose _) : ℚ) (n.factorial : ℚ), ← mul_sum]
    linear_combination -(n.factorial : ℚ) * hsum

private theorem exists_coefficients :
    ∃ C : ℕ → ℕ → ℤ, ∀ {i n : ℕ}, i ≤ n →
      (C n i : ℚ) = ((n + 1).factorial : ℚ) * bernoulli i := by
  refine ⟨fun n i => ⌊((n + 1).factorial : ℚ) * bernoulli i⌋, ?_⟩
  intro i n hi
  obtain ⟨z, hz⟩ := scale_mem (Nat.factorial_dvd_factorial (Nat.add_le_add_right hi 1))
    (factorial_bernoulli i)
  change (z : ℚ) = _ at hz
  simp [← hz]

private theorem eval_half (n : ℕ) :
    (Polynomial.bernoulli n).eval (2 : ℚ)⁻¹ =
      (2 / 2 ^ n - 1) * bernoulli n := by
  apply (Rat.cast_injective (α := ℝ))
  push_cast
  change (algebraMap ℚ ℝ) ((Polynomial.bernoulli n).eval (2 : ℚ)⁻¹) = _
  rw [← Polynomial.eval_map_apply]
  simpa [bernoulliFun] using bernoulliFun_eval_half n

section ClearingDenominators

variable {C : ℕ → ℕ → ℤ}
variable (hC : ∀ {i n : ℕ}, i ≤ n → (C n i : ℚ) = ((n + 1).factorial : ℚ) * bernoulli i)
include hC

private theorem coeff_num (n : ℕ) :
    C n n * ((bernoulli n).den : ℤ) = ((n + 1).factorial : ℤ) * (bernoulli n).num := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hC (le_refl n), mul_assoc]
  have hd : ((bernoulli n).den : ℚ) ≠ 0 := by exact_mod_cast (bernoulli n).den_ne_zero
  rw [(eq_div_iff hd).mp (bernoulli n).num_div_den.symm]

private theorem coeff_zero_iff {p n : ℕ} [hp : Fact p.Prime] (hlt : n + 1 < p) :
    (C n n : ZMod p) = 0 ↔ (p : ℤ) ∣ (bernoulli n).num := by
  have hid := congrArg (fun z : ℤ => (z : ZMod p)) (coeff_num hC n)
  push_cast at hid
  have hD : ((n + 1).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.out.coprime_iff_not_dvd.mp (hp.out.coprime_factorial_of_lt hlt)
  constructor
  · intro h
    rw [h, zero_mul] at hid
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hid.symm).resolve_left hD)
  · intro hb
    have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
    rw [hn, mul_zero] at hid
    apply (mul_eq_zero.mp hid).resolve_right
    intro hden
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hden
    have hg := Nat.dvd_gcd (Int.natCast_dvd.mp hb) hd
    rw [(bernoulli n).reduced] at hg
    exact hp.out.not_dvd_one hg

/-- Compare the same integer polynomial at `p+1` and `1` modulo `p`. -/
private theorem half_sum_relation {p : ℕ} [Fact p.Prime] (hp : Odd p) (j : ℕ) :
    (2 : ZMod p) ^ (j + 1) * ((j + 2).factorial : ZMod p) * (j + 1) * (∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ j) =
      (2 - 2 * 2 ^ (j + 1)) * (C (j + 1) (j + 1) : ZMod p) := by
  let V (n : ℕ) (t : ℤ) : ℤ :=
    ∑ i ∈ range (n + 1), C n i * n.choose i * 2 ^ i * t ^ (n - i)

  have cast_value (n : ℕ) (t : ℤ) :
      (V n t : ℚ) = 2 ^ n * ((n + 1).factorial : ℚ) *
        (Polynomial.bernoulli n).eval ((t : ℚ) / 2) := by
    simp only [V, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Polynomial.bernoulli, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Finset.mul_sum, div_pow]
    refine sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := by simpa using hi
    rw [hC hin, show (2 : ℚ) ^ n = 2 ^ i * 2 ^ (n - i) by
      rw [← pow_add, Nat.add_sub_of_le hin]]
    field_simp

  have value_one (n : ℕ) :
      V n 1 = (2 - 2 ^ n) * C n n := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [cast_value, Int.cast_one, one_div, eval_half, hC (le_refl n)]
    field_simp

  have value_twice (m j : ℕ) :
      V (j + 1) (2 * (m : ℤ)) = 2 ^ (j + 1) *
        (C (j + 1) (j + 1) + ((j + 2).factorial : ℤ) * (j + 1) *
         ∑ a ∈ range m, (a : ℤ) ^ j) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [cast_value]
    push_cast
    rw [show 2 * (m : ℚ) / 2 = m by ring, Polynomial.bernoulli_succ_eval,
      hC (le_refl _)]
    ring

  have value_congr (p n : ℕ) {t u : ℤ} (h : (t : ZMod p) = u) :
      (V n t : ZMod p) = (V n u : ZMod p) := by
    simp only [V, Int.cast_sum, Int.cast_mul, Int.cast_pow, h]
  have ht : ((2 * ((p / 2 + 1 : ℕ) : ℤ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
    have he : 2 * (p / 2 + 1) = p + 1 := by obtain ⟨q, hq⟩ := hp; omega
    exact_mod_cast (show ((2 * (p / 2 + 1) : ℕ) : ZMod p) = 1 by rw [he]; simp)
  have h := value_congr p (j + 1) ht
  rw [value_twice, value_one] at h
  push_cast at h
  linear_combination h

private theorem scaled_faulhaber (m n : ℕ) :
    (n + 1 : ℤ) * ((n + 1).factorial : ℤ) * ↑(∑ a ∈ range m, a ^ n) =
    ∑ i ∈ range (n + 1), C n i * ((n + 1).choose i : ℤ) * (m : ℤ) ^ (n + 1 - i) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [sum_range_pow, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [hC (by simpa using hi)]
  field_simp

end ClearingDenominators

/-- Faulhaber at `p` detects a Bernoulli numerator by divisibility of a power sum by `p²`. -/
theorem full_sum_test {p n : ℕ} [hp : Fact p.Prime] (hlt : n + 1 < p) :
    p ^ 2 ∣ (∑ a ∈ range p, a ^ n) ↔ (p : ℤ) ∣ (bernoulli n).num := by
  obtain ⟨C, hC⟩ := exists_coefficients
  -- Only the final term of Faulhaber can survive modulo `p²`.
  have h := scaled_faulhaber hC p n
  rw [sum_range_succ, Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one] at h
  have hrest : (p : ℤ) ^ 2 ∣ ∑ i ∈ range n,
      C n i * ((n + 1).choose i : ℤ) * (p : ℤ) ^ (n + 1 - i) := by
    refine Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (pow_dvd_pow _ ?_) _
    have := mem_range.mp hi
    omega
  have hn : p.Coprime (n + 1) := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
  have hf := hp.out.coprime_factorial_of_lt hlt
  have hc : IsCoprime (p : ℤ) (n + 1 : ℤ) := by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hn)
  have hc' : IsCoprime (p : ℤ) ((n + 1).factorial : ℤ) := Nat.isCoprime_iff_coprime.mpr hf
  have hi : (p : ℤ) ^ 2 ∣ (n + 1 : ℤ) * ((n + 1).factorial : ℤ) * ↑(∑ a ∈ range p, a ^ n) ↔
      (p : ℤ) ∣ C n n := by
    rw [h, dvd_add_right hrest, sq, mul_dvd_mul_iff_right (by exact_mod_cast hp.out.ne_zero)]
    push_cast
    exact ⟨hc.dvd_of_dvd_mul_right, fun hd => dvd_mul_of_dvd_left hd _⟩
  rw [← coeff_zero_iff hC hlt, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hi]
  constructor
  · intro hd
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  · intro hd
    exact_mod_cast ((hc.mul_right hc').pow_left (m := 2)).dvd_of_dvd_mul_left hd

/-- The half-range test records exactly the exceptional multiplier. -/
theorem half_sum_test {p j : ℕ} [hp : Fact p.Prime]
    (hodd : Odd p) (hlt : j + 2 < p) :
    (∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ j) = 0 ↔
      (2 : ZMod p) ^ (j + 1) = 1 ∨ (p : ℤ) ∣ (bernoulli (j + 1)).num := by
  obtain ⟨C, hC⟩ := exists_coefficients
  have h := half_sum_relation hC hodd j
  have ht : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hf : ((j + 2).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.out.coprime_iff_not_dvd.mp (hp.out.coprime_factorial_of_lt hlt)
  have hj : (j + 1 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hd := mul_ne_zero (mul_ne_zero (pow_ne_zero (j + 1) ht) hf) hj
  have hm : (2 - 2 * 2 ^ (j + 1) : ZMod p) = 0 ↔ (2 : ZMod p) ^ (j + 1) = 1 := by
    rw [← mul_one_sub, mul_eq_zero, or_iff_right ht, sub_eq_zero, eq_comm]
  rw [← coeff_zero_iff hC hlt, ← hm, ← mul_eq_zero, ← h, mul_eq_zero, or_iff_right hd]

/-- A sum of an odd number of signs, fewer than `p`, survives reduction modulo `p`. -/
private theorem signs_sum_ne_zero {p : ℕ} {s : Finset ℕ} {v : ℕ → ℤ}
    (hsign : ∀ a ∈ s, v a = 1 ∨ v a = -1) (hodd : Odd s.card) (hlt : s.card < p) :
    (∑ a ∈ s, (v a : ZMod p)) ≠ 0 := by
  intro h
  have hdiv : (p : ℤ) ∣ ∑ a ∈ s, v a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    simpa only [Int.cast_sum] using h)
  have hb : |∑ a ∈ s, v a| < (p : ℤ) := calc
    _ ≤ ∑ a ∈ s, |v a| := Finset.abs_sum_le_sum_abs _ _
    _ = (s.card : ℤ) := by
      calc _ = ∑ _a ∈ s, (1 : ℤ) := sum_congr rfl (by
             intro a ha; rcases hsign a ha with h | h <;> simp [h])
           _ = _ := by simp
    _ < _ := by exact_mod_cast hlt
  have hz := Int.eq_zero_of_abs_lt_dvd hdiv hb
  have hone : ((∑ a ∈ s, v a : ℤ) : ZMod 2) = 1 := calc
    _ = ∑ _a ∈ s, (1 : ZMod 2) := by
      rw [Int.cast_sum]; apply sum_congr rfl
      intro a ha; rcases hsign a ha with h | h
      · simp [h]
      · rw [h]; decide
    _ = 1 := by simpa using hodd.natCast_zmod_two
  simp [hz] at hone

/-- The quadratic character has a nonzero lower-half sum when the number of terms is odd. -/
theorem midpoint_sum_ne_zero {p : ℕ} [hp : Fact p.Prime] (hodd : Odd (p / 2)) :
    (∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ (p / 2)) ≠ 0 := by
  have hp2 := hp.out.two_le
  have hpositive : p / 2 ≠ 0 := by omega
  have hsmall : p / 2 < p := by omega
  have hs := @signs_sum_ne_zero p (range (p / 2)) (fun a => legendreSym p (a + 1))
    (by
      intro a ha
      apply legendreSym.eq_one_or_neg_one
      push_cast
      rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp ha; omega))
    (by simpa using hodd) (by simpa using hsmall)
  simpa only [sum_range_succ', Nat.cast_zero, zero_pow hpositive, add_zero,
    legendreSym.eq_pow, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_succ] using hs

/-- When `p = 4d+1`, exactly `d` of the first `2d` positive residues are squares. -/
private theorem half_squares {p d : ℕ} [hp : Fact p.Prime] (hpd : p = 4 * d + 1) :
    ((range (2 * d)).filter (fun a => legendreSym p ((a + 1 : ℕ) : ℤ) = 1)).card = d := by
  let L (a : ℕ) := legendreSym p ((a + 1 : ℕ) : ℤ)
  have hp2 := hp.out.two_le
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_neg_one hc, ZMod.card]
    exact ZMod.χ₄_nat_one_mod_four (by omega)
  have hall : ∑ a ∈ range p, quadraticChar (ZMod p) (a : ZMod p) = 0 := by
    rw [← quadraticChar_sum_zero hc]
    exact sum_bij' (fun a _ => (a : ZMod p)) (fun x _ => x.val)
      (by simp) (fun x _ => mem_range.mpr x.val_lt)
      (fun a ha => ZMod.val_natCast_of_lt (mem_range.mp ha)) (fun x _ => ZMod.natCast_zmod_val x)
      (by simp)
  rw [show range p = range ((2 * d + 2 * d) + 1) by congr 1; omega,
    sum_range_succ', Nat.cast_zero, MulChar.map_zero, add_zero, sum_range_add] at hall
  replace hall : (∑ a ∈ range (2 * d), L a) + (∑ a ∈ range (2 * d), L (2 * d + a)) = 0 := by
    simpa only [L, legendreSym, Int.cast_natCast] using hall
  have hmirror : (∑ a ∈ range (2 * d), L (2 * d + a)) = ∑ a ∈ range (2 * d), L a := by
    rw [← sum_range_reflect L (2 * d)]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    have hm : ((2 * d + a + 1 : ℕ) : ZMod p) = - ((2 * d - 1 - a + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show 2 * d + a + 1 + (2 * d - 1 - a + 1) = p by omega]; simp
    simp only [L, legendreSym, Int.cast_natCast]
    rw [hm, neg_eq_neg_one_mul, map_mul, hneg, one_mul]
  rw [hmirror] at hall
  have hsign (a : ℕ) (ha : a ∈ range (2 * d)) : L a = 1 ∨ L a = -1 := by
    apply legendreSym.eq_one_or_neg_one
    push_cast; rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp ha; omega)
  -- On the lower half the character takes values ±1. Its sum counts squares minus nonsquares.
  have hcount : (∑ a ∈ range (2 * d), L a) =
      2 * (((range (2 * d)).filter (fun a => L a = 1)).card : ℤ) - 2 * d := by
    calc
      _ = ∑ a ∈ range (2 * d), ((if L a = 1 then (2 : ℤ) else 0) - 1) := by
        refine sum_congr rfl fun a ha => ?_
        rcases hsign a ha with h | h <;> simp [h]
      _ = _ := by rw [sum_sub_distrib, ← sum_filter]; simp; ring
  change ((range (2 * d)).filter (fun a => L a = 1)).card = d
  omega

/-- The odd quartic character and its inverse cannot both have zero half-sum. -/
theorem quarter_sums {p d : ℕ} [hp : Fact p.Prime] (hpd : p = 4 * d + 1) (hod : Odd d) :
    ¬ ((∑ a ∈ range (2 * d), (a + 1 : ZMod p) ^ d) = 0 ∧
       (∑ a ∈ range (2 * d), (a + 1 : ZMod p) ^ (3 * d)) = 0) := by
  intro ⟨h1, h3⟩
  let S := (range (2 * d)).filter (fun a => legendreSym p ((a + 1 : ℕ) : ℤ) = 1)
  let v (a : ℕ) : ℤ := if (a + 1 : ZMod p) ^ d = 1 then 1 else -1
  have hcard : S.card = d := half_squares hpd
  have hn := @signs_sum_ne_zero p S v (by intro a _; unfold v; split <;> simp)
    (hcard ▸ hod) (by rw [hcard]; omega)
  have hs : (∑ a ∈ range (2 * d), ((a + 1 : ZMod p) ^ d + (a + 1 : ZMod p) ^ (3 * d))) =
      2 * ∑ a ∈ S, (v a : ZMod p) := by
    rw [mul_sum]; simp only [S, sum_filter]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    have hx : (((a + 1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
      push_cast; rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hsq : ((a + 1 : ZMod p) ^ d) ^ 2 = (legendreSym p ((a + 1 : ℕ) : ℤ) : ZMod p) := by
      rw [← pow_mul, legendreSym.eq_pow, show d * 2 = p / 2 by omega]; push_cast; rfl
    rw [show 3 * d = d + d * 2 by omega, pow_add, pow_mul]
    rcases legendreSym.eq_one_or_neg_one p hx with hpos | hneg
    · rw [hpos, if_pos rfl]
      rw [hpos, Int.cast_one] at hsq
      by_cases h : (a + 1 : ZMod p) ^ d = 1
      · rw [show v a = 1 by simp [v, h], h]; norm_num
      · have hn := (sq_eq_one_iff.mp hsq).resolve_left h
        rw [show v a = -1 by simp [v, h], hn]; norm_num
    · rw [hneg, if_neg (by decide)]
      rw [hneg, Int.cast_neg, Int.cast_one] at hsq
      rw [hsq]; ring
  rw [sum_add_distrib, h1, h3, zero_add] at hs
  apply hn
  apply (mul_eq_zero.mp hs.symm).resolve_left
  change ((2 : ℕ) : ZMod p) ≠ 0
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by obtain ⟨q,hq⟩ := hod; omega)

private theorem not_dvd_bernoulli_two {p : ℕ} (hp : p.Prime) :
    ¬ (p : ℤ) ∣ (bernoulli 2).num := by
  rw [bernoulli_two, Rat.inv_ofNat_num]
  exact_mod_cast hp.not_dvd_one

/-- The midpoint has a nonzero Bernoulli numerator modulo `p`. -/
theorem midpoint_not_dvd {p d : ℕ} [hp : Fact p.Prime] (hpd : p = 2 * d + 1) (hd : Odd d) :
    ¬ (p : ℤ) ∣ (bernoulli (d + 1)).num := by
  by_cases h : d = 1
  · subst d; exact not_dvd_bernoulli_two hp.out
  obtain ⟨q, hq⟩ := hd
  have hpodd : Odd p := ⟨d, by omega⟩
  have hmid : p / 2 = d := by omega
  intro hb
  have hs := (half_sum_test hpodd (by omega : d + 2 < p)).mpr (Or.inr hb)
  exact midpoint_sum_ne_zero (p := p) (by rw [hmid]; exact ⟨q, hq⟩) (by simpa only [hmid] using hs)

/-- For `p = 4d+1` and odd `d`, the indices `d+1` and `3d+1` cannot both be irregular. -/
theorem quartic_not_both_dvd {p d : ℕ} [hp : Fact p.Prime] (hpd : p = 4 * d + 1) (hd : Odd d) :
    ¬ ((p : ℤ) ∣ (bernoulli (d + 1)).num ∧ (p : ℤ) ∣ (bernoulli (3 * d + 1)).num) := by
  intro ⟨hb, hb'⟩
  by_cases h : d = 1
  · subst d; exact not_dvd_bernoulli_two hp.out hb
  obtain ⟨q, hq⟩ := hd
  have hpodd : Odd p := ⟨2 * d, by omega⟩
  have hhalf : p / 2 = 2 * d := by omega
  have hs := (half_sum_test hpodd (by omega : d + 2 < p)).mpr (Or.inr hb)
  have hs' := (half_sum_test hpodd (by omega : 3 * d + 2 < p)).mpr (Or.inr hb')
  apply quarter_sums hpd ⟨q, hq⟩
  constructor
  · simpa only [hhalf, sum_range_succ', Nat.cast_zero, zero_pow (by omega : d ≠ 0),
      add_zero, Nat.cast_succ] using hs
  · simpa only [hhalf, sum_range_succ', Nat.cast_zero, zero_pow (by omega : 3 * d ≠ 0),
      add_zero, Nat.cast_succ] using hs'

end BernoulliSums

private theorem sorted_pair (regular : H1) (exceptional : H2) {p d e : ℕ}
    [hp : Fact p.Prime] (hpodd : Odd p) (hd : Odd d) (he : Odd e) (hmin : 3 ≤ d)
    (hle : d ≤ e) (hsum : d + e + 1 = p) :
    ¬ ((p : ℤ) ∣ (bernoulli (d + 1)).num ∧ (p : ℤ) ∣ (bernoulli (e + 1)).num) := by
  intro ⟨hb, hb'⟩
  rcases hle.eq_or_lt with h | hlt
  · exact midpoint_not_dvd (p := p) (by omega) hd hb
  by_cases hq : e = 3 * d
  · exact quartic_not_both_dvd (p := p) (by omega) hd ⟨hb, by simpa only [hq] using hb'⟩
  have hdS := (half_sum_test hpodd (by omega : d + 2 < p)).mpr (Or.inr hb)
  have heS := (half_sum_test hpodd (by omega : e + 2 < p)).mpr (Or.inr hb')
  have hproduct : (2 : ZMod p) ^ (d + 1) * 2 ^ (e + 1) = 4 := by
    rw [← pow_add, show d + 1 + (e + 1) = p + 1 by omega, pow_succ, ZMod.pow_card]; norm_num
  by_cases hD : (2 : ZMod p) ^ (d + 1) = 1
  · exact exceptional p d e hp.out hd he hmin (by omega) hsum hD (by simpa [hD] using hproduct)
      ((full_sum_test (by omega : (d + 1) + 1 < p)).mpr hb) heS
  by_cases hE : (2 : ZMod p) ^ (e + 1) = 1
  · exact exceptional p e d hp.out he hd (by omega) hmin (by omega) hE (by simpa [hE] using hproduct)
      ((full_sum_test (by omega : (e + 1) + 1 < p)).mpr hb') hdS
  exact regular p d e hp.out hd he hmin hlt hsum hq hD hE ⟨hdS, heS⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_21125.main := by
  intro regular exceptional p hp hpodd k hEven hk hbound ⟨hb, hb'⟩
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hk2 : k = 2
  · exact not_dvd_bernoulli_two hp (hk2 ▸ hb)
  let d := k - 1
  let e := p - k
  have hd1 : d + 1 = k := by dsimp [d]; omega
  have hd2 := Nat.even_iff.mp hEven
  have hp2 := Nat.odd_iff.mp hpodd
  have hd : Odd d := Nat.odd_iff.mpr (by omega)
  have he : Odd e := Nat.odd_iff.mpr (by dsimp [e]; omega)
  have hsum : d + e + 1 = p := by dsimp [e]; omega
  rw [← hd1] at hb
  change (p : ℤ) ∣ (bernoulli (e + 1)).num at hb'
  rcases le_total d e with h | h
  · exact sorted_pair regular exceptional hpodd hd he (by omega) h hsum ⟨hb, hb'⟩
  · exact sorted_pair regular exceptional hpodd he hd (by dsimp [e]; omega) h (by omega) ⟨hb', hb⟩

end OMA.R_mo_21125_R1
