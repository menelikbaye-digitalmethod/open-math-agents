import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R1

/-!
For the exponents in the finite step, use Lucas–Lehmer residues or known proper
Wagstaff divisors. For the remaining exponents, small modular divisors can be
eliminated uniformly. The second step searches above that sieve bound but below
the square root of the Wagstaff number.

The divisor test extends the modular argument in the parent reduction by @desenyon.
-/

-- Credit: @Alewawa

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H1_R1

open Mersenne

/-- The bounded search and the known exponents with explicit divisor certificates. -/
def H1 : Prop := ∀ p : ℕ, 7 ≤ p →
    (p ≤ 1024 ∨ p ∈ [89, 107, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213, 21701, 23209, 44497, 86243, 110503, 132049, 216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951, 32582657, 37156667, 42643801, 43112609, 57885161, 77232917, 82589933, 136279841]) →
    p.Prime → Odd p → ¬ Nat.IsSpecialForm p → (mersenne p).Prime → ¬ Nat.GivesWagstaffPrime p

/-- After the small-divisor tests, a proper factor can be found in the remaining interval. -/
def H2 : Prop := ∀ p : ℕ, 1024 < p →
    p ∉ [89, 107, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213, 21701, 23209, 44497, 86243, 110503, 132049, 216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951, 32582657, 37156667, 42643801, 43112609, 57885161, 77232917, 82589933, 136279841] →
    p.Prime → Odd p → ¬ (2*p+1).Prime → ¬ Nat.IsSpecialForm p → (mersenne p).Prime →
    (∀ q : ℕ, 1 < q → q ≤ 256*p+1 → q.Coprime 3 → 2^p % q ≠ q-1) →
    ∃ q : ℕ, 256*p+1 < q ∧ q^2 ≤ (2^p+1)/3 ∧ q.Coprime 3 ∧ 2^p % q = q-1

lemma residue_excludes_wagstaff {p q : ℕ} (ho : Odd p) (hq : 1 < q)
    (hc : q.Coprime 3) (hs : 3 * q < 2^p + 1) (hr : 2^p % q = q - 1) :
    ¬ Nat.GivesWagstaffPrime p := by
  have hthree : 3 ∣ 2^p + 1 := by
    simpa using ho.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
  have heq := Nat.div_mul_cancel hthree
  have hdvd : q ∣ 2^p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hr, Nat.mod_eq_of_lt hq, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hdvd' : q ∣ (2^p + 1) / 3 := hc.dvd_of_dvd_mul_right (heq.symm ▸ hdvd)
  intro hw
  rcases hw.2.eq_one_or_self_of_dvd q hdvd' with he | he <;> omega

lemma sieve_bound (p : ℕ) (hp : 16 ≤ p) : 3 * (256*p+1) < 2^p + 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ]
    omega

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1.H1 := by
  classical
  intro hfinite htail p hlo hp ho ht hs hm
  by_cases hsmall : p ≤ 1024 ∨ p ∈ [89, 107, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213, 21701, 23209, 44497, 86243, 110503, 132049, 216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951, 32582657, 37156667, 42643801, 43112609, 57885161, 77232917, 82589933, 136279841]
  · exact hfinite p hlo hsmall hp ho hs hm
  by_cases hwitness : ∃ q : ℕ, 1 < q ∧ q ≤ 256*p+1 ∧ q.Coprime 3 ∧ 2^p % q = q-1
  · obtain ⟨q, hq, hqbound, hc, hr⟩ := hwitness
    exact residue_excludes_wagstaff ho hq hc (by have := sieve_bound p (by omega); omega) hr
  · have hlarge : 1024 < p := by omega
    have hnot : p ∉ [89, 107, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941, 11213, 21701, 23209, 44497, 86243, 110503, 132049, 216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951, 32582657, 37156667, 42643801, 43112609, 57885161, 77232917, 82589933, 136279841] := fun hm => hsmall (Or.inr hm)
    have hsieve (q : ℕ) (hql : 1 < q) (hqu : q ≤ 256*p+1) (hc : q.Coprime 3) :
        2^p % q ≠ q-1 := fun hr => hwitness ⟨q, hql, hqu, hc, hr⟩
    obtain ⟨q, hq, hqbound, hc, hr⟩ := htail p hlarge hnot hp ho ht hs hm hsieve
    have hqone : 1 < q := by omega
    have hmul : q < q^2 := by
      simpa only [pow_two, mul_one] using Nat.mul_lt_mul_of_pos_left hqone (by omega : 0 < q)
    have hqproper := hmul.trans_le hqbound
    exact residue_excludes_wagstaff ho hqone hc (by omega) hr

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H1_R1
