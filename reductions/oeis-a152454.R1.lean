import OMAStatements.S_oeis_a152454
import Mathlib

/-!
# Odd preimages of the sum of proper divisors

Credit: @kelanok. Source: T. D. Noe, OEIS A152454, https://oeis.org/A152454.
For the distinct-primes version of Goldbach and the identity s(pq) = 1 + p + q, see
A. R. Booker, Finite connected components of the aliquot graph, Section 1.

For an odd row index n > 7, complementary proper divisors give the strict bound
k < ((n - 1)/2) ^ 2. A prime square cannot occur in such a row.

A product of two distinct Goldbach primes is itself in the row. It dominates all
even competitors. For any remaining competitor k, the cofactor of its least prime
factor is composite. For odd k this gives k² ≤ (n - 4)³. A Goldbach product P
with (n - 4)³ ≤ P² therefore settles the row. All odd rows from 9 through 99 are
covered explicitly. On larger rows without such a pair, the two hypotheses
address odd prime powers and odd composites having multiple distinct primes.
-/

namespace OMA.R_oeis_a152454_R1

open OMA.S_oeis_a152454

private lemma factor_pair {n k : ℕ} (hn : 7 < n) (hk : s k = n) :
    ∃ p q : ℕ, p = k.minFac ∧ p.Prime ∧ p ≤ q ∧ k = p * q := by
  have htwo : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp [s] at hk <;> omega
  have hnp : ¬ k.Prime := by
    intro h
    have := Nat.sum_properDivisors_eq_one_iff_prime.mpr h
    unfold s at hk
    omega
  exact ⟨_, _, rfl, Nat.minFac_prime (by omega), Nat.minFac_le_div (by omega) hnp,
    (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm⟩

private lemma square_excluded {n p : ℕ} (hn : Odd n) (hlarge : 7 < n)
    (hp : p.Prime) (hk : s (p * p) = n) : False := by
  rw [← sq, s, Nat.properDivisors_prime_pow hp] at hk
  simp [Finset.sum_range_succ] at hk
  obtain ⟨d, hd⟩ := hn
  rcases hp.eq_two_or_odd with h | h <;> omega

private lemma divisor_sum_bound {p q : ℕ} (hp : 1 < p) (hpq : p < q) :
    1 + p + q ≤ s (p * q) := by
  have hsub : ({1,p,q} : Finset ℕ) ⊆ (p * q).properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr (by nlinarith)
    · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by nlinarith⟩
    · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, by nlinarith⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  simpa [s, hp.ne, (hp.trans hpq).ne, hpq.ne, add_assoc] using h

theorem strict_bound {n k : ℕ} (hn : Odd n) (hlarge : 7 < n) (hk : s k = n) :
    k < ((n - 1) / 2) ^ 2 := by
  obtain ⟨p,q,_,hp,hpq,rfl⟩ := factor_pair hlarge hk
  have hlt : p < q := lt_of_le_of_ne hpq (fun he => by
    subst q
    exact square_excluded hn hlarge hp hk)
  have hs := divisor_sum_bound hp.one_lt hlt
  rw [hk] at hs
  obtain ⟨d, hd⟩ := hn
  have hd' : (n - 1) / 2 = d := by omega
  rw [hd']
  have hsum : p + q ≤ 2*d := by omega
  have hprod : (p + q) ^ 2 ≤ (2*d) ^ 2 := Nat.pow_le_pow_left hsum 2
  have hx : 0 < ((q : ℤ) - p) ^ 2 := by
    apply sq_pos_of_pos
    exact sub_pos.mpr (by exact_mod_cast hlt)
  zify at hprod ⊢
  nlinarith

private lemma sum_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    s (p * q) = 1 + p + q := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hlt.ne
  have ht := hc.sum_divisors_mul
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at ht
  rw [Nat.Prime.divisors hp, Nat.Prime.divisors hq] at ht
  simp [hp.ne_one.symm, hq.ne_one.symm] at ht
  unfold s
  nlinarith

private lemma goldbach_pair {n : ℕ} (hG : StrongGoldbach) (ho : Odd n) (hn : 7 < n) :
    ∃ p q : ℕ, (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1) := by
  obtain ⟨t,ht⟩ := ho
  exact hG (n - 1) ⟨t, by omega⟩ (by omega)

private lemma pair_mem {n p q : ℕ} (hn : 7 < n) (h : (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1)) :
    s (p * q) = n := by
  obtain ⟨hp,hq,hl,he⟩ := h
  rw [sum_prime_product hp hq hl]
  omega

private lemma even_dominated {n k p q : ℕ} (hn : 7 < n) (hk : s k = n) (he : Even k)
    (hg : (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1)) : k ≤ p * q := by
  obtain ⟨t,ht⟩ := he
  have hfac : k = 2 * t := by omega
  have ht3 : 2 < t := by
    by_contra! hh
    have hsmall : ∀ i < 3, s (2*i) ≤ 3 := by decide
    have hle := hsmall t (by omega)
    rw [← hfac, hk] at hle
    omega
  have hs := divisor_sum_bound (p := 2) (by decide) ht3
  rw [← hfac, hk] at hs
  obtain ⟨hp,hq,_,hsum⟩ := hg
  have hprod := Nat.zero_le ((p - 2) * (q - 2))
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hlin : k + 4 ≤ 2 * (p + q) := by omega
  zify at hprod hlin ⊢
  push_cast [Int.ofNat_sub hp2, Int.ofNat_sub hq2] at hprod
  nlinarith

private lemma cubic_bound {n k : ℕ} (hn : 7 < n) (hk : s k = n) (odd : Odd k)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p * q) : k ^ 2 ≤ (n - 4) ^ 3 := by
  obtain ⟨p,q,he,hp,hpq,hkprod⟩ := factor_pair hn hk
  have hp2 := hp.two_le
  have hqpos : 0 < q := by omega
  have hqnp : ¬ q.Prime := fun h => hnp ⟨p,q,hp,h,hkprod⟩
  have hdiv : q ∣ k := ⟨p,by rw [hkprod, Nat.mul_comm]⟩
  have hp3 : 3 ≤ p := by
    by_contra! hh
    have heq : p = 2 := by omega
    obtain ⟨t,ht⟩ := odd
    rw [heq] at hkprod
    omega
  have hlt : p < q := lt_of_le_of_ne hpq fun eq => hqnp (eq ▸ hp)
  have hsum := divisor_sum_bound hp.one_lt hlt
  rw [← hkprod, hk] at hsum
  have hqn : q ≤ n - 4 := by omega
  have hmin := Nat.minFac_prime (n := q) (by omega)
  have hle : p ≤ q.minFac := he ▸ Nat.minFac_le_of_dvd hmin.two_le ((Nat.minFac_dvd q).trans hdiv)
  have hsq : p ^ 2 ≤ q := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hqpos hqnp)
  calc
    k ^ 2 = p ^ 2 * q ^ 2 := by rw [hkprod, mul_pow]
    _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hsq
    _ = q ^ 3 := by ring
    _ ≤ (n - 4) ^ 3 := Nat.pow_le_pow_left hqn 3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- A bounded search for a sufficiently large Goldbach product in the first rows. -/
private lemma small_pairs : ∀ i : Fin 101, let n := i.val
    7 < n → n % 2 = 1 → n ≠ 15 →
      ∃ j : Fin 101, let p := j.val
        p.Prime ∧ (n - 1 - p).Prime ∧ p < n - 1 - p ∧ p + (n - 1 - p) = n - 1 ∧
        (n - 4) ^ 3 ≤ (p * (n - 1 - p)) ^ 2 := by decide

/-- Remaining odd prime-power preimages without a sufficiently large Goldbach pair. -/
def H1 : Prop := StrongGoldbach → ∀ n k : ℕ, Odd n → 100 < n → s k = n →
  Odd k → IsPrimePow k →
  ¬ (∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u + v = n - 1) ∧ (n - 4) ^ 3 ≤ (u * v) ^ 2) →
  ∃ p q : ℕ, (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1) ∧ k ≤ p * q

/-- Remaining odd preimages with at least two distinct primes and at least three factors. -/
def H2 : Prop := StrongGoldbach → ∀ n k : ℕ, Odd n → 100 < n → s k = n →
  Odd k → ¬ IsPrimePow k →
  ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p * q) →
  ¬ (∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u + v = n - 1) ∧ (n - 4) ^ 3 ≤ (u * v) ^ 2) →
  ∃ p q : ℕ, (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1) ∧ k ≤ p * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152454.main := by
  intro powCase mixedCase
  refine ⟨fun _ ho hn _ hk => strict_bound ho hn hk, ?_⟩
  intro hG n ho hn
  obtain ⟨p₀,q₀,h₀⟩ := goldbach_pair hG ho hn
  have hbound : BddAbove {k : ℕ | s k = n} :=
    ⟨_, fun k hk => (strict_bound ho hn hk).le⟩
  obtain ⟨k,hmax⟩ := hbound.exists_isGreatest_of_nonempty ⟨_, pair_mem hn h₀⟩
  have hk : s k = n := hmax.1
  suffices hd : ∃ p q : ℕ, (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1) ∧ k ≤ p * q by
    obtain ⟨p,q,hg,hle⟩ := hd
    have he : k = p * q := hle.antisymm (hmax.2 (pair_mem hn hg))
    exact ⟨p,q,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,he ▸ hmax⟩
  by_cases odd : Odd k
  · by_cases sem : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p * q
    · obtain ⟨p,q,hp,hq,he⟩ := sem
      rcases lt_trichotomy p q with hl | heq | hl
      · have hs := sum_prime_product hp hq hl
        have hr : s (p * q) = n := he ▸ hk
        exact ⟨p,q,⟨hp,hq,hl,by omega⟩,he.le⟩
      · subst q
        exact (square_excluded ho hn hp (he ▸ hk)).elim
      · have he' : k = q * p := by rw [he, Nat.mul_comm]
        have hs := sum_prime_product hq hp hl
        have hr : s (q * p) = n := he' ▸ hk
        exact ⟨q,p,⟨hq,hp,hl,by omega⟩,he'.le⟩
    · by_cases hb : (∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u + v = n - 1) ∧ (n - 4) ^ 3 ≤ (u * v) ^ 2)
      · obtain ⟨p,q,hg,hcomp⟩ := hb
        have hpow := (cubic_bound hn hk odd sem).trans hcomp
        exact ⟨p,q,hg,le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge hpow⟩
      · by_cases large : 100 < n
        · by_cases power : IsPrimePow k
          · exact powCase hG n k ho large hk odd power hb
          · exact mixedCase hG n k ho large hk odd power sem hb
        · have h15 : n = 15 := by
            by_contra hne
            obtain ⟨p,hp,hq,hl,hs,hbnd⟩ := small_pairs ⟨n,by omega⟩ hn (Nat.odd_iff.mp ho) hne
            exact hb ⟨_,_,⟨hp,hq,hl,hs⟩,hbnd⟩
          have hk15 := hk.trans h15
          have hlt := strict_bound ho hn hk
          rw [h15] at hlt
          norm_num at hlt
          have hsmall : ∀ i < 49, s i = 15 → i ≤ 33 := by decide
          exact ⟨3,11,by rw [h15]; decide,hsmall k hlt hk15⟩
  · exact ⟨_,_,h₀,even_dominated hn hk (Nat.not_odd_iff_even.mp odd) h₀⟩

end OMA.R_oeis_a152454_R1
