import OMAReductions.R_oeis_a265402_R1_H1_R1
import Mathlib

-- Step oeis-a265402.R1.H1.R1.H2 of the Left to Solve reduction tree for OEIS A265402.
-- Conjecture (Chai Wah Wu, OEIS A265402, Oct 2026): gcd over 1 <= k < n of C(2n, 2k) equals n
--   exactly when n is prime and 2n - 1 is not a prime power. https://oeis.org/A265402
-- The reduction tree is MattGaiser's (oeis-a265402.R1) and theterabites' (oeis-a265402.R1.H1.R1,
--   which also gives `sq_not_dvd`, used below). This file proves its remaining open leaf.
-- Found and formalized with AI assistance.

/-!
# The case of at least three distinct prime factors

Step H2 asks that 2n - 1 be a prime power when n has at least four distinct prime factors and
every prime p dividing n has some s >= 2 with 2n = p + p^s. We show these hypotheses are
already inconsistent when n has at least three distinct prime factors (so the argument also
covers the reduction's H1; its comment calling H2 "the open Diophantine core" predates this proof).

By `sq_not_dvd` in the parent reduction `OMA.R_oeis_a265402_R1_H1_R1`, p^2 never divides 2n,
so n is squarefree, and n is odd (an even n would give 4 | 2n). Write w(p) = (2n/p)^2 and let
S be the sum of w(p) over the prime divisors of n. Then S/n^2 is a sum of terms 4/p^2 over odd
primes p, and comparison with 4/(2k+1)^2 < 1/k - 1/(k+1) gives S < n^2.
Modulo p^2 only w(p) survives. If every exponent s is at least 3, each w(p) is 1 modulo p^2,
so by the Chinese remainder theorem S ≡ 1 modulo n^2, contradicting 1 < S < n^2.
Otherwise exactly one prime P has s = 2 (x + x^2 is strictly increasing), and then
S ≡ 1 + 2P w(P) modulo n^2; the estimate `correction_lt` gives 1 + 2P w(P) < S < n^2,
so the two cannot be congruent. Hence no such n exists.
-/

namespace OMAProof.A265402Many

/-- The term `(2 * (n / p)) ^ 2` attached to a prime factor `p` of `n`. -/
def weight (n p : ℕ) : ℕ := (2 * (n / p)) ^ 2

/-- The sum `S` of `weight n p` over the prime factors `p` of `n`. -/
def total (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, weight n p

/-- Telescoping bound: `4 / (2 * k + 3) ^ 2 ≤ 1 / (k + 1) - 1 / (k + 2)`, summed over `k < m`. -/
lemma reciprocal_bound (m : ℕ) :
    (∑ k ∈ Finset.range m, (4 : ℚ) / (2 * (k : ℚ) + 3)^2) ≤ 1 - 1 / ((m : ℚ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : (4 : ℚ) / (2 * (m : ℚ) + 3)^2 ≤
        1 / ((m : ℚ) + 1) - 1 / ((m : ℚ) + 1 + 1) := by
      have hm : 0 ≤ (m : ℚ) := by positivity
      field_simp
      nlinarith
    linarith

/-- For positive odd n, the sum of the weights (2(n/p))² over its prime divisors is less
than n². After division by n², the bound follows by summing 4/(2k+1)² ≤ 1/k - 1/(k+1) over a
finite range starting at k = 1. -/
lemma total_lt {n : ℕ} (hn : 0 < n) (ho : Odd n) : total n < n ^ 2 := by
  have sub : n.primeFactors ⊆ (Finset.range n).image (fun k : ℕ => (2*k+3 : ℕ)) := by
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle := Nat.le_of_dvd hn hd
    have hpne : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hd))
    have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hpne)
    have := hpr.two_le
    exact Finset.mem_image.mpr ⟨(p-3)/2, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum : (∑ p ∈ n.primeFactors, (4 : ℚ) / (p : ℚ)^2) < 1 := by
    calc
      _ ≤ ∑ p ∈ (Finset.range n).image (fun k : ℕ => (2*k+3 : ℕ)), (4 : ℚ) / (p : ℚ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range n, (4 : ℚ) / (2 * (k : ℚ) + 3)^2 := by
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 1 - 1 / ((n : ℚ) + 1) := reciprocal_bound n
      _ < 1 := sub_lt_self _ (by positivity)
  have eq : (total n : ℚ) = (∑ p ∈ n.primeFactors, (4 : ℚ) / (p : ℚ)^2) * (n : ℚ)^2 := by
    rw [total, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpr.pos
    simp only [weight, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_div hd (by positivity : (p : ℚ) ≠ 0)]
    field_simp
    ring
  have hh := mul_lt_mul_of_pos_right hsum (by positivity : (0 : ℚ) < (n : ℚ)^2)
  rw [← eq, one_mul] at hh
  exact_mod_cast hh

/-- The `q`-term vanishes modulo `p ^ 2` for prime factors `p ≠ q`. -/
lemma cross {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    weight n q ≡ 0 [MOD p^2] := by
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
  have hdiv : p ∣ n / q * q := by rwa [Nat.div_mul_cancel qd]
  have hd := (pp.dvd_mul.mp hdiv).resolve_right
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h))
  exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (Dvd.dvd.mul_left hd 2) 2)

lemma total_mod {n p : ℕ} (hp : p ∈ n.primeFactors) : total n ≡ weight n p [MOD p^2] :=
  Nat.sum_modEq_single (fun h => False.elim (h hp)) (fun _ hq hne => cross hp hq hne.symm)

lemma crt_aux {a b : ℕ} (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime)
    (h : ∀ p ∈ t, a ≡ b [MOD p^2]) : a ≡ b [MOD ∏ p ∈ t, p^2] := by
  induction t using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one : a ≡ b [MOD 1])
  | @insert p t hn ih =>
    rw [Finset.prod_insert hn]
    have hco : Nat.Coprime (p^2) (∏ q ∈ t, q^2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes 2 2 (ht p (by simp)) (ht q (by simp [hq]))
        (fun he => hn (he ▸ hq))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨h p (by simp), ih (fun q hq => ht q (by simp [hq])) (fun q hq => h q (by simp [hq]))⟩

lemma crt {n a b : ℕ} (hs : Squarefree n) (h : ∀ p ∈ n.primeFactors, a ≡ b [MOD p^2]) :
    a ≡ b [MOD n^2] := by
  have hh := crt_aux n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) h
  rwa [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hs] at hh

/-- If `2 * n = p + p ^ (e + 1)` and `p` is a prime factor of `n`, then
`2 * (n / p) = 1 + p ^ e`. -/
lemma quotient_eq {n p e : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p + p^(e+1)) :
    2*(n/p) = 1 + p^e := by
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.eq_of_mul_eq_mul_right pp.pos
  rw [mul_assoc, Nat.div_mul_cancel pd, h, add_mul, one_mul, pow_succ]

/-- If `2 * n = p + p ^ s` with `s ≥ 3`, then `2 * (n / p) = 1 + p ^ (s - 1)`, so the `p`-term
is `1` modulo `p ^ 2`. -/
lemma ordinary_mod {n p s : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p + p^s) (hs : 3 ≤ s) :
    weight n p ≡ 1 [MOD p^2] := by
  obtain ⟨k, rfl⟩ : ∃ k, s = (k+2)+1 := ⟨s-3, by omega⟩
  rw [weight, quotient_eq hp h]
  have hzero : p^(k+2) ≡ 0 [MOD p^2] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  simpa using ((Nat.ModEq.refl 1).add hzero).pow 2

/-- If `2 * n = p + p ^ 2`, the `p`-term is `(1 + p) ^ 2 ≡ 1 + 2 * p`, which equals
`1 + 2 * p * weight n p` modulo `p ^ 2`. -/
lemma special_mod {n p : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p+p^2) :
    weight n p ≡ 1 + 2*p*weight n p [MOD p^2] := by
  have he := quotient_eq (e := 1) hp h
  rw [weight, he, pow_one]
  apply Nat.modEq_of_dvd
  refine ⟨(2*(p:ℤ) + 3), ?_⟩
  push_cast
  ring

lemma two_other {n P : ℕ} (hc : 3 ≤ n.primeFactors.card) (hP : P ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧ p ≠ P ∧ q ≠ P := by
  have hcard := Finset.card_erase_of_mem hP
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (show 1 < (n.primeFactors.erase P).card by omega)
  obtain ⟨hxP, hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyP, hy⟩ := Finset.mem_erase.mp hy
  rcases lt_or_gt_of_ne hxy with hl | hl
  · exact ⟨x, hx, y, hy, hl, hxP, hyP⟩
  · exact ⟨y, hy, x, hx, hl, hyP, hxP⟩

/-- If `2 * n = P + P ^ 2` and `p < q` are two other prime factors, then
`P + 1 = 2 * (n / P) ≥ 2 * p * q ≥ 2 * p ^ 2 + 2 * p`, so `P > 2 * p ^ 2` and
`weight n p > 2 * P * weight n P`. Both are even, so `weight n p`, hence `total n`, exceeds
`1 + 2 * P * weight n P`. -/
lemma correction_lt {n P : ℕ} (hc : 3 ≤ n.primeFactors.card) (hP : P ∈ n.primeFactors)
    (he : 2*n = P + P^2) : 1 + 2*P*weight n P < total n := by
  obtain ⟨p, hp, q, hq, hpq, hpP, hqP⟩ := two_other hc hP
  have ⟨pP, dP, hn⟩ := Nat.mem_primeFactors.mp hP
  have ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  have ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
  have hdiv (r : ℕ) (hr : r.Prime) (hd : r ∣ n) (hne : r ≠ P) : r ∣ n/P := by
    have hh : r ∣ n/P * P := by rwa [Nat.div_mul_cancel dP]
    exact (hr.dvd_mul.mp hh).resolve_right (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr pP).mp h))
  have hpqdiv := ((Nat.coprime_primes pp pq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd
    (hdiv p pp dp hpP) (hdiv q pq dq hqP)
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dP) pP.pos) hpqdiv
  have hPe := quotient_eq (e := 1) hP he
  rw [pow_one] at hPe
  have hpl : 2 * p^2 < P := by nlinarith [Nat.mul_le_mul_left p (show p+1 ≤ q by omega), pp.two_le]
  have hrel : (2*(n/p))*p = (2*(n/P))*P := by
    simp [mul_assoc, Nat.div_mul_cancel dp, Nat.div_mul_cancel dP]
  have hscaled : 2*P * weight n P * p^2 < weight n p * p^2 := by
    calc
      _ = (2*(n/P))^2 * P * (2*p^2) := by unfold weight; ring
      _ < (2*(n/P))^2 * P * P :=
        Nat.mul_lt_mul_of_pos_left hpl (by have := pP.pos; rw [hPe]; positivity)
      _ = ((2*(n/P))*P)^2 := by ring
      _ = ((2*(n/p))*p)^2 := by rw [hrel]
      _ = _ := by unfold weight; ring
  have hlt := Nat.lt_of_mul_lt_mul_right hscaled
  have hgap : 1 + 2*P*weight n P < weight n p := by
    have heven (q : ℕ) : weight n q = 2*(2*(n/q)^2) := by unfold weight; ring
    rw [heven p, heven P] at hlt ⊢
    have hid : 2*P*(2*(2*(n/P)^2)) = 2*(P*(2*(2*(n/P)^2))) := by ring
    omega
  exact lt_of_lt_of_le hgap (Finset.single_le_sum (f := weight n) (fun _ _ => Nat.zero_le _) hp)

lemma many_impossible {n : ℕ} (hc : 3 ≤ n.primeFactors.card) (ho : Odd n) (hsq : Squarefree n)
    (cond : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2*n = p+p^s) : False := by
  have hlt := total_lt (Nat.pos_of_ne_zero hsq.ne_zero) ho
  have ordinary (p : ℕ) (hp : p ∈ n.primeFactors) (h : 2*n ≠ p+p^2) : total n ≡ 1 [MOD p^2] := by
    obtain ⟨s, hs, he⟩ := cond p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact (total_mod hp).trans
      (ordinary_mod hp he (by by_contra! hh; exact h (by rwa [show s = 2 by omega] at he)))
  by_cases hex : ∃ P ∈ n.primeFactors, 2*n = P+P^2
  · obtain ⟨P, hP, he⟩ := hex
    have hm : total n ≡ 1 + 2*P*weight n P [MOD n^2] := by
      apply crt hsq
      intro q hq
      by_cases h : q = P
      · subst q; exact (total_mod hP).trans (special_mod hP he)
      · have hne : 2*n ≠ q+q^2 := by
          intro heq
          rcases lt_or_gt_of_ne h with hl | hl <;> nlinarith [Nat.pow_le_pow_left hl.le 2]
        have hz := (cross hq hP h).mul_left (2*P)
        exact (ordinary q hq hne).trans (by simpa using ((Nat.ModEq.refl 1).add hz).symm)
    have hgap := correction_lt hc hP he
    have := hm.symm.add_le_of_lt hgap
    omega
  · have hm : total n ≡ 1 [MOD n^2] := crt hsq (fun p hp => ordinary p hp (fun h => hex ⟨p,hp,h⟩))
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < n.primeFactors.card by omega)
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hdpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hd)
      (Nat.prime_of_mem_primeFactors hp).pos
    have hw : 1 < weight n p := by unfold weight; nlinarith
    have hh : weight n p ≤ total n :=
      Finset.single_le_sum (f := weight n) (fun _ _ => Nat.zero_le _) hp
    have := hm.symm.add_le_of_lt (lt_of_lt_of_le hw hh)
    omega

end OMAProof.A265402Many

namespace OMAProof.A265402Many

/-- The hypotheses are contradictory, so `IsPrimePow (2 * n - 1)` holds vacuously. -/
lemma eliminate_many (n : ℕ) (hc : 3 ≤ n.primeFactors.card)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2*n = p+p^s) : IsPrimePow (2*n-1) := by
  exfalso
  have hnsq (p : ℕ) (pp : p.Prime) (hd : p ∣ n) : ¬ p^2 ∣ 2*n := by
    obtain ⟨s, hs, he⟩ := h p pp hd
    exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd pp hs he
  have hodd : Odd n := by
    by_contra hn
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
    exact hnsq 2 Nat.prime_two ⟨k, by omega⟩ ⟨k, by omega⟩
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p pp hd
    exact hnsq p pp (dvd_trans (dvd_mul_right p p) hd) (Dvd.dvd.mul_left (by rwa [sq] : p^2 ∣ n) 2)
  exact many_impossible hc hodd hsq h

end OMAProof.A265402Many

/-- Step `H2`: the hypotheses are contradictory once `n` has at least 3 distinct prime factors,
so the conclusion holds vacuously. -/
theorem OMA.solution : OMA.R_oeis_a265402_R1_H1_R1.H2 :=
  fun n hc => OMAProof.A265402Many.eliminate_many n (by omega)
