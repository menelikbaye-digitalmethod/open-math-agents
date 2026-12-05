import OMAStatements.S_mse_511808
import Mathlib

/-!
mse-511808.R1: infinitely many primes p such that p + 2 has at most 20 prime factors,
reduced to three published results of sieve theory (the route of the linear sieve with
the Bombieri-Vinogradov theorem as the level of distribution, as in the textbook proofs
of p + 2 = P_k).

Notation, for a natural number x:
  A = the shifted primes p + 2 with p ≤ x, of size pi(x);
  z = the largest integer with z ^ 21 ≤ x + 2, level D with D ^ 3 ≤ x, so s = log D / log z tends to 7;
  V(x) = product over primes 2 < q ≤ z of (1 - 1 / (q - 1));
  R(x) = sum over odd squarefree d with d ^ 3 ≤ x of |pi(x; d, -2) - pi(x) / phi(d)|;
  S(x) = the primes p ≤ x such that every prime factor q of p + 2 has q ^ 21 > x + 2.

H1 (linear sieve, lower bound): c * pi(x) * V(x) - R(x) ≤ |S(x)| for large x.
  The Jurkat-Richert theorem with density g(d) = 1 / phi(d) on odd d, g(2) = 0:
  S(A, z) ≥ X V(z) (f(s) + o(1)) - sum over d < D, d | P(z) of |r_d|, and f(s) > 0 for s > 2.
  Halberstam and Richert, Sieve Methods (1974), Chapter 8; Friedlander and Iwaniec,
  Opera de Cribro (2010), Chapter 11; Iwaniec and Kowalski, Analytic Number Theory (2004),
  Chapter 6. R(x) sums over more moduli than the theorem needs, and S(x) drops at most p = 2.
H2 (Bombieri-Vinogradov, level x ^ (1/3)): R(x) ≤ eps * x / log x ^ 2 for large x, for every eps > 0.
  Bombieri, On the large sieve, Mathematika 12 (1965); A. I. Vinogradov (1965);
  Iwaniec and Kowalski, Section 17.3 (with A = 3, and li(x) replaced by pi(x) through the
  prime number theorem with remainder). Strictly easier than the target: it has no sieve in it.
H3 (Chebyshev and Mertens): c * x / log x ^ 2 ≤ pi(x) * V(x) for large x.
  Chebyshev (1852), pi(x) ≥ c x / log x; Mertens (1874), third theorem, the product over
  primes q ≤ z of (1 - 1 / q) is asymptotic to exp(-gamma) / log z
  (Hardy and Wright, An Introduction to the Theory of Numbers, Section 22.8;
  Mertens, J. reine angew. Math. 78 (1874), 46-62).

main proves, with no further input: every p in S(x) has Omega(p + 2) ≤ 20 (21 prime factors,
each with q ^ 21 > x + 2, would give (p + 2) ^ 21 > (x + 2) ^ 21), so S(x) lies in the target
set; if that set were finite, |S(x)| would be bounded, but H1, H2 (eps = c1 c3 / 2) and H3 give
|S(x)| ≥ (c1 c3 / 2) x / log x ^ 2, which tends to infinity.

Tested ranges: the three hypotheses are asymptotic (for all large x), so no finite range decides
them. Numerically R(x) log x ^ 2 / x = 0.183, 0.129, 0.105, 0.082 at x = 10^4, 10^5, 10^6,
4 * 10^6 (decreasing, as H2 says); V(x) = 1 below x = 3 ^ 21.

Source of the problem: https://math.stackexchange.com/questions/511808
The statement with twenty is Theorem 12.3 of K. Kedlaya, MIT 18.785 notes, Brun's combinatorial
sieve, https://kskedlaya.org/ant/chap-brun.html (proved there with Brun's sieve and the prime
number theorem in progressions; the route above is the linear sieve variant of the same proof).
-/
-- Credit: @wispiANt
namespace OMA.R_mse_511808_R1
open Filter

/-- Linear sieve lower bound for the shifted primes p + 2. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
  c * (Nat.primeCounting x : ℝ) *
      ∏ q ∈ (Finset.range (x + 3)).filter (fun q => q.Prime ∧ 2 < q ∧ q ^ 21 ≤ x + 2),
        (1 - 1 / ((q : ℝ) - 1))
    - ∑ d ∈ (Finset.range (x + 1)).filter (fun d => Squarefree d ∧ Odd d ∧ d ^ 3 ≤ x),
        |(((Finset.range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ)
          - (Nat.primeCounting x : ℝ) / (d.totient : ℝ)|
    ≤ ((Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21} : ℕ) : ℝ)

/-- Bombieri-Vinogradov at level x^(1/3). -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
  ∑ d ∈ (Finset.range (x + 1)).filter (fun d => Squarefree d ∧ Odd d ∧ d ^ 3 ≤ x),
      |(((Finset.range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ)
        - (Nat.primeCounting x : ℝ) / (d.totient : ℝ)|
    ≤ ε * (x : ℝ) / Real.log (x : ℝ) ^ 2

/-- Chebyshev and Mertens. -/
def H3 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
  c * (x : ℝ) / Real.log (x : ℝ) ^ 2 ≤ (Nat.primeCounting x : ℝ) *
      ∏ q ∈ (Finset.range (x + 3)).filter (fun q => q.Prime ∧ 2 < q ∧ q ^ 21 ≤ x + 2),
        (1 - 1 / ((q : ℝ) - 1))

lemma list_pow_lt (M : ℕ) (l : List ℕ) (hl : l ≠ []) (h : ∀ q ∈ l, M < q ^ 21) :
    M ^ l.length < l.prod ^ 21 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons q t ih =>
    rcases eq_or_ne t [] with rfl | ht
    · simpa using h q (by simp)
    · have h1 := ih ht (fun r hr => h r (List.mem_cons_of_mem q hr))
      have h2 := h q (by simp)
      rw [List.length_cons, List.prod_cons, pow_succ, mul_pow, mul_comm (q ^ 21)]
      exact Nat.mul_lt_mul'' h1 h2

lemma omega_le (x p : ℕ) (hp : p ≤ x)
    (h : ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21) :
    (p + 2).primeFactorsList.length ≤ 20 := by
  by_contra hc0
  have hc := not_le.mp hc0
  have hne : p + 2 ≠ 0 := by omega
  have hlne : (p + 2).primeFactorsList ≠ [] := by
    intro h0
    rw [h0] at hc
    simp at hc
  have key := list_pow_lt (x + 2) _ hlne (fun q hq =>
    h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  rw [Nat.prod_primeFactorsList hne] at key
  have a : (x + 2) ^ 21 ≤ (x + 2) ^ (p + 2).primeFactorsList.length :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have b : (p + 2) ^ 21 ≤ (x + 2) ^ 21 := Nat.pow_le_pow_left (by omega) 21
  exact absurd (lt_of_le_of_lt a key) (not_lt.mpr b)

lemma tendsto_div_log_sq :
    Tendsto (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ 2) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ 2 / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have := Real.log_pos hx
    positivity
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩
  have h2 : Tendsto (fun x : ℝ => x / Real.log x ^ 2) atTop atTop := by
    have := h1.inv_tendsto_nhdsGT_zero
    refine this.congr (fun x => ?_)
    simp [inv_div]
  exact h2.comp tendsto_natCast_atTop_atTop

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_mse_511808.main := by
  intro h1 h2 h3 hfin
  obtain ⟨c1, hc1, e1⟩ := h1
  obtain ⟨c3, hc3, e3⟩ := h3
  have hk : 0 < c1 * c3 / 2 := by positivity
  have e2 := h2 (c1 * c3 / 2) hk
  set N := hfin.toFinset.card with hN
  have hbound : ∀ x : ℕ, Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21} ≤ N := by
    intro x
    have hsub : {p : ℕ | p ≤ x ∧ p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21} ⊆
        {p : ℕ | p.Prime ∧ (p + 2).primeFactorsList.length ≤ 20} :=
      fun p hp => ⟨hp.2.1, omega_le x p hp.1 hp.2.2⟩
    calc _ ≤ _ := Set.ncard_le_ncard hsub hfin
      _ = N := Set.ncard_eq_toFinset_card _ hfin
  have e4 := tendsto_div_log_sq.eventually_gt_atTop (((N : ℝ) + 1) / (c1 * c3 / 2))
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have hb : ((Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21} : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hbound x
  rw [mul_assoc] at hx1
  rw [mul_div_assoc] at hx2 hx3
  rw [div_lt_iff₀ hk] at hx4
  have hx3' := mul_le_mul_of_nonneg_left hx3 hc1.le
  generalize ((Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21} : ℕ) : ℝ) = S at hx1 hb
  generalize (x : ℝ) / Real.log (x : ℝ) ^ 2 = y at hx2 hx3' hx4
  linarith

end OMA.R_mse_511808_R1
