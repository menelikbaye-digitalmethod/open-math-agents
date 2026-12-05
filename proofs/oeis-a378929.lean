import OMAStatements.S_oeis_a378929
import Mathlib

/-!
# OEIS A378929: every orbit of n -> n*d(n)/gcd(n, d(n))^2 is eventually periodic

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

For every even K > 0, the divisors of K! form an invariant finite set.
To bound the prime valuations of d(x), count the primes q for which the
factorial exponent plus one reaches each prime-power threshold t. The map
q ↦ ⌊(q+1)/2⌋ embeds these primes in the integers from 1 through ⌊K/t⌋.
Legendre's formula then gives d(x) ∣ K!. Taking K = 2n traps the orbit of n.
-/

open OMA.S_oeis_a378929

namespace OMA.A378929Proof

-- An ordered repetition in a finite orbit propagates under every further iterate.
lemma finite_orbit (n : ℕ) (S : Finset ℕ) (hn : n ∈ S)
    (hc : ∀ x ∈ S, f x ∈ S) :
    ∃ s t : ℕ, 0 < t ∧ ∀ k : ℕ, orbit n (s + k + t) = orbit n (s + k) := by
  have hm (k : ℕ) : orbit n k ∈ S := by
    induction k with
    | zero => exact hn
    | succ k ih => exact hc _ ih
  obtain ⟨i, j, hij, heq⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem (f := orbit n) hm
  refine ⟨i, j - i, by omega, fun k => ?_⟩
  suffices orbit n (j + k) = orbit n (i + k) by
    rwa [show i + k + (j - i) = j + k by omega]
  induction k with
  | zero => simpa using heq.symm
  | succ k ih => exact congrArg f ih

lemma factorial_exp_bound {K q : ℕ} (hK : K ≠ 0) (hq : q.Prime) :
    (q - 1) * K.factorial.factorization q < K := by
  let : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq]
  exact sub_one_mul_padicValNat_factorial_lt_of_ne_zero q hK

lemma factorial_exp_succ_le {K q : ℕ} (hK : K ≠ 0) (hq : q.Prime) :
    K.factorial.factorization q + 1 ≤ K := by
  have hb := factorial_exp_bound hK hq
  have hm := Nat.mul_le_mul_right (K.factorial.factorization q)
    (show 1 ≤ q - 1 by have := hq.two_le; omega)
  exact Nat.succ_le_of_lt (by simpa only [one_mul] using (hm.trans_lt hb))

/-- For an odd prime 2s+1, the Legendre bound is strict. Both sides are even,
so there are at least two units of slack. The remaining difference is
(s−1)(t−2), which is nonnegative. -/
private lemma odd_prime_bound {K s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t)
    (heven : K % 2 = 0) (h : 2 * (s * (t - 1)) < K) : (s + 1) * t ≤ K := by
  have gap : 2 * (s * (t - 1)) + 2 ≤ K := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [show j + 2 - 1 = j + 1 by omega] at gap
  nlinarith only [gap, Nat.zero_le (i * j)]

/-- Distinct qualifying primes have distinct indices in [1, K/t]. -/
lemma threshold_card_le {K t : ℕ} (hK : K ≠ 0) (heven : K % 2 = 0)
    (ht : 2 ≤ t) (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime)
    (he : ∀ q ∈ S, t ≤ K.factorial.factorization q + 1) :
    S.card ≤ K / t := by
  let rank (q : ℕ) := (q + 1) / 2
  have maps : ∀ q ∈ S, rank q ∈ Finset.Icc 1 (K / t) := by
    intro q hq
    have prime := hp q hq
    have hq2 := prime.two_le
    have threshold := he q hq
    refine Finset.mem_Icc.mpr ⟨by dsimp [rank]; omega, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
    rcases prime.eq_two_or_odd' with rfl | ⟨s, rfl⟩
    · simpa [rank] using threshold.trans (factorial_exp_succ_le hK prime)
    · have bound := factorial_exp_bound hK prime
      simp only [Nat.add_sub_cancel, Nat.mul_assoc] at bound
      rw [show rank (2 * s + 1) = s + 1 by dsimp [rank]; omega]
      apply odd_prime_bound (by omega) ht heven
      exact lt_of_le_of_lt (by gcongr; omega) bound
  have inj : Set.InjOn rank S := by
    intro p hp' q hq' eq
    have hp2 := (hp p hp').two_le
    have hq2 := (hp q hq').two_le
    have hpp := (hp p hp').eq_two_or_odd
    have hqq := (hp q hq').eq_two_or_odd
    dsimp [rank] at eq
    omega
  simpa using Finset.card_le_card_of_injOn rank maps inj

-- The next iterate is lcm(x,d(x)) / gcd(x,d(x)), a divisor of the lcm.
lemma f_dvd_of_dvd {x M : ℕ} (hM : M ≠ 0) (hx : x ∣ M) (hd : d x ∣ M) :
    f x ∣ M := by
  have hx0 := ne_zero_of_dvd_ne_zero hM hx
  have hg := Nat.gcd_pos_of_pos_left (d x) (Nat.pos_of_ne_zero hx0)
  rw [f, ← Nat.gcd_mul_lcm, pow_two, Nat.mul_div_mul_left _ _ hg]
  exact (Nat.div_dvd_of_dvd ((Nat.gcd_dvd_left x (d x)).trans (Nat.dvd_lcm_left _ _))).trans
    (Nat.lcm_dvd hx hd)

-- Count prime-power divisibilities in each exponent plus one, interchange
-- the finite sums, and apply the threshold bound and Legendre formula.
lemma d_dvd_factorial {K x : ℕ} (hK : K ≠ 0) (heven : K % 2 = 0)
    (hx : x ∣ K.factorial) : d x ∣ K.factorial := by
  classical
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero K) hx
  have hfac : ∀ q, x.factorization q ≤ K.factorial.factorization q :=
    (Nat.factorization_le_iff_dvd hx0 (Nat.factorial_ne_zero K)).mpr hx
  have heBound : ∀ q ∈ x.primeFactors, x.factorization q + 1 ≤ K := by
    intro q hq
    exact (Nat.add_le_add_right (hfac q) 1).trans
      (factorial_exp_succ_le hK (Nat.prime_of_mem_primeFactors hq))
  have hd0 : d x ≠ 0 := by simpa only [d, Ne, Finset.card_eq_zero, Nat.divisors_eq_empty] using hx0
  apply (Nat.factorization_prime_le_iff_dvd hd0 (Nat.factorial_ne_zero K)).mp
  intro p hp
  rw [d, Nat.card_divisors hx0, Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero _)]
  calc
    ∑ q ∈ x.primeFactors, (x.factorization q + 1).factorization p =
        ∑ q ∈ x.primeFactors, ∑ a ∈ Finset.Ico 1 K,
          if p ^ a ∣ x.factorization q + 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega)
        ((heBound q hq).trans_lt (Nat.lt_pow_self hp.one_lt))]
      simp [Finset.sum_boole]
    _ = ∑ a ∈ Finset.Ico 1 K, ∑ q ∈ x.primeFactors,
          if p ^ a ∣ x.factorization q + 1 then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ Finset.Ico 1 K, K / p ^ a := by
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.sum_boole]
      apply threshold_card_le hK heven
      · calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos (Finset.mem_Ico.mp ha).1
      · intro q hq
        exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      · intro q hq
        have hpow := Nat.le_of_dvd (show 0 < x.factorization q + 1 by omega)
          (Finset.mem_filter.mp hq).2
        exact hpow.trans (Nat.add_le_add_right (hfac q) 1)
    _ = K.factorial.factorization p :=
      (Nat.factorization_factorial hp (Nat.log_lt_self p hK)).symm

end OMA.A378929Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a378929.main := by
  intro n hn
  apply OMA.A378929Proof.finite_orbit n (Nat.factorial (2 * n)).divisors
  · exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (by omega) (by omega),
      Nat.factorial_ne_zero _⟩
  · intro x hx
    have hxd := (Nat.mem_divisors.mp hx).1
    exact Nat.mem_divisors.mpr ⟨OMA.A378929Proof.f_dvd_of_dvd
      (Nat.factorial_ne_zero _) hxd
      (OMA.A378929Proof.d_dvd_factorial (by omega) (by omega) hxd),
      Nat.factorial_ne_zero _⟩


