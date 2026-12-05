import OMAReductions.R_Erdos396_erdos_396_R4
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.ByContra

/-! A finite-interval criterion for the aligned endpoint in Erdős 396.
The increasing sequence of indices m with m ∣ C(2m,m) is OEIS A014847.
Arbitrarily long runs are equivalent to the aligned event condition. Any fixed finite
collection of primes may be omitted from the individual divisibility tests. [Upstream PR 42437](https://github.com/lefttosolve2/open-math-agents/pull/42437) uses
positive upper densities in a different inductive reduction. Its transport
argument also appears in the proof of the finite-interval lemma. Dehorty's
Small Prime Barrier theorem (github.com/jdehorty/erdos396) treats individual
non-governors in a witness. -/
namespace OMA.R_Erdos396_erdos_396_R4_H2_R3

/-- Every sufficiently long individual run of A014847 contains a congruence-aligned
endpoint. The location of the endpoint is controlled in each specified interval. -/
def H1 : Prop := ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ a : ℕ,
    (∀ j : ℕ, j < k+D → a+j+1 ∣ (a+j+1).centralBinom) →
    ∃ n : ℕ, a+k < n ∧ n ≤ a+k+D ∧
      (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → k+1 < p → ∀ i : ℕ, i ≤ k →
        (n-i).factorization p ≤ n.centralBinom.factorization p)

/-- A run passes the self-divisibility test at primes above one fixed bound. -/
def H2 : Prop := ∃ B : ℕ, ∀ L : ℕ, ∃ a : ℕ, ∀ j : ℕ, j < L →
    ∀ p : ℕ, p.Prime → B < p →
    (a+j+1).factorization p ≤ (a+j+1).centralBinom.factorization p

/-- Inside a run that begins after a, pick n with its entire backward k-window in the run and D ∣ n+1. -/
theorem multiple_in_run (a k D : ℕ) (hD : 0 < D) : ∃ n : ℕ,
    a+k < n ∧ n ≤ a+k+D ∧ D ∣ n+1 := by
  let b := a+k+1
  let n := b + (D - (b+1)%D)%D
  have hm := Nat.mod_lt (b+1) hD
  have ht := Nat.mod_lt (D - (b+1)%D) hD
  have he : D ∣ n+1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    change (b+(D-(b+1)%D)%D+1)%D = 0
    rw [show b + (D-(b+1)%D)%D + 1 = (b+1) + (D-(b+1)%D)%D by omega,
      Nat.add_mod, Nat.mod_mod]
    by_cases hz : (b+1)%D = 0
    · simp [hz]
    · rw [Nat.mod_eq_of_lt (by omega : D-(b+1)%D < D)]
      rw [Nat.add_sub_of_le (by omega : (b+1)%D ≤ D),Nat.mod_self]
  exact ⟨n, by dsimp [n,b]; omega, by dsimp [n,b] at *; omega, he⟩

private theorem pow_tall (k p : ℕ) (hp : 2 ≤ p) : 2*(k+1) ≤ p^(k+2) := by
  have h : k+1 ≤ 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [show k+1+1 = (k+1)+1 by omega, pow_succ]; omega
  calc
    _ ≤ 2 * 2^(k+1) := Nat.mul_le_mul_left 2 h
    _ = 2^(k+2) := by rw [show k+2 = (k+1)+1 by omega,pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_left hp _

/-- On a fixed congruence progression, all k+1 neighboring integers pass
the individual central-binomial test at the prime p. Kummer gives k+1
simultaneous carries in a block of digit positions above the offset. -/
theorem small_primes_in_window (n k p : ℕ) (hp : p.Prime) (hn : k < n)
    (h : p^(2*k+2) ∣ n+1) (i : ℕ) (hi : i ≤ k) :
    (n-i).factorization p ≤ (n-i).centralBinom.factorization p := by
  let m := n-i
  have hmi : m+(i+1) = n+1 := by dsimp [m]; omega
  have hpos : m ≠ 0 := by dsimp [m]; omega
  have hlo : (m.factorization p) < k+2 := by
    by_contra! hh
    have h1 : p^(k+2) ∣ m := (hp.pow_dvd_iff_le_factorization hpos).mpr hh
    have h2 : p^(k+2) ∣ m+(i+1) := by
      rw [hmi]
      exact (pow_dvd_pow _ (by omega : k+2 ≤ 2*k+2)).trans h
    have h3 := Nat.le_of_dvd (by omega : 0 < i+1) ((Nat.dvd_add_iff_right h1).mpr h2)
    have hp' := pow_tall k p hp.two_le
    omega
  let H := Nat.log p (m+m) + 2*k+3
  have hlog : Nat.log p (m+m) < H := by dsimp [H]; omega
  change m.factorization p ≤ m.centralBinom.factorization p
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hincl : (Finset.Icc (k+2) (2*k+2)) ⊆ ((Finset.Ico 1 H).filter
      (fun j => p^j ≤ m % p^j + m % p^j)) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj₁, hj₂⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp [H]; omega⟩,?_⟩
    have hlarge := (pow_tall k p hp.two_le).trans (Nat.pow_le_pow_right hp.pos hj₁)
    have hd : p^j ∣ (i+1) + m := by
      rw [Nat.add_comm,hmi]
      exact (pow_dvd_pow _ hj₂).trans h
    have hnd : ¬p^j ∣ i+1 := by
      intro hd'
      have := Nat.le_of_dvd (by omega : 0 < i+1) hd'
      omega
    have hr := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hd hnd
    rw [Nat.mod_eq_of_lt (by omega : i+1 < p^j)] at hr
    omega
  have hc := Finset.card_le_card hincl
  rw [Nat.card_Icc] at hc
  omega

/-- Removing finitely many prime tests does not affect the existence of
arbitrarily long runs of genuinely self-dividing indices. -/
theorem restore_small_primes (h : H2) :
    ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ i : ℕ, i ≤ k → n-i ∣ (n-i).centralBinom := by
  rcases h with ⟨B, hs⟩
  intro k
  let D := B.factorial^(2*k+2)
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  obtain ⟨a,ha⟩ := hs (k+D)
  obtain ⟨n,hn,hn',hdiv⟩ := multiple_in_run a k D hD
  refine ⟨n,by omega,?_⟩
  intro i hi
  apply (Nat.factorization_prime_le_iff_dvd (by omega : n-i ≠ 0) (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  by_cases hb : p ≤ B
  · apply small_primes_in_window n k p hp (by omega) _ i hi
    exact (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hb) _).trans hdiv
  · have h0 := ha (n-i-a-1) (by omega) p hp (by omega)
    simpa only [show a+(n-i-a-1)+1 = n-i by omega] using h0

theorem alignedOfHypotheses (h1 : H1) (h2 : H2) : OMA.R_Erdos396_erdos_396_R4.H2 := by
  intro k
  obtain ⟨D,hD,extract⟩ := h1 k
  obtain ⟨w,hw,hrun⟩ := restore_small_primes h2 (k+D)
  have hgood : ∀ j : ℕ, j < k+D → w-(k+D)+j+1 ∣ (w-(k+D)+j+1).centralBinom := by
    intro j hj
    have he : w-(k+D-(j+1)) = w-(k+D)+j+1 := by omega
    simpa only [he] using hrun (k+D-(j+1)) (by omega)
  obtain ⟨n,hn,_,hp,hbig⟩ := extract (w-(k+D)) hgood
  exact ⟨n,by omega,hp,hbig⟩

/-- If the prime also exceeds twice the offset, no numerator factor
or denominator factor of the central-binomial recurrence is divisible by it. -/
theorem transport_eq {p m : ℕ} (hp : p.Prime) (hm : p ∣ m) :
    ∀ i : ℕ, 2*i < p → m.centralBinom.factorization p = (m+i).centralBinom.factorization p := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hn : ¬ p ∣ m+i+1 := by
      intro hd
      have h : p ∣ i+1 := (Nat.dvd_add_iff_right hm).mpr (by simpa [Nat.add_assoc] using hd)
      have := Nat.le_of_dvd (by omega : 0 < i+1) h
      omega
    have hodd : ¬ p ∣ 2*(m+i)+1 := by
      intro hd
      have hm' : p ∣ 2*m := dvd_mul_of_dvd_right hm _
      have h : p ∣ 2*i+1 := (Nat.dvd_add_iff_right hm').mpr
        (by simpa only [Nat.mul_add,Nat.add_assoc] using hd)
      have := Nat.le_of_dvd (by omega : 0 < 2*i+1) h
      omega
    have htwo : ¬ p ∣ 2 := by
      intro ht
      have := Nat.le_of_dvd (by decide : 0 < 2) ht
      omega
    have hh : ¬ p ∣ 2*(2*(m+i)+1) := fun hd => (hp.dvd_mul.mp hd).elim htwo hodd
    have hrec := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_mul_centralBinom_succ (m+i))
    change ((m+i+1) * (m+i+1).centralBinom).factorization p =
      ((2*(2*(m+i)+1)) * (m+i).centralBinom).factorization p at hrec
    rw [Nat.factorization_mul (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by omega : 2*(2*(m+i)+1) ≠ 0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hh, Nat.zero_add, Nat.zero_add] at hrec
    exact (ih (by omega)).trans hrec.symm

/-- Conversely, the aligned endpoints imply arbitrarily long true A014847 runs.
Thus the unproved large-prime-run criterion is exact for the assigned event leaf. -/
theorem largePrimeRunsOfAligned (h : OMA.R_Erdos396_erdos_396_R4.H2) : H2 := by
  refine ⟨0,?_⟩
  intro L
  obtain ⟨n,hn,hsmall,hlarge⟩ := h (2*L+2)
  refine ⟨n-L,?_⟩
  intro j hj p hp _
  let i := L-(j+1)
  have hi : i ≤ L := by dsimp [i]; omega
  have he : n-L+j+1 = n-i := by dsimp [i]; omega
  rw [he]
  by_cases hb : p ≤ 2*L+3
  · apply small_primes_in_window n L p hp (by omega) _ i hi
    exact (pow_dvd_pow _ (by omega : 2*L+2 ≤ 2*L+2+1)).trans (hsmall p hp (by omega))
  · by_cases hd : p ∣ n-i
    · have heq := transport_eq hp hd i (by omega)
      rw [Nat.sub_add_cancel (by omega : i ≤ n)] at heq
      rw [heq]
      exact hlarge p hp (by omega) i (by omega)
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- Moving the common right endpoint less than p steps preserves the p-part
of the divisibility test originating at a multiple of p. -/
theorem transport {p m : ℕ} (hm : p ∣ m) :
    ∀ i : ℕ, i < p → m.centralBinom.factorization p ≤ (m+i).centralBinom.factorization p := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hn : ¬ p ∣ m+i+1 := by
      intro h
      have ht : p ∣ i+1 := (Nat.dvd_add_iff_right hm).mpr (by simpa [Nat.add_assoc] using h)
      exact (by omega : ¬ p ≤ i+1) (Nat.le_of_dvd (by omega) ht)
    have hv : (m+i).centralBinom ∣ (m+i+1) * (m+i+1).centralBinom := by
      rw [Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_left _ _
    have he := (Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero _) (mul_ne_zero
      (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _))).mpr hv p
    refine (ih (by omega)).trans ?_
    rw [Nat.factorization_mul (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, Nat.zero_add] at he
    simpa only [Nat.add_assoc] using he



theorem interval_extraction : H1 := by
  intro k
  let D := (k+1).factorial^(k+1)
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  refine ⟨D,hD,?_⟩
  intro a ha
  obtain ⟨n,hn,hu,hd⟩ := multiple_in_run a k D hD
  refine ⟨n,hn,hu,?_,?_⟩
  · intro p hp hpk
    exact (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) _).trans hd
  · intro p hp hpbig i hi
    by_cases hpm : p ∣ n-i
    · have hj : n-i-a-1 < k+D := by omega
      have hgood := ha (n-i-a-1) hj
      rw [show a+(n-i-a-1)+1 = n-i by omega] at hgood
      have hv := (Nat.factorization_le_iff_dvd (by omega : n-i≠0) (Nat.centralBinom_ne_zero _)).mpr hgood p
      have ht := transport hpm i (by omega)
      rw [Nat.sub_add_cancel (by omega : i ≤ n)] at ht
      exact hv.trans ht
    · simp [Nat.factorization_eq_zero_of_not_dvd hpm]

/-- Arbitrarily long consecutive runs of positive indices that divide their own
central binomial coefficient (OEIS A014847). -/
theorem selfDividingRunsOfLargePrimeRuns (h : H2) : (∀ L : ℕ, ∃ a : ℕ, ∀ j : ℕ, j<L → a+j+1 ∣ (a+j+1).centralBinom) := by
  intro L
  obtain ⟨n,hn,hh⟩ := restore_small_primes h L
  refine ⟨n-L,?_⟩
  intro j hj
  have he : n-L+j+1 = n-(L-(j+1)) := by omega
  rw [he]
  exact hh _ (by omega)

theorem largePrimeRunsOfSelfDividingRuns (h : (∀ L : ℕ, ∃ a : ℕ, ∀ j : ℕ, j<L → a+j+1 ∣ (a+j+1).centralBinom)) : H2 := by
  refine ⟨0,?_⟩
  intro L
  obtain ⟨a,ha⟩ := h L
  refine ⟨a,?_⟩
  intro j hj p _ _
  exact (Nat.factorization_le_iff_dvd (by omega : a+j+1 ≠ 0)
    (Nat.centralBinom_ne_zero _)).mpr (ha j hj) p

/-- The aligned endpoint condition from the merged R4 statement holds for every
window size precisely when A014847 contains arbitrarily long consecutive runs. -/
theorem aligned_iff_self_dividing_runs : OMA.R_Erdos396_erdos_396_R4.H2 ↔
    ∀ L : ℕ, ∃ a : ℕ, ∀ j : ℕ, j<L → a+j+1 ∣ (a+j+1).centralBinom :=
  ⟨fun h => selfDividingRunsOfLargePrimeRuns (largePrimeRunsOfAligned h),
   fun h => alignedOfHypotheses interval_extraction (largePrimeRunsOfSelfDividingRuns h)⟩

/-- The same criterion permits omitting all primes below any one fixed cutoff. -/
theorem aligned_iff_large_prime_runs : OMA.R_Erdos396_erdos_396_R4.H2 ↔
    ∃ B : ℕ, ∀ L : ℕ, ∃ a : ℕ, ∀ j : ℕ, j<L → ∀ p : ℕ, p.Prime → B<p →
      (a+j+1).factorization p ≤ (a+j+1).centralBinom.factorization p :=
  ⟨largePrimeRunsOfAligned, alignedOfHypotheses interval_extraction⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4.H2 := alignedOfHypotheses
end OMA.R_Erdos396_erdos_396_R4_H2_R3
