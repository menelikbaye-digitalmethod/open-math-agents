import OMAStatements.S_oeis_a335431
import Mathlib

/-! Fixed points of the binary prime permutation. Every nonzero input reduces to
its odd part. On an all-ones binary word the permutation has an explicit prime
value. This leaves the prime and composite cases for odd words with a zero. -/

namespace OMA.R_oeis_a335431_R1

open OMA.S_oeis_a335431

/-- Prime fixed points with odd input are Mersenne primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → A332214 p = p → IsMersennePrime p

/-- An odd composite whose binary representation has a zero is never fixed. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
    (∀ e : ℕ, n ≠ 2^e - 1) → A332214 n ≠ n

theorem two_not_mersenne : ¬ IsMersennePrime 2 := by
  rintro ⟨_, e, h⟩
  rcases e with _ | e
  · norm_num at h
  rcases e with _ | e
  · norm_num at h
  rw [pow_succ, pow_succ] at h
  have hp : 0 < (2:ℕ)^e := by positivity
  omega

theorem perm_one : A332211 1 = 2 := by
  classical
  let P := fun p : ℕ => p.Prime ∧ ¬ IsMersennePrime p
  have ht : P 2 := ⟨Nat.prime_two, two_not_mersenne⟩
  have hcount : Nat.count P 2 = 0 := by
    rw [Nat.count_succ P 1, Nat.count_succ P 0]
    simp [P, Nat.not_prime_zero, Nat.not_prime_one]
  have hh := Nat.nth_count ht
  rw [hcount] at hh
  simpa [A332211, nonMersennePrime, P, Nat.not_prime_one] using hh

theorem perm_prime_or_zero (j : ℕ) : (A332211 j).Prime ∨ A332211 j = 0 := by
  unfold A332211
  split
  · exact Or.inl ‹_›
  · let P := fun p : ℕ => p.Prime ∧ ¬ IsMersennePrime p
    let k := ((Finset.Icc 1 (j-1)).filter (fun i => ¬ (2^i-1).Prime)).card
    have hm : Nat.nth P k ∈ Set.range (Nat.nth P) := ⟨k, rfl⟩
    have h := Nat.range_nth_subset hm
    rcases h with hz | hp
    · exact Or.inr hz
    · exact Or.inl hp.1

theorem rank_nth (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k+1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k+1
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k

theorem shift_prime {p : ℕ} (hp : p.Prime) :
    A003961 p = Nat.nth Nat.Prime (Nat.primeCounting p) := by
  rw [A003961, hp.factorization]
  simp [Finsupp.prod_single_index]

theorem relabel_prime {p : ℕ} (hp : p.Prime) :
    A332212 p = A332211 (Nat.primeCounting p) := by
  rw [A332212, hp.factorization]
  simp [Finsupp.prod_single_index]

theorem relabel_two : A332212 2 = 2 := by
  have hr := rank_nth 0
  rw [Nat.nth_prime_zero_eq_two] at hr
  rw [relabel_prime Nat.prime_two, hr]
  exact perm_one

theorem relabel_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A332212 (a*b) = A332212 a * A332212 b := by
  simp only [A332212, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem encode_double {n : ℕ} (hn : n ≠ 0) : A163511 (2*n) = 2 * A163511 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [show 2*(m+1) = 2*m+2 by omega, A163511]
  rw [if_pos (by omega), show (2*m+2)/2=m+1 by omega]

theorem encode_double_add_one {n : ℕ} (hn : n ≠ 0) :
    A163511 (2*n+1) = A003961 (A163511 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, A163511]
  rw [if_neg (by omega), show (2*m+1+2)/2=m+1 by omega]

theorem encode_ne_zero (n : ℕ) : A163511 n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [A163511]; decide
    rcases n with _ | n
    · rw [A163511]; decide
    rw [A163511]
    split
    · exact mul_ne_zero (by decide) (ih _ (by omega))
    · unfold A003961 Finsupp.prod
      exact (Finset.prod_pos fun i _ => pow_pos (Nat.prime_nth_prime _).pos _).ne'

theorem double_image {n : ℕ} (hn : n ≠ 0) : A332214 (2*n) = 2*A332214 n := by
  unfold A332214
  rw [encode_double hn, relabel_mul (by decide) (encode_ne_zero n), relabel_two]

theorem encode_ones (t : ℕ) :
    A163511 (2^(t+1)-1) = Nat.nth Nat.Prime t := by
  induction t with
  | zero => simpa [A163511] using Nat.nth_prime_zero_eq_two.symm
  | succ t ih =>
    have one : 1 < (2:ℕ)^(t+1) := one_lt_pow₀ (by decide) (by omega)
    have he : 2^(t+1+1)-1 = 2*(2^(t+1)-1)+1 := by rw [pow_succ]; omega
    rw [he, encode_double_add_one (by omega), ih, shift_prime (Nat.prime_nth_prime _), rank_nth]

theorem ones_image (t : ℕ) : A332214 (2^(t+1)-1) = A332211 (t+1) := by
  rw [A332214, encode_ones, relabel_prime (Nat.prime_nth_prime _), rank_nth]

theorem mersenne_fixed {q : ℕ} (hq : IsMersennePrime q) : A332214 q = q := by
  obtain ⟨hp,e,rfl⟩ := hq
  cases e with
  | zero => norm_num at hp
  | succ t => rw [ones_image, A332211, if_pos hp]

theorem family_fixed {q : ℕ} (hq : IsMersennePrime q) (k : ℕ) :
    A332214 (q*2^k) = q*2^k := by
  induction k with
  | zero => simpa using mersenne_fixed hq
  | succ k ih =>
    have hm : q*2^(k+1) = 2*(q*2^k) := by ring
    rw [hm, double_image (mul_ne_zero hq.1.ne_zero (pow_ne_zero _ (by decide))), ih]

theorem ones_fixed_prime {n e : ℕ} (hn : 1 < n) (he : n = 2^e-1)
    (hf : A332214 n = n) : n.Prime := by
  cases e with
  | zero => simp at he; omega
  | succ t =>
    rw [he, ones_image] at hf
    obtain hp | hz := perm_prime_or_zero (t+1)
    · simpa only [he, ← hf] using hp
    · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335431.main := by
  intro hprime hcomp n
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro fixed
      by_cases hn : n ≤ 1
      · interval_cases n
        · simp [A332214, A163511, A332212] at fixed
        · have hf : A332214 1 = 2 := by simpa [A332214, A163511] using relabel_two
          omega
      by_cases he : n % 2 = 0
      · have nsplit : n = 2*(n/2) := by omega
        have hsub : A332214 (n/2) = n/2 := by
          have hmul := double_image (n := n/2) (by omega)
          rw [← nsplit, fixed] at hmul
          omega
        obtain ⟨q,k,hq,hk⟩ := ih (n/2) (by omega) hsub
        exact ⟨q,k+1,hq,by calc
          n = 2*(n/2) := nsplit
          _ = 2*(q*2^k) := by rw [hk]
          _ = q*2^(k+1) := by ring⟩
      · have odd : Odd n := Nat.odd_iff.mpr (by omega)
        by_cases hp : n.Prime
        · exact ⟨n,0,hprime n hp odd fixed, by simp⟩
        · exfalso
          apply hcomp n odd (by omega) hp _ fixed
          intro e heq
          exact hp (ones_fixed_prime (by omega) heq fixed)
  · rintro ⟨q,k,hq,rfl⟩
    exact family_fixed hq k

end OMA.R_oeis_a335431_R1
