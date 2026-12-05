import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1
import Mathlib

/-!
The prime-factorial sieve of jiyongparkphysics and the smooth-neighbor approach
of DanielZagaynov identify a large prime divisor. Strip off the three largest
factorials, padding by ones when needed. Two multiplicative functions can rule
out the residual integer if they compare one way on each allowable factorial
and the opposite way on the residual integer. The second hypothesis only uses
ordinary integers, prime divisors and such multiplicative functions.

For example the functions can compare a power of an integer with a power of
its part supported on 2 and 3. Counting the factors of 2 and 3 turns such a
comparison into additional prime powers dividing the consecutive product.

The corrected table accompanying Luca and Najman's
[On the largest prime factor of x squared minus one](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf)
gives the short-prime step: among 100-smooth neighboring integers, the upper
neighbors passing the prime-factorial test are 2,3,4,9,16,25,81,225.
-/

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2

/-- The corrected smooth-neighbor table leaves a prime of size at least 101. -/
def H1 : Prop :=
  ∀ n : ℕ, 225 < n →
    (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p.factorial ∣ n*(n-1)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n*(n-1) ∧ 101 ≤ p

/-- Separate the residual integer after peeling the three largest factorials. -/
def H2 : Prop :=
  ∀ n a b c R : ℕ, 10000000 < n → 8192 ∣ n*(n-1) →
    101 ≤ a → a ≤ n-2 → 1 ≤ c → c ≤ b → b ≤ a →
    n*(n-1) = a.factorial * (b.factorial * (c.factorial * R)) →
    (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p ≤ a ∧ p.factorial ∣ n*(n-1)) →
    ∃ f g : ℕ →* ℕ, (∀ j : ℕ, 1 < j → j ≤ c → f j.factorial ≤ g j.factorial) ∧
      g R < f R

section Proof

lemma prime_bound {p a : ℕ} (hp : p.Prime) (l : List ℕ)
    (bound : ∀ j ∈ l, j ≤ a) (h : p ∣ (l.map Nat.factorial).prod) : p ≤ a := by
  induction l with
  | nil => exact False.elim (hp.not_dvd_one (by simpa using h))
  | cons j l ih =>
    change p ∣ j.factorial * (l.map Nat.factorial).prod at h
    rcases hp.dvd_mul.mp h with h | h
    · exact le_trans (hp.dvd_factorial.mp h) (bound j (by simp))
    · exact ih (fun k hk => bound k (by simp [hk])) h

lemma preserve_bound (f g : ℕ →* ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, f j.factorial ≤ g j.factorial) :
    f (l.map Nat.factorial).prod ≤ g (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    exact Nat.mul_le_mul (h j (by simp)) (ih (fun k hk => h k (by simp [hk])))

lemma split_tail (a : ℕ) (ha : 1 ≤ a) (l : List ℕ) (hs : l.Pairwise (· ≥ ·))
    (lo : ∀ j ∈ l, 1 < j) (hi : ∀ j ∈ l, j ≤ a) :
    ∃ (b c : ℕ) (t : List ℕ), 1 ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      (∀ j ∈ t, 1 < j ∧ j ≤ c) ∧
      (l.map Nat.factorial).prod = b.factorial * (c.factorial * (t.map Nat.factorial).prod) := by
  cases l with
  | nil => exact ⟨1, 1, [], le_rfl, le_rfl, ha, by simp, by simp⟩
  | cons b l =>
    have hb := hi b (by simp)
    cases l with
    | nil => exact ⟨b, 1, [], le_rfl, le_of_lt (lo b (by simp)), hb, by simp, by simp⟩
    | cons c t =>
      have hbc := (List.pairwise_cons.mp hs).1 c (by simp)
      have hct := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
      exact ⟨b, c, t, le_of_lt (lo c (by simp)), hbc, hb,
        fun j hj => ⟨lo j (by simp [hj]), hct j hj⟩, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1.H2 := by
  intro small large n l hn hd2 allFac hs lo hi he
  obtain ⟨p, hp, hpF, hp101⟩ := small n (by omega) allFac
  cases l with
  | nil => exact hp.not_dvd_one (by simpa [he] using hpF)
  | cons a l =>
    have ht := List.pairwise_cons.mp hs
    have bounds : ∀ j ∈ a :: l, j ≤ a := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      · exact ht.1 j hj
    have primeInfo (q : ℕ) (hq : q.Prime) (hqF : q ∣ n*(n-1)) :
        q ≤ a ∧ q.factorial ∣ n*(n-1) :=
      ⟨prime_bound hq (a :: l) bounds (he ▸ hqF), allFac q hq hqF⟩
    have ha := hp101.trans (primeInfo p hp hpF).1
    obtain ⟨b, c, t, hc, hcb, hba, htBound, hprod⟩ :=
      split_tail a (by omega) l ht.2 (fun j hj => lo j (by simp [hj])) ht.1
    let R := (t.map Nat.factorial).prod
    have eq : n*(n-1) = a.factorial * (b.factorial * (c.factorial * R)) := by
      change n*(n-1) = a.factorial * (l.map Nat.factorial).prod at he
      rw [he, hprod]
    obtain ⟨f, g, comparisons, reverse⟩ := large n a b c R hn hd2 ha (hi a (by simp))
      hc hcb hba eq primeInfo
    exact (not_lt_of_ge (preserve_bound f g t (fun j hj =>
      comparisons j (htBound j hj).1 (htBound j hj).2))) reverse

end Proof

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2
