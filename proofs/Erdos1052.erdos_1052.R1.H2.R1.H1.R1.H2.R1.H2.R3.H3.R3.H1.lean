import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R3
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R3.H1:
Glues the merged sibling reduction R1 (@ChristFollower873461) and its merged proofs
R1.H1 (@vinnividivicci, @kaleidoKurt) and R1.H2 (VestigeClub) to prove R3.H1.
-/

section GlueR1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3
-- Credit: @ChristFollower873461
-- uses note #247298

namespace OMA.Glue_R3H3R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (setup hK5 kill_sq mod_of_dvd_odd)

/-- Exclude the four-divisible exponent class and the five-divisible residue class. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    (padicValNat 2 n % 4 = 0 ∨ padicValNat 2 n % 20 = 10) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    False

/-- Bound the valuation of primes at least 53 in the remaining 2 mod 4 exponent class. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 53 ≤ q → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → ¬ 5 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (padicValNat 2 n).factorization q ≤ K

lemma seed_dvd_of_odd_dvd {m t : ℕ} (hm4 : m % 4 = 2) (ht : t % 2 = 1) (hd : t ∣ m) :
    1 + 2 ^ (2 * t) ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨a, rfl⟩ : Odd t := Nat.odd_iff.mpr ht
  rcases Nat.even_or_odd' k with ⟨u, rfl | rfl⟩
  · rcases Nat.even_or_odd' u with ⟨v, rfl | rfl⟩
    · exfalso
      have h4 : (2 * a + 1) * (2 * (2 * v)) = 4 * ((2 * a + 1) * v) := by ring
      omega
    · have hodd : Odd (2 * v + 1) := ⟨v, rfl⟩
      have hh := hodd.nat_add_dvd_pow_add_pow (2 ^ (2 * (2 * a + 1))) 1
      rw [one_pow, ← pow_mul,
        show 2 * (2 * a + 1) * (2 * v + 1) = (2 * a + 1) * (2 * (2 * v + 1)) from by ring] at hh
      simpa [Nat.add_comm] using hh
  · exfalso
    have h2 : (2 * a + 1) * (2 * u + 1) = 2 * (2 * a * u + a + u) + 1 := by ring
    omega

lemma sq_seed_kill {m t p c : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (ht : t % 2 = 1) (hd : t ∣ m)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hdiv : p ∣ 1 + 2 ^ (2 * t))
    (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hcsq : c * c ∣ p + 1) : False := by
  obtain ⟨_, S2, _, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hseed := hdiv.trans (seed_dvd_of_odd_dvd hm4 ht hd)
  have gp : p ∈ P := S2 p hp hp2 (by simp [hp5]) hseed
  refine kill_sq hP E (one_dvd _) (F := {p}) (by simp [gp]) hc hc2 hc5 ?_
  rw [Finset.prod_singleton]
  exact hcsq.mul_left _

lemma two_seed_three_kill {m t p1 p2 : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (ht : t % 2 = 1) (hd : t ∣ m)
    (hp1 : p1.Prime) (hp1_2 : p1 ≠ 2) (hp1_5 : p1 ≠ 5) (hd1 : p1 ∣ 1 + 2 ^ (2 * t))
    (hp2 : p2.Prime) (hp2_2 : p2 ≠ 2) (hp2_5 : p2 ≠ 5) (hd2 : p2 ∣ 1 + 2 ^ (2 * t))
    (hne : p1 ≠ p2) (h3_1 : 3 ∣ p1 + 1) (h3_2 : 3 ∣ p2 + 1) : False := by
  obtain ⟨_, S2, _, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hD := seed_dvd_of_odd_dvd hm4 ht hd
  have g1 : p1 ∈ P := S2 p1 hp1 hp1_2 (by simp [hp1_5]) (hd1.trans hD)
  have g2 : p2 ∈ P := S2 p2 hp2 hp2_2 (by simp [hp2_5]) (hd2.trans hD)
  refine kill_sq hP E (one_dvd _) (F := {p1, p2})
    (by simp [Finset.insert_subset_iff, g1, g2]) Nat.prime_three (by decide) (by decide) ?_
  rw [Finset.prod_pair hne]
  exact (mul_dvd_mul h3_1 h3_2).mul_left _

lemma not_dvd_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) : ¬ 7 ∣ m := fun hd =>
  two_seed_three_kill hP E hm4 (by decide) hd
    (p1 := 29) (by norm_num) (by decide) (by decide) (by norm_num)
    (p2 := 113) (by norm_num) (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide)

lemma not_dvd_27 {m : ℕ} {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) : ¬ 27 ∣ m := by
  intro hd
  obtain ⟨S1, S2, _, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hD := seed_dvd_of_odd_dvd hm4 (by decide : 27 % 2 = 1) hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by decide) (by simp)
    ((by norm_num : 13 ∣ 1 + 2 ^ 54).trans hD)
  have g279073 : 279073 ∈ P := S2 279073 (by norm_num) (by decide) (by simp)
    ((by norm_num : 279073 ∣ 1 + 2 ^ 54).trans hD)
  have g139537 : 139537 ∈ P := S1 139537 (by norm_num) (by decide) (by simp)
    279073 g279073 (by norm_num)
  refine kill_sq hP E (one_dvd _) (F := {13, 139537})
    (by simp [Finset.insert_subset_iff, g13, g139537]) (c := 7) (by norm_num) (by decide) (by decide) ?_
  rw [Finset.prod_pair (by decide)]
  norm_num

lemma not_dvd_19 {m : ℕ} {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) : ¬ 19 ∣ m := by
  intro hd
  obtain ⟨_, S2, _, _, _, _, _, _⟩ := facts hP (hK5 4) E
  have hD := seed_dvd_of_odd_dvd hm4 (by decide : 19 % 2 = 1) hd
  have h229 : 229 ∣ 2 ^ m + 1 := (by norm_num : 229 ∣ 1 + 2 ^ 38).trans hD
  have g457 : 457 ∈ P := S2 457 (by norm_num) (by decide) (by simp)
    ((by norm_num : 457 ∣ 1 + 2 ^ 38).trans hD)
  refine kill_sq hP E h229 (F := {457}) (by simp [g457]) (c := 229) (by norm_num) (by decide) (by decide) ?_
  rw [Finset.prod_singleton]
  norm_num

lemma bound_of_not_pow_dvd {m q K : ℕ} (hm0 : m ≠ 0) (hq : q.Prime) (h : ¬ q ^ (K + 1) ∣ m) :
    m.factorization q ≤ K := by
  by_contra! hgt
  exact h ((hq.pow_dvd_iff_le_factorization hm0).mpr hgt)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 q
  by_cases hqp : q.Prime
  · by_cases hq53 : 53 ≤ q
    · obtain ⟨K, hK⟩ := h2 q hqp hq53
      refine ⟨K, fun n hn hs he hev h128 hr => ?_⟩
      have hm0 : padicValNat 2 n ≠ 0 := by omega
      have hm2 : padicValNat 2 n % 2 = 0 := Nat.even_iff.mp hev
      have hm4 : padicValNat 2 n % 4 = 2 := by
        by_contra hne
        exact h1 n hn hs he (Or.inl (by omega)) h128 hr
      have hn5 : ¬ 5 ∣ padicValNat 2 n := by
        intro hd5
        obtain ⟨k, hk⟩ := hd5
        have h10 : padicValNat 2 n % 20 = 10 := by omega
        exact h1 n hn hs he (Or.inr h10) h128 hr
      obtain ⟨hP, _, E⟩ := setup hn hs
      rw [he] at E
      have hn7 : ¬ 7 ∣ padicValNat 2 n := not_dvd_7 hP E hm4
      exact hK n hn hs he hm4 hn5 hn7 h128 hr
    · refine ⟨2, fun n hn hs he hev h128 hr => ?_⟩
      have hm0 : padicValNat 2 n ≠ 0 := by omega
      have hm2 : padicValNat 2 n % 2 = 0 := Nat.even_iff.mp hev
      have hm4 : padicValNat 2 n % 4 = 2 := by
        by_contra hne
        exact h1 n hn hs he (Or.inl (by omega)) h128 hr
      have hn5 : ¬ 5 ∣ padicValNat 2 n := by
        intro hd5
        obtain ⟨k, hk⟩ := hd5
        exact h1 n hn hs he (Or.inr (by omega)) h128 hr
      obtain ⟨hP, _, E⟩ := setup hn hs
      rw [he] at E
      have hq52 : q ≤ 52 := by omega
      have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨
          q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := by
        interval_cases q <;> first | omega | (exfalso; revert hqp; decide)
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 1) ?_).trans (by decide)
        intro hd4; change 4 ∣ padicValNat 2 n at hd4; omega
      · exact bound_of_not_pow_dvd hm0 hqp (K := 2) (not_dvd_27 hP E hm4)
      · exact (bound_of_not_pow_dvd hm0 hqp (K := 0) (by simpa using hn5)).trans (by decide)
      · exact (bound_of_not_pow_dvd hm0 hqp (K := 0) (by simpa using not_dvd_7 hP E hm4)).trans (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 1) (fun hd => ?_)).trans (by decide)
        exact sq_seed_kill hP E hm4 (t := 121) (by decide) hd (p := 91961) (by norm_num) (by decide)
          (by decide) (by norm_num) Nat.prime_three (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact sq_seed_kill hP E hm4 (t := 13) (by decide) (by simpa using hd) (p := 53) (by norm_num) (by decide)
          (by decide) (by norm_num) Nat.prime_three (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact sq_seed_kill hP E hm4 (t := 17) (by decide) (by simpa using hd) (p := 953) (by norm_num) (by decide)
          (by decide) (by norm_num) Nat.prime_three (by decide) (by decide) (by decide)
      · exact (bound_of_not_pow_dvd hm0 hqp (K := 0) (by simpa using not_dvd_19 hP E hm4)).trans (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact sq_seed_kill hP E hm4 (t := 23) (by decide) (by simpa using hd) (p := 1013) (by norm_num) (by decide)
          (by decide) (by norm_num) (c := 13) (by norm_num) (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 1) (fun hd => ?_)).trans (by decide)
        have h1682 : 366677 ∣ 1 + 2 ^ (2 * 841) := by
          apply Nat.dvd_of_mod_eq_zero
          have h29 : 2 ^ 29 % 366677 = 55784 := by norm_num
          have h841 : (2 ^ 29) ^ 29 % 366677 = 163510 := by
            rw [Nat.pow_mod, h29, show 29 = 15 + 14 from rfl, pow_add, Nat.mul_mod]
            norm_num
          rw [show 2 * 841 = 29 * 29 * 2 from rfl, pow_mul, pow_mul, Nat.add_mod, Nat.pow_mod, h841]
        exact sq_seed_kill hP E hm4 (t := 841) (by decide) hd (p := 366677) (by norm_num) (by decide)
          (by decide) h1682 Nat.prime_three (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact two_seed_three_kill hP E hm4 (t := 31) (by decide) (by simpa using hd)
          (p1 := 8681) (by norm_num) (by decide) (by decide) (by norm_num)
          (p2 := 384773) (by norm_num) (by decide) (by decide) (by norm_num)
          (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact sq_seed_kill hP E hm4 (t := 37) (by decide) (by simpa using hd) (p := 593) (by norm_num) (by decide)
          (by decide) (by norm_num) Nat.prime_three (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact sq_seed_kill hP E hm4 (t := 41) (by decide) (by simpa using hd) (p := 10169) (by norm_num) (by decide)
          (by decide) (by norm_num) Nat.prime_three (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact two_seed_three_kill hP E hm4 (t := 43) (by decide) (by simpa using hd)
          (p1 := 173) (by norm_num) (by decide) (by decide) (by norm_num)
          (p2 := 500177) (by norm_num) (by decide) (by decide) (by norm_num)
          (by decide) (by decide) (by decide)
      · refine (bound_of_not_pow_dvd hm0 hqp (K := 0) (fun hd => ?_)).trans (by decide)
        exact sq_seed_kill hP E hm4 (t := 47) (by decide) (by simpa using hd) (p := 3761) (by norm_num) (by decide)
          (by decide) (by norm_num) Nat.prime_three (by decide) (by decide) (by decide)
  · exact ⟨0, fun n _ _ _ _ _ _ => by rw [Nat.factorization_eq_zero_of_not_prime _ hqp]⟩

end OMA.Glue_R3H3R1
end GlueR1

section GlueH1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R1.H1
-- Credit: @vinnividivicci

/-!
# Step R3.H3.R1.H1: Exclude `a % 4 = 0` and `a % 20 = 10` for `z = 5, e = 4, a ≥ 128`

We prove `OMA.Glue_R3H3R1.H1` by showing that neither
`padicValNat 2 n % 4 = 0` nor `padicValNat 2 n % 20 = 10` can occur when `n` is a unitary perfect
number with `z = 5, e = 4`, `128 ≤ padicValNat 2 n`, and all small 2-adic classes ruled out.

- In the `a % 20 = 10` branch, `1025 = 25 * 41 ∣ 2^a + 1`, so `41 ∈ P` is closed (`¬ 41 ∣ p + 1`
  for all `p ∈ P`), supplies `3` and `7`, and leaves 5-adic budget `b = 1` outside `{3, 7, 41, 79,
  157, 313}`. A single preorder certificate node (`hi = 13`, zero children) closes the branch.
- In the `a % 4 = 0` branch, writing `a = 2^t * u` with `u` odd and `t ≥ 20` (from the excluded
  2-adic classes), the Fermat number `2^(2^t) + 1 ≡ 2 (mod 3)` has a prime divisor `q ≡ 2 (mod 3)`
  dividing `2^a + 1` with `q ≥ 2^(t+2) + 1 ≥ 4194305`. Since `q ∣ 2^a + 1`, `q` is closed and
  supplies `3`, leaving all remaining primes in `T = (P \ {3, 79, 157, 313}).erase q` congruent to
  `1 (mod 3)` with 5-adic budget `b = 3`. A 71-node preorder certificate (`max_hi = 1675`) closes
  this branch completely.

The preorder certificate checker (exact Mersenne tail up to `2^62 - 1` and per-slot upper bounds)
follows the framework of `@kaleidoKurt` in `R2.H2.R1.H2`, adapted here with tail-recursive subset
products and `p % 3 = 1` filtering.
-/

namespace OMA.P_Erdos1052_R3H3R1H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B
    two_pow_of_no_odd_prime exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK54 setup)

-- Section 1. Computable candidate generation and trial-division rejection.

def productsAux (H : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | c :: cs, acc =>
    if H < c then productsAux H cs acc
    else productsAux H cs (acc.flatMap (fun d => if c * d ≤ H then [d, c * d] else [d]))

def products (H : Nat) (slots : List Nat) : List Nat := productsAux H slots [1]

theorem productsAux_complete (H : Nat) (slots acc : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (a : Nat) (ha0 : 0 < a) (ha : a ∈ acc)
    (hH : a * (slots.filter f).prod ≤ H) :
    a * (slots.filter f).prod ∈ productsAux H slots acc := by
  induction slots generalizing acc a with
  | nil => simpa [productsAux] using ha
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    unfold productsAux
    by_cases hf : f c = true
    · have hfil : (c :: cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfil, List.prod_cons] at hH ⊢
      have hprod_pos : 0 < (cs.filter f).prod :=
        List.prod_pos fun d hd => hcs d (List.mem_filter.mp hd).1
      have hca : c * a ≤ H := by nlinarith
      have hnotlt : ¬ H < c := by nlinarith
      rw [if_neg hnotlt]
      have hmem : c * a ∈ acc.flatMap (fun d => if c * d ≤ H then [d, c * d] else [d]) := by
        rw [List.mem_flatMap]
        exact ⟨a, ha, by simp [hca]⟩
      have hmul : c * a * (cs.filter f).prod = a * (c * (cs.filter f).prod) := by ring
      rw [← hmul]
      exact ih _ hcs (c * a) (Nat.mul_pos hc ha0) hmem (hmul.symm ▸ hH)
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have hfil : (c :: cs).filter f = cs.filter f := by simp [hf']
      rw [hfil] at hH ⊢
      split_ifs with hlt
      · exact ih acc hcs a ha0 ha hH
      · have hmem : a ∈ acc.flatMap (fun d => if c * d ≤ H then [d, c * d] else [d]) := by
          rw [List.mem_flatMap]
          exact ⟨a, ha, by split_ifs <;> simp⟩
        exact ih _ hcs a ha0 hmem hH

theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  simpa [products] using productsAux_complete H slots [1] f hp 1 Nat.one_pos (by simp) (by simpa using hH)

def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, z => if z ≤ H then z :: doubles H fuel (2 * z) else []

theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel) (hH : z * 2 ^ k ≤ H) :
    z * 2 ^ k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z * 1 := by simp
      _ ≤ z * 2 ^ k := Nat.mul_le_mul_left _ (Nat.one_le_pow k 2 (by omega))
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z * 2 ^ (k + 1) = (2 * z) * 2 ^ k := by rw [pow_succ]; ring
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2 * z) k (by omega) hH)

def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi + 1) slots).flatMap fun d =>
    (List.range (b + 1)).flatMap fun j =>
      doubles (hi + 1) K (2 * (5 ^ j * d))

def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z - 1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))

theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p + 1 = 2 ^ k * 5 ^ j * (slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi + 1 := by
    have hpow : 1 ≤ 2 ^ k * 5 ^ j := Nat.mul_pos (by positivity) (by positivity)
    calc d = 1 * d := by simp
      _ ≤ (2 ^ k * 5 ^ j) * d := Nat.mul_le_mul_right _ hpow
      _ = p + 1 := hform.symm
      _ ≤ hi + 1 := by omega
  have hdm : d ∈ products (hi + 1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r, hr⟩ : ∃ r : Nat, k = r + 1 := ⟨k - 1, by omega⟩
  have hshift : p + 1 = (2 * (5 ^ j * d)) * 2 ^ r := by
    rw [hform, hr, pow_succ]; ring
  have hm : p + 1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d, hdm, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p + 1, hm, by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo, hhi⟩⟩

private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih => exact Nat.mul_pos (hp c (by simp)).pos (ih fun d hd => hp d (by simp [hd]))

private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q = c
    · subst q; simp [hnot]
    · simp [he, Ne.symm he]

private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2 ^ k * 5 ^ j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 5 then j else 0) + (if q ∈ l then 1 else 0) := by
  have h2 : (2 : Nat) ^ k ≠ 0 := by positivity
  have h5 : (5 : Nat) ^ j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h5) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h5, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_five.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq5 : q = 5 <;> simp_all [eq_comm]

theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hdvd : n ∣ 2 ^ K * 5 ^ b * slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2 ^ k * 5 ^ j * (slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 5
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2 ^ K * 5 ^ b * slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q = 2 then K else 0) + (if q = 5 then b else 0) +
        (if q ∈ slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h5 : 5 ∉ slots := fun hc => by have := (hp 5 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC5 : 5 ∉ C := fun hc => h5 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k, h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j, h5] using hbound 5 Nat.prime_five
  refine ⟨k, j, hk, hkK, hjb, ?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q = 2
  · subst q; simp [k, hC2]
  · by_cases hq5 : q = 5
    · subst q; simp [j, hC5]
    · simp only [if_neg hq2, if_neg hq5, zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2, if_neg hq5, zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem, decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot, Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot, Nat.factorization_eq_zero_of_not_prime _ hq]

theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p + 1 ∣ 2 ^ K * 5 ^ b * slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨k, j, hk, hkK, hj, hf⟩ :=
    divisor_form (by omega : p + 1 ≠ 0) (Nat.dvd_of_mod_eq_zero (by omega)) hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p + 1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf

def divisorReject (p a : Nat) : Bool := decide (1 < a ∧ a < p ∧ p % a = 0)

theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha, hap, hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega

def trialBases : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p

theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false =>
    have h := (List.all_eq_true.mp hcheck) p hp
    simpa [hskip, hb] using h
  | true => exact False.elim (hr p hb hpr)

-- Section 2. Exact rational weights, Mersenne tail, and state transitions.

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr

def Frac.mul (a b : Frac) : Frac := ⟨a.n * b.n, a.d * b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n ^ k, a.d ^ k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ) / a.d

def aWeight (p : Nat) : Frac := ⟨p + 1, p⟩
def bWeight (p : Nat) : Frac := ⟨p + 1, p - 1⟩

structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d

def ltL (cfg : Cfg) (a : Frac) : Bool := decide (a.n * cfg.lower.d < cfg.lower.n * a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool := decide (a.n * cfg.upper.d < cfg.upper.n * a.d)

structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr

structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat :=
  [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233,
   3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31,
   3, 7, 3, 179951, 3, 0]

def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0

def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k || divisorReject (2 ^ k - 1) (mDiv k)

private theorem mCheck_all : (List.range 62).all mCheck = true := by decide

private theorem mExp_allowed {q k : Nat} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (h62 : k < 62) :
    k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2 ^ k - 1 = q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (divisorReject_sound h hq)

private theorem mValues_map : mExponents.map (fun k => 2 ^ k - 1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h <;> omega

private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hsmall : q < 2 ^ 62 - 1) :
    q ∈ mValues := by
  have hk62 : k < 62 := by
    by_contra! hn
    have hp : 2 ^ 62 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k, mExp_allowed hq hk hk62, by omega⟩

def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x < p then bWeight p else ⟨1, 1⟩))
    ⟨2 ^ 60, 2 ^ 60 - 1⟩

def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x + 1) (2 * c - 1))))
    ((s.w.mul (mt x)).mul ((bWeight (x + 1)).pow s.b))

def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b - e.j, s.w.mul (aWeight e.p)⟩

def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  candidates cfg.K s.b lo hi s.slots

def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || p % 3 != 1 || !(ltU cfg (s.w.mul (aWeight p)))

def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p + 1 = 2 ^ e.k * 5 ^ e.j * e.consumed.prod)

def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi + 1 ≤ 2 ^ cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  cover (cand cfg s lo hi) (skip cfg s) trialReject (es.map Edge.p) &&
  es.all (shape s)

structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 7 ≤ q ∧ (q ≤ s.last ∨ q ∈ cfg.fixed)
  future_prime : ∀ p ∈ T, p.Prime ∧ 7 ≤ p ∧ s.last < p
  future_mod3 : ∀ p ∈ T, p % 3 = 1
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p + 1 → c ∣ p' + 1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 → ¬ c * c ∣ p + 1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 5 ^ (s.b + 1) ∣ ∏ p ∈ T, (p + 1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1 + 1 / (p : ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1 + 1 / (p : ℚ)) < cfg.upper.val

def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T

-- Section 3. Soundness of the sharp bound and branch rule.

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem aw_ge (p : Nat) : 1 ≤ AW p := le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by linarith [aw_ge p]
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p := (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by linarith [bw_ge hp]

private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]

private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) : 0 < a.val :=
  div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)

private theorem ltL_iff {cfg : Cfg} {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0 : ℚ) < a.d := by exact_mod_cast hd
  have hL : (0 : ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL, decide_eq_true_eq]
  change (a.n * cfg.lower.d < cfg.lower.n * a.d) ↔
    (a.n : ℚ) / a.d < (cfg.lower.n : ℚ) / cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h

private theorem ltU_iff {cfg : Cfg} {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0 : ℚ) < a.d := by exact_mod_cast hd
  have hU : (0 : ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU, decide_eq_true_eq]
  change (a.n * cfg.upper.d < cfg.upper.n * a.d) ↔
    (a.n : ℚ) / a.d < (cfg.upper.n : ℚ) / cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.mul_pos ha (hf p (by simp))) (fun q hq => hf q (by simp [hq]))

private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p - 1; omega
    · decide

private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) : 0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x + 1 - 1) ^ s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p _
    change 0 < max (x + 1) (2 * p - 1) - 1
    have := le_max_left (x + 1) (2 * p - 1)
    omega

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1

private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl

private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) * ((2 ^ 60 : ℚ) / (2 ^ 60 - 1)) := by
  unfold mt
  rw [fold_val, List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x < p then bWeight p else ⟨1, 1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x < p
    · simp only [MB, if_pos hxp]; exact val_b (mValues_ge p hp)
    · simp [MB, hxp, Frac.val]
  rw [hm]
  change ((2 ^ 60 : Nat) : ℚ) / (((2 ^ 60 : Nat) - 1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num; ring

theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p + 1 = 2 ^ k)
    (hx : ∀ p ∈ R, x < p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p < 2 ^ 62 - 1)
  let Q := R.filter (fun p => ¬ p < 2 ^ 62 - 1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k, hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl fun p hps => (if_pos (hx p (hS hps))).symm
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2 ^ 60 : ℚ) / (2 ^ 60 - 1) := by
    have ht := tail_bound Q.card Q (2 ^ 62 - 1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k, hk⟩ := hm p (hQ hpq)
        obtain ⟨k', hk'⟩ := hm p' (hQ hpq')
        have hkk : k < k' := by
          by_contra! hn
          have hh : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p < 2 ^ 62 - 1) BW).symm
  rw [hsplit, mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le)
    (Finset.prod_nonneg fun p hpm => le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))

private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x + 1) ^ s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x + 1) (2 * c - 1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega), List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x + 1) (2 * p - 1))).val) =
      s.slots.map (fun p => BW (max (x + 1) (2 * p - 1))) :=
    List.map_congr_left fun p _ => val_b (by have := le_max_left (x + 1) (2 * p - 1); omega)
  rw [hmap]

private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p :=
  Finset.one_le_prod fun p _ => aw_ge p

private theorem budget_sum {cfg : Cfg} {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p + 1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega

private theorem budget_card {cfg : Cfg} {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h5 : ∀ p ∈ R, 5 ∣ p + 1) : R.card ≤ s.b := by
  calc R.card = ∑ _p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p + 1).factorization 5 :=
      Finset.sum_le_sum fun p hp => Nat.prime_five.factorization_pos_of_dvd (by omega) (h5 p hp)
    _ ≤ ∑ p ∈ T, (p + 1).factorization 5 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => Nat.zero_le _
    _ ≤ s.b := budget_sum h

private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

theorem sharp_sound {cfg : Cfg} {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 7 ≤ p := fun p hp => by
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1, h'.2.1⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr fun p hp hpt => by
    rcases (h.slots_prime p (List.mem_toFinset.mp hp)).2.2 with hm | hm
    · exact (not_lt_of_ge (hm.trans hx)) (hTx p hpt)
    · exact h.excluded p hpt hm
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x + 1) (2 * p - 1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 7 ≤ p := fun p hp => by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := fun p hp hne => by
    obtain ⟨hpr, h2, h5⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h5) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := fun p hp => by
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x + 1) (2 * p - 1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x + 1) (2 * p - 1)) (by have := le_max_left (x + 1) (2 * p - 1); omega)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β, ho, AW, BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := fun ho => hone (by simpa [f, ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f, ho, he] using hfp)
      obtain ⟨hc, hc2, _⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := fun ho => hone (by simpa [f, ho] using hfp)
      have ho' : p' ∉ O := fun ho' => by
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f, ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f, ho, hh] using hfp)
      obtain ⟨hc, hc2, hc5⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f, ho, ho'] using he
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc5) (hg p).1 (by rw [he']; exact (hg p').1))
    hβ
    (fun p hp hfp => by
      have ho : p ∉ O := fun ho => hone (by simpa [f, ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f, ho, hh] using hfp)
      obtain ⟨hc, hc2, _⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x + 1) (2 * g p - 1)) from if_pos hco]
        have hmax : max (x + 1) (2 * g p - 1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x + 1) (2 * g p - 1); omega) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht, ?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho), by simpa [f, ho] using hone⟩
      · obtain ⟨ht, hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht), by rw [hf p ht, hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr)
  have hBO : (∏ p ∈ O, β p) = (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x + 1) (2 * p - 1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => if_pos hp
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p :=
    Finset.prod_congr rfl fun p hp => if_neg (hnot p (hR hp))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO, hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos fun p _ => aw_pos p
  have hTbound : (∏ p ∈ T, AW p) ≤ (∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R5 := R.filter (fun p => 5 ∣ p + 1)
  let RM := R.filter (fun p => ¬ 5 ∣ p + 1)
  have hR5 : R5 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb5 : (∏ p ∈ R5, BW p) ≤ BW (x + 1) ^ s.b := by
    have hcard := budget_card h hR5 fun p hp => (Finset.mem_filter.mp hp).2
    refine le_trans ?_ (pow_le_pow_right₀ (bw_ge (by omega)) hcard)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (bw_pos (by have := hTx p (hR5 hp); omega)).le)
      (fun p hp => B_anti (by omega) (by have := hTx p (hR5 hp); omega))
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p + 1 = 2 ^ k := fun p hp => by
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h5 := (Finset.mem_filter.mp hp).2
      refine two_pow_of_no_odd_prime fun c hc hc2 hd => ?_
      have h' := (hg p).2.1 hg1 c hc hc2 hd
      have : c = 5 := by simpa using h'
      exact h5 (this ▸ hd)
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ R5, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 5 ∣ p + 1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x + 1) ^ s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb5 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x + 1) (2 * p - 1)) :=
    Finset.prod_nonneg fun p _ => (bw_pos (by have := le_max_left (x + 1) (2 * p - 1); omega)).le
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring

private theorem least_children {cfg : Cfg} {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hd : c ∣ p + 1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc5 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)

private theorem least_dvd {cfg : Cfg} {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p + 1 ≤ 2 ^ cfg.K) :
    p + 1 ∣ 2 ^ cfg.K * 5 ^ s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2 ^ cfg.K * 5 ^ s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p + 1 ≠ 0) h0).mp
  intro q hq
  rw [form_factorization s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2 : Nat) ≠ 5 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq5 : q = 5
    · subst q
      have hbound : (p + 1).factorization 5 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p + 1).factorization 5)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (5 : Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq5, zero_add]
      by_cases hd : q ∣ p + 1
      · have hm := least_children h hp hmin hq hq2 hq5 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq5
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _

private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p + 1 = 2 ^ e.k * 5 ^ e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hs
  rcases hs with ⟨hk, hj, hn, hsub, he⟩
  exact ⟨hk, hj, hn, fun c hc => by simpa using hsub c hc, he⟩

private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔ (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next, List.mem_filter]

private theorem advance {cfg : Cfg} {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk, hj, hn, hsub, he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 7 ≤ c ∧ (c ≤ s.last ∨ c ∈ cfg.fixed) :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p + 1).factorization 5 = e.j := by
    rw [he, form_factorization e.consumed hn (fun c hc => (hcons c hc).1)]
    have h5 : 5 ∉ e.consumed := fun hc => by have := (hcons 5 hc).2.1; omega
    simp [h5]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p + 1 := fun c hc => by
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc5 : c ≠ 5 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_factorization e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2, hc5, hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := fun hm => by
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      rcases (h.slots_prime e.p ho).2.2 with hle | hm
      · omega
      · exact h.excluded e.p hp hm
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl, by simp, fun a ha b hb hab => ?_⟩
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 7 ≤ r ∧ e.p < r := fun r hr => by
    obtain ⟨hne, hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1, hr'.2.1, lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) = s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_, hnewnodup, ?_, hnextprime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 3 ≤ e.p; omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho, _⟩ | rfl
    · obtain ⟨hpr, h7, hle⟩ := h.slots_prime c ho
      exact ⟨hpr, h7, hle.imp_left fun hl => by change c ≤ e.p; omega⟩
    · exact ⟨hpp.1, hpp.2.1, Or.inl le_rfl⟩
  · intro r hr
    exact h.future_mod3 r (Finset.mem_of_mem_erase hr)
  · intro r hr c hc hc2 hc5 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc5 hd) with ho | ht
    · apply Finset.mem_union.mpr; left
      apply List.mem_toFinset.mpr; apply next_slots_mem.mpr; left
      refine ⟨List.mem_toFinset.mp ho, fun hccons => ?_⟩
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc5 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr; left
        apply List.mem_toFinset.mpr; apply next_slots_mem.mpr; right; rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp, ht⟩))
  · intro r hr r' hr' c hc hc2 hc5 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc5 hd hd'
  · intro r hr c hc hc2 hc5
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc5
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => by omega
    change 5 ^ (s.b - e.j + 1) ∣ ∏ r ∈ T.erase e.p, (r + 1) at hbad
    have hf := (Nat.prime_five.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r + 1).factorization 5) hp, hjexact] at hall
    omega
  · change 0 < s.w.n * (e.p + 1) ∧ 0 < s.w.d * e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega), Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]; exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]; exact h.weight_hi

theorem branch_sound {cfg : Cfg} {s : St} {lo hi : Nat} {es : List Edge}
    (hck : checkBranch cfg s lo hi es = true) (hclosed : ∀ e ∈ es, ¬ Viable cfg (next s e)) :
    ¬ Viable cfg s := by
  classical
  intro ⟨T, h⟩
  simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
  rcases hck with ⟨hx, hd, hn, hlo, hhi, hhiK, hw, hloCheck, hhiCheck, hcand, hshape⟩
  have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
  have hT : T.Nonempty := by
    by_contra hne
    have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hWL := h.weight_lo
    rw [hzero, Finset.prod_empty, mul_one] at hWL
    exact (not_lt_of_ge hWL) hwlt
  let p := T.min' hT
  have hp : p ∈ T := Finset.min'_mem T hT
  have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
  obtain ⟨hppPrime, hpp7, hppLast⟩ := h.future_prime p hp
  have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
  have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
    rw [← Finset.mul_prod_erase T AW hp]
    apply mul_le_mul_of_nonneg_left _ hwpos.le
    have hh := weight_prod_ge (T.erase p)
    nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
  have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
  have hplo : lo < p := by
    rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
    · have he' : lo = s.last := by simpa using he
      omega
    · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := fun hh => by simp [hh] at he
      have hlo0 : 0 < lo := by omega
      have hloDen : 0 < (s.w.mul (aWeight lo)).d := Nat.mul_pos h.weight_pos.2 hlo0
      have hge : cfg.upper.val ≤ s.w.val * AW lo := by
        by_contra! hlt
        apply hnlt
        apply (ltU_iff (cfg := cfg) hloDen).mpr
        rw [val_mul, val_a hlo0]
        exact hlt
      by_contra! hple
      have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
      exact (not_lt_of_ge (hge.trans hl)) hltU
  have hphi : p ≤ hi := by
    by_contra! hlt
    have hcap := sharp_sound h hhi fun r hr => lt_of_lt_of_le hlt (hmin r hr)
    have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
  have hdiv := least_dvd h hp hmin (by omega : p + 1 ≤ 2 ^ cfg.K)
  have hraw : p ∈ cand cfg s lo hi :=
    candidate_of_prime_dvd h.slots_nodup
      (fun c hc => ⟨(h.slots_prime c hc).1, (h.slots_prime c hc).2.1⟩)
      hppPrime hpp7 hplo hphi hdiv
  have hdpos : 0 < (s.w.mul (aWeight p)).d := Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
  have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
    apply (ltU_iff (cfg := cfg) hdpos).mpr
    rw [val_mul, val_a (by omega)]
    exact hltU
  have hmod3 : p % 3 = 1 := h.future_mod3 p hp
  have hskip : skip cfg s p = false := by
    simp [skip, h.excluded p hp, hmod3, hpass]
  have hpcand : p ∈ es.map Edge.p :=
    cover_prime hcand hraw hppPrime hskip fun q hq => trialReject_sound hq
  obtain ⟨e, he, hep⟩ := List.mem_map.mp hpcand
  have hp' : e.p ∈ T := by rw [hep]; exact hp
  have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
  exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩

-- Section 4. Preorder checker and certificates.

inductive Step where
  | node (lo hi : Nat) (es : List Edge)

def check (cfg : Cfg) : List Step → List St → Bool
  | [], goals => goals.isEmpty
  | _ :: _, [] => false
  | .node lo hi es :: rest, s :: ss =>
    checkBranch cfg s lo hi es && check cfg rest (es.map (next s) ++ ss)

theorem check_sound {cfg : Cfg} (steps : List Step) (goals : List St)
    (h : check cfg steps goals = true) : ∀ s ∈ goals, ¬ Viable cfg s := by
  induction steps generalizing goals with
  | nil =>
    cases goals with
    | nil => intro _ hs; simp at hs
    | cons _ _ => simp [check] at h
  | cons step rest ih =>
    cases goals with
    | nil => simp [check] at h
    | cons s ss =>
      cases step with
      | node lo hi es =>
        obtain ⟨hb, hrest⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
        have hall := ih (es.map (next s) ++ ss) hrest
        have hch : ∀ e ∈ es, ¬ Viable cfg (next s e) := fun e he =>
          hall (next s e) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩)))
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact branch_sound hb hch
        · exact hall r (List.mem_append.mpr (Or.inr hr))

def rootOf (fixed : List Nat) (b : Nat) : St :=
  ⟨3, [], b, ⟨(fixed.map (· + 1)).prod, fixed.prod⟩⟩

def cfgMod20 : Cfg :=
  ⟨⟨625 * 10 ^ 15, 313 * (10 ^ 15 + 1)⟩, ⟨625, 313⟩, 12, [3, 7, 41, 79, 157, 313], by decide, by decide⟩

def cfgMod4 : Cfg :=
  ⟨⟨625 * 4194304, 313 * 4194306⟩, ⟨625, 313⟩, 12, [3, 79, 157, 313], by decide, by decide⟩

private def stepsMod20 : List Step := [
  .node 3 13 []
]

private def stepsMod4 : List Step := [
  .node 3 19 [⟨7,3,0,[]⟩,⟨19,2,1,[]⟩],
  .node 7 34 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
  .node 13 50 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
  .node 19 74 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
  .node 31 127 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
  .node 37 155 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
  .node 61 208 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩,⟨199,3,2,[]⟩],
  .node 73 291 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩,⟨199,3,2,[]⟩],
  .node 103 406 [⟨127,7,0,[]⟩,⟨199,3,2,[]⟩],
  .node 127 715 [⟨199,3,2,[]⟩,⟨487,3,0,[61]⟩],
  .node 199 850 [⟨397,1,0,[199]⟩,⟨487,3,0,[61]⟩,⟨823,3,0,[103]⟩],
  .node 397 1082 [⟨487,3,0,[61]⟩,⟨823,3,0,[103]⟩],
  .node 487 1391 [⟨823,3,0,[103]⟩],
  .node 823 1675 [],
  .node 823 1175 [],
  .node 487 1030 [⟨823,3,0,[103]⟩],
  .node 823 1100 [],
  .node 823 858 [],
  .node 487 790 [],
  .node 199 408 [⟨397,1,0,[199]⟩],
  .node 397 412 [],
  .node 127 454 [⟨199,3,2,[]⟩],
  .node 199 466 [⟨397,1,0,[199]⟩],
  .node 397 488 [⟨487,3,0,[61]⟩],
  .node 487 489 [],
  .node 199 247 [],
  .node 103 261 [⟨127,7,0,[]⟩,⟨199,3,2,[]⟩],
  .node 127 395 [⟨199,3,2,[]⟩],
  .node 199 393 [],
  .node 199 213 [],
  .node 127 299 [⟨199,3,2,[]⟩],
  .node 199 266 [],
  .node 199 199 [],
  .node 73 197 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
  .node 103 244 [⟨127,7,0,[]⟩,⟨199,3,2,[]⟩],
  .node 127 363 [⟨199,3,2,[]⟩],
  .node 199 348 [],
  .node 199 199 [],
  .node 127 281 [⟨199,3,2,[]⟩],
  .node 199 242 [],
  .node 103 178 [⟨127,7,0,[]⟩],
  .node 127 257 [⟨199,3,2,[]⟩],
  .node 199 209 [],
  .node 127 206 [⟨199,3,2,[]⟩],
  .node 199 199 [],
  .node 61 134 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
  .node 103 145 [⟨127,7,0,[]⟩],
  .node 127 203 [⟨151,3,0,[19]⟩,⟨199,3,2,[]⟩],
  .node 151 222 [⟨199,3,2,[]⟩],
  .node 199 199 [],
  .node 199 199 [],
  .node 127 170 [⟨151,3,0,[19]⟩],
  .node 151 175 [],
  .node 103 127 [⟨127,7,0,[]⟩],
  .node 127 143 [],
  .node 127 133 [],
  .node 37 99 [⟨73,1,0,[37]⟩],
  .node 73 113 [⟨103,3,0,[13]⟩],
  .node 103 120 [],
  .node 31 79 [⟨61,1,0,[31]⟩],
  .node 61 85 [],
  .node 19 44 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
  .node 31 67 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
  .node 37 81 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩],
  .node 61 89 [⟨73,1,0,[37]⟩],
  .node 73 96 [],
  .node 73 84 [],
  .node 61 68 [],
  .node 37 47 [],
  .node 31 47 [],
  .node 19 20 []
]

set_option maxHeartbeats 0 in
theorem closed_mod20 : ¬ Viable cfgMod20 (rootOf [3, 7, 41, 79, 157, 313] 1) :=
  check_sound stepsMod20 [rootOf [3, 7, 41, 79, 157, 313] 1] (by decide +kernel) _ (by simp)

set_option maxHeartbeats 0 in
theorem closed_mod4 : ¬ Viable cfgMod4 (rootOf [3, 79, 157, 313] 3) :=
  check_sound stepsMod4 [rootOf [3, 79, 157, 313] 3] (by decide +kernel) _ (by simp)

-- Section 5. Arithmetic bridge and final proof.

theorem weight_list (f : List Nat) (good : f.Nodup) (pos : ∀ c ∈ f, 0 < c) :
    (((f.map (· + 1)).prod : Nat) : ℚ) / (f.prod : ℚ) = ∏ p ∈ f.toFinset, AW p := by
  induction f with
  | nil => simp
  | cons p f ih =>
    obtain ⟨hout, hn⟩ := List.nodup_cons.mp good
    have hp : 0 < p := pos p (by simp)
    have ht : ∀ c ∈ f, 0 < c := fun c hc => pos c (by simp [hc])
    have hd : f.prod ≠ 0 := List.prod_ne_zero fun h => by have := ht 0 h; omega
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hout), ← ih hn ht]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one, AW]
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd' : (f.prod : ℚ) ≠ 0 := by exact_mod_cast hd
    field_simp

theorem balance_prod {m : Nat} {P : Finset Nat} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    ∏ p ∈ P, AW p = (625 / 313 : ℚ) * (2 : ℚ) ^ m / ((2 : ℚ) ^ m + 1) := by
  have hprod : 0 < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hfac : (∏ p ∈ P, AW p) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
    simp only [AW]; field_simp
  have ht : (0 : ℚ) < (2 : ℚ) ^ m + 1 := by positivity
  have hc := congrArg (Nat.cast : Nat → ℚ) E
  push_cast at hc
  rw [pow_succ] at hc
  rw [hfac]
  field_simp [hprod.ne', ht.ne']
  nlinarith only [hc]

theorem not_v5_pow {m k : Nat} {P T : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h79 : 79 ∈ P) (hT : T ⊆ P.erase 79) (h5m : 5 ^ k ∣ 2 ^ m + 1) (hk : k ≤ 3) :
    ¬ 5 ^ (4 - k) ∣ ∏ p ∈ T, (p + 1) := by
  intro hdT
  have hdEr : 5 ^ (4 - k) ∣ ∏ p ∈ P.erase 79, (p + 1) :=
    hdT.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hT)
  have hsplit : ∏ p ∈ P, (p + 1) = (79 + 1) * ∏ p ∈ P.erase 79, (p + 1) :=
    (Finset.mul_prod_erase P (fun p => p + 1) h79).symm
  have hd5 : 5 ^ 5 ∣ (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
    rw [hsplit]
    have h1 : 5 ^ 5 = 5 ^ k * (5 * 5 ^ (4 - k)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have h2 : 5 * 5 ^ (4 - k) ∣ (79 + 1) * ∏ p ∈ P.erase 79, (p + 1) :=
      mul_dvd_mul (by decide : 5 ∣ 79 + 1) hdEr
    rw [h1]
    exact ((mul_dvd_mul h5m h2).mul_left (1 + 5 ^ 4)).trans (Dvd.intro 1 (by ring))
  rw [E] at hd5
  have hcop2 : Nat.Coprime (5 ^ 5) (2 ^ (m + 1)) :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr (by decide)).pow _ _
  have hcopP : Nat.Coprime (5 ^ 5) (∏ p ∈ P, p) :=
    Nat.Coprime.pow_left 5 (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_five (hP p hp).1).mpr fun e => h5P (e ▸ hp))
  have hd5' : 5 ^ 5 ∣ 5 ^ 4 := by
    have h1 : 5 ^ 5 ∣ 5 ^ 4 * ∏ p ∈ P, p := by
      rw [mul_assoc] at hd5
      exact hcop2.dvd_of_dvd_mul_left hd5
    exact hcopP.dvd_of_dvd_mul_right h1
  norm_num at hd5'

theorem fermat_ge {m : Nat} (hm4 : m % 4 = 0) (hm0 : m ≠ 0)
    (hr : ∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset Nat),
      m % 2 ^ (r + 1) ≠ 2 ^ r) :
    ∃ q : Nat, q.Prime ∧ q % 3 = 2 ∧ 4194305 ≤ q ∧ q ∣ 2 ^ m + 1 := by
  obtain ⟨t, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have ht2 : 2 ≤ t := by
    by_contra! hlt
    obtain ⟨v, hv⟩ := hu
    rw [hmu, hv] at hm4
    interval_cases t <;> omega
  have hcls : m % 2 ^ (t + 1) = 2 ^ t := by
    obtain ⟨v, rfl⟩ := hu
    rw [hmu, pow_succ, Nat.mul_mod_mul_left]
    simp
  have ht20 : 20 ≤ t := by
    by_contra! hlt
    interval_cases t <;> exact hr _ (by decide) hcls
  have hmod : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : Nat) ≡ 1 [MOD 3] := by decide
    have hpow := h4.pow (2 ^ s)
    change (2 ^ (2 ^ (s + 1)) + 1) % 3 = 2
    rw [pow_succ', pow_mul]
    change 4 ^ (2 ^ s) + 1 ≡ 2 [MOD 3]
    simpa using hpow.add_right 1
  obtain ⟨q, hq, hqF, hq3⟩ := exists_prime_mod3 _ hmod
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hq hqF
  have hk0 : 0 < k := by
    by_contra! h0
    have hkzero : k = 0 := by omega
    rw [hkzero, zero_mul, zero_add] at hk
    exact hq.ne_one hk
  have hpow22 : 4194304 ≤ 2 ^ (t + 2) := by
    have : 2 ^ 22 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    exact this
  have hmul : 2 ^ (t + 2) ≤ k * 2 ^ (t + 2) := Nat.le_mul_of_pos_left _ hk0
  refine ⟨q, hq, hq3, by omega, hqF.trans ?_⟩
  simpa [Nat.fermatNumber, hmu, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1

theorem step_proof : OMA.Glue_R3H3R1.H1 := by
  classical
  intro n hn hRep he5 hcase h128 hr
  obtain ⟨hP, h5P, E⟩ := setup hn hRep
  rw [he5] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset Nat))
  set m := padicValNat 2 n
  have hnz : ∀ {c : Nat}, c ≠ 5 → c ∉ ({5} : Finset Nat) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ := facts hP hK54 E
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by decide) (hnz (by decide)) (by norm_num)
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by decide) (hnz (by decide)) 313 g313 (by norm_num)
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by decide) (hnz (by decide)) 157 g157 (by norm_num)
  have s313 : ∀ p ∈ P, ¬ 313 ∣ p + 1 := S8 313 (by norm_num) (by decide) (hnz (by decide)) (by norm_num)
  have hbal := balance_prod hP E
  have hl2 : (2 : ℚ) ^ 128 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h128
  have ht2 : (0 : ℚ) < (2 : ℚ) ^ m + 1 := by positivity
  rcases hcase with hm4 | hm20
  · obtain ⟨q, hq, hq3, hqbig, hqdvd⟩ := fermat_ge hm4 (by omega) hr
    have hq2 : q ≠ 2 := by omega
    have hq5 : q ≠ 5 := by omega
    have gq : q ∈ P := S2 q hq hq2 (hnz hq5) hqdvd
    have sq : ∀ p ∈ P, ¬ q ∣ p + 1 := S4 q hq hq2 (hnz hq5) hqdvd
    have g3 : 3 ∈ P := S1 3 Nat.prime_three (by decide) (hnz (by decide)) q gq (by omega)
    let f : List Nat := [3, 79, 157, 313]
    have hfP : f.toFinset ⊆ P := by
      intro x hx
      simp only [f, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hqf : q ∉ f.toFinset := by
      simp only [f, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; omega
    let T := (P \ f.toFinset).erase q
    have hTP : T ⊆ P := (Finset.erase_subset _ _).trans Finset.sdiff_subset
    have hqPf : q ∈ P \ f.toFinset := Finset.mem_sdiff.mpr ⟨gq, hqf⟩
    have hwF : (rootOf f 3).w.val = ∏ p ∈ f.toFinset, AW p :=
      weight_list f (by decide) (by decide)
    have hprodEq : (∏ p ∈ f.toFinset, AW p) * (AW q * ∏ p ∈ T, AW p) = ∏ p ∈ P, AW p := by
      rw [Finset.mul_prod_erase (P \ f.toFinset) AW hqPf, mul_comm]
      exact Finset.prod_sdiff hfP
    apply closed_mod4
    refine ⟨T, ⟨le_rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro p hp
      have hpP := hTP hp
      have hpne := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)
      have hpp := (hP p hpP).1
      have hp2 := (hP p hpP).2
      have hp3 : p ≠ 3 := fun e => hpne.2 (e ▸ by decide)
      have hp5 : p ≠ 5 := fun e => h5P (e ▸ hpP)
      have hp7 : 7 ≤ p := by
        by_contra! hlt
        interval_cases p <;> first | exact absurd rfl hp2 | exact absurd rfl hp3 | exact absurd rfl hp5 | exact absurd hpp (by norm_num)
      exact ⟨hpp, hp7, by change 3 < p; omega⟩
    · intro p hp
      have hpP := hTP hp
      have hpq : p ≠ q := Finset.ne_of_mem_erase hp
      have hp3 : p ≠ 3 := fun e => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).2 (e ▸ by decide)
      have hne0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hpP).1).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      by_contra hne1
      exact hpq (S3 3 Nat.prime_three (by decide) (hnz (by decide)) p hpP q gq (by omega) (by omega))
    · intro p hp c hc hc2 hc5 hd
      have hpP := hTP hp
      have hcP : c ∈ P := S1 c hc hc2 (hnz hc5) p hpP hd
      have hcq : c ≠ q := fun e => sq p hpP (e ▸ hd)
      have hcf : c ∉ f.toFinset := by
        intro hm
        simp only [f, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact (Finset.ne_of_mem_erase hp) (S3 3 Nat.prime_three (by decide) (hnz (by decide)) p hpP q gq hd (by omega))
        · have he := S3 79 (by norm_num) (by decide) (hnz (by decide)) p hpP 157 g157 hd (by decide)
          exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).2 (he ▸ by decide)
        · have he := S3 157 (by norm_num) (by decide) (hnz (by decide)) p hpP 313 g313 hd (by decide)
          exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).2 (he ▸ by decide)
        · exact s313 p hpP hd
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcq, Finset.mem_sdiff.mpr ⟨hcP, hcf⟩⟩)
    · intro p hp p' hp' c hc hc2 hc5 hd hd'
      exact S3 c hc hc2 (hnz hc5) p (hTP hp) p' (hTP hp') hd hd'
    · intro p hp c hc hc2 hc5
      exact S6 c hc hc2 (hnz hc5) p (hTP hp)
    · intro p hp hm
      exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).2 (List.mem_toFinset.mpr hm)
    · have hTsub : T ⊆ P.erase 79 := fun p hp =>
        Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).2 (e ▸ by decide), hTP hp⟩
      simpa [rootOf] using not_v5_pow hP h5P E g79 hTsub (by simp : 5 ^ 0 ∣ 2 ^ m + 1) (by decide)
    · decide
    · change cfgMod4.lower.val ≤ (rootOf f 3).w.val * ∏ p ∈ T, AW p
      rw [hwF]
      have hqle : AW q ≤ AW 4194305 := aw_anti (by omega) hqbig
      have hqpos : 0 < AW q := aw_pos q
      have hTpos : 0 ≤ (∏ p ∈ f.toFinset, AW p) * ∏ p ∈ T, AW p :=
        mul_nonneg (Finset.prod_nonneg fun p _ => (aw_pos p).le) (Finset.prod_nonneg fun p _ => (aw_pos p).le)
      have hmulP : ∏ p ∈ P, AW p ≤ ((∏ p ∈ f.toFinset, AW p) * ∏ p ∈ T, AW p) * AW 4194305 := by
        rw [← hprodEq]
        calc (∏ p ∈ f.toFinset, AW p) * (AW q * ∏ p ∈ T, AW p)
            = ((∏ p ∈ f.toFinset, AW p) * ∏ p ∈ T, AW p) * AW q := by ring
          _ ≤ ((∏ p ∈ f.toFinset, AW p) * ∏ p ∈ T, AW p) * AW 4194305 :=
              mul_le_mul_of_nonneg_left hqle hTpos
      have hPlow : cfgMod4.lower.val * AW 4194305 ≤ ∏ p ∈ P, AW p := by
        rw [hbal, le_div_iff₀ ht2]
        norm_num [cfgMod4, Frac.val, AW] at hl2 ⊢
        linarith
      have hApos : (0 : ℚ) < AW 4194305 := aw_pos 4194305
      nlinarith
    · change (rootOf f 3).w.val * (∏ p ∈ T, AW p) < cfgMod4.upper.val
      rw [hwF]
      have hTpos : 0 ≤ (∏ p ∈ f.toFinset, AW p) * ∏ p ∈ T, AW p :=
        mul_nonneg (Finset.prod_nonneg fun p _ => (aw_pos p).le) (Finset.prod_nonneg fun p _ => (aw_pos p).le)
      have hleP : (∏ p ∈ f.toFinset, AW p) * ∏ p ∈ T, AW p ≤ ∏ p ∈ P, AW p := by
        rw [← hprodEq]
        have hq1 : 1 ≤ AW q := aw_ge q
        nlinarith [mul_nonneg hTpos (sub_nonneg.mpr hq1)]
      have hPhigh : ∏ p ∈ P, AW p < cfgMod4.upper.val := by
        rw [hbal, div_lt_iff₀ ht2]
        norm_num [cfgMod4, Frac.val]
      exact hleP.trans_lt hPhigh
  · have h1025 : 1025 ∣ 2 ^ m + 1 := by
      have hm_eq : m = 10 * (2 * (m / 20) + 1) := by omega
      have ho : Odd (2 * (m / 20) + 1) := ⟨m / 20, rfl⟩
      have h := ho.nat_add_dvd_pow_add_pow (2 ^ 10) 1
      rw [one_pow, ← pow_mul, ← hm_eq] at h
      simpa using h
    have h41dvd : 41 ∣ 2 ^ m + 1 := (by decide : 41 ∣ 1025).trans h1025
    have h25dvd : 5 ^ 2 ∣ 2 ^ m + 1 := (by decide : 5 ^ 2 ∣ 1025).trans h1025
    have g41 : 41 ∈ P := S2 41 (by norm_num) (by decide) (hnz (by decide)) h41dvd
    have s41 : ∀ p ∈ P, ¬ 41 ∣ p + 1 := S4 41 (by norm_num) (by decide) (hnz (by decide)) h41dvd
    have g3 : 3 ∈ P := S1 3 Nat.prime_three (by decide) (hnz (by decide)) 41 g41 (by decide)
    have g7 : 7 ∈ P := S1 7 (by norm_num) (by decide) (hnz (by decide)) 41 g41 (by decide)
    let f : List Nat := [3, 7, 41, 79, 157, 313]
    have hfP : f.toFinset ⊆ P := by
      intro x hx
      simp only [f, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    let T := P \ f.toFinset
    have hTP : T ⊆ P := Finset.sdiff_subset
    have hwF : (rootOf f 1).w.val = ∏ p ∈ f.toFinset, AW p :=
      weight_list f (by decide) (by decide)
    have hprodEq : (∏ p ∈ f.toFinset, AW p) * ∏ p ∈ T, AW p = ∏ p ∈ P, AW p := by
      rw [mul_comm]; exact Finset.prod_sdiff hfP
    apply closed_mod20
    refine ⟨T, ⟨le_rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro p hp
      have hpP := hTP hp
      have hpne := Finset.mem_sdiff.mp hp
      have hpp := (hP p hpP).1
      have hp2 := (hP p hpP).2
      have hp3 : p ≠ 3 := fun e => hpne.2 (e ▸ by decide)
      have hp5 : p ≠ 5 := fun e => h5P (e ▸ hpP)
      have hp7 : 7 ≤ p := by
        by_contra! hlt
        interval_cases p <;> first | exact absurd rfl hp2 | exact absurd rfl hp3 | exact absurd rfl hp5 | exact absurd hpp (by norm_num)
      exact ⟨hpp, hp7, by change 3 < p; omega⟩
    · intro p hp
      have hpP := hTP hp
      have hp41 : p ≠ 41 := fun e => (Finset.mem_sdiff.mp hp).2 (e ▸ by decide)
      have hp3 : p ≠ 3 := fun e => (Finset.mem_sdiff.mp hp).2 (e ▸ by decide)
      have hne0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hpP).1).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      by_contra hne1
      exact hp41 (S3 3 Nat.prime_three (by decide) (hnz (by decide)) p hpP 41 g41 (by omega) (by decide))
    · intro p hp c hc hc2 hc5 hd
      have hpP := hTP hp
      have hcP : c ∈ P := S1 c hc hc2 (hnz hc5) p hpP hd
      have hcf : c ∉ f.toFinset := by
        intro hm
        simp only [f, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · have he := S3 3 Nat.prime_three (by decide) (hnz (by decide)) p hpP 41 g41 hd (by decide)
          exact (Finset.mem_sdiff.mp hp).2 (he ▸ by decide)
        · have he := S3 7 (by norm_num) (by decide) (hnz (by decide)) p hpP 41 g41 hd (by decide)
          exact (Finset.mem_sdiff.mp hp).2 (he ▸ by decide)
        · exact s41 p hpP hd
        · have he := S3 79 (by norm_num) (by decide) (hnz (by decide)) p hpP 157 g157 hd (by decide)
          exact (Finset.mem_sdiff.mp hp).2 (he ▸ by decide)
        · have he := S3 157 (by norm_num) (by decide) (hnz (by decide)) p hpP 313 g313 hd (by decide)
          exact (Finset.mem_sdiff.mp hp).2 (he ▸ by decide)
        · exact s313 p hpP hd
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcP, hcf⟩)
    · intro p hp p' hp' c hc hc2 hc5 hd hd'
      exact S3 c hc hc2 (hnz hc5) p (hTP hp) p' (hTP hp') hd hd'
    · intro p hp c hc hc2 hc5
      exact S6 c hc hc2 (hnz hc5) p (hTP hp)
    · intro p hp hm
      exact (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hm)
    · have hTsub : T ⊆ P.erase 79 := fun p hp =>
        Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp hp).2 (e ▸ by decide), hTP hp⟩
      simpa [rootOf] using not_v5_pow hP h5P E g79 hTsub h25dvd (by decide)
    · decide
    · change cfgMod20.lower.val ≤ (rootOf f 1).w.val * ∏ p ∈ T, AW p
      rw [hwF, hprodEq, hbal, le_div_iff₀ ht2]
      norm_num [cfgMod20, Frac.val] at hl2 ⊢
      linarith
    · change (rootOf f 1).w.val * (∏ p ∈ T, AW p) < cfgMod20.upper.val
      rw [hwF, hprodEq, hbal, div_lt_iff₀ ht2]
      norm_num [cfgMod20, Frac.val]

end OMA.P_Erdos1052_R3H3R1H1

theorem OMA.Glue_R3H3R1_solH1 : OMA.Glue_R3H3R1.H1 :=
  OMA.P_Erdos1052_R3H3R1H1.step_proof
end GlueH1

section GlueH2

/-! A uniform bound of ten for every prime q >= 53 in the binary exponent
when its dyadic level is one and the only repeated odd component is 5^4.
The Mersenne-leaf estimate adapts the argument of VestigeClub, PR 52757. -/

namespace UnitarySourcePartition

open Finset
open scoped ArithmeticFunction.Omega

/-- Each source absorbs a disjoint group of simple primes. Its remaining
factor is integral, and the product of all remaining factors is exactly D. -/
theorem partition {I : Type*} [Fintype I] (P : Finset ℕ) (C : I → ℕ) {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (∏ i, C i) * (∏ p ∈ P, (p+1)) = D * ∏ p ∈ P, p) :
    ∃ (T : I → Finset ℕ) (Z : I → ℕ),
      (∀ i, T i ⊆ P) ∧ (∀ p ∈ P, ∃! i, p ∈ T i) ∧
      (∀ i, C i * (∏ p ∈ T i, (p+1)) = Z i * ∏ p ∈ T i, p) ∧
      (∏ i, Z i) = D := by
  classical
  induction P using Finset.induction_on_max generalizing C with
  | empty =>
    exact ⟨fun _ => ∅, C, by simp, by simp, by simp, by simpa using balance⟩
  | insert p P above ih =>
    have fresh : p ∉ P := fun h => (Nat.lt_irrefl p) (above p h)
    obtain ⟨prime,odd⟩ := primes p (mem_insert_self ..)
    have entries (r : ℕ) (hr : r ∈ P) := primes r (mem_insert_of_mem hr)
    rw [prod_insert fresh, prod_insert fresh] at balance
    have missing (r : ℕ) (hr : r ∈ P) : ¬ p ∣ r+1 := by
      intro dvd
      have lt := above r hr
      have le := Nat.le_of_dvd (Nat.succ_pos r) dvd
      have hp := prime.eq_two_or_odd
      have ht := (entries r hr).1.eq_two_or_odd
      have rp := (entries r hr).2
      omega
    have divides : p ∣ (∏ i, C i) * ((p+1)*(∏ r ∈ P,(r+1))) :=
      balance ▸ dvd_mul_of_dvd_right (dvd_mul_right p _) _
    have root : p ∣ ∏ i, C i := by
      rcases prime.dvd_mul.mp divides with hd | hd
      · exact hd
      rcases prime.dvd_mul.mp hd with hd | hd
      · have := Nat.dvd_sub hd (dvd_refl p)
        exact False.elim (prime.not_dvd_one (by simpa using this))
      · obtain ⟨r,hr,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
        exact False.elim (missing r hr hd)
    obtain ⟨i,_,k,hk⟩ := (prime.prime.dvd_finsetProd_iff _).mp root
    let C' := Function.update C i (k*(p+1))
    have moved : (∏ j,C' j)*p = (∏ j,C j)*(p+1) := by
      rw [show (∏ j,C' j) = k*(p+1)*∏ j ∈ univ.erase i,C j by
        simpa [C',Finset.sdiff_singleton_eq_erase] using
          (prod_update_of_mem (mem_univ i) C (k*(p+1)))]
      rw [←mul_prod_erase univ C (mem_univ i),hk]
      ring
    have smaller : (∏ j,C' j)*(∏ r ∈ P,(r+1)) = D*∏ r ∈ P,r := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      calc p*((∏ j,C' j)*(∏ r ∈ P,(r+1))) =
            ((∏ j,C' j)*p)*(∏ r ∈ P,(r+1)) := by ring
        _ = (∏ j,C j)*((p+1)*(∏ r ∈ P,(r+1))) := by rw [moved]; ring
        _ = D*(p*(∏ r ∈ P,r)) := balance
        _ = p*(D*∏ r ∈ P,r) := by ring
    obtain ⟨U,Z,sub,part,eq,total⟩ := ih C' entries smaller
    let T := Function.update U i (insert p (U i))
    have memT (j : I) (q : ℕ) : q ∈ T j ↔ q ∈ U j ∨ (j=i ∧ q=p) := by
      by_cases hj : j=i
      · subst j; simp [T,or_comm]
      · simp [T,hj]
    refine ⟨T,Z,?_,?_,?_,total⟩
    · intro j q hq
      rcases (memT j q).mp hq with h | ⟨_,rfl⟩
      · exact mem_insert_of_mem (sub j h)
      · exact mem_insert_self ..
    · intro q hq
      rcases mem_insert.mp hq with same | hq
      · subst q
        exact ⟨i,(memT i p).mpr (Or.inr ⟨rfl,rfl⟩),fun j hj =>
          ((memT j p).mp hj).elim (fun h => False.elim (fresh (sub j h))) And.left⟩
      · obtain ⟨j,hj,only⟩ := part q hq
        exact ⟨j,(memT j q).mpr (Or.inl hj),fun t ht =>
          only t (((memT t q).mp ht).elim id (fun h => False.elim (fresh (h.2 ▸ hq))))⟩
    · intro j
      by_cases hj : j=i
      · subst j
        have prev := eq i
        simp [C'] at prev
        have newp : p ∉ U i := fun h => fresh (sub i h)
        simp only [T,Function.update_self,prod_insert newp,hk]
        calc p*k*((p+1)*(∏ r ∈ U i,(r+1))) = p*(k*(p+1)*(∏ r ∈ U i,(r+1))) := by ring
          _ = Z i*(p*∏ r ∈ U i,r) := by rw [prev]; ring
      · simpa [C',T,Function.update_of_ne hj] using eq j

private theorem prod_odd_part {I : Type*} (S : Finset I) (Z : I → ℕ) :
    ordCompl[2] (∏ i ∈ S,Z i) = ∏ i ∈ S,ordCompl[2] (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp only [prod_insert hi,Nat.ordCompl_mul,ih]

/-- After removing powers of two, the remaining budgets multiply to c.
Their numbers of prime factors, counted with multiplicity, add to Ω(c). -/
theorem odd_budget {I : Type*} [Fintype I] {Z : I → ℕ} {a c : ℕ}
    (odd : Odd c) (total : (∏ i,Z i)=2^a*c) :
    (∏ i,ordCompl[2] (Z i))=c ∧ (∑ i,Ω (ordCompl[2] (Z i)))=Ω c := by
  have prod : (∏ i,ordCompl[2] (Z i))=c := by
    rw [←prod_odd_part,total,Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two odd.not_two_dvd_nat]
  refine ⟨prod,?_⟩
  let f (i : I) := ordCompl[2] (Z i)
  have nc : c ≠ 0 := by obtain ⟨k,hk⟩ := odd; omega
  have nz : (∏ i,f i) ≠ 0 := prod ▸ nc
  have add (S : Finset I) (good : (∏ i ∈ S,f i) ≠ 0) :
      (∑ i ∈ S,Ω (f i))=Ω (∏ i ∈ S,f i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [prod_insert hi] at good
      have g := mul_ne_zero_iff.mp good
      rw [sum_insert hi,prod_insert hi,ArithmeticFunction.cardFactors_mul g.1 g.2,ih g.2]
  exact (add univ nz).trans (congrArg ArithmeticFunction.cardFactors prod)

/-- If a component has a power of two as its remaining factor, every odd
prime supplied by a successor belongs to the component, with a unique supplier. -/
theorem dyadic_closed {C t : ℕ} {T : Finset ℕ}
    (entries : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ r ∈ T,(r+1))=2^t*∏ r ∈ T,r) :
    (∀ r ∈ T,∀ q,q.Prime → q ≠ 2 → q ∣ r+1 → q ∈ T) ∧
    (∀ q ∈ T,∀ r ∈ T,∀ s ∈ T,q ∣ r+1 → q ∣ s+1 → r=s) := by
  classical
  have cop {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : q.Coprime (2^t) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr h2).pow_right t
  constructor
  · intro r hr q prime h2 hd
    have d := (hd.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left C
    rw [balance] at d
    obtain ⟨p,hp,hqp⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((cop prime h2).dvd_of_dvd_mul_left d)
    exact (Nat.prime_dvd_prime_iff_eq prime (entries p hp).1).mp hqp ▸ hp
  · intro q hq r hr s hs h1 h2
    by_contra different
    have subset : ({r,s} : Finset ℕ) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hr
      · exact (mem_singleton.mp h) ▸ hs
    have d := prod_dvd_prod_of_subset {r,s} T (fun p : ℕ => p+1) subset
    rw [prod_pair different] at d
    have whole := ((mul_dvd_mul h1 h2).trans d).mul_left C
    rw [balance] at whole
    obtain ⟨pr,odd⟩ := entries q hq
    have bad := ((cop pr odd).mul_left (cop pr odd)).dvd_of_dvd_mul_left whole
    have sf : Squarefree (∏ p ∈ T,p) := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp r hr ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (entries p hp).1 (entries r hr).1).mpr ne)) (fun p hp => (entries p hp).1.squarefree)
    exact Nat.squarefree_iff_prime_squarefree.mp sf q pr bad

end UnitarySourcePartition

namespace UnitaryLayerBudget
namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_component {b u : ℕ} (hc : ¬(b+1).Prime) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  rcases Nat.even_or_odd b with hb | odd
  swap
  · have ht := leaf_bound odd hb3 L (fun q hq =>
      ⟨(leaves q hq).1,hlarge q hq,(leaves q hq).2⟩)
    exact (not_le_of_gt (required_exceeds B hB u hu)) (value ▸ graham.trans ht)
  have next (q : ℕ) (hq : q∈L) : 2^(b+1) < q := by
    obtain ⟨e,he⟩ := (leaves q hq).2
    have big := hlarge q hq
    have epos : b < e := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have ep : e.Prime := Nat.Prime.of_mersenne (show (mersenne e).Prime by
      have eq : mersenne e=q := by unfold mersenne; omega
      rw [eq]; exact (leaves q hq).1)
    have ele : b+1 < e := by
      by_contra! le
      apply hc
      rwa [show b+1=e by omega]
    have powle := Nat.pow_le_pow_right (by decide : 0<2) (show b+2≤e by omega)
    rw [show b+2=(b+1)+1 by omega,pow_succ] at powle
    have twole : 2≤2^(b+1) := by rw [pow_succ]; have := Nat.one_le_pow b 2 (by decide); omega
    omega
  have ho : Odd (b+1) := by simpa using hb.add_odd (by decide : Odd 1)
  have ht := leaf_bound ho (by omega) L (fun q hq =>
    ⟨(leaves q hq).1,next q hq,(leaves q hq).2⟩)
  have weaker : (4*(2:ℚ)^(b+1))/(4*(2:ℚ)^(b+1)-3) ≤ 4*B/(4*B-3) := by
    rw [pow_succ]
    change 4*(B*2)/(4*(B*2)-3) ≤ 4*B/(4*B-3)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hA := graham.trans (ht.trans weaker)
  linarith [required_exceeds B hB u hu]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_forest {b u : ℕ} (hc : ¬(b+1).Prime) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hc hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end ForestMersenneTail
open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A factor strictly between one half and two can be an integer power of two
only when it is one. -/
theorem eq_reciprocal_of_dyadic {t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=2^t) : A = 1/F := by
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

namespace GeometricQuotient

def bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos (n : ℕ) : 0 < bump n := by
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one (n : ℕ) : 1 ≤ bump n := by
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec (n : ℕ) : bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti {a b : ℕ} (h : a ≤ b) : bump b ≤ bump a := by
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

def corr (b u : ℕ) : ℚ := bump (b * u) / bump b

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds {b u : ℕ} (hb : 3 ≤ b) (hu : 2 ≤ u) :
    8 / 9 ≤ corr b u ∧ corr b u ≤ 1 := by
  have hbound : bump b ≤ 9/8 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal (b u : ℕ) :
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar {b u c : ℕ} (hu : 2 ≤ u)
    (hc : 2^(b*u)+1 = (2^b+1)*c) :
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    simpa only [bump_spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end GeometricQuotient

end UnitaryLayerBudget

namespace UnitaryFermatSieve

/-- Each distinct composite exponent from a prime-power layer costs a unit. -/
def Budget (B q e h : ℕ) : Prop :=
  ∀ I : Finset ℕ, (∀ j ∈ I, j < e ∧ ¬(B*q^j+1).Prime) → I.card ≤ h

theorem periodic_bound {B q e h L start period : ℕ}
    (budget : Budget B q e h) (pos : 0 < period) (modulus : 1 < L)
    (seed : L ∣ B*q^start+1) (proper : L < B*q^start+1)
    (cycle : q^period ≡ 1 [MOD L]) (base : 0 < q) :
    e ≤ start+period*h := by
  classical
  by_contra! large
  let f (t : ℕ) := start+period*t
  have inject : Function.Injective f := by
    intro t u eq
    apply Nat.eq_of_mul_eq_mul_left pos
    exact Nat.add_left_cancel eq
  let I := (Finset.range (h+1)).image f
  have cardI : I.card=h+1 := by
    dsimp [I]
    rw [Finset.card_image_of_injective _ inject,Finset.card_range]
  have caps := budget I (by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have t_le : t≤h := by have := Finset.mem_range.mp ht; omega
    have bounded := Nat.mul_le_mul_left period t_le
    refine ⟨by dsimp [f]; omega,?_⟩
    have modpow : q^(period*t) ≡ 1 [MOD L] := by
      simpa only [pow_mul,one_pow] using cycle.pow t
    have md : B*q^(f t)+1 ≡ B*q^start+1 [MOD L] := by
      dsimp [f]; rw [pow_add,←mul_assoc]
      simpa only [mul_one] using (modpow.mul_left (B*q^start)).add_right 1
    have divides : L ∣ B*q^(f t)+1 := (Nat.modEq_zero_iff_dvd.mp
      (md.trans (Nat.modEq_zero_iff_dvd.mpr seed)))
    have monotone := Nat.mul_le_mul_left B (Nat.pow_le_pow_right base (show start ≤ f t by
      dsimp [f]; omega))
    intro prime
    rcases (Nat.dvd_prime prime).mp divides with equal | equal <;> omega)
  omega

end UnitaryFermatSieve

namespace UnitaryLayerBudget

open Finset UnitarySourcePartition
open scoped ArithmeticFunction.Omega

private theorem abundance {T : Finset ℕ} (hT : ∀ p ∈ T,p.Prime) :
    (∏ p ∈ T,(1+1/(p:ℚ))) =
    ((∏ p ∈ T,(p+1) : ℕ):ℚ)/((∏ p ∈ T,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have pos : (0:ℚ)<p := by exact_mod_cast (hT p hp).pos
  field_simp

/-- Each geometric quotient at a composite Mersenne exponent consumes an
odd prime factor of its integral remainder. -/
theorem charged {T : Finset ℕ} {C Z m u : ℕ}
    (primes : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ p ∈ T,(p+1))=Z*∏ p ∈ T,p)
    (ab : (∏ p ∈ T,(1+1/(p:ℚ)))<2)
    (eq : 2^(m*u)+1=(2^m+1)*C)
    (large : 3 ≤ m) (composite : ¬(m+1).Prime)
    (hu : 2 ≤ u) (nz : Z ≠ 0) : 1 ≤ Ω (ordCompl[2] Z) := by
  by_contra! low
  have pos := Nat.ordCompl_pos 2 nz
  have ho : ordCompl[2] Z=1 := by
    by_contra hn
    have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<ordCompl[2] Z by omega)
    omega
  let t := Z.factorization 2
  have dz : Z=2^t := by
    have fact := Nat.ordProj_mul_ordCompl_eq_self Z 2
    rw [ho,mul_one] at fact
    exact fact.symm
  rw [dz] at balance
  obtain ⟨closed,unique⟩ := dyadic_closed primes balance
  let A : ℚ := ∏ p ∈ T,(1+1/(p:ℚ))
  have obs : A ≠ 1 / GeometricQuotient.corr m u := by
    rw [GeometricQuotient.reciprocal]
    exact ForestMersenneTail.no_zero_forest composite large hu T primes closed unique
  have big : 1 ≤ A := Finset.one_le_prod (fun p _ =>
    le_add_of_nonneg_right (show (0:ℚ)≤1/p by positivity))
  have prodpos : 0<∏ p ∈ T,p := Finset.prod_pos (fun p hp => (primes p hp).1.pos)
  have raw : A * (C:ℚ) = 2^t := by
    dsimp only [A]
    rw [abundance (fun p hp => (primes p hp).1)]
    have eqQ : (C:ℚ)*((∏ p ∈ T,(p+1) : ℕ):ℚ) =
        (2:ℚ)^t*((∏ p ∈ T,p : ℕ):ℚ) := by exact_mod_cast balance
    have posQ : ((∏ p ∈ T,p : ℕ):ℚ) ≠ 0 := by exact_mod_cast prodpos.ne'
    field_simp
    linarith only [eqQ]
  have vv : A*GeometricQuotient.corr m u*(2:ℚ)^(m*u-m) = 2^t := by
    rw [mul_assoc,←GeometricQuotient.step_scalar hu eq]
    exact raw
  have bounds := GeometricQuotient.corr_bounds large hu
  exact obs (eq_reciprocal_of_dyadic big ab (by linarith [bounds.1]) bounds.2 vv)

private def block (m q : ℕ) := (2^(m*q)+1)/(2^m+1)

private theorem block_eq (m : ℕ) {q : ℕ} (odd : Odd q) :
    2^(m*q)+1=(2^m+1)*block m q := by
  obtain ⟨v,hv⟩ := GeometricQuotient.extract_step m odd
  simp [block,hv]

private theorem telescope (B : ℕ) {q : ℕ} (odd : Odd q) (e : ℕ) :
    (2^B+1)*(∏ j ∈ range e,block (B*q^j) q) = 2^(B*q^e)+1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prod_range_succ,←mul_assoc,ih,pow_succ,←mul_assoc,←block_eq _ odd]

/-- The repeated odd core limits the number of composite exponents among
all quasi-geometric stages between B and B q^e. -/
theorem budget_from_balance {a B q e v H c : ℕ} {P : Finset ℕ}
    (pe : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (oddCore : Odd c) (coreLe : c ≤ H)
    (E : ((2^a+1)*H)*(∏ p ∈ P,(p+1))=2^(a+1)*c*(∏ p ∈ P,p))
    (av : a=(B*q^e)*v) (vo : Odd v) (qo : Odd q) (qp : 2≤q)
    (bp : 1≤B) : UnitaryFermatSieve.Budget B q e (Ω c) := by
  classical
  obtain ⟨R,hR⟩ := GeometricQuotient.extract_step (B*q^e) vo
  rw [←av] at hR
  let C : Fin (e+1) → ℕ := Fin.cons (H*R*(2^B+1)) (fun j : Fin e => block (B*q^j.val) q)
  have source : (∏i,C i)=(2^a+1)*H := by
    rw [Fin.prod_univ_succ]
    simp only [C,Fin.cons_zero,Fin.cons_succ]
    rw [Fin.prod_univ_eq_prod_range (fun j => block (B*q^j) q),mul_assoc,
      telescope B qo e,hR]
    ring
  obtain ⟨T,Z,sub,_,eq,total⟩ := partition P C pe (source ▸ E)
  have cap := (odd_budget oddCore total).2
  have cp : 0<c := by obtain ⟨k,hk⟩ := oddCore; omega
  have nz (i : Fin (e+1)) : Z i ≠ 0 := by
    intro zero
    have := Finset.prod_eq_zero (mem_univ i) zero
    rw [total] at this
    exact (Nat.mul_pos (by positivity) cp).ne' this
  have allab : (∏ p ∈ P,(1+1/(p:ℚ)))<2 := by
    have pp : 0<∏ p ∈ P,p := prod_pos fun p hp => (pe p hp).1.pos
    rw [abundance (fun p hp => (pe p hp).1)]
    apply (div_lt_iff₀ (by exact_mod_cast pp)).mpr
    suffices hn : (∏ p ∈ P,(p+1))<2*(∏ p ∈ P,p) by exact_mod_cast hn
    by_contra! h
    have s : 2^(a+1)*c<(2^a+1)*H*2 := by
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left (2^a) coreLe,coreLe,cp]
    have hl := Nat.mul_lt_mul_of_pos_right s pp
    have hr := Nat.mul_le_mul_left ((2^a+1)*H) h
    rw [E] at hr
    nlinarith only [hl,hr]
  let cost (i : Fin (e+1)) := Ω (ordCompl[2] (Z i))
  intro J hJ
  let f : (↑J : Type) ↪ Fin (e+1) :=
    ⟨fun j => (⟨j.val,(hJ j.val j.property).1⟩ : Fin e).succ,
      fun j k eq => Subtype.ext (Nat.succ.inj (congrArg Fin.val eq))⟩
  have positive (i : Fin (e+1)) (hi : i ∈ univ.map f) : 1 ≤ cost i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    let m := B*q^j.val
    have bound := hJ j.val j.property
    have ample : 1 ≤ m := by
      have := Nat.mul_le_mul_left B (Nat.one_le_pow j.val q (by omega))
      dsimp [m]; omega
    have big : 3 ≤ m := by
      by_contra! lt
      have comp : ¬(m+1).Prime := bound.2
      have cases : m=1 ∨ m=2 := by omega
      rcases cases with h | h <;> rw [h] at comp <;> norm_num at comp
    apply charged (C:=C (f j)) (m:=m) (u:=q) (fun p hp => pe p (sub _ hp)) (eq _)
    · exact (prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) (sub _)
        (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans_lt allab
    · have cc (k : Fin e) : C k.succ = block (B*q^k.val) q := Fin.cons_succ ..
      rw [show C (f j)=block m q from cc ⟨j.val,bound.1⟩]
      exact block_eq m qo
    · exact big
    · exact bound.2
    · exact qp
    · exact nz _
  have count : (univ.map f).card≤∑ i,cost i := calc
    (univ.map f).card = ∑ _ ∈ univ.map f,(1:ℕ) := by simp
    _ ≤ ∑ i ∈ univ.map f,cost i := sum_le_sum positive
    _ ≤ ∑ i,cost i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [cost,cap] using count

end UnitaryLayerBudget

open UnitaryLayerBudget UnitaryFermatSieve
open scoped ArithmeticFunction.Omega

theorem OMA.Glue_R3H3R1_solH2 :
    OMA.Glue_R3H3R1.H2 := by
  intro q prime big
  refine ⟨10,?_⟩
  intro n hn hs five modulo _ _ _ _
  let a := padicValNat 2 n
  let e := a.factorization q
  change e ≤ 10
  change a % 4 = 2 at modulo
  obtain ⟨entries,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  rw [five] at balance
  have qo := prime.odd_of_ne_two (by omega)
  have eq : a = 2*(a/2) := by omega
  have cop := ((Nat.coprime_primes prime Nat.prime_two).mpr (show q≠2 by omega)).pow_left e
  have power : q^e ∣ a := Nat.ordProj_dvd a q
  rw [eq] at power
  obtain ⟨v,hv⟩ := cop.dvd_of_dvd_mul_left power
  have odd : Odd (a/2) := ⟨a/4,by omega⟩
  rw [hv] at odd
  have vo : Odd v := (Nat.odd_mul.mp odd).2
  have shape : a=2*q^e*v := by
    calc a = 2*(a/2) := eq
      _ = 2*(q^e*v) := by rw [hv]
      _ = _ := by ring
  have budget := budget_from_balance entries (by decide : Odd (5^4 : ℕ))
    (by decide : (5:ℕ)^4 ≤ 1+5^4) balance shape vo qo (by omega) (by decide : 1≤2)
  have cycle : q^2 ≡ 1 [MOD 3] := Nat.ModEq.pow_card_sub_one_eq_one Nat.prime_three
    ((Nat.coprime_primes prime Nat.prime_three).mpr (by omega))
  have seed : 3 ∣ 2*q^2+1 := Nat.modEq_zero_iff_dvd.mp
    (((cycle.mul_left 2).add_right 1).trans (by decide))
  have gt : 3 < 2*q^2+1 := by nlinarith only [big,sq_nonneg (q:ℤ)]
  have bound := periodic_bound budget (by decide : 0<2) (by decide : 1<3) seed gt cycle prime.pos
  have four : Ω ((5:ℕ)^4) = 4 := ArithmeticFunction.cardFactors_apply_prime_pow (by decide)
  change e ≤ 2+2*Ω ((5:ℕ)^4) at bound
  rw [four] at bound
  exact bound
end GlueH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R3.H1 := by
  intro q _
  exact OMA.Glue_R3H3R1.main OMA.Glue_R3H3R1_solH1 OMA.Glue_R3H3R1_solH2 q
