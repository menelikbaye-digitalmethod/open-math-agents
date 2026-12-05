import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3
-- Credit: @ChristFollower873461
-- uses note #247298

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1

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

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1
