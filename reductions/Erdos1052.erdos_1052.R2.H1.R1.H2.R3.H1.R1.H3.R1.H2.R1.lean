import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R1

/-!
# Odd squares and common prime divisors of two shifts

Write `x = p + 1` for a simple odd prime of a unitary perfect number, and let
`y` be the product of the other shifted components. Then `x * y = 2 * n`.
If an odd prime `q` divides `x`, it is repeated in `n` precisely when
`q ^ 2 ∣ x` or `q ∣ y`. In either case its entire power in `x` divides the
gcd with the repeated odd part.

The two hypotheses bound odd square divisors of a single shift and primes
occurring once in that shift and again in a different shift. The converse
bounds follow from the same prime-power criterion.
-/

-- Credit: @UlteriorAI. The desk notes of @sitrucp give the complementary
-- product formula over all simple shifts. The balance is the classical
-- unitary divisor product of Subbarao and Warren (1966).

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R1_H2_R1

open Finset
open scoped BigOperators

/-- Bound the roots of odd squares dividing one simple shift. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ p ∈ S, ∀ d : ℕ, Odd d → d ^ 2 ∣ p + 1 → d ≤ A

/-- Bound each odd prime occurring exactly once in a simple shift and also in a second shift. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card → ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → ¬ q ^ 2 ∣ p + 1 →
      ∀ r ∈ n.primeFactors.erase p, q ∣ 1 + r ^ n.factorization r → q ≤ B

theorem mem_of_prime_dvd_prod_powers {P : Finset ℕ} {f : ℕ → ℕ} {q : ℕ}
    (hP : ∀ r ∈ P, Nat.Prime r) (hq : q.Prime) (h : q ∣ ∏ r ∈ P, r ^ f r) : q ∈ P := by
  obtain ⟨r, hr, hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  have heq := ((Nat.dvd_prime (hP r hr)).mp (hq.dvd_of_dvd_pow hd)).resolve_left hq.ne_one
  simpa [heq] using hr

/-- With the balanced product split at one factor, this tests every positive power
of an odd prime for divisibility into the gcd. -/
theorem prime_pow_dvd_gcd_iff {n x y q k : ℕ} (hn : n ≠ 0) (hxy : x * y = 2 * n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 0 < k) :
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    q ^ k ∣ Nat.gcd (∏ r ∈ R, r ^ n.factorization r) x ↔
      q ^ k ∣ x ∧ (q ^ 2 ∣ x ∨ q ∣ y) := by
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  change q ^ k ∣ Nat.gcd (∏ r ∈ R, r ^ n.factorization r) x ↔ _
  have hnonzero : x * y ≠ 0 := hxy ▸ mul_ne_zero (by decide) hn
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hnonzero
  have hval : x.factorization q + y.factorization q = n.factorization q := by
    simpa only [Nat.factorization_mul hx hy, Nat.factorization_mul (by decide : 2 ≠ 0) hn,
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add]
      using congrArg (fun a : ℕ => a.factorization q) hxy
  have hmem : q ∈ R ↔ 2 ≤ n.factorization q := by
    simp only [R, Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  constructor
  · intro hd
    obtain ⟨hc, hxk⟩ := Nat.dvd_gcd_iff.mp hd
    have hR := mem_of_prime_dvd_prod_powers
      (fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) hq
      ((dvd_pow_self q hk.ne').trans hc)
    have hnq := hmem.mp hR
    refine ⟨hxk, ?_⟩
    by_cases hsq : q ^ 2 ∣ x
    · exact Or.inl hsq
    · right
      by_contra hqy
      have hyq := Nat.factorization_eq_zero_of_not_dvd hqy
      rw [hq.pow_dvd_iff_le_factorization hx] at hsq
      omega
  · rintro ⟨hxk, hqxy⟩
    have hxq := (hq.pow_dvd_iff_le_factorization hx).mp hxk
    have hnq : 2 ≤ n.factorization q := by
      rcases hqxy with hsq | hqy
      · have h := (hq.pow_dvd_iff_le_factorization hx).mp hsq
        omega
      · have h := hq.factorization_pos_of_dvd hy hqy
        omega
    exact Nat.dvd_gcd ((pow_dvd_pow q (show k ≤ n.factorization q by omega)).trans
      (Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) (hmem.mpr hnq))) hxk

/-- Any bound on the original gcd bounds every odd square divisor and every
odd prime shared with the complementary product. -/
theorem divisors_of_gcd_le {n x y M : ℕ} (hn : n ≠ 0) (hxy : x * y = 2 * n) :
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    Nat.gcd (∏ r ∈ R, r ^ n.factorization r) x ≤ M →
      (∀ d : ℕ, Odd d → d ^ 2 ∣ x → d ^ 2 ≤ M) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ x → q ∣ y → q ≤ M) := by
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  let g := Nat.gcd (∏ r ∈ R, r ^ n.factorization r) x
  change g ≤ M → _
  intro hM
  have hx : x ≠ 0 := left_ne_zero_of_mul (hxy ▸ mul_ne_zero (by decide) hn)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hx)
  constructor
  · intro d hd hs
    have hdn : d ≠ 0 := by rintro rfl; simp at hd
    have hdiv : d ^ 2 ∣ g := by
      refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hdn) hg.ne').mp ?_
      intro q hq
      by_cases hqd : q ∣ d
      · have hq2 : q ≠ 2 := by
          rintro rfl
          exact Nat.prime_two.coprime_iff_not_dvd.mp hd.coprime_two_left hqd
        have hsquare : q ^ 2 ∣ x := (pow_dvd_pow_of_dvd hqd 2).trans hs
        have hv := hq.factorization_pos_of_dvd hdn hqd
        have hpos : 0 < (d ^ 2).factorization q := by simp [Nat.factorization_pow]; omega
        apply (hq.pow_dvd_iff_le_factorization hg.ne').mp
        exact (prime_pow_dvd_gcd_iff hn hxy hq hq2 hpos).mpr
          ⟨(Nat.ordProj_dvd (d ^ 2) q).trans hs, Or.inl hsquare⟩
      · simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hqd]
    exact (Nat.le_of_dvd hg hdiv).trans hM
  · intro q hq hq2 hqx hqy
    have hdiv := (prime_pow_dvd_gcd_iff hn hxy hq hq2 (by decide : 0 < 1)).mpr
      ⟨by simpa using hqx, Or.inr hqy⟩
    exact (Nat.le_of_dvd hg (by simpa [g, R] using hdiv)).trans hM

/-- If the square roots are at most A and the single-occurrence shared primes
are at most B, the gcd is at most A³ times the product of all primes up to B. -/
theorem gcd_le_of_square_and_shared {n x y A B : ℕ} (hn : n ≠ 0) (hxy : x * y = 2 * n)
    (hsquare : ∀ d : ℕ, Odd d → d ^ 2 ∣ x → d ≤ A)
    (hshared : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ x → ¬ q ^ 2 ∣ x → q ∣ y → q ≤ B) :
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    Nat.gcd (∏ r ∈ R, r ^ n.factorization r) x ≤ A ^ 3 * primorial B := by
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  let c := ∏ r ∈ R, r ^ n.factorization r
  let g := Nat.gcd c x
  let d := Nat.floorRoot 2 g
  change g ≤ _
  have hx : x ≠ 0 := left_ne_zero_of_mul (hxy ▸ mul_ne_zero (by decide) hn)
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_right c (Nat.pos_of_ne_zero hx)).ne'
  have hd : d ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hg⟩
  have hdx : d ^ 2 ∣ g := Nat.floorRoot_pow_dvd
  have ht : ¬ 2 ∣ g := by
    intro ht
    have hr : 2 ∈ R := mem_of_prime_dvd_prod_powers
      (fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) Nat.prime_two
      (ht.trans (Nat.gcd_dvd_left c x))
    exact (Finset.mem_filter.mp hr).2.1 rfl
  have hodd : Odd d := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => ht ((h.trans (dvd_pow_self d (by decide : 2 ≠ 0))).trans hdx)))
  have hdA := hsquare d hodd (hdx.trans (Nat.gcd_dvd_right c x))
  have hpos : 0 < d ^ 3 * primorial B :=
    Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hd) _) (primorial_pos B)
  have hdiv : g ∣ d ^ 3 * primorial B := by
    refine (Nat.factorization_prime_le_iff_dvd hg hpos.ne').mp ?_
    intro q hq
    have hdq : d.factorization q = g.factorization q / 2 := by
      simp [d, Nat.factorization_floorRoot]
    rw [Nat.factorization_mul (pow_ne_zero _ hd) (primorial_ne_zero B), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hdq]
    by_cases h1 : g.factorization q = 1
    · have hqg : q ^ 1 ∣ g := (hq.pow_dvd_iff_le_factorization hg).mpr h1.ge
      have hq2 : q ≠ 2 := by rintro rfl; exact ht (by simpa using hqg)
      have h := (prime_pow_dvd_gcd_iff hn hxy hq hq2 (by decide : 0 < 1)).mp hqg
      have hns : ¬ q ^ 2 ∣ x := by
        intro hs
        have hh : q ^ 2 ∣ g :=
          (prime_pow_dvd_gcd_iff hn hxy hq hq2 (by decide : 0 < 2)).mpr ⟨hs, Or.inl hs⟩
        have := (hq.pow_dvd_iff_le_factorization hg).mp hh
        omega
      have hqB := hshared q hq hq2 (by simpa using h.1) hns (h.2.resolve_left hns)
      have := hq.factorization_pos_of_dvd (primorial_ne_zero B) (hq.dvd_primorial_iff.mpr hqB)
      omega
    · omega
  exact (Nat.le_of_dvd hpos hdiv).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdA 3))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hbalance _
  refine ⟨A ^ 3 * primorial B, ?_⟩
  intro n hn ha hseed S R c hcard p hp
  have hpn := Finset.mem_filter.mp hp
  obtain ⟨hnpos, hprod⟩ := hbalance n hn
  let y := ∏ r ∈ n.primeFactors.erase p, (1 + r ^ n.factorization r)
  have hxy : (p + 1) * y = 2 * n := by
    have he := (Finset.mul_prod_erase n.primeFactors (fun r => 1 + r ^ n.factorization r)
      hpn.1).trans hprod
    simpa only [y, hpn.2.2, pow_one, Nat.add_comm 1 p] using he
  apply gcd_le_of_square_and_shared hnpos.ne' hxy (hA n hn ha hseed hcard p hp)
  intro q hq hq2 hqx hns hqy
  obtain ⟨r, hr, hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqy
  exact hB n hn ha hseed hcard p hp q hq hq2 hqx hns r hr hd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1_H3_R1_H2_R1
