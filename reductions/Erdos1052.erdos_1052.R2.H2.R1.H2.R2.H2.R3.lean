import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2

/-!
# Quadratic-reciprocity seed elimination, square-obstruction closure, and mod-24 split

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2` by proving unconditionally that:
1. Every odd powerful core `c` with `c.primeFactors.card = 1` has the form `c = q ^ e`
   (`q.Prime`, `q ≠ 2`, `2 ≤ e`, `q ^ e ≠ 9`), and `u = (2 ^ a + 1) * (1 + q ^ e)`.
2. Any core with an odd prime `r ≠ q` satisfying `r ^ 2 ∣ 1 + q ^ e` has an EMPTY solution set
   and is closed vacuously with `V = 0`.
3. Every prime `p ∈ S` with `3 ≤ (1 + p).factorization 2` satisfies `p % 8 = 7`, hence
   `¬ p ∣ 2 ^ a + 1` by quadratic reciprocity (2 is a square and -1 is a nonsquare in `ZMod p`).
   This eliminates ALL binary-seed divisors `p ∣ 2 ^ a + 1` (for both even and odd `a`) with
   uniform bound `2`.
4. Every `p ∈ S` dividing `1 + q ^ e` satisfies `(1 + p).factorization 2 ≤ 2 + q ^ e` (depending
   only on `c`).
5. Every remaining prime `p ∈ S` with `3 ≤ (1 + p).factorization 2` must have a shifted parent
   `r ∈ S` with `p ∣ 1 + r` and `2 * p - 1 ≤ r`, and satisfies `p % 24 = 7` (`H1`) or
   `p % 24 = 23` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3

/-- Extract `c = q ^ e` for an odd powerful integer with a single prime factor. -/
lemma exists_prime_pow_of_card_one {c : ℕ} (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) (hcard : c.primeFactors.card = 1) :
    ∃ q e : ℕ, q.Prime ∧ q ≠ 2 ∧ 2 ≤ e ∧ c = q ^ e := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨q, hqset⟩ := Finset.card_eq_one.mp hcard
  have hqmem : q ∈ c.primeFactors := hqset.symm ▸ Finset.mem_singleton_self q
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hqmem))
  refine ⟨q, c.factorization q, hqp, hq2, hpow q hqmem, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hc0
  rw [Finsupp.prod, Nat.support_factorization, hqset, Finset.prod_singleton] at hprod
  exact hprod.symm

/-- Expand `u` for `b = 2 ^ a * q ^ e`. -/
lemma u_eq_mul_of_prime_pow {a q e : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (he : 1 ≤ e) :
    let b := 2 ^ a * q ^ e
    ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r) = (2 ^ a + 1) * (1 + q ^ e) := by
  intro b
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hpf : b.primeFactors = ({2, q} : Finset ℕ) := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hqe0,
      Nat.primeFactors_prime_pow (by omega : a ≠ 0) Nat.prime_two,
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) hq]
    ext x
    simp
  have hf2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqe0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hq2.symm, add_zero]
  have hfq : b.factorization q = e := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqe0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same, zero_add]
  rw [hpf, Finset.prod_pair hq2.symm, hf2, hfq, add_comm 1 (2 ^ a)]

/-- No square of an odd prime `r ≠ q` divides the RHS `2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p`. -/
lemma no_sq_dvd_rhs {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hS : ∀ p ∈ S, p.Prime) :
    ¬ r ^ 2 ∣ 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
  intro hdvd
  have hcop2 : Nat.Coprime (r ^ 2) (2 * 2 ^ a) :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).mul_right
      (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right a)).pow_left 2
  have hcopq : Nat.Coprime (r ^ 2) (q ^ e) :=
    (((Nat.coprime_primes hr hq).mpr hrq).pow_right e).pow_left 2
  have hcop : Nat.Coprime (r ^ 2) (2 * (2 ^ a * q ^ e)) := by
    rw [show 2 * (2 ^ a * q ^ e) = (2 * 2 ^ a) * q ^ e by ring]
    exact hcop2.mul_right hcopq
  have hr2_prod : r ^ 2 ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hdvd
  have hsq : Squarefree (∏ p ∈ S, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx) (hS y hy)).mpr hxy))
      (fun x hx => (hS x hx).squarefree)
  have hru : IsUnit r := hsq r (by simpa only [sq] using hr2_prod)
  exact hr.ne_one (Nat.isUnit_iff.mp hru)

/-- A prime `p ≡ 7 (mod 8)` cannot divide `2 ^ a + 1`. -/
lemma seed_not_seven {p a : ℕ} (hp : p.Prime) (h7 : p % 8 = 7) : ¬ p ∣ 2 ^ a + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  have hs := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hsq := hs.pow a
  rw [hneg] at hsq
  have hm := FiniteField.isSquare_neg_one_iff.mp hsq
  rw [ZMod.card] at hm
  omega

/-- Branch 1: square-obstruction-free single-prime core with shifted-parent primes `p ≡ 7 (mod 24)`. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → q ^ e ≠ 9 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 7 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ 1 + q ^ e →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

/-- Branch 2: square-obstruction-free single-prime core with shifted-parent primes `p ≡ 23 (mod 24)`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → q ^ e ≠ 9 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ 1 + q ^ e →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 c hc hpow hcard hne9
  obtain ⟨q, e, hq, hq2, he2, rfl⟩ := exists_prime_pow_of_card_one hc hpow hcard
  by_cases hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e
  · obtain ⟨V1, hV1⟩ := h1 q e hq hq2 he2 hne9 hnosq
    obtain ⟨V2, hV2⟩ := h2 q e hq hq2 he2 hne9 hnosq
    refine ⟨max (max 2 (2 + q ^ e)) (max V1 V2), ?_⟩
    intro a S b u ha5 hScard hSsub hSprime hbal p hpS
    have hu : u = (2 ^ a + 1) * (1 + q ^ e) := u_eq_mul_of_prime_pow (by omega) hq hq2 (by omega)
    have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ r ∈ S, (1 + r)) =
        2 * (2 ^ a * q ^ e) * ∏ r ∈ S, r := by
      simpa only [b, hu] using hbal
    by_cases hv3 : 3 ≤ (1 + p).factorization 2
    · have h8dvd : 8 ∣ 1 + p := by
        have h23 : 2 ^ 3 ∣ 1 + p :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hv3
        simpa using h23
      have hp7 : p % 8 = 7 := by omega
      have hpPrime : p.Prime := (hSprime p hpS).1
      have hnoseed : ¬ p ∣ 2 ^ a + 1 := seed_not_seven hpPrime hp7
      by_cases hpcore : p ∣ 1 + q ^ e
      · have hple : p ≤ 1 + q ^ e := Nat.le_of_dvd (by positivity) hpcore
        have hpow_le : 2 ^ (1 + p).factorization 2 ≤ 1 + p :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (1 + p) 2)
        have hv_lt : (1 + p).factorization 2 < 2 ^ (1 + p).factorization 2 :=
          Nat.lt_two_pow_self
        have hv_le : (1 + p).factorization 2 ≤ 2 + q ^ e := by omega
        exact hv_le.trans ((le_max_right 2 (2 + q ^ e)).trans (le_max_left _ _))
      · have hpdvd_lhs : p ∣ (2 ^ a + 1) * (1 + q ^ e) * (∏ r ∈ S, (1 + r)) := by
          rw [hbal']
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) _
        have hp_prod : p ∣ ∏ r ∈ S, (1 + r) := by
          rcases hpPrime.dvd_mul.mp hpdvd_lhs with hpu | hpprod
          · rcases hpPrime.dvd_mul.mp hpu with hps | hpc
            · exact (hnoseed hps).elim
            · exact (hpcore hpc).elim
          · exact hpprod
        obtain ⟨r, hrS, hpr⟩ := (hpPrime.prime.dvd_finsetProd_iff _).mp hp_prod
        have hr_ge : 2 * p - 1 ≤ r := by
          have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (hSsub hrS)).1
          have hrOdd : Odd r := (hSprime r hrS).1.odd_of_ne_two (by omega)
          have h2dvd : 2 ∣ 1 + r := by obtain ⟨k, hk⟩ := hrOdd; exact ⟨k + 1, by omega⟩
          have hcop : Nat.Coprime 2 p :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have h2p : 2 * p ∣ 1 + r := hcop.mul_dvd_of_dvd_of_dvd h2dvd hpr
          have h2ple : 2 * p ≤ 1 + r := Nat.le_of_dvd (by omega) h2p
          omega
        have hparent : ∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r := ⟨r, hrS, hpr, hr_ge⟩
        have hp3 : p % 3 ≠ 0 := by
          intro h0
          have hdvd3 : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
          have heq3 : p = 3 := (hpPrime.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdvd3
          omega
        have hmod24 : p % 24 = 7 ∨ p % 24 = 23 := by omega
        rcases hmod24 with h24_7 | h24_23
        · exact (hV1 a S ha5 hScard hSsub hSprime hbal p hpS hv3 h24_7 hnoseed hpcore hparent).trans
            ((le_max_left V1 V2).trans (le_max_right _ _))
        · exact (hV2 a S ha5 hScard hSsub hSprime hbal p hpS hv3 h24_23 hnoseed hpcore hparent).trans
            ((le_max_right V1 V2).trans (le_max_right _ _))
    · have hv2 : (1 + p).factorization 2 ≤ 2 := by omega
      exact hv2.trans ((le_max_left 2 (2 + q ^ e)).trans (le_max_left _ _))
  · refine ⟨0, ?_⟩
    push Not at hnosq
    obtain ⟨r, hr, hr2, hrq, hr2_dvd⟩ := hnosq
    intro a S b u ha5 _ _ hSprime hbal
    have hu : u = (2 ^ a + 1) * (1 + q ^ e) := u_eq_mul_of_prime_pow (by omega) hq hq2 (by omega)
    have hbal' : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by
      simpa only [b, hu] using hbal
    have hr2_rhs : r ^ 2 ∣ 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p :=
      hbal' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr2_dvd _) _
    exact (no_sq_dvd_rhs hq hr hr2 hrq (fun p hp => (hSprime p hp).1) hr2_rhs).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3
