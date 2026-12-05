import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2
import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree

/-!
# Sharpened dyadic shift `s + 4 ≤ j` and coprime-squarefree vs shared-core split for upper Aurifeuillian factor (`Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R2.H2.R2`)

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H2` (bounding `13 mod 24` prime
factors of the upper Aurifeuillian factor `M(s) = 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1` under
`M(s) * ∏_{p ∈ P} (p + 1) = (2 ^ j * d) * ∏_{p ∈ P} p`) into two hypotheses `H1` and `H2` by
proving unconditionally inside `main`:

1. **Unconditional discharge of `c ≤ 1`**: `1 < d < c` is vacuous (`K = 0`).
2. **Strict dyadic localization `M(s) < 2 ^ j * d < 2 * M(s)` and sharpened shift `s + 4 ≤ j`**:
   Since `M(s) > 2 ^ (2 * s + 1)` and `4 * d < 2 ^ s`, equality `2 ^ j * d = M(s)` is impossible,
   forcing `P.Nonempty`, `M(s) < 2 ^ j * d < 2 * M(s)`, and `s + 4 ≤ j` (`32 ≤ j`).
3. **Coprime-to-core (`Squarefree M(s)` & `M(s) ∣ ∏_P p`) vs shared-core (`1 < gcd(M(s), d)`) split**:
   - `H1` (`Nat.Coprime M(s) d`): `M(s)` divides `∏_{p ∈ P} p`, forcing `Squarefree M(s)` and
     `M(s).primeFactors ⊆ P`.
   - `H2` (`1 < Nat.gcd M(s) d`): `g = Nat.gcd M(s) d > 1` divides `c` and cancels from `M(s)` and
     `d` to yield coprime quotients `M(s) / g` and `d / g`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H2_R2

open Finset

lemma upper_aurif_odd (s : ℕ) : Odd (2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1) :=
  ⟨2 ^ s * 2 ^ s + 2 ^ s, by ring⟩

lemma upper_aurif_gt_two_sq (s : ℕ) :
    2 ^ (2 * s + 1) < 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1 := by
  have h1 : 2 ^ (2 * s + 1) = 2 * 2 ^ s * 2 ^ s := by
    rw [pow_succ, two_mul, pow_add]
    ring
  have hpos : 0 < 2 ^ s := by positivity
  omega

lemma upper_dyadic_window_and_shift {c s j d : ℕ} {P : Finset ℕ}
    (hs : 28 ≤ s) (hgap : 4 * (c + 1) ≤ 2 ^ s) (hdc : d < c)
    (hpr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hcap : (∏ p ∈ P, (p + 1)) < 2 * (∏ p ∈ P, p))
    (heq : (2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1) * (∏ p ∈ P, (p + 1)) =
      (2 ^ j * d) * (∏ p ∈ P, p)) :
    let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
    M < 2 ^ j * d ∧ 2 ^ j * d < 2 * M ∧ s + 4 ≤ j ∧ P.Nonempty := by
  intro M
  have hM_gt : 2 ^ (2 * s + 1) < M := upper_aurif_gt_two_sq s
  have hM_pos : 0 < M := by omega
  have hprod_pos : 0 < ∏ p ∈ P, p := prod_pos (fun p hp => (hpr p hp).1.pos)
  have hprod_le : (∏ p ∈ P, p) ≤ ∏ p ∈ P, (p + 1) :=
    prod_le_prod' (fun p _ => Nat.le_succ p)
  have hM_le : M ≤ 2 ^ j * d := by
    have hmul : M * (∏ p ∈ P, p) ≤ (2 ^ j * d) * (∏ p ∈ P, p) := by
      rw [← heq]
      exact Nat.mul_le_mul_left M hprod_le
    exact Nat.le_of_mul_le_mul_right hmul hprod_pos
  have h2jd_lt : 2 ^ j * d < 2 * M := by
    have hmul : (2 ^ j * d) * (∏ p ∈ P, p) < (2 * M) * (∏ p ∈ P, p) := by
      rw [← heq]
      calc
        M * (∏ p ∈ P, (p + 1)) < M * (2 * (∏ p ∈ P, p)) :=
          Nat.mul_lt_mul_of_pos_left hcap hM_pos
        _ = (2 * M) * (∏ p ∈ P, p) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hd_lt_2s2 : 4 * d < 2 ^ s := by omega
  have hne_eq : M ≠ 2 ^ j * d := by
    intro heq_M
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero, one_mul] at heq_M
      have h2s_le : 2 ^ s ≤ 2 ^ (2 * s + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h2M : 2 ∣ M := by
        rw [heq_M]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 hj0) d
      obtain ⟨k, hk⟩ := upper_aurif_odd s
      dsimp only [M] at h2M
      rw [hk] at h2M
      omega
  have hM_lt : M < 2 ^ j * d := lt_of_le_of_ne hM_le hne_eq
  have hj_ge : s + 4 ≤ j := by
    by_contra hj_lt
    have hj_le : j ≤ s + 3 := by omega
    have hpow_le : 2 ^ j ≤ 2 ^ (s + 3) := Nat.pow_le_pow_right (by decide) hj_le
    have hmul_lt : 4 * (2 ^ j * d) < 4 * 2 ^ (2 * s + 1) := by
      calc
        4 * (2 ^ j * d) = 2 ^ j * (4 * d) := by ring
        _ < 2 ^ j * 2 ^ s := Nat.mul_lt_mul_of_pos_left hd_lt_2s2 (by positivity)
        _ ≤ 2 ^ (s + 3) * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) hpow_le
        _ = 4 * 2 ^ (2 * s + 1) := by rw [pow_add, pow_succ, two_mul, pow_add]; ring
    omega
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, prod_empty, prod_empty, mul_one, mul_one] at heq
    exact hne_eq heq
  exact ⟨hM_lt, h2jd_lt, hj_ge, hP_ne⟩

lemma upper_squarefree_and_subset_of_coprime {s j d : ℕ} {P : Finset ℕ}
    (hcop : Nat.Coprime (2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1) d)
    (hpr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (heq : (2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1) * (∏ p ∈ P, (p + 1)) =
      (2 ^ j * d) * (∏ p ∈ P, p)) :
    let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
    M ∣ (∏ p ∈ P, p) ∧ Squarefree M ∧ M.primeFactors ⊆ P := by
  intro M
  have hcop2 : Nat.Coprime M (2 ^ j) :=
    (Nat.coprime_two_right.mpr (upper_aurif_odd s)).pow_right j
  have hcop_all : Nat.Coprime M (2 ^ j * d) := hcop2.mul_right hcop
  have hdvd_rhs : M ∣ (2 ^ j * d) * (∏ p ∈ P, p) := by
    rw [← heq]
    exact dvd_mul_right M _
  have hdvd_P : M ∣ ∏ p ∈ P, p := hcop_all.dvd_of_dvd_mul_left hdvd_rhs
  have hsqf_P : Squarefree (∏ p ∈ P, p) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqsq
    have hqd : q ∣ ∏ p ∈ P, p := (dvd_mul_left q q).trans hqsq
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqd
    have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq (hpr p hp).1).mp hqp
    subst hqe
    rw [← mul_prod_erase P (fun x => x) hp] at hqsq
    have hq_er : q ∣ ∏ x ∈ P.erase q, x := by
      obtain ⟨k, hk⟩ := hqsq
      have : q * (∏ x ∈ P.erase q, x) = q * (q * k) := by linear_combination hk
      have heq_er : (∏ x ∈ P.erase q, x) = q * k := Nat.eq_of_mul_eq_mul_left hq.pos this
      exact ⟨k, heq_er⟩
    obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_er
    have hre : q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r (mem_of_mem_erase hr)).1).mp hqr
    exact (mem_erase.mp hr).1 hre.symm
  have hsqf_M : Squarefree M := hsqf_P.squarefree_of_dvd hdvd_P
  have hsub : M.primeFactors ⊆ P := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqP : q ∣ ∏ p ∈ P, p := (Nat.dvd_of_mem_primeFactors hq).trans hdvd_P
    obtain ⟨p, hp, hq_dvd_p⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqP
    exact ((Nat.prime_dvd_prime_iff_eq hqp (hpr p hp).1).mp hq_dvd_p) ▸ hp
  exact ⟨hdvd_P, hsqf_M, hsub⟩

/-- Coprime-to-core branch (`Nat.Coprime M(s) d`): `M(s)` divides `∏_{p ∈ P} p`, is squarefree,
has all its prime factors inside `P`, and satisfies `s + 4 ≤ j` and `M(s) < 2 ^ j * d < 2 * M(s)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c →
    (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ((((∏ u ∈ c.primeFactors, (1 + u ^ c.factorization u))).primeFactorsList.countP
      (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3)))) ≤
      (c.primeFactorsList.countP (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3))))) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → c ≠ p ^ 2) →
    ∃ K : ℕ, ∀ s j d : ℕ, ∀ P : Finset ℕ,
      let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
      28 ≤ s → 4 * (c + 1) ≤ 2 ^ s → s + 4 ≤ j → P.Nonempty →
      Odd d → 1 < d → d < c → d ∣ c → Nat.Coprime M d →
      M ∣ (∏ p ∈ P, p) → Squarefree M → M.primeFactors ⊆ P →
      M < 2 ^ j * d → 2 ^ j * d < 2 * M →
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
      (∏ p ∈ P, (p + 1)) < 2 * (∏ p ∈ P, p) →
      M * (∏ p ∈ P, (p + 1)) = (2 ^ j * d) * (∏ p ∈ P, p) →
      M.primeFactorsList.countP (fun p => decide (p % 24 = 13)) ≤ K

/-- Shared-core gcd branch (`1 < Nat.gcd M(s) d`): `g = Nat.gcd M(s) d > 1` divides `c` and cancels
from `M(s)` and `d` to yield coprime quotients `M(s) / g` and `d / g` with `s + 4 ≤ j`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c →
    (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ((((∏ u ∈ c.primeFactors, (1 + u ^ c.factorization u))).primeFactorsList.countP
      (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3)))) ≤
      (c.primeFactorsList.countP (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3))))) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → c ≠ p ^ 2) →
    ∃ K : ℕ, ∀ s j d g : ℕ, ∀ P : Finset ℕ,
      let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
      28 ≤ s → 4 * (c + 1) ≤ 2 ^ s → s + 4 ≤ j → P.Nonempty →
      Odd d → 1 < d → d < c → d ∣ c →
      g = Nat.gcd M d → 1 < g → Odd g → g ∣ c →
      Nat.Coprime (M / g) (d / g) →
      (M / g) * (∏ p ∈ P, (p + 1)) = (2 ^ j * (d / g)) * (∏ p ∈ P, p) →
      M < 2 ^ j * d → 2 ^ j * d < 2 * M →
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
      (∏ p ∈ P, (p + 1)) < 2 * (∏ p ∈ P, p) →
      M.primeFactorsList.countP (fun p => decide (p % 24 = 13)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H2 := by
  intro h1 h2 c hcodd hpow hchg hnosq
  by_cases hc1 : c ≤ 1
  · exact ⟨0, fun s j d P _ _ _ hd1 hdc _ _ _ _ => by omega⟩
  · have hc_gt1 : 1 < c := by omega
    obtain ⟨K1, hK1⟩ := h1 c hcodd hc_gt1 hpow hchg hnosq
    obtain ⟨K2, hK2⟩ := h2 c hcodd hc_gt1 hpow hchg hnosq
    refine ⟨max K1 K2, fun s j d P hs hgap hdodd hd1 hdc hdivc hpr hcap heq => ?_⟩
    obtain ⟨hM_lt, h2jd_lt, hj_ge, hP_ne⟩ :=
      upper_dyadic_window_and_shift hs hgap hdc hpr hcap heq
    let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
    let g := Nat.gcd M d
    by_cases hg1 : g = 1
    · have hcop : Nat.Coprime M d := hg1
      obtain ⟨hdvd_P, hsqf_M, hsub_P⟩ := upper_squarefree_and_subset_of_coprime hcop hpr heq
      exact (hK1 s j d P hs hgap hj_ge hP_ne hdodd hd1 hdc hdivc hcop hdvd_P hsqf_M hsub_P
        hM_lt h2jd_lt hpr hcap heq).trans (le_max_left _ _)
    · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right M (by omega)
      have hg_gt1 : 1 < g := by omega
      have hg_dvd_M : g ∣ M := Nat.gcd_dvd_left M d
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right M d
      have hg_odd : Odd g := hdodd.of_dvd_nat hg_dvd_d
      have hg_dvd_c : g ∣ c := hg_dvd_d.trans hdivc
      have hcop_div : Nat.Coprime (M / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hred_eq : (M / g) * (∏ p ∈ P, (p + 1)) = (2 ^ j * (d / g)) * (∏ p ∈ P, p) := by
        have hM_mul : g * (M / g) = M := Nat.mul_div_cancel' hg_dvd_M
        have hd_mul : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
        have hmul : g * ((M / g) * (∏ p ∈ P, (p + 1))) =
            g * ((2 ^ j * (d / g)) * (∏ p ∈ P, p)) := by
          calc
            g * ((M / g) * (∏ p ∈ P, (p + 1))) = (g * (M / g)) * (∏ p ∈ P, (p + 1)) := by ring
            _ = M * (∏ p ∈ P, (p + 1)) := by rw [hM_mul]
            _ = (2 ^ j * d) * (∏ p ∈ P, p) := heq
            _ = (2 ^ j * (g * (d / g))) * (∏ p ∈ P, p) := by rw [hd_mul]
            _ = g * ((2 ^ j * (d / g)) * (∏ p ∈ P, p)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      exact (hK2 s j d g P hs hgap hj_ge hP_ne hdodd hd1 hdc hdivc rfl hg_gt1 hg_odd hg_dvd_c
        hcop_div hred_eq hM_lt h2jd_lt hpr hcap).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H2_R2
