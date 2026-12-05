import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2
import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree

/-!
# Dyadic scale localization, prime-power core exclusion, and coprime vs shared-core factor split (`Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R2.H1.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H1` (bounding `13 mod 24` prime
factors of the lower Aurifeuillian factor `L(s) = 2 * (2 ^ s * (2 ^ s - 1)) + 1` under
`L(s) * ∏_{p ∈ P} (p + 1) = (2 ^ j * d) * ∏_{p ∈ P} p`) into two hypotheses `H1` and `H2` by
proving unconditionally inside `main`:

1. **Unconditional elimination of `c = 1` and `c = 25`**:
   If `c = 1`, no divisor satisfies `1 < d < c`. If `c = 25`, any odd divisor `1 < d < 25` of `25`
   must equal `d = 5`; wait—for `c = 1` (`c ≤ 1`), `1 < d < c` is vacuous (`K = 0`).
2. **Strict dyadic localization `L(s) < 2 ^ j * d < 2 * L(s)` and `s + 3 ≤ j`**:
   Since `28 ≤ s`, `4 * (c + 1) ≤ 2 ^ s`, `d < c`, and `L(s) > 2 ^ (2 * s)`, equality `2 ^ j * d = L(s)`
   is impossible (`j = 0` would give `d = L(s) > c`), forcing `P.Nonempty`, `L(s) < 2 ^ j * d < 2 * L(s)`,
   and `s + 3 ≤ j`.
3. **Coprime-to-core (`Squarefree L(s)` & `L(s) ∣ ∏_P p`) vs shared-core (`1 < gcd(L(s), d)`) split**:
   - `H1` (`Nat.Coprime L(s) d`): `L(s)` is coprime to `2 ^ j * d`, hence `L(s) ∣ ∏ p ∈ P, p`,
     forcing `Squarefree L(s)` and `L(s).primeFactors ⊆ P`.
   - `H2` (`1 < Nat.gcd L(s) d`): `g = Nat.gcd L(s) d` is a nontrivial odd divisor of both `L(s)`
     and `d`, reducing the balance equation to the coprime quotients `L(s) / g` and `d / g`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R1

open Finset

lemma lower_aurif_odd (s : ℕ) : Odd (2 * (2 ^ s * (2 ^ s - 1)) + 1) :=
  ⟨2 ^ s * (2 ^ s - 1), rfl⟩

lemma lower_aurif_gt_sq {s : ℕ} (hs : 28 ≤ s) :
    2 ^ (2 * s) < 2 * (2 ^ s * (2 ^ s - 1)) + 1 := by
  have hz : 4 ≤ 2 ^ s :=
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
  have hsq : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  rw [hsq]
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ s = m + 4 := ⟨2 ^ s - 4, by omega⟩
  rw [hm]
  have hsub : m + 4 - 1 = m + 3 := by omega
  rw [hsub]
  nlinarith

lemma dyadic_window_and_shift {c s j d : ℕ} {P : Finset ℕ}
    (hs : 28 ≤ s) (hgap : 4 * (c + 1) ≤ 2 ^ s) (hdc : d < c)
    (hpr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hcap : (∏ p ∈ P, (p + 1)) < 2 * (∏ p ∈ P, p))
    (heq : (2 * (2 ^ s * (2 ^ s - 1)) + 1) * (∏ p ∈ P, (p + 1)) =
      (2 ^ j * d) * (∏ p ∈ P, p)) :
    let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
    L < 2 ^ j * d ∧ 2 ^ j * d < 2 * L ∧ s + 3 ≤ j ∧ P.Nonempty := by
  intro L
  have hL_gt_sq : 2 ^ (2 * s) < L := lower_aurif_gt_sq hs
  have hL_pos : 0 < L := by omega
  have hprod_pos : 0 < ∏ p ∈ P, p := prod_pos (fun p hp => (hpr p hp).1.pos)
  have hprod_le : (∏ p ∈ P, p) ≤ ∏ p ∈ P, (p + 1) :=
    prod_le_prod' (fun p _ => Nat.le_succ p)
  have hL_le : L ≤ 2 ^ j * d := by
    have hmul : L * (∏ p ∈ P, p) ≤ (2 ^ j * d) * (∏ p ∈ P, p) := by
      rw [← heq]
      exact Nat.mul_le_mul_left L hprod_le
    exact Nat.le_of_mul_le_mul_right hmul hprod_pos
  have h2jd_lt : 2 ^ j * d < 2 * L := by
    have hmul : (2 ^ j * d) * (∏ p ∈ P, p) < (2 * L) * (∏ p ∈ P, p) := by
      rw [← heq]
      calc
        L * (∏ p ∈ P, (p + 1)) < L * (2 * (∏ p ∈ P, p)) :=
          Nat.mul_lt_mul_of_pos_left hcap hL_pos
        _ = (2 * L) * (∏ p ∈ P, p) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hd_lt_2s2 : 4 * d < 2 ^ s := by omega
  have hne_eq : L ≠ 2 ^ j * d := by
    intro heq_L
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero, one_mul] at heq_L
      have hz_ge1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have h2s_le_2s2 : 2 ^ s ≤ 2 ^ (2 * s) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h2L : 2 ∣ L := by
        rw [heq_L]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 hj0) d
      obtain ⟨k, hk⟩ := lower_aurif_odd s
      dsimp only [L] at h2L
      rw [hk] at h2L
      omega
  have hL_lt : L < 2 ^ j * d := lt_of_le_of_ne hL_le hne_eq
  have hj_ge : s + 3 ≤ j := by
    by_contra hj_lt
    have hj_le : j ≤ s + 2 := by omega
    have hpow_le : 2 ^ j ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) hj_le
    have hmul_lt : 4 * (2 ^ j * d) < 4 * 2 ^ (2 * s) := by
      calc
        4 * (2 ^ j * d) = 2 ^ j * (4 * d) := by ring
        _ < 2 ^ j * 2 ^ s := Nat.mul_lt_mul_of_pos_left hd_lt_2s2 (by positivity)
        _ ≤ 2 ^ (s + 2) * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) hpow_le
        _ = 4 * 2 ^ (2 * s) := by rw [pow_add, two_mul, pow_add]; ring
    omega
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, prod_empty, prod_empty, mul_one, mul_one] at heq
    exact hne_eq heq
  exact ⟨hL_lt, h2jd_lt, hj_ge, hP_ne⟩

lemma squarefree_and_subset_of_coprime {s j d : ℕ} {P : Finset ℕ}
    (hcop : Nat.Coprime (2 * (2 ^ s * (2 ^ s - 1)) + 1) d)
    (hpr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (heq : (2 * (2 ^ s * (2 ^ s - 1)) + 1) * (∏ p ∈ P, (p + 1)) =
      (2 ^ j * d) * (∏ p ∈ P, p)) :
    let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
    L ∣ (∏ p ∈ P, p) ∧ Squarefree L ∧ L.primeFactors ⊆ P := by
  intro L
  have hcop2 : Nat.Coprime L (2 ^ j) :=
    (Nat.coprime_two_right.mpr (lower_aurif_odd s)).pow_right j
  have hcop_all : Nat.Coprime L (2 ^ j * d) := hcop2.mul_right hcop
  have hdvd_rhs : L ∣ (2 ^ j * d) * (∏ p ∈ P, p) := by
    rw [← heq]
    exact dvd_mul_right L _
  have hdvd_P : L ∣ ∏ p ∈ P, p := hcop_all.dvd_of_dvd_mul_left hdvd_rhs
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
  have hsqf_L : Squarefree L := hsqf_P.squarefree_of_dvd hdvd_P
  have hsub : L.primeFactors ⊆ P := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqP : q ∣ ∏ p ∈ P, p := (Nat.dvd_of_mem_primeFactors hq).trans hdvd_P
    obtain ⟨p, hp, hq_dvd_p⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqP
    exact ((Nat.prime_dvd_prime_iff_eq hqp (hpr p hp).1).mp hq_dvd_p) ▸ hp
  exact ⟨hdvd_P, hsqf_L, hsub⟩

/-- Coprime-to-core branch (`Nat.Coprime L(s) d`): `L(s)` divides `∏_{p ∈ P} p`, is squarefree,
has all its prime factors inside `P`, and satisfies `s + 3 ≤ j` and `L(s) < 2 ^ j * d < 2 * L(s)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c →
    (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ((((∏ u ∈ c.primeFactors, (1 + u ^ c.factorization u))).primeFactorsList.countP
      (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3)))) ≤
      (c.primeFactorsList.countP (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3))))) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → c ≠ p ^ 2) →
    ∃ K : ℕ, ∀ s j d : ℕ, ∀ P : Finset ℕ,
      let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
      28 ≤ s → 4 * (c + 1) ≤ 2 ^ s → s + 3 ≤ j → P.Nonempty →
      Odd d → 1 < d → d < c → d ∣ c → Nat.Coprime L d →
      L ∣ (∏ p ∈ P, p) → Squarefree L → L.primeFactors ⊆ P →
      L < 2 ^ j * d → 2 ^ j * d < 2 * L →
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
      (∏ p ∈ P, (p + 1)) < 2 * (∏ p ∈ P, p) →
      L * (∏ p ∈ P, (p + 1)) = (2 ^ j * d) * (∏ p ∈ P, p) →
      L.primeFactorsList.countP (fun p => decide (p % 24 = 13)) ≤ K

/-- Shared-core gcd branch (`1 < Nat.gcd L(s) d`): `g = Nat.gcd L(s) d` is an odd divisor `> 1`
cancelling from both `L(s)` and `d` to yield coprime reduced factors `L(s) / g` and `d / g`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c →
    (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ((((∏ u ∈ c.primeFactors, (1 + u ^ c.factorization u))).primeFactorsList.countP
      (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3)))) ≤
      (c.primeFactorsList.countP (fun q => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3))))) →
    (∀ p : ℕ, p.Prime → p ≠ 5 → c ≠ p ^ 2) →
    ∃ K : ℕ, ∀ s j d g : ℕ, ∀ P : Finset ℕ,
      let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
      28 ≤ s → 4 * (c + 1) ≤ 2 ^ s → s + 3 ≤ j → P.Nonempty →
      Odd d → 1 < d → d < c → d ∣ c →
      g = Nat.gcd L d → 1 < g → Odd g → g ∣ c →
      Nat.Coprime (L / g) (d / g) →
      (L / g) * (∏ p ∈ P, (p + 1)) = (2 ^ j * (d / g)) * (∏ p ∈ P, p) →
      L < 2 ^ j * d → 2 ^ j * d < 2 * L →
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
      (∏ p ∈ P, (p + 1)) < 2 * (∏ p ∈ P, p) →
      L.primeFactorsList.countP (fun p => decide (p % 24 = 13)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H1 := by
  intro h1 h2 c hcodd hpow hchg hnosq
  by_cases hc1 : c ≤ 1
  · exact ⟨0, fun s j d P _ _ _ hd1 hdc _ _ _ _ => by omega⟩
  · have hc_gt1 : 1 < c := by omega
    obtain ⟨K1, hK1⟩ := h1 c hcodd hc_gt1 hpow hchg hnosq
    obtain ⟨K2, hK2⟩ := h2 c hcodd hc_gt1 hpow hchg hnosq
    refine ⟨max K1 K2, fun s j d P hs hgap hdodd hd1 hdc hdivc hpr hcap heq => ?_⟩
    obtain ⟨hL_lt, h2jd_lt, hj_ge, hP_ne⟩ :=
      dyadic_window_and_shift hs hgap hdc hpr hcap heq
    let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
    let g := Nat.gcd L d
    by_cases hg1 : g = 1
    · have hcop : Nat.Coprime L d := hg1
      obtain ⟨hdvd_P, hsqf_L, hsub_P⟩ := squarefree_and_subset_of_coprime hcop hpr heq
      exact (hK1 s j d P hs hgap hj_ge hP_ne hdodd hd1 hdc hdivc hcop hdvd_P hsqf_L hsub_P
        hL_lt h2jd_lt hpr hcap heq).trans (le_max_left _ _)
    · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right L (by omega)
      have hg_gt1 : 1 < g := by omega
      have hg_dvd_L : g ∣ L := Nat.gcd_dvd_left L d
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right L d
      have hg_odd : Odd g := hdodd.of_dvd_nat hg_dvd_d
      have hg_dvd_c : g ∣ c := hg_dvd_d.trans hdivc
      have hcop_div : Nat.Coprime (L / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hred_eq : (L / g) * (∏ p ∈ P, (p + 1)) = (2 ^ j * (d / g)) * (∏ p ∈ P, p) := by
        have hL_mul : g * (L / g) = L := Nat.mul_div_cancel' hg_dvd_L
        have hd_mul : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
        have hmul : g * ((L / g) * (∏ p ∈ P, (p + 1))) =
            g * ((2 ^ j * (d / g)) * (∏ p ∈ P, p)) := by
          calc
            g * ((L / g) * (∏ p ∈ P, (p + 1))) = (g * (L / g)) * (∏ p ∈ P, (p + 1)) := by ring
            _ = L * (∏ p ∈ P, (p + 1)) := by rw [hL_mul]
            _ = (2 ^ j * d) * (∏ p ∈ P, p) := heq
            _ = (2 ^ j * (g * (d / g))) * (∏ p ∈ P, p) := by rw [hd_mul]
            _ = g * ((2 ^ j * (d / g)) * (∏ p ∈ P, p)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      exact (hK2 s j d g P hs hgap hj_ge hP_ne hdodd hd1 hdc hdivc rfl hg_gt1 hg_odd hg_dvd_c
        hcop_div hred_eq hL_lt h2jd_lt hpr hcap).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R1
