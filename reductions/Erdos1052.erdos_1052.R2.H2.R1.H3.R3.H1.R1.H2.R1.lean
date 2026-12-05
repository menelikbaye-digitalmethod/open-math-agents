import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R1

Decomposes Cunningham-chain edges `p < r` with `p | r + 1` among odd primes `p, r in S` for
multi-prime odd powerful cores via the odd part `ordCompl[2] (r + 1)`:
1. Since `r` is odd, `2 | r + 1` and `p | ordCompl[2] (r + 1)` with `2 * p <= r + 1`.
2. Either `ordCompl[2] (r + 1) = p` (pure binary shift `r + 1 = 2 ^ k * p`, placed in `H1`), or
   the odd quotient `ordCompl[2] (r + 1) / p >= 3` and `2 <= ordProj[2] (r + 1)` force
   `6 * p <= r + 1` with `p < ordCompl[2] (r + 1)` (rapid-descent edge, placed in `H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1

theorem cunningham_edge_dichotomy {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : p ∣ r + 1) :
    (2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p) ∨
      (6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧ p < ordCompl[2] (r + 1)) := by
  have hr_pos : 0 < r + 1 := Nat.succ_pos r
  have hrmod : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have h2_dvd_r1 : 2 ∣ r + 1 := by omega
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by norm_num)).symm
  have h2p_dvd : 2 * p ∣ r + 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd_r1 hd
  have h2p_le : 2 * p ≤ r + 1 := Nat.le_of_dvd hr_pos h2p_dvd
  have h_fac : 2 ^ (r + 1).factorization 2 * ordCompl[2] (r + 1) = r + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
  have hcop_pow : Nat.Coprime p (2 ^ (r + 1).factorization 2) :=
    (hcop.pow_left _).symm
  have hp_dvd_oc : p ∣ ordCompl[2] (r + 1) :=
    hcop_pow.dvd_of_dvd_mul_left (h_fac.symm ▸ hd)
  have hoc_pos : 0 < ordCompl[2] (r + 1) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, mul_zero] at h_fac
    omega
  have hp_le_oc : p ≤ ordCompl[2] (r + 1) := Nat.le_of_dvd hoc_pos hp_dvd_oc
  rcases eq_or_lt_of_le hp_le_oc with hoc_eq | hoc_lt
  · exact Or.inl ⟨h2p_le, hoc_eq.symm⟩
  · right
    refine ⟨?_, hd, hoc_lt⟩
    set q := ordCompl[2] (r + 1) / p
    have hoc_eq : ordCompl[2] (r + 1) = p * q := (Nat.mul_div_cancel' hp_dvd_oc).symm
    have hq_gt1 : 1 < q := by
      by_contra hle
      have hq1 : q ≤ 1 := by omega
      have : p * q ≤ p := by nlinarith [hp.two_le]
      omega
    have hndvd2 : ¬ 2 ∣ ordCompl[2] (r + 1) :=
      Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero r)
    have hq_ndvd2 : ¬ 2 ∣ q := fun h2q =>
      hndvd2 (hoc_eq ▸ dvd_mul_of_dvd_right h2q p)
    have hq_ge3 : 3 ≤ q := by omega
    have h3p_le : 3 * p ≤ ordCompl[2] (r + 1) := by
      rw [hoc_eq]
      nlinarith
    have hfac_ge1 : 1 ≤ (r + 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp h2_dvd_r1
    have hpow_ge2 : 2 ≤ 2 ^ (r + 1).factorization 2 := by
      have : 2 ^ 1 ≤ 2 ^ (r + 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) hfac_ge1
      simpa using this
    calc 6 * p = 2 * (3 * p) := by ring
      _ ≤ 2 ^ (r + 1).factorization 2 * ordCompl[2] (r + 1) :=
          Nat.mul_le_mul hpow_ge2 h3p_le
      _ = r + 1 := h_fac

/-- Pure binary Cunningham descendants `ordCompl[2] (r + 1) = p` in `S` for multi-prime cores. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M21 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)).card ≤ M21

/-- Composite-cofactor rapid-descent Cunningham descendants `6 * p <= r + 1` in `S` for multi-prime cores. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M22 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1))).card ≤ M22

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.H2 := by
  intro hH1 hH2 c hc_odd hc_pow hc_card hc225
  obtain ⟨M21, hM21⟩ := hH1 c hc_odd hc_pow hc_card hc225
  obtain ⟨M22, hM22⟩ := hH2 c hc_odd hc_pow hc_card hc225
  refine ⟨M21 + M22, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSub hSprime heq hcard
  set D := S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)
  set S1 := S.filter (fun p => ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)
  set S2 := S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
    p < ordCompl[2] (r + 1))
  have hsub : D ⊆ S1 ∪ S2 := by
    intro p hp
    obtain ⟨hpS, r, hrS, _, hpr⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := (hSprime p hpS).1
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hSub hpS)).1
    have hp2 : p ≠ 2 := by omega
    have hrp : r.Prime := (hSprime r hrS).1
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (hSub hrS)).1
    have hr2 : r ≠ 2 := by omega
    rcases cunningham_edge_dichotomy hpp hp2 hrp hr2 hpr with hbin | hcomp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, r, hrS, hbin⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, r, hrS, hcomp⟩)
  calc D.card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ M21 + M22 :=
        add_le_add (hM21 a S ha5 hS4 hSub hSprime heq hcard)
          (hM22 a S ha5 hS4 hSub hSprime heq hcard)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1
