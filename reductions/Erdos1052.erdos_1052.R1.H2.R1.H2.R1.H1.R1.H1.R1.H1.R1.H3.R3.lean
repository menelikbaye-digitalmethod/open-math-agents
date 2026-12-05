import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @joshuadc11

/-!
Structural kernel-cardinality and seed-witness reduction for the thick `223, 607` family with
`128 ∣ padicValNat 2 n`.
Proves:
1. `kernel_card_le_44`: `S.card ≤ 44` via `prod_one_add_mul_le` with `c = 5 / 48`.
2. `exists_small_kernel_prime`: `∃ w ∈ S, 2100 ≤ w ∧ w < 25005 * S.card` (hence `w < 1100220`)
   via `one_sub_sum_mul_prod_le`.
3. `mod256` and `seed_small_partner`: the kernel witness `z ∈ S` dividing `2 ^ a + 1` satisfies
   `z % 768 = 257`, `Even (n.factorization z)`, `2100 ≤ z`, and either `25000 ≤ z` or one of three
   forced kernel pairs `(13313, 39937)`, `(17921, 10753)`, `(19457, 136193)`.
Splits `H3` into:
- `H1`: two-prime kernel (`S = {z, w}` with `z < 50010 ∨ w < 50010`).
- `H2`: multi-prime kernel (`3 ≤ S.card ≤ 44`) with bounded seed witness `z < 25005 * S.card`.
- `H3`: multi-prime kernel (`3 ≤ S.card ≤ 44`) with large seed witness `25005 * S.card ≤ z` and a
  distinct bounded kernel prime `w ∈ S` (`2100 ≤ w < 25005 * S.card`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3

open scoped BigOperators

/-- Two-prime thick kernel (`S = {z, w}`): `z` divides `2^a + 1`, `z ≡ 257 (mod 768)`,
`Even (n.factorization z)`, `min z w < 50010`, and small `z < 25000` forces one of 3 exact pairs. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ z w : ℕ, S = {z, w} → z ≠ w →
    z ∣ 2 ^ padicValNat 2 n + 1 → z % 768 = 257 → Even (n.factorization z) →
    2100 ≤ z → 2100 ≤ w → (z < 50010 ∨ w < 50010) →
    (25000 ≤ z ∨ (z = 13313 ∧ w = 39937) ∨ (z = 17921 ∧ w = 10753) ∨ (z = 19457 ∧ w = 136193)) →
    padicValNat 2 n ≤ A

/-- Multi-prime thick kernel (`3 ≤ S.card ≤ 44`) with a bounded seed witness `z ∈ S`
(`z < 25005 * S.card < 1100220`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    ∀ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 → z % 768 = 257 → Even (n.factorization z) →
    2100 ≤ z → z < 25005 * S.card →
    (25000 ≤ z ∨ (z = 13313 ∧ 39937 ∈ S) ∨ (z = 17921 ∧ 10753 ∈ S) ∨ (z = 19457 ∧ 136193 ∈ S)) →
    padicValNat 2 n ≤ A

/-- Multi-prime thick kernel (`3 ≤ S.card ≤ 44`) with a large seed witness `z ∈ S`
(`25005 * S.card ≤ z`) and a distinct small kernel prime `w ∈ S` (`2100 ≤ w < 25005 * S.card`). -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    ∀ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 → z % 768 = 257 → Even (n.factorization z) →
    25005 * S.card ≤ z →
    ∀ w ∈ S, w ≠ z → 2100 ≤ w → w < 25005 * S.card →
    padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

private lemma kernel_card_le_44 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 44 := by
  by_contra hgt
  have h45 : (45 : ℚ) ≤ S.card := by exact_mod_cast (show 45 ≤ S.card by omega)
  let a : ℕ → ℚ := fun z => ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ))
  have ha_nn : ∀ z ∈ S, 0 ≤ a z := by
    intro z hz
    have hle : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    dsimp [a]
    positivity
  have h1a : ∀ z ∈ S, 1 + a z = ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hle : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
    dsimp [a]
    field_simp [hden]
    ring
  have hle_term : ∀ z ∈ S, 1 + 5 / (z : ℚ) ≤ 1 + (5 / 48 : ℚ) * a z := by
    intro z hz
    have hle : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hzpos : (0 : ℚ) < z := by linarith
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    have hfrac : (5 : ℚ) / z ≤ (5 / 48 : ℚ) * a z := by
      dsimp [a]
      rw [div_mul_div_comm, div_le_div_iff₀ hzpos (by positivity)]
      nlinarith
    linarith
  have hprod1 : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ ∏ z ∈ S, (1 + (5 / 48 : ℚ) * a z) :=
    Finset.prod_le_prod (fun z _ => by positivity) hle_term
  have hprod2 := prod_one_add_mul_le S a (5 / 48) (by norm_num) (by norm_num) ha_nn
  have hprod_eq : ∏ z ∈ S, (1 + a z) =
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_congr rfl h1a
  rw [hprod_eq] at hprod2
  have hbound : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 1 + (5 / 48 : ℚ) * (2101 / 2097 - 1) := by
    have : (5 / 48 : ℚ) * (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) - 1) ≤
        (5 / 48 : ℚ) * (2101 / 2097 - 1) := by linarith
    linarith
  linarith

private lemma exists_small_kernel_prime {S : Finset ℕ}
    (hcard : 0 < S.card)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ w ∈ S, w < 25005 * S.card := by
  by_contra h
  push Not at h
  have hsub := one_sub_sum_mul_prod_le S (fun z => (5 : ℚ) / z) (fun _ _ => by positivity)
  have hSpos : (0 : ℚ) < S.card := by exact_mod_cast hcard
  have hsum : ∑ z ∈ S, (5 : ℚ) / z ≤ 1 / 5001 := by
    calc ∑ z ∈ S, (5 : ℚ) / z
        ≤ ∑ _z ∈ S, (5 : ℚ) / (25005 * (S.card : ℚ)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzle : (25005 * (S.card : ℚ)) ≤ z := by exact_mod_cast h z hz
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hzle
      _ = (S.card : ℚ) * ((5 : ℚ) / (25005 * (S.card : ℚ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 / 5001 := by field_simp [hSpos.ne']; ring
  nlinarith

private lemma mod256 {z a : ℕ} (hzp : z.Prime) (hz : 2 < z) (h128 : 128 ∣ a) (hd : z ∣ 2 ^ a + 1) :
    z % 256 = 1 := by
  have : Fact z.Prime := ⟨hzp⟩
  obtain ⟨m, rfl⟩ := h128
  have e1 := neg_one_of_dvd hd
  have hx128 : ((2 : ZMod z) ^ m) ^ 128 = -1 := by rw [← pow_mul, mul_comm]; exact e1
  have hord : orderOf ((2 : ZMod z) ^ m) = 2 ^ (7 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 7)
      (by rw [show (2 : ℕ) ^ 7 = 128 by norm_num, hx128]; exact neg_one_ne_one hz)
      (by rw [show (2 : ℕ) ^ (7 + 1) = 128 * 2 by norm_num, pow_mul, hx128]; norm_num)
  have hx0 : (2 : ZMod z) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hx128
    exact one_ne_zero (neg_eq_zero.mp hx128.symm)
  obtain ⟨k, hk⟩ := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have := hzp.two_le
  omega

private lemma class_root_13313 {a : ℕ} (h64 : 64 ∣ a) (hd : 13313 ∣ 2 ^ a + 1) :
    39937 ∣ 2 ^ a + 1 :=
  class_root (q := 39937) (o := 104) (t := 52) h64 hd (by decide) (by decide) rfl
    (by norm_num) (by decide)

private lemma class_root_17921 {a : ℕ} (h64 : 64 ∣ a) (hd : 17921 ∣ 2 ^ a + 1) :
    10753 ∣ 2 ^ a + 1 :=
  class_root (q := 10753) (o := 140) (t := 70) h64 hd (by decide) (by decide) rfl
    (by norm_num) (by decide)

private lemma class_root_19457 {a : ℕ} (h64 : 64 ∣ a) (hd : 19457 ∣ 2 ^ a + 1) :
    136193 ∣ 2 ^ a + 1 :=
  class_root (q := 136193) (o := 76) (t := 38) h64 hd (by decide) (by decide) rfl
    (by norm_num) (by decide)

set_option maxHeartbeats 800000 in
private lemma seed_small_partner {n z : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q)
    (hadm2 : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n) (h128 : 128 ∣ padicValNat 2 n)
    (hzS : z ∈ S) (hzd : z ∣ 2 ^ padicValNat 2 n + 1) (hz3 : z % 3 = 2) :
    z % 768 = 257 ∧ 2100 ≤ z ∧
    (25000 ≤ z ∨ (z = 13313 ∧ 39937 ∈ S) ∨ (z = 17921 ∧ 10753 ∈ S) ∨ (z = 19457 ∧ 136193 ∈ S)) := by
  have hNS : ∀ q ∈ S, q.Prime ∧ 128 ≤ q ∧ S.card + 3 ≤ q := fun q hq =>
    ⟨((hS q).mp hq).1, hadm1 q hq⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hzp : z.Prime := ((hS z).mp hzS).1
  have hzlo : 2100 ≤ z := hNb z hzS
  have hz256 : z % 256 = 1 := mod256 hzp (by omega) h128 hzd
  have hz768 : z % 768 = 257 := by omega
  refine ⟨hz768, hzlo, ?_⟩
  by_cases h25 : 25000 ≤ z
  · exact Or.inl h25
  · right
    have h0 : padicValNat 2 n ≠ 0 := by omega
    have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr h0)
    obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
    obtain ⟨S1, S5, S2, _⟩ := facts hP hK E
    have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by norm_num, h5, big_notMem hNb (by norm_num)⟩
    have h283 : ¬ 283 ∣ n := fun hd => by
      rcases hl 283 (by norm_num) hd (by norm_num) with e | e | e | e | e | e | e | e <;>
        exact absurd e (by norm_num)
    have h1051 : ¬ 1051 ∣ n := fun hd => by
      rcases hl 1051 (by norm_num) hd (by norm_num) with e | e | e | e | e | e | e | e <;>
        exact absurd e (by norm_num)
    have h64d : 64 ∣ padicValNat 2 n := (by norm_num : 64 ∣ 128).trans h128
    have hlist := z_list hzp (by omega) hzlo (by omega)
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hzd (fun hd => no_div (c := 128) (t := 13) (by norm_num) (by decide) (by decide) h128 hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 35) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 128) (t := 31) (by norm_num) (by decide) (by decide) h128 hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 37) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 77) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 89) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 128) (t := 23) (by norm_num) (by decide) (by decide) h128 hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 95) (by norm_num) (by decide) (by decide) h64d hd)
    · left
      refine ⟨rfl, ?_⟩
      by_contra hnotS
      have hq := class_root_13313 h64d hzd
      have hp := S5 39937 (by norm_num) (by norm_num) hnotS hq
      have hc := S1 1051 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) 39937 hp (by norm_num)
      exact h1051 ((hmem 1051).mp hc).2.2.1
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 107) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 128) (t := 55) (by norm_num) (by decide) (by decide) h128 hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 119) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 125) (by norm_num) (by decide) (by decide) h64d hd)
    · right; left
      refine ⟨rfl, ?_⟩
      by_contra hnotS
      have hq := class_root_17921 h64d hzd
      have hp := S5 10753 (by norm_num) (by norm_num) hnotS hq
      have hc := S1 283 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) 10753 hp (by norm_num)
      exact h283 ((hmem 283).mp hc).2.2.1
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 149) (by norm_num) (by decide) (by decide) h64d hd)
    · right; right
      refine ⟨rfl, ?_⟩
      by_contra hnotS
      have hq := class_root_19457 h64d hzd
      have hp := S5 136193 (by norm_num) (by norm_num) hnotS hq
      have h5eq := S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) 136193 hp 5 m5
        (by norm_num) (by norm_num)
      omega
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 155) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 64) (t := 167) (by norm_num) (by decide) (by decide) h64d hd)
    · exact absurd hzd (fun hd => no_div (c := 128) (t := 91) (by norm_num) (by decide) (by decide) h128 hd)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 _h4 h3 h5 h7 h19 hres _h16 _h64 h31 hl
    h223 h607 h48 hthick h2card h128 => ?_⟩
  have hNS : ∀ q ∈ S, q.Prime ∧ 128 ≤ q ∧ S.card + 3 ≤ q := fun q hq =>
    ⟨((hS q).mp hq).1, hadm1 q hq⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hcard44 : S.card ≤ 44 := kernel_card_le_44 hadm1 hadm2 hthick
  obtain ⟨⟨z, hzS, hzd, hz3⟩, heven⟩ := hres S subset_rfl hNS hadm2
  have hzeven : Even (n.factorization z) := heven z hzS hz3
  obtain ⟨hz768, hz2100, hpartner⟩ := seed_small_partner h hS hadm1 hadm2 h5 hl h48 h128 hzS hzd hz3
  have hcard_pos : 0 < S.card := Nat.lt_of_lt_of_le (by norm_num) h2card
  obtain ⟨w, hwS, hwlt⟩ := exists_small_kernel_prime hcard_pos hthick
  have hw2100 : 2100 ≤ w := hNb w hwS
  by_cases hc2 : S.card = 2
  · have herase : (S.erase z).card = 1 := by
      have h1 := Finset.card_erase_add_one hzS
      rw [hc2] at h1
      exact Nat.add_right_cancel h1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp herase
    have hSeq : S = {z, u} := by
      rw [← Finset.insert_erase hzS, hu]
    have huS : u ∈ S := by rw [hSeq]; simp
    have hzu : z ≠ u := by
      rintro rfl
      have : z ∈ S.erase z := by rw [hu]; simp
      exact (Finset.mem_erase.mp this).1 rfl
    have hu2100 : 2100 ≤ u := hNb u huS
    have hmin : z < 50010 ∨ u < 50010 := by
      rw [hc2] at hwlt
      rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl
      · exact Or.inl hwlt
      · exact Or.inr hwlt
    have hpart2 : 25000 ≤ z ∨ (z = 13313 ∧ u = 39937) ∨ (z = 17921 ∧ u = 10753) ∨
        (z = 19457 ∧ u = 136193) := by
      rcases hpartner with h25 | ⟨hzEq, hm⟩ | ⟨hzEq, hm⟩ | ⟨hzEq, hm⟩
      · exact Or.inl h25
      · rw [hSeq, Finset.mem_insert, Finset.mem_singleton, hzEq] at hm
        rcases hm with hne | heq
        · exact absurd hne (by norm_num)
        · exact Or.inr (Or.inl ⟨hzEq, heq.symm⟩)
      · rw [hSeq, Finset.mem_insert, Finset.mem_singleton, hzEq] at hm
        rcases hm with hne | heq
        · exact absurd hne (by norm_num)
        · exact Or.inr (Or.inr (Or.inl ⟨hzEq, heq.symm⟩))
      · rw [hSeq, Finset.mem_insert, Finset.mem_singleton, hzEq] at hm
        rcases hm with hne | heq
        · exact absurd hne (by norm_num)
        · exact Or.inr (Or.inr (Or.inr ⟨hzEq, heq.symm⟩))
    exact (hA1 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hres hl h48 h128 hthick
      z u hSeq hzu hzd hz768 hzeven hz2100 hu2100 hmin hpart2).trans (le_max_left _ _)
  · have h3card : 3 ≤ S.card := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h2card (Ne.symm hc2))
    by_cases hzsm : z < 25005 * S.card
    · exact (hA2 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hres hl h48 h128 hthick
        h3card hcard44 z hzS hzd hz768 hzeven hz2100 hzsm hpartner).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hzge : 25005 * S.card ≤ z := Nat.le_of_not_lt hzsm
      have hwne : w ≠ z := (Nat.lt_of_lt_of_le hwlt hzge).ne
      exact (hA3 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hres hl h48 h128 hthick
        h3card hcard44 z hzS hzd hz768 hzeven hzge w hwS hwne hw2100 hwlt).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3
