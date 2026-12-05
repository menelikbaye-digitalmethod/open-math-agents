import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Rat

/-!
Products of at most a fixed number of factors 1 + 5/p with odd p stay a
positive distance from 5001/5000. They lie in a compact set of rationals
with odd denominators. It follows that the thick factor product already
exceeds the threshold on a bounded subset of the repeated primes.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H2.R1
-- Credit: @Max-Henning-Junghans

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1

open Filter
open scoped BigOperators Pointwise Topology

/-- A uniform gap below the thickness threshold for products of bounded length. -/
private theorem thickness_gap (m : ℕ) :
    ∃ l : ℚ, l < 5001 / 5000 ∧
      ∀ S : Finset ℕ, S.card ≤ m → (∀ p ∈ S, Odd p) →
        (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000 →
        (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ l := by
  let f : ℕ → ℚ := fun j => 1 + 5 / ((2 * j + 1 : ℕ) : ℚ)
  let C : Set ℚ := insert 1 (Set.range f)
  have hNat : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N, fun j hj => by omega⟩
  have hlim : Tendsto f atTop (𝓝 1) := by
    have hz := (tendsto_const_div_atTop_nhds_zero_nat (5 : ℚ)).comp hNat
    simpa only [f, Function.comp_apply, add_zero] using
      (tendsto_const_nhds (x := (1 : ℚ))).add hz
  have hC : IsCompact C := hlim.isCompact_insert_range
  have hCompact (k : ℕ) : IsCompact (C ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      change IsCompact ({1} : Set ℚ)
      exact isCompact_singleton
    | succ k ih => simpa only [pow_succ] using ih.mul hC
  have hCden {x : ℚ} (hx : x ∈ C) :
      ∃ n d : ℤ, d % 2 = 1 ∧ x = (n : ℚ) / (d : ℚ) := by
    rcases Set.mem_insert_iff.mp hx with h | ⟨j, rfl⟩
    · exact ⟨1, 1, by decide, by simp [h]⟩
    refine ⟨(2 * j + 1 : ℕ) + (5 : ℤ), (2 * j + 1 : ℕ), by omega, ?_⟩
    dsimp [f]
    push_cast
    have hq : (2 : ℚ) * j + 1 ≠ 0 := by positivity
    field_simp
  have hDen (k : ℕ) :
      ∀ x ∈ C ^ k, ∃ n d : ℤ, d % 2 = 1 ∧ x = (n : ℚ) / (d : ℚ) := by
    induction k with
    | zero =>
      intro x hx
      have h : x = 1 := Set.mem_one.mp (by simpa only [pow_zero] using hx)
      exact ⟨1, 1, by decide, by simp [h]⟩
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
      obtain ⟨n, d, hd, haEq⟩ := ih a ha
      obtain ⟨n', d', hd', hbEq⟩ := hCden hb
      refine ⟨n * n', d * d', ?_, ?_⟩
      · rw [Int.mul_emod, hd, hd']; decide
      · rw [haEq, hbEq, Int.cast_mul, Int.cast_mul, div_mul_div_comm]
  have hnot : (5001 / 5000 : ℚ) ∉ C ^ m := by
    intro h
    obtain ⟨n, d, hd, hEq⟩ := hDen m _ h
    have hd0 : (d : ℚ) ≠ 0 := by
      exact_mod_cast (show d ≠ 0 by omega)
    have hCross := (div_eq_div_iff (by norm_num : (5000 : ℚ) ≠ 0) hd0).mp hEq
    have hInt : (5001 : ℤ) * d = n * 5000 := by exact_mod_cast hCross
    omega
  have hOne (k : ℕ) : (1 : ℚ) ∈ C ^ k := by
    induction k with
    | zero => simp [Set.mem_one]
    | succ k ih =>
      rw [pow_succ]
      exact Set.mem_mul.mpr ⟨1, ih, 1, Set.mem_insert 1 _, one_mul _⟩
  have hProd (S : Finset ℕ) (hOdd : ∀ p ∈ S, Odd p) :
      (∏ p ∈ S, (1 + 5 / (p : ℚ))) ∈ C ^ S.card := by
    induction S using Finset.induction_on with
    | empty => simp [Set.mem_one]
    | @insert p S hp ih =>
      rw [Finset.card_insert_of_notMem hp, Finset.prod_insert hp, pow_succ]
      have hRest := ih (fun q hq => hOdd q (Finset.mem_insert_of_mem hq))
      have hFactor : (1 + 5 / (p : ℚ)) ∈ C := by
        obtain ⟨j, hj⟩ := hOdd p (Finset.mem_insert_self p S)
        exact Set.mem_insert_of_mem 1 (Set.mem_range.mpr ⟨j, by rw [hj]⟩)
      exact Set.mem_mul.mpr ⟨_, hRest, _, hFactor, mul_comm _ _⟩
  have hNhds : (C ^ m)ᶜ ∈ 𝓝 (5001 / 5000 : ℚ) :=
    (hCompact m).isClosed.isOpen_compl.mem_nhds hnot
  obtain ⟨l, u, ⟨hl, hu⟩, hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hNhds
  refine ⟨l, hl, fun S hCard hOdd hUpper => ?_⟩
  let x := ∏ p ∈ S, (1 + 5 / (p : ℚ))
  have hMem : x ∈ C ^ m := by
    rw [← Nat.add_sub_of_le hCard, pow_add]
    exact Set.mem_mul.mpr ⟨x, hProd S hOdd, 1, hOne (m - S.card), mul_one _⟩
  by_contra! hxl
  exact (hSub (show x ∈ Set.Ioo l u from ⟨hxl, hUpper.trans_lt hu⟩)) hMem

/-- Primes above a uniform cutoff can all be removed without losing thickness. -/
theorem bounded_thick_core (m : ℕ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ m → (∀ p ∈ S, Odd p) →
      5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
        5001 / 5000 < ∏ p ∈ S.filter (fun p => p ≤ B), (1 + 5 / (p : ℚ)) := by
  obtain ⟨l, hl, hGap⟩ := thickness_gap m
  let R : ℚ := 5001 / 5000
  change l < R at hl
  obtain ⟨B, hB⟩ := exists_nat_gt (5 * R / (R - l))
  have hBL := (div_lt_iff₀ (sub_pos.mpr hl)).mp hB
  refine ⟨B, ?_⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hCard hOdd hThick
    by_cases hSmall : ∀ p ∈ S, p ≤ B
    · have hEq : S.filter (fun p => p ≤ B) = S := Finset.filter_true_of_mem hSmall
      rwa [hEq]
    push Not at hSmall
    obtain ⟨z, hzS, hzB⟩ := hSmall
    let X := ∏ p ∈ S.erase z, (1 + 5 / (p : ℚ))
    have hEraseCard : (S.erase z).card ≤ m :=
      (Finset.card_le_card (Finset.erase_subset z S)).trans hCard
    have hEraseOdd (p : ℕ) (hp : p ∈ S.erase z) : Odd p := hOdd p (Finset.mem_of_mem_erase hp)
    have hEraseThick : R < X := by
      by_contra! hThin
      have hBound : X ≤ l := hGap _ hEraseCard hEraseOdd hThin
      have hRatio : (5 * R) / (z : ℚ) < R - l := by
        have hzq : (B : ℚ) < z := by exact_mod_cast hzB
        have hzpos : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
        apply (div_lt_iff₀ hzpos).mpr
        calc
          5 * R < (B : ℚ) * (R - l) := hBL
          _ < (z : ℚ) * (R - l) := mul_lt_mul_of_pos_right hzq (sub_pos.mpr hl)
          _ = (R - l) * (z : ℚ) := mul_comm _ _
      have hLe : (5 * X) / (z : ℚ) ≤ (5 * R) / (z : ℚ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hExpand : (∏ p ∈ S, (1 + 5 / (p : ℚ))) =
          X + 5 * X / (z : ℚ) := by
        rw [← Finset.mul_prod_erase S (fun p : ℕ => 1 + 5 / (p : ℚ)) hzS]
        change (1 + 5 / (z : ℚ)) * X = _
        ring
      have hStrict : R < X + 5 * X / (z : ℚ) := hExpand ▸ hThick
      linarith
    have hEq : (S.erase z).filter (fun p => p ≤ B) = S.filter (fun p => p ≤ B) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
        ⟨⟨fun he => (not_le_of_gt hzB) (he ▸ h.2), h.1⟩, h.2⟩⟩
    rw [← hEq]
    exact ih (S.erase z) (Finset.erase_ssubset hzS) hEraseCard hEraseOdd hEraseThick

private theorem donor_ne {w p e : ℕ} (hw : w.Prime) (hw2 : 2 < w)
    (hdvd : w ^ 2 ∣ p ^ (e % (w - 1)) + 1) : p ≠ w := by
  intro hp
  subst p
  have hd : w ∣ w ^ (e % (w - 1)) + 1 := (dvd_pow_self w (by decide : 2 ≠ 0)).trans hdvd
  by_cases he : e % (w - 1) = 0
  · rw [he, pow_zero] at hd
    exact (not_le_of_gt hw2) (Nat.le_of_dvd (by decide : 0 < 1 + 1) hd)
  · have h := Nat.dvd_sub hd (dvd_pow_self w he)
    rw [show w ^ (e % (w - 1)) + 1 - w ^ (e % (w - 1)) = 1 by omega] at h
    exact hw.not_dvd_one h



/-- Bound the Fermat index when the witness is a simple prime. -/
def H1 : Prop :=
  ∀ B w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    5001 / 5000 < ∏ p ∈ S.filter (fun p => p ≤ B), (1 + 5 / (p : ℚ)) → B < z →
    (∃ p ∈ n.primeFactors.erase 2, p ∉ S ∧ n.factorization p = 1 ∧ 2 * w ^ 2 ∣ p + 1) → k ≤ L

/-- Bound the Fermat index when the witness is a bounded repeated prime. -/
def H2 : Prop :=
  ∀ B w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    5001 / 5000 < ∏ p ∈ S.filter (fun p => p ≤ B), (1 + 5 / (p : ℚ)) → B < z →
    (∃ p ∈ S, p ≠ w ∧ p ≤ B ∧ ¬ w ∣ n.factorization p ∧
      p ^ (w - 1) ≡ 1 [MOD w ^ 2] ∧
      w ^ 2 ∣ p ^ (n.factorization p % (w - 1)) + 1) → k ≤ L

/-- Bound the Fermat index when the witness is a repeated prime above the cutoff. -/
def H3 : Prop :=
  ∀ B w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    5001 / 5000 < ∏ p ∈ S.filter (fun p => p ≤ B), (1 + 5 / (p : ℚ)) → B < z →
    (∃ p ∈ S, p ≠ w ∧ B < p ∧ ¬ w ∣ n.factorization p ∧
      p ^ (w - 1) ≡ 1 [MOD w ^ 2] ∧
      w ^ 2 ∣ p ^ (n.factorization p % (w - 1)) + 1) → k ≤ L

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1.H2 := by
  intro h1 h2 h3 w
  obtain ⟨B, hBounded⟩ := bounded_thick_core 44
  obtain ⟨L₁, hL₁⟩ := h1 B w
  obtain ⟨L₂, hL₂⟩ := h2 B w
  obtain ⟨L₃, hL₃⟩ := h3 B w
  refine ⟨max B (max L₁ (max L₂ L₃)), ?_⟩
  intro n hn hns S hS hS128 hRatio h4 h3n h5 h7 h19 hN h16 h64 h31 hSmall
    h223 h607 ha48 hThick hS2 hS44 hLarge hExists h1024 k t z hk ht ha hzS hz3
    hzF hzOrder hwS hwMax hwNotSeed hDonor
  by_cases hkB : k ≤ B
  · exact hkB.trans (le_max_left _ _)
  have hOdd : ∀ p ∈ S, Odd p := fun p hp =>
    ((hS p).mp hp).1.odd_of_ne_two ((hS p).mp hp).2.1
  have hThickCore := hBounded S hS44 hOdd hThick
  have hzPos : 0 < z - 1 := Nat.sub_pos_of_lt
    ((by decide : 1 < 2626).trans_le (hLarge z hzS))
  have hPow := Nat.le_of_dvd hzPos hzOrder
  have hStep := Nat.lt_two_pow_self (n := k + 2)
  have hzB : B < z := (lt_of_not_ge hkB).trans_le <|
    (Nat.le_add_right k 2).trans (hStep.le.trans (hPow.trans (Nat.sub_le z 1)))
  obtain ⟨p, hpMem, hpClass, hpExp, hpMod, hpDvd⟩ := hDonor
  have hwPrime := ((hS w).mp hwS).1
  have hpw : p ≠ w := donor_ne hwPrime
    ((by decide : 2 < 2626).trans_le (hLarge w hwS)) hpDvd
  have hFinal : k ≤ max L₁ (max L₂ L₃) := by
    by_cases hpS : p ∈ S
    · by_cases hpB : p ≤ B
      · exact (hL₂ n hn hns S hS hS128 hRatio h4 h3n h5 h7 h19 hN h16 h64 h31 hSmall h223
          h607 ha48 hThick hS2 hS44 hLarge hExists h1024 k t z hk ht ha hzS hz3 hzF hzOrder
          hwS hwMax hwNotSeed hThickCore hzB ⟨p, hpS, hpw, hpB, hpExp, hpMod, hpDvd⟩).trans
            ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hL₃ n hn hns S hS hS128 hRatio h4 h3n h5 h7 h19 hN h16 h64 h31 hSmall h223
          h607 ha48 hThick hS2 hS44 hLarge hExists h1024 k t z hk ht ha hzS hz3 hzF hzOrder
          hwS hwMax hwNotSeed hThickCore hzB ⟨p, hpS, hpw, lt_of_not_ge hpB, hpExp, hpMod, hpDvd⟩).trans
            ((le_max_right _ _).trans (le_max_right _ _))
    · have hpN := Finset.mem_of_mem_erase hpMem
      have hpPrime := Nat.prime_of_mem_primeFactors hpN
      have hpPos := hpPrime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpN)
      have hpLess : ¬ 2 ≤ n.factorization p := fun h =>
        hpS ((hS p).mpr ⟨hpPrime, Finset.ne_of_mem_erase hpMem,
          (hpPrime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
      have hpOne : n.factorization p = 1 := Nat.le_antisymm
        (Nat.lt_succ_iff.mp (lt_of_not_ge hpLess)) (Nat.succ_le_of_lt hpPos)
      exact (hL₁ n hn hns S hS hS128 hRatio h4 h3n h5 h7 h19 hN h16 h64 h31 hSmall h223
        h607 ha48 hThick hS2 hS44 hLarge hExists h1024 k t z hk ht ha hzS hz3 hzF hzOrder
        hwS hwMax hwNotSeed hThickCore hzB
        ⟨p, hpMem, hpS, hpOne, hpClass.resolve_left hpS⟩).trans (le_max_left _ _)
  exact hFinal.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1
