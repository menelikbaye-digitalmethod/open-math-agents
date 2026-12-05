import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2
import Mathlib.NumberTheory.Primorial

/-!
For a finite set of dyadic prime intervals, count all integers with a prime factor
in one of the intervals. The primorial bound gives at most `4 * 2^j / j` primes
in `[2^j, 2^(j+1))`. Each divides at most `X / 2^j` positive integers up to `X`.

Apply this estimate at the upper end of the prime range. If `L = log₂(MT) + 1`,
the last `⌊L / (8BM + 1)⌋` intervals together cost at most `T / (2B)` block indices.
This leaves a digit obstruction problem with the prime range cut off at a
fixed exponent below one for each fixed `B` and `M`. The converse uses the
original bound on blocks of length `2M` with window parameter `2k + 2`.
Each surviving doubled block supplies its second half at the original scale.
-/

-- Credit: @UlteriorAI
namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2

open Finset

/-- An exceptional set for any finite selection of dyadic prime intervals.
The integer `a` is a common lower bound for their exponents. -/
def H1 : Prop :=
  ∀ (X a : ℕ) (J : Finset ℕ), (∀ j ∈ J, a ≤ j) →
    a * ((range X).filter fun s => ∃ p ∈ s.primeFactors, Nat.log 2 p ∈ J).card ≤
      4 * J.card * X

/-- The digit obstruction count with the highest dyadic prime intervals
omitted and an extra `T / (2B)` of room for their contribution. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ,
      let L := Nat.log 2 (M * T) + 1
      let a := L - L / (8 * B * M + 1)
      let starts := (range (M * T)).filter fun s =>
        M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ p < 2 ^ a ∧
          ∀ d ∈ Nat.digits p (s / p), 2 * d < p
      (starts.image (fun s => s / M)).card +
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / (2 * B) < T

section DyadicIntervals

private def shell (j : ℕ) : Finset ℕ :=
  (range (2 ^ (j + 1))).filter fun p => p.Prime ∧ 2 ^ j ≤ p

private lemma shell_card (j : ℕ) : j * (shell j).card ≤ 4 * 2 ^ j := by
  have sub : shell j ⊆ Nat.primesLE (2 ^ (j + 1)) := by
    intro p hp
    obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp hr).le, hprime⟩
  have hprod : (∏ p ∈ shell j, p) ≤ primorial (2 ^ (j + 1)) := by
    rw [primorial_eq_prod_primesLE]
    exact Nat.le_of_dvd (primorial_pos (2 ^ (j + 1)))
      (prod_dvd_prod_of_subset _ _ id sub)
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (j * (shell j).card) = ∏ _p ∈ shell j, 2 ^ j := by simp [pow_mul]
    _ ≤ ∏ p ∈ shell j, p := prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun _ hp => (mem_filter.mp hp).2.2)
    _ ≤ primorial (2 ^ (j + 1)) := hprod
    _ ≤ 4 ^ (2 ^ (j + 1)) := primorial_le_four_pow _
    _ = 2 ^ (4 * 2 ^ j) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      congr 1
      rw [pow_succ]
      ring

private def multiples (X j : ℕ) : Finset ℕ :=
  (shell j).biUnion fun p => (Ioc 0 X).filter fun s => p ∣ s

private lemma multiples_card (X j : ℕ) : j * (multiples X j).card ≤ 4 * X := by
  have count : (multiples X j).card ≤ (shell j).card * (X / 2 ^ j) := by
    apply card_biUnion_le_card_mul
    intro p hp
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ j)).mpr
    exact (Nat.mul_le_mul_left (X / p) (mem_filter.mp hp).2.2).trans (Nat.div_mul_le_self X p)
  calc
    j * (multiples X j).card ≤ j * ((shell j).card * (X / 2 ^ j)) :=
      Nat.mul_le_mul_left _ count
    _ = (j * (shell j).card) * (X / 2 ^ j) := by ring
    _ ≤ (4 * 2 ^ j) * (X / 2 ^ j) := Nat.mul_le_mul_right _ (shell_card j)
    _ ≤ 4 * X := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_div_le X _)

/-- The estimate does not require disjointness of the sets of multiples. -/
theorem dyadic_prime_factor_bound : H1 := by
  intro X a J ha
  have sub : ((range X).filter fun s => ∃ p ∈ s.primeFactors, Nat.log 2 p ∈ J) ⊆
      J.biUnion (multiples X) := by
    intro s hs
    obtain ⟨hr, p, hp, hj⟩ := mem_filter.mp hs
    obtain ⟨hprime, hdiv, hspos⟩ := Nat.mem_primeFactors.mp hp
    refine mem_biUnion.mpr ⟨Nat.log 2 p, hj, mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_pow_succ_log_self (by decide) _),
        hprime, Nat.pow_log_le_self _ hprime.ne_zero⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hspos, (mem_range.mp hr).le⟩, hdiv⟩
  calc
    _ ≤ a * ∑ j ∈ J, (multiples X j).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ J, a * (multiples X j).card := mul_sum ..
    _ ≤ ∑ _j ∈ J, 4 * X := sum_le_sum fun j hj =>
      (Nat.mul_le_mul_right _ (ha j hj)).trans (multiples_card X j)
    _ = 4 * J.card * X := by simp; ring

end DyadicIntervals

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2 := by
  intro bound truncated k
  obtain ⟨B, hkB, h⟩ := truncated k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, hc⟩ := h M hM hsmooth
  let X := M * T
  let L := Nat.log 2 X + 1
  let w := L / (8 * B * M + 1)
  let a := L - w
  let E := (range X).filter fun s => ∃ p ∈ s.primeFactors, Nat.log 2 p ∈ Ico a L
  let S := (range X).filter fun s =>
    M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧
      ∀ d ∈ Nat.digits p (s / p), 2 * d < p
  let U := (range X).filter fun s =>
    M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ p < 2 ^ a ∧
      ∀ d ∈ Nat.digits p (s / p), 2 * d < p
  change (U.image (fun s => s / M)).card +
    (k + 1) * (T / B + Nat.sqrt X + 1) + T / (2 * B) < T at hc
  have hB : 0 < B := by omega
  have hMp : 0 < M := by omega
  have hD : 0 < 8 * B * M := by positivity
  have hwlt : w < L := Nat.div_lt_self (by dsimp [L]; omega) (by omega)
  have ha : 0 < a := Nat.sub_pos_of_lt hwlt
  have hw : 8 * B * M * w ≤ a := by
    have hle : (8 * B * M + 1) * w ≤ L := Nat.mul_div_le _ _
    rw [Nat.add_mul, Nat.one_mul] at hle
    dsimp only [a]
    omega
  have hsize : (Ico a L).card = w := by
    rw [Nat.card_Ico]
    exact Nat.sub_sub_self hwlt.le
  have hE : a * E.card ≤ 4 * w * X := by
    simpa only [E, hsize] using bound X a (Ico a L) (fun j hj => (mem_Ico.mp hj).1)
  have hEB : E.card ≤ T / (2 * B) := by
    apply (Nat.le_div_iff_mul_le (show 0 < 2 * B by omega)).mpr
    refine Nat.le_of_mul_le_mul_left ?_ ha
    calc
      a * (E.card * (2 * B)) = 2 * B * (a * E.card) := by ring
      _ ≤ 2 * B * (4 * w * X) := Nat.mul_le_mul_left _ hE
      _ = (8 * B * M * w) * T := by dsimp only [X]; ring
      _ ≤ a * T := Nat.mul_le_mul_right _ hw
  have cover : S.image (fun s => s / M) ⊆
      U.image (fun s => s / M) ∪ E.image (fun s => s / M) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨hr, hmod, p, hp, hBp, hd⟩ := mem_filter.mp hs
    by_cases hlt : p < 2 ^ a
    · exact mem_union_left _ (mem_image.mpr
        ⟨s, mem_filter.mpr ⟨hr, hmod, p, hp, hBp, hlt, hd⟩, rfl⟩)
    · apply mem_union_right
      refine mem_image.mpr ⟨s, mem_filter.mpr ⟨hr, p, hp, mem_Ico.mpr ⟨?_, ?_⟩⟩, rfl⟩
      · exact (Nat.le_log_iff_pow_le (by decide) (Nat.prime_of_mem_primeFactors hp).ne_zero).mpr
          (Nat.le_of_not_gt hlt)
      · have hpx : p < X := (Nat.le_of_mem_primeFactors hp).trans_lt (mem_range.mp hr)
        exact Nat.log_lt_of_lt_pow (Nat.prime_of_mem_primeFactors hp).ne_zero
          (hpx.trans (Nat.lt_pow_succ_log_self (by decide) X))
  have hcard : (S.image (fun s => s / M)).card ≤ (U.image (fun s => s / M)).card + E.card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  refine ⟨T, ?_⟩
  change (S.image (fun s => s / M)).card + (k + 1) * (T / B + Nat.sqrt X + 1) < T
  omega

private lemma half_block_count {M T : ℕ} (hM : 0 < M) (S D : Finset ℕ)
    (hrange : S ⊆ range (M * 2 * T))
    (hodd : ∀ s ∈ S, s / M % 2 = 1 → s ∈ D) :
    (S.image (fun s => s / M)).card ≤ T + (D.image (fun s => s / (M * 2))).card := by
  let evens := (range T).image (fun t => 2 * t)
  let old := D.image (fun s => s / (M * 2))
  let odds := old.image (fun t => 2 * t + 1)
  have incl : S.image (fun s => s / M) ⊆ evens ∪ odds := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    have hquot : s / M / 2 = s / (M * 2) := Nat.div_div_eq_div_mul ..
    have hu : s / (M * 2) < T := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M * 2)).mpr
      rw [Nat.mul_comm]
      exact mem_range.mp (hrange hs)
    by_cases he : s / M % 2 = 0
    · exact mem_union_left _ (mem_image.mpr ⟨s / (M * 2), mem_range.mpr hu, by omega⟩)
    · have ho : s / M % 2 = 1 := by omega
      exact mem_union_right _ (mem_image.mpr
        ⟨s / (M * 2), mem_image.mpr ⟨s, hodd s hs ho, rfl⟩, by omega⟩)
  have heven : evens.card ≤ T := card_image_le.trans (by simp)
  have hoddcard : odds.card ≤ old.card := card_image_le
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add heven hoddcard))

/-- Doubling the block length pays for the extra counting margin. -/
theorem truncated_of_full (full : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2) : H2 := by
  intro k
  obtain ⟨B, hkB, h⟩ := full (2 * k + 2)
  refine ⟨B, by omega, fun M hM hsmooth => ?_⟩
  have smooth : ∀ p : ℕ, p.Prime → p ∣ M * 2 → p ≤ B := by
    intro p hp hd
    rcases hp.dvd_mul.mp hd with hm | htwo
    · exact hsmooth p hp hm
    · exact (Nat.le_of_dvd (by decide : 0 < 2) htwo).trans (by omega)
  obtain ⟨T, hc⟩ := h (M * 2) (by omega) smooth
  let X := M * 2 * T
  have hX : M * (2 * T) = X := (Nat.mul_assoc M 2 T).symm
  let L := Nat.log 2 X + 1
  let a := L - L / (8 * B * M + 1)
  let S := (range X).filter fun s =>
    M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ p < 2 ^ a ∧
      ∀ d ∈ Nat.digits p (s / p), 2 * d < p
  let D := (range X).filter fun s =>
    M * 2 ≤ s % (M * 2) + (2 * k + 2) + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧
      ∀ d ∈ Nat.digits p (s / p), 2 * d < p
  change (D.image (fun s => s / (M * 2))).card +
    (2 * k + 2 + 1) * (T / B + Nat.sqrt X + 1) < T at hc
  have hcount := half_block_count (M := M) (T := T) (by omega) S D
    (filter_subset _ _) (by
      intro s hs ho
      obtain ⟨hr, hmod, p, hp, hBp, _, hd⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hr, ?_, p, hp, hBp, hd⟩
      rw [Nat.mod_mul, ho]
      omega)
  have hdiv : 2 * T / B ≤ 2 * (T / B) + 1 := by
    rw [two_mul, two_mul, Nat.add_div (show 0 < B by omega)]
    split <;> omega
  have herr : (k + 1) * (2 * T / B + Nat.sqrt X + 1) + 2 * T / (2 * B) ≤
      (2 * k + 2 + 1) * (T / B + Nat.sqrt X + 1) := by
    rw [Nat.mul_div_mul_left T B (by decide : 0 < 2)]
    calc
      _ ≤ (k + 1) * (2 * (T / B) + 1 + Nat.sqrt X + 1) + T / B := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (k * Nat.sqrt X)]
  refine ⟨2 * T, ?_⟩
  dsimp only
  rw [hX]
  change (S.image (fun s => s / M)).card +
    (k + 1) * (2 * T / B + Nat.sqrt X + 1) + 2 * T / (2 * B) < 2 * T
  omega

theorem truncated_iff_full : H2 ↔ OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2 :=
  ⟨main dyadic_prime_factor_bound, truncated_of_full⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2
