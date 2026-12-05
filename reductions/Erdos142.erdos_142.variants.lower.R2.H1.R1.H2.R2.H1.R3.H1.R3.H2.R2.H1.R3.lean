import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
Behrend's 1946 lower bound, formalized as `Behrend.roth_lower_bound_explicit`
in Mathlib, gives the cubic estimate up to the stated density threshold.
The translation from `range N` to `Icc 1 N` gives the interval comparison
referenced in PR #57236. The parent reduction (PR #52907) uses a ternary
construction at the square-root scale. Its `ternary_lower_bound` also
gives positivity of the three-term extremal number on nonempty intervals.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R3

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2
  (ternary_lower_bound)

/-- The parent estimate for large intervals above the Behrend density threshold. -/
def H1 : Prop :=
  ∃ p K : ℕ, 2 ≤ p ∧ ∀ (M : ℕ) (B : Fin 4 → Finset ℕ), 0 < M →
    (∀ j, B j ⊆ range M ∧ (p - 1) * r 4 M ≤ p * (B j).card ∧
      ∀ u d, 0 < d → ¬ ∀ k < 4, u + k * d ∈ B j) →
    (∀ (j : Fin 4 → Fin 4) (u : Fin 4 → ℕ), j 0 ≠ j 1 →
      (∀ k, u k ∈ B (j k)) →
      ((j 0).val + 4 * u 0) + ((j 2).val + 4 * u 2) = 2 * ((j 1).val + 4 * u 1) →
      ((j 1).val + 4 * u 1) + ((j 3).val + 4 * u 3) = 2 * ((j 2).val + 4 * u 2) → False) →
    4 * M ≤ (∑ j, (B j).card) ^ 2 →
    4096 ≤ 4 * M →
    ((4 * M : ℕ) : ℝ) * Real.exp (-(8 / 3 : ℝ) *
      Real.sqrt (Real.log ((4 * M : ℕ) : ℝ))) < ((∑ j, (B j).card : ℕ) : ℝ) →
    (∑ j, (B j).card) ^ 3 ≤ K * (4 * M) * (r 3 (4 * M)) ^ 2

/-- The cubic estimate at or below the Behrend density threshold. -/
def H2 : Prop :=
  ∀ N s : ℕ, 4096 ≤ N →
    (s : ℝ) ≤ (N : ℝ) * Real.exp (-(8 / 3 : ℝ) * Real.sqrt (Real.log (N : ℝ))) →
    s ^ 3 ≤ N * (r 3 N) ^ 2

private theorem roth_le_r (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  classical
  obtain ⟨S, hS, hcard, hfree⟩ := rothNumberNat_spec N
  let T := S.image (fun x => x + 1)
  have hT : T ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hyN := Finset.mem_range.mp (hS hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hTfree : (T : Set ℕ).IsAPOfLengthFree 3 := by
    apply free_of_noAP (by decide)
    rintro ⟨a, d, hd, hmem⟩
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (hmem 0 (by decide))
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp (hmem 1 (by decide))
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp (hmem 2 (by decide))
    change x ∈ (S : Set ℕ) at hx
    change y ∈ (S : Set ℕ) at hy
    change z ∈ (S : Set ℕ) at hz
    have hmid : x + z = y + y := by omega
    have hmid' : z + x = y + y := by omega
    have hxy : x ≠ y := by omega
    have hxz : x ≠ z := by omega
    have hyz : y ≠ z := by omega
    unfold ThreeAPFree at hfree
    try unfold Set.Pairwise at hfree
    try simp only [two_nsmul, two_mul] at hfree
    first
    | have he := hfree hx hy hz hmid
      omega
    | have he := hfree hx hz hy hmid
      omega
    | have he := hfree x hx y hy z hz hmid
      omega
    | have he := hfree x hx z hz y hy hmid
      omega
    | solve_by_elim only [hfree, hx, hy, hz, hmid, hmid', hxy, hxz, hyz,
        Ne.symm, Eq.symm, And.left, And.right]
  have hTc : T.card = S.card := Finset.card_image_of_injective _ (by
    intro x y h
    dsimp at h
    omega)
  rw [← hcard]
  exact hTc.symm.le.trans (card_le_maxCard hT hTfree)

theorem low_total_bound : H2 := by
  intro N s hN hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show (0 : ℕ) < N by omega)
  let t := Real.sqrt (Real.log (N : ℝ))
  let a : ℝ := -(8 / 3 : ℝ) * t
  let b : ℝ := -(4 : ℝ) * t
  change (s : ℝ) ≤ (N : ℝ) * Real.exp a at hs
  have hBehrend : (N : ℝ) * Real.exp b < (rothNumberNat N : ℝ) := by
    dsimp [b, t]
    simpa only [neg_mul, mul_comm] using Behrend.roth_lower_bound_explicit hN
  have hRoth : (rothNumberNat N : ℝ) ≤ (r 3 N : ℝ) := by
    exact_mod_cast (roth_le_r N)
  have hr : (N : ℝ) * Real.exp b ≤ (r 3 N : ℝ) :=
    (hBehrend.trans_le hRoth).le
  have hexp : Real.exp a ^ 3 = Real.exp b ^ 2 := calc
    _ = Real.exp (a + a + a) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ = Real.exp (b + b) := congrArg Real.exp (by dsimp [a, b]; ring)
    _ = _ := by rw [Real.exp_add, pow_two]
  have hreal : (s : ℝ) ^ 3 ≤ (N : ℝ) * (r 3 N : ℝ) ^ 2 := calc
    _ ≤ ((N : ℝ) * Real.exp a) ^ 3 := pow_le_pow_left₀ (by positivity) hs 3
    _ = (N : ℝ) * ((N : ℝ) * Real.exp b) ^ 2 := by
      rw [mul_pow, mul_pow, hexp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hNpos.le
  exact_mod_cast hreal

private theorem small_total_bound {N s : ℕ} (hpos : 0 < N) (hN : N < 4096)
    (hs : s ≤ N) : s ^ 3 ≤ 4096 ^ 2 * N * (r 3 N) ^ 2 := by
  have hr : 1 ≤ r 3 N := by
    by_contra! h
    have hz : r 3 N = 0 := by omega
    have hb : N ≤ 0 := by simpa [hz] using ternary_lower_bound N
    omega
  have hs' : s ≤ 4096 := hs.trans hN.le
  have hr' : 1 ≤ (r 3 N) ^ 2 := by
    simpa only [one_pow] using (Nat.pow_le_pow_left hr 2)
  calc
    s ^ 3 = s ^ 2 * s := by ring
    _ ≤ 4096 ^ 2 * N := Nat.mul_le_mul (Nat.pow_le_pow_left hs' 2) hs
    _ ≤ _ := by
      simpa only [mul_one] using Nat.mul_le_mul_left (4096 ^ 2 * N) hr'

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2.H1 := by
  rintro ⟨p, K₀, hp, hlarge⟩ hlow
  let K : ℕ := max (4096 ^ 2) K₀
  have hKsmall : 4096 ^ 2 ≤ K := le_max_left _ _
  have hKlarge : K₀ ≤ K := le_max_right _ _
  refine ⟨p, K, hp, ?_⟩
  intro M B hM hB hmixed hsquare
  let N : ℕ := 4 * M
  let s : ℕ := ∑ j : Fin 4, (B j).card
  change s ^ 3 ≤ K * N * (r 3 N) ^ 2
  have weaken (C : ℕ) (hC : C ≤ K) (h : s ^ 3 ≤ C * N * (r 3 N) ^ 2) :
      s ^ 3 ≤ K * N * (r 3 N) ^ 2 :=
    h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
  by_cases hN : 4096 ≤ N
  · by_cases hdense : (N : ℝ) * Real.exp (-(8 / 3 : ℝ) *
        Real.sqrt (Real.log (N : ℝ))) < (s : ℝ)
    · exact weaken K₀ hKlarge (hlarge M B hM hB hmixed hsquare hN hdense)
    · have hone : 1 ≤ K := (show 1 ≤ (4096 : ℕ) ^ 2 by norm_num).trans hKsmall
      apply weaken 1 hone
      simpa only [one_mul] using hlow N s hN (le_of_not_gt hdense)
  · have hpos : 0 < N := by dsimp [N]; omega
    have hsum : s ≤ N := calc
      s ≤ ∑ _j : Fin 4, M := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Finset.card_range] using Finset.card_le_card (hB j).1
      _ = N := by simp [N]
    exact weaken (4096 ^ 2) hKsmall (small_total_bound hpos (lt_of_not_ge hN) hsum)

theorem from_high_density (h : H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2.H1 :=
  main h low_total_bound

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R3
