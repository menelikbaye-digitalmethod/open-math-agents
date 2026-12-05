import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1

-- Reduction Erdos325.erdos_325.variants.weaker.R1.H1.R1
-- Credit: @kamijyojapan

/-!
For exponents from 3 to 25, count equal sums in a positive box. A collision
with a shared coordinate cancels to an equality of two sums of two powers.
For this part there are nine choices of common positions and at most B choices
for their value. In the remaining equation, fix a nonzero difference
a^k - c^k = d^k - b^k. Then |d - b| divides |a^k - c^k|, and for a fixed
positive gap h the function n ↦ (n+h)^k - n^k is strictly increasing.
Thus the usual divisor bound gives a route to the shared-coordinate estimate.
The other collisions have disjoint coordinate sets. Separate bounds for
these two counts imply the desired lower bound by finite Cauchy–Schwarz.
Both moment bounds are hypotheses.
-/

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1

open Finset Filter Asymptotics

/-- Disjoint-coordinate collisions in the positive box. -/
def H1 : Prop :=
  ∀ δ > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C ≥ (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
    let S := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B
    let f := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
    let digits := fun t : ℕ × ℕ × ℕ => ({t.1, t.2.1, t.2.2} : Finset ℕ)
    let E := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
    ((E.filter (fun p => Disjoint (digits p.1) (digits p.2))).card : ℝ) ≤
      C * (B : ℝ) ^ 3 * (B : ℝ) ^ δ

/-- Collisions with a shared coordinate in the positive box. -/
def H2 : Prop :=
  ∀ δ > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C ≥ (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
    let S := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B
    let f := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
    let digits := fun t : ℕ × ℕ × ℕ => ({t.1, t.2.1, t.2.2} : Finset ℕ)
    let E := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
    ((E.filter (fun p => ¬ Disjoint (digits p.1) (digits p.2))).card : ℝ) ≤
      C * (B : ℝ) ^ 3 * (B : ℝ) ^ δ

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R1.H1 := by
  intro h₁ h₂ ε hε k hk hk'
  obtain ⟨C, hC, h₁⟩ := h₁ ε hε k hk hk'
  obtain ⟨D, hD, h₂⟩ := h₂ ε hε k hk hk'
  refine IsBigO.of_bound (216 * (C + D)) ?_
  filter_upwards [eventually_ge_atTop (6 ^ k)] with x hx
  obtain ⟨B, hB, hBx, hxB⟩ := OMA.R_Erdos325_erdos_325_variants_weaker_R1.exists_B k (by omega) x hx
  let S := Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B
  let f := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
  let E := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  let digits := fun t : ℕ × ℕ × ℕ => ({t.1, t.2.1, t.2.2} : Finset ℕ)
  let P := fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => Disjoint (digits p.1) (digits p.2)
  have hsplit : ((E.filter P).card : ℝ) + (E.filter (fun p => ¬ P p)).card = E.card := by
    exact_mod_cast E.card_filter_add_card_filter_not P
  have hE : (E.card : ℝ) ≤ (C + D) * (B : ℝ) ^ 3 * (B : ℝ) ^ ε := calc
    _ = _ := hsplit.symm
    _ ≤ _ := add_le_add (h₁ B hB) (h₂ B hB)
    _ = _ := by ring
  have hCS := OMA.R_Erdos325_erdos_325_variants_weaker_R1.card_sq_le_card_image_mul S f
  have hcard : S.card = B ^ 3 := OMA.R_Erdos325_erdos_325_variants_weaker_R1.card_cube B
  rw [hcard] at hCS
  have hCS' : ((B : ℝ) ^ 3) ^ 2 ≤ ((S.image f).card : ℝ) * E.card := by
    exact_mod_cast hCS
  have hI : ((S.image f).card : ℝ) ≤ (Erdos325.cardIsSumThreePowerBelow k x : ℝ) := by
    exact_mod_cast OMA.R_Erdos325_erdos_325_variants_weaker_R1.card_image_le k B x hBx
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hEnergy := mul_le_mul hI hE (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbox : (B : ℝ) ^ 3 ≤ (C + D) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) *
      (B : ℝ) ^ ε := by
    apply le_of_mul_le_mul_right (a := (B : ℝ) ^ 3) _ (by positivity)
    calc
      (B : ℝ) ^ 3 * (B : ℝ) ^ 3 = ((B : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ _ := hCS'.trans hEnergy
      _ = _ := by ring
  have hsmall : B ≤ x := by
    have hBk : B ≤ B ^ k := le_self_pow₀ hB (by omega)
    omega
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ B)
    (show (B : ℝ) ≤ x by exact_mod_cast hsmall) hε.le
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_sub hxpos, div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
  calc
    (x : ℝ) ^ (3 / k : ℝ) ≤ 216 * (B : ℝ) ^ 3 := hxB
    _ ≤ _ := mul_le_mul_of_nonneg_left hbox (by norm_num : (0 : ℝ) ≤ 216)
    _ ≤ 216 * ((C + D) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) * (x : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)
    _ = _ := by ring

end OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1
