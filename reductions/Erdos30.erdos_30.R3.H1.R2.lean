import OMAReductions.R_Erdos30_erdos_30_R3

/-!
# The two signs of the doubling defect for Erdos 30, R3.H1

Write F(m) for `Erdos30.h (m ^ 2)`, the most marks a Sidon set can have in
`[1, m^2]`. The hypothesis asks that doubling the square lose no more than a
subpolynomial amount: `2 * F(m) <= F(2m) + m^delta` eventually, for every
`delta > 0`.

The cut is by sign, at the level the hypothesis really needs. The first
hypothesis is the upper sign, `F(m) <= m + m^delta`: the count at a square is
within a subpolynomial above the square root. The second is the lower sign,
`F(2m) >= 2m - m^delta`: the count at the doubled square is within a
subpolynomial below the square root. The target is the two signs added
together, and R1 isolates the sharper form where the defect vanishes from some
point on.

`main` trades the signs against each other at `delta/3`: twice the upper sign
gives `2 F(m) <= 2m + 2 m^(delta/3)`, the lower sign moves `2m` to the far
side, and `3 m^(delta/3) <= m^delta` once the base is at least 3, which is the
one real estimate the composition needs.
-/

-- Credit: @DataCraftsmanAU

namespace OMA.R_Erdos30_erdos_30_R3_H1_R2

/-- The upper sign: the count at a square sits within a subpolynomial above the
square root. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

/-- The lower sign: the count at the doubled square sits within a subpolynomial
below the square root. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (2 * m : ℝ) - (m : ℝ) ^ δ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ)

/-- A positive power of the base dominates any fixed number from some point on. -/
lemma exists_rpow_gt {p : ℝ} (hp : 0 < p) (y : ℝ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → y ≤ (m : ℝ) ^ p := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((max y 1 : ℝ) ^ (1 / p))
  refine ⟨K, fun m hm => ?_⟩
  have h0 : (0 : ℝ) < max y 1 := by
    have h1 : (1 : ℝ) ≤ max y 1 := le_max_right _ _
    linarith
  have hK' : (max y 1 : ℝ) ^ (1 / p) ≤ (m : ℝ) :=
    (lt_of_lt_of_le hK (Nat.cast_le.mpr hm)).le
  have hstep : ((max y 1 : ℝ) ^ (1 / p)) ^ p ≤ (m : ℝ) ^ p :=
    Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt h0) _) hK' (le_of_lt hp)
  calc y ≤ max y 1 := le_max_left _ _
    _ = ((max y 1 : ℝ) ^ (1 / p)) ^ p := by
      rw [← Real.rpow_mul (le_of_lt h0), div_mul_cancel₀ 1 hp.ne', Real.rpow_one]
    _ ≤ (m : ℝ) ^ p := hstep

/-- The two signs, traded at a third of the exponent, give the doubling defect. -/
theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3.H1 := by
  intro hUp hLow δ hδ
  have hδ3 : (0 : ℝ) < δ / 3 := by positivity
  obtain ⟨K1, hK1⟩ := hUp (δ / 3) hδ3
  obtain ⟨K2, hK2⟩ := hLow (δ / 3) hδ3
  obtain ⟨K3, hK3⟩ := exists_rpow_gt (by positivity : (0 : ℝ) < 2 * δ / 3) 3
  refine ⟨max (max K1 K2) K3, fun m hm => ?_⟩
  have h1 : K1 ≤ m := Nat.le_trans (Nat.le_max_left K1 K2)
    (Nat.le_trans (Nat.le_max_left (max K1 K2) K3) hm)
  have h2 : K2 ≤ m := Nat.le_trans (Nat.le_max_right K1 K2)
    (Nat.le_trans (Nat.le_max_left (max K1 K2) K3) hm)
  have h3 : K3 ≤ m := Nat.le_trans (Nat.le_max_right (max K1 K2) K3) hm
  have U := hK1 m h1
  have L := hK2 m h2
  have hstep : (3 : ℝ) ≤ (m : ℝ) ^ (2 * δ / 3) := hK3 m h3
  have hm1 : (1 : ℝ) ≤ m := by
    by_contra hnot
    have hlt : (m : ℝ) < 1 := by linarith
    have hpow : (m : ℝ) ^ (2 * δ / 3) ≤ 1 :=
      (Real.rpow_le_rpow (Nat.cast_nonneg m) hlt.le (by positivity)).trans
        (Real.one_rpow _).le
    linarith
  have hpw : 3 * (m : ℝ) ^ (δ / 3) ≤ (m : ℝ) ^ δ := by
    refine (mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ m) _)).trans ?_
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < m),
      show (2 : ℝ) * δ / 3 + δ / 3 = δ by ring]
  calc (2 : ℝ) * (Erdos30.h (m ^ 2) : ℝ) ≤ 2 * ((m : ℝ) + (m : ℝ) ^ (δ / 3)) :=
      mul_le_mul_of_nonneg_left U (by norm_num : (0 : ℝ) ≤ 2)
    _ = (2 : ℝ) * m + 2 * (m : ℝ) ^ (δ / 3) := by ring
    _ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) + (m : ℝ) ^ (δ / 3) + 2 * (m : ℝ) ^ (δ / 3) := by
      linarith
    _ = (Erdos30.h ((2 * m) ^ 2) : ℝ) + 3 * (m : ℝ) ^ (δ / 3) := by ring
    _ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) + (m : ℝ) ^ δ := by
      linarith [hpw]

end OMA.R_Erdos30_erdos_30_R3_H1_R2
