import OMAReductions.R_OeisA219791_conjecture_1_R1

-- Reduction OeisA219791.conjecture_1.R1.H2.R1 of step OeisA219791.conjecture_1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA219791_conjecture_1_R1_H2_R1

/-- For totals `4 * m`, center the two even summands at `2 * m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2500000 < m →
    ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m ^ 2 - d ^ 2) ^ 2 + 1)

/-- For totals `4 * m + 2`, halve the even summands to obtain an odd total. -/
def H2 : Prop :=
  ∀ m : ℕ, 2500000 ≤ m →
    ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m * (m + 1) - d * (d + 1)) ^ 2 + 1)

/-- For odd totals `2 * m + 1`, center the summands at `m` and `m + 1`. -/
def H3 : Prop :=
  ∀ m : ℕ, 5000000 ≤ m →
    ∃ d : ℕ, d < m ∧ Nat.Prime ((m * (m + 1) - d * (d + 1)) ^ 2 + 1)

private theorem centered_product (m d b : ℕ) (hd : d ≤ m) :
    (m - d) * (m + d + b) = m * (m + b) - d * (d + b) := by
  apply Nat.eq_sub_of_add_eq
  have hm : m = (m - d) + d := (Nat.sub_add_cancel hd).symm
  generalize m - d = z at *
  rw [hm]
  ring

private theorem pos_of_partition {n x y : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hsum : x + y = n) (hp : Nat.Prime ((x * y) ^ 2 + 1)) :
    0 < OeisA219791.a n := by
  rw [OeisA219791.a, Finset.card_pos]
  exact ⟨x, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by simpa only [show n - x = y by omega] using hp⟩⟩

private theorem pos_of_even_partition {m d b : ℕ} (hd : d < m)
    (hp : Nat.Prime (16 * (m * (m + b) - d * (d + b)) ^ 2 + 1)) :
    0 < OeisA219791.a (2 * (2 * m + b)) := by
  refine pos_of_partition (x := 2 * (m - d)) (y := 2 * (m + d + b))
    (by omega) (by omega) (by omega) ?_
  have hprod : (2 * (m - d)) * (2 * (m + d + b)) =
      4 * (m * (m + b) - d * (d + b)) := by
    rw [← centered_product m d b hd.le]
    ring
  rw [hprod, mul_pow]
  exact hp

theorem main : H1 → H2 → H3 → OMA.R_OeisA219791_conjecture_1_R1.H2 := by
  intro h₁ h₂ h₃ n _ _ _ _ _ hn
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 :=
    ⟨n / 2, by omega⟩
  · obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, k = 2 * m ∨ k = 2 * m + 1 :=
      ⟨k / 2, by omega⟩
    · obtain ⟨d, hd, hp⟩ := h₁ m (by omega)
      apply pos_of_even_partition (b := 0) hd
      simpa [pow_two] using hp
    · obtain ⟨d, hd, hp⟩ := h₂ m (by omega)
      exact pos_of_even_partition hd hp
  · obtain ⟨d, hd, hp⟩ := h₃ k (by omega)
    refine pos_of_partition (x := k - d) (y := k + d + 1)
      (by omega) (by omega) (by omega) ?_
    rwa [centered_product k d 1 hd.le]

end OMA.R_OeisA219791_conjecture_1_R1_H2_R1
