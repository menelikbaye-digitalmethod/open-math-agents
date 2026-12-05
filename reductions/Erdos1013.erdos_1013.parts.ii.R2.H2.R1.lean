import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2

-- Reduction Erdos1013.erdos_1013.parts.ii.R2.H2.R1 of step Erdos1013.erdos_1013.parts.ii.R2.H2
-- Credit: @Alewawa

/-! A quadratic construction budget and a superquadratic lower bound. -/

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1

/-- A triangle-free graph of chromatic number `k` gives a quadratic vertex budget
for constructing a triangle-free graph of chromatic number `k + 1`. -/
def H1 : Prop :=
  ∃ C K : ℕ, ∀ k n : ℕ, K ≤ k →
    (∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k) →
    ∃ G : SimpleGraph (Fin (n + C * (k * k))),
      G.CliqueFree 3 ∧ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)

/-- The minimum order eventually dominates every fixed multiple of the square
of the chromatic number. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B * (k * k) ≤ Erdos1013.h3 k

private theorem minimum_attained {k : ℕ} (hk : Erdos1013.h3 k ≠ 0) :
    ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)), G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  let S : Set ℕ := {n | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}
  change sInf S ≠ 0 at hk
  change sInf S ∈ S
  apply Nat.sInf_mem
  by_contra h
  exact hk (by rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty])

theorem main : H1 → H2 → OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H2 := by
  rintro ⟨C, KG, hG⟩ hL m _hm
  obtain ⟨KL, hKL⟩ := hL (max 1 (m * C))
  refine ⟨max KG (max KL 1), ?_⟩
  intro k hk
  have hkG : KG ≤ k := by omega
  have hkL : KL ≤ k := by omega
  have hkpos : 0 < k := by omega
  have hlower := hKL k hkL
  have hpos : 0 < Erdos1013.h3 k :=
    (Nat.mul_pos (by omega : 0 < max 1 (m * C)) (Nat.mul_pos hkpos hkpos)).trans_le hlower
  obtain ⟨G, hGfree, hGchrom⟩ :=
    hG k (Erdos1013.h3 k) hkG (minimum_attained (Nat.ne_of_gt hpos))
  have hstep := Erdos1013.h3_le G hGfree hGchrom
  have hbudget : m * (C * (k * k)) ≤ Erdos1013.h3 k := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right (k * k) (le_max_right 1 (m * C))).trans hlower
  calc
    m * Erdos1013.h3 (k + 1) ≤ m * (Erdos1013.h3 k + C * (k * k)) :=
      Nat.mul_le_mul_left m hstep
    _ = m * Erdos1013.h3 k + m * (C * (k * k)) := Nat.mul_add _ _ _
    _ ≤ m * Erdos1013.h3 k + Erdos1013.h3 k := Nat.add_le_add_left hbudget _
    _ = (m + 1) * Erdos1013.h3 k := by rw [Nat.add_mul, Nat.one_mul]

end OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1
