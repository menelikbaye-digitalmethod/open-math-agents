import OMAReductions.R_OeisA262824_conjecture_5_R1_H2_R1

-- Reduction OeisA262824.conjecture_5.R1.H2.R1.H2.R1 of step OeisA262824.conjecture_5.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1

private def oddShift (t : ℕ) : ℕ :=
  2 * t * (t + 1) * (2 * t ^ 2 + 2 * t + 1)

/-- For residue 0 modulo 4, use an even square root and an even fourth root. -/
def H1 : Prop :=
  ∀ m : ℕ, 2000 < m →
    ∃ a b c : ℕ, ∃ t : Fin 6,
      m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4

/-- For residue 1 modulo 4, use an even square root and an odd fourth root. -/
def H2 : Prop :=
  ∀ m : ℕ, 2000 ≤ m → m ≠ 2652 →
    ∃ a b c : ℕ, ∃ t : Fin 6,
      m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + oddShift t

/-- For residue 2 modulo 4, use an odd square root and an even fourth root. -/
def H3 : Prop :=
  ∀ m : ℕ, 2000 ≤ m → m ≠ 2123 →
    ∃ a b c : ℕ, ∃ t : Fin 6,
      m = 2 * a * (a + 1) + 2 * b ^ 3 + c ^ 3 + 4 * (t : ℕ) ^ 4

/-- For residue 3 modulo 4, use an odd square root and an odd fourth root. -/
def H4 : Prop :=
  ∀ m : ℕ, 2000 ≤ m →
    ∃ a b c : ℕ, ∃ t : Fin 6,
      m = 2 * a * (a + 1) + 2 * b ^ 3 + c ^ 3 + oddShift t

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA262824_conjecture_5_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n _ hn
  by_cases h : n = 8494
  · subst n
    exact ⟨51, 3, 6, 7, by decide⟩
  by_cases h' : n = 10609
  · subst n
    exact ⟨71, 3, 5, 0, by decide⟩
  set m := n / 4 with hm
  have hr : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases rem : n % 4
  · have he : n = 4 * m := by omega
    obtain ⟨a, b, c, t, ht⟩ := h1 m (by omega)
    refine ⟨2 * a, 2 * b, c, 2 * (t : ℕ), ?_⟩
    rw [he, ht]
    ring
  · have he : n = 4 * m + 1 := by omega
    obtain ⟨a, b, c, t, ht⟩ := h2 m (by omega) (by omega)
    refine ⟨2 * a, 2 * b, c, 2 * (t : ℕ) + 1, ?_⟩
    rw [he, ht]
    unfold oddShift
    ring
  · have he : n = 4 * m + 2 := by omega
    obtain ⟨a, b, c, t, ht⟩ := h3 m (by omega) (by omega)
    refine ⟨2 * a + 1, 2 * b, c, 2 * (t : ℕ), ?_⟩
    rw [he, ht]
    ring
  · have he : n = 4 * m + 3 := by omega
    obtain ⟨a, b, c, t, ht⟩ := h4 m (by omega)
    refine ⟨2 * a + 1, 2 * b, c, 2 * (t : ℕ) + 1, ?_⟩
    rw [he, ht]
    unfold oddShift
    ring

end OMA.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1
