import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1

open Filter

/-- A quantitative monochromatic progression bound for exponentially many colors. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → Fin (4 ^ m), ∃ a e : ℕ, 0 < e ∧
      ∀ i < k, a + i * e < 4 ^ (m ^ D) ∧ c (a + i * e) = c a

/-- At polynomial logarithmic interval length, translates of a dense set
cover the interval using at most the square of its reciprocal density bound. -/
def H2 : Prop :=
  ∀ D : ℕ, ∀ᶠ m : ℕ in atTop,
    let N := 4 ^ (m ^ D)
    ∀ S : Finset ℕ, S ⊆ Finset.range N → N ≤ 2 ^ m * S.card →
      ∃ c : ℕ → Fin (4 ^ m), ∃ t : Fin (4 ^ m) → ℕ,
        ∀ x < N, ∃ y ∈ S, x + N = t (c x) + y

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1.H1 := by
  intro hcolor hcover k hk
  obtain ⟨D, hD, hc⟩ := hcolor k hk
  refine ⟨D, hD, ?_⟩
  filter_upwards [hc, hcover D] with m hm hw
  dsimp only
  intro S hS hd
  obtain ⟨c, t, ht⟩ := hw S hS hd
  obtain ⟨a, e, he, hprog⟩ := hm c
  have ha := (hprog 0 (by omega)).1
  simp only [Nat.zero_mul, Nat.add_zero] at ha
  obtain ⟨b, _, hb⟩ := ht a ha
  refine ⟨b, e, he, ?_⟩
  intro i hi
  obtain ⟨hlt, heq⟩ := hprog i hi
  obtain ⟨y, hy, hxy⟩ := ht _ hlt
  rw [heq] at hxy
  have : b + i * e = y := by omega
  exact this ▸ hy

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1
