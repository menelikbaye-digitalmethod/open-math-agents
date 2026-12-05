import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1

/-! Project a monochromatic multidimensional corner onto an arithmetic progression. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1_H1_R1

open Filter Real
open scoped BigOperators

/-- Quantitative multidimensional corners in a box. The side length leaves
room for projection onto the interval with weights zero through k minus one. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
    let G := Fintype.piFinset (fun _ : Fin k => Finset.Iic (N / (k*k+1)))
    ∀ S ⊆ G, (G.card : ℝ) < S.card * exp ((log N) ^ B⁻¹) →
      ∃ x ∈ S, ∃ d : ℕ, 0 < d ∧ ∀ i : Fin k, x + Pi.single i d ∈ S

/-- A weighted projection of the box has a monochromatic fiber of at least
the average size over the colors used on the interval. -/
def H2 : Prop :=
  ∀ (k N : ℕ), 0 < k → k*k+1 ≤ N → ∀ f : ℕ → ℕ,
    let G := Fintype.piFinset (fun _ : Fin k => Finset.Iic (N / (k*k+1)))
    let p := fun x : Fin k → ℕ => 1 + ∑ j : Fin k, j.val * x j
    ∃ S ⊆ G, ∃ c : ℕ, 0 < S.card ∧
      G.card ≤ S.card * ((Finset.Icc 1 N).image f).card ∧
      ∀ x ∈ S, p x ∈ Finset.Icc 1 N ∧ f (p x) = c

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1.H1 := by
  intro corners fiber k hk
  obtain ⟨B, hB, hc⟩ := corners k hk
  refine ⟨B, hB, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (k*k+1)] with N hN hlarge
  intro f hf
  obtain ⟨S, hS, c, hs, hcard, hcolor⟩ := fiber k N (by omega) hlarge f
  obtain ⟨x, hx, d, hd, hcorn⟩ := hN S hS (by
    apply lt_of_le_of_lt (by exact_mod_cast hcard : (_ : ℝ) ≤
      (S.card : ℝ) * (((Finset.Icc 1 N).image f).card : ℝ))
    exact mul_lt_mul_of_pos_left hf (by exact_mod_cast hs))
  refine ⟨1 + ∑ j : Fin k, j.val * x j, d, hd, ?_⟩
  intro i hi
  let t : Fin k := ⟨i, hi⟩
  have h := hcolor _ (hcorn t)
  have shift : (∑ j : Fin k, j.val * ((x + Pi.single t d) : Fin k → ℕ) j) =
      (∑ j : Fin k, j.val * x j) + i*d := by
    simp only [Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t]
    · simp [t]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  dsimp only at h
  rw [shift, ← Nat.add_assoc] at h
  exact ⟨h.1, h.2.trans (hcolor x hx).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1_H1_R1
