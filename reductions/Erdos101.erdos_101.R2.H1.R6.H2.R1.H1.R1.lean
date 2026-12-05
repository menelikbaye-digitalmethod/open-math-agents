import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R1

/-! Rescaling the point representatives makes the three mixed coefficients cancel. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

/-- Seek a common linear relation after rescaling the homogeneous point
representatives. Count supporting lines before selecting any witnesses. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ,
    ∀ (S B : Finset ℝ²) (D : ℕ),
    let L := linesWithPointsFor 4 (S : Set ℝ²)
    let deg := fun p : ℝ² => (L ∩ {l : AffineSubspace ℝ ℝ² | p ∈ l}).ncard
    N ≤ S.card → B ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ B.card → η * (S.card : ℝ) ^ 2 ≤ L.ncard →
    η * S.card ≤ D → 3 * D ≤ S.card → (∀ p ∈ S, η * S.card ≤ deg p) →
    (∀ p ∈ B, D ≤ deg p ∧ deg p < 2 * D) →
    ∃ (M : Finset (AffineSubspace ℝ ℝ²)) (r : S → ℝˣ) (u v : ℝˣ),
      σ * (S.card : ℝ) ^ 2 ≤ M.card ∧ ∀ l ∈ M, l ∈ L ∧
        ∃ x y z : S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ l = line[ℝ, (x : ℝ²), (y : ℝ²)] ∧
          (u * r x : ℝˣ).val + (v * r y : ℝˣ).val = (r z).val ∧
          (u * r x : ℝˣ).val • (x : ℝ²) + (v * r y : ℝˣ).val • (y : ℝ²) =
            (r z).val • (z : ℝ²)

/-- A nondegenerate affine relation makes every pair determine its line.
One witness per supporting line therefore gives disjoint pair projections. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (M : Finset (AffineSubspace ℝ ℝ²)) (a b : S → S → ℝˣ),
    let P := fun (x y z : S) => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (a x z : ℝ) + (b y z : ℝ) = 1 ∧
      (a x z : ℝ) • (x : ℝ²) + (b y z : ℝ) • (y : ℝ²) = (z : ℝ²)
    (∀ l ∈ M, ∃ x y z : S, l = line[ℝ, (x : ℝ²), (y : ℝ²)] ∧ P x y z) →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ M.card ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      ∀ e ∈ T, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ M ∧ P e.1 e.2.1 e.2.2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1.H1 := by
  intro geometry mark η hη hsmall
  obtain ⟨σ, hσ, N, hg⟩ := geometry η hη hsmall
  refine ⟨1, 0, σ, hσ, N, ?_⟩
  intro S B D L deg hn hBS h5 hB hL hD h3 hmin hreg
  obtain ⟨M, r, u, v, hsize, hM⟩ := hg S B D hn hBS h5 hB hL hD h3 hmin hreg
  let a (x z : S) := u * r x / r z
  let b (y z : S) := v * r y / r z
  let d (x y : S) := v * r y / (u * r x)
  obtain ⟨T, hd, hc, hi, ht⟩ := mark S M a b (by
    intro l hl
    obtain ⟨x, y, z, hxy, hxz, hyz, he, hs, hp⟩ := (hM l hl).2
    refine ⟨x, y, z, he, hxy, hxz, hyz, ?_, ?_⟩
    · simp only [a, b, Units.val_div_eq_div_val, ← add_div, hs, div_self (r z).ne_zero]
    · have hh := congrArg (fun p : ℝ² => (r z).val⁻¹ • p) hp
      simp only [a, b, Units.val_div_eq_div_val]
      simpa only [div_eq_inv_mul, smul_add, smul_smul,
        inv_mul_cancel₀ (r z).ne_zero, one_smul] using hh)
  refine ⟨T, hd, hsize.trans (by exact_mod_cast hc), hi, ?_, a, b, d, ?_,
    {1}, ∅, by simp, by simp, ?_⟩
  · intro e he
    obtain ⟨hl, hxy, hxz, hyz, _⟩ := ht e he
    exact ⟨hxy, hxz, hyz, (hM _ hl).1⟩
  · intro e he
    obtain ⟨_, _, _, _, hs, hp⟩ := ht e he
    exact ⟨hs, hp, by simp only [a, b, d, div_div_div_cancel_right]⟩
  · intro x y z _ _ _
    left
    apply Finset.mem_singleton.mpr
    simp only [a, b, d, div_mul_div_cancel', div_self']

end OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R1
