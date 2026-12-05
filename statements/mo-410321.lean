import Mathlib

/-!
# Closure of the diagonal orbit of an irrational unimodular grid

Question: Let `G = SL(d, ℝ)`, `Γ = SL(d, ℤ)`, `X_d = G / Γ` be the space of unimodular lattices,
`Y_d = (G ⋉ ℝ^d) / (Γ ⋉ ℤ^d)` be the space of unimodular grids (translated lattices `x + v`),
`π : Y_d → X_d` be the natural projection `x + v ↦ x`, and `A ≤ G` be the subgroup of diagonal
matrices with positive entries. If `y₀ ∈ π⁻¹(x₀)` is irrational (its translation vector does not
lie in the `ℚ`-span of the lattice `x₀`), must `closure (A • y₀)` contain the entire fiber
`π⁻¹(x₀)`?

Answer: No. For every `d ≥ 2`, there exist `x₀ ∈ X_d` and an irrational grid `y₀ ∈ π⁻¹(x₀)`
whose `A`-orbit closure does not contain `π⁻¹(x₀)`.

Source: https://mathoverflow.net/questions/410321
-/

namespace OMA.S_mo_410321

open Matrix

/-- The real special linear group `SL(d, ℝ)`. -/
abbrev SLReal (d : ℕ) : Type := Matrix.SpecialLinearGroup (Fin d) ℝ

/-- The integer special linear group `SL(d, ℤ)`. -/
abbrev SLInt (d : ℕ) : Type := Matrix.SpecialLinearGroup (Fin d) ℤ

/-- Canonical embedding `SL(d, ℤ) →* SL(d, ℝ)`. -/
def castSL {d : ℕ} : SLInt d →* SLReal d :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

/-- Right `SL(d, ℤ)`-equivalence on `SL(d, ℝ)` defining `X_d = SL(d, ℝ) / SL(d, ℤ)`. -/
def latticeSetoid (d : ℕ) : Setoid (SLReal d) where
  r g₁ g₂ := ∃ γ : SLInt d, g₂ = g₁ * castSL γ
  iseqv :=
    { refl := fun g => ⟨1, by simp⟩
      symm := fun {g₁ g₂} ⟨γ, h⟩ => ⟨γ⁻¹, by rw [h, map_inv, mul_inv_cancel_right]⟩
      trans := fun {g₁ g₂ g₃} ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ =>
        ⟨γ₁ * γ₂, by rw [h₂, h₁, map_mul, mul_assoc]⟩ }

/-- The space `X_d = SL(d, ℝ) / SL(d, ℤ)` of unimodular lattices, with the quotient topology. -/
abbrev UnimodularLattice (d : ℕ) : Type := Quotient (latticeSetoid d)

/-- Right `(SL(d, ℤ) ⋉ ℤ^d)`-equivalence on `SL(d, ℝ) × ℝ^d` defining the space of unimodular
grids `Y_d = (SL(d, ℝ) ⋉ ℝ^d) / (SL(d, ℤ) ⋉ ℤ^d)`. -/
def gridSetoid (d : ℕ) : Setoid (SLReal d × (Fin d → ℝ)) where
  r p₁ p₂ := ∃ (γ : SLInt d) (m : Fin d → ℤ),
    p₂.1 = p₁.1 * castSL γ ∧ p₂.2 = p₁.2 + p₁.1.1.mulVec (fun i => (m i : ℝ))
  iseqv :=
    { refl := fun p => ⟨1, 0, by simp, by
        have h0 : (fun i : Fin d => ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
        rw [h0, Matrix.mulVec_zero, add_zero]⟩
      symm := fun {p₁ p₂} ⟨γ, m, hg, hv⟩ => by
        have hcast : (castSL γ⁻¹).1.mulVec (fun i => (m i : ℝ)) =
            fun i => (((γ⁻¹).1.mulVec m) i : ℝ) := by
          ext i
          have hval : ∀ j, (castSL γ⁻¹).1 i j = ((γ⁻¹).1 i j : ℝ) := fun _ => rfl
          simp only [Matrix.mulVec, dotProduct, hval, Int.cast_sum, Int.cast_mul]
        refine ⟨γ⁻¹, -((γ⁻¹).1.mulVec m), ?_, ?_⟩
        · rw [hg, map_inv, mul_inv_cancel_right]
        · have hneg : (fun i => ((-((γ⁻¹).1.mulVec m)) i : ℝ)) =
              -(fun i => (((γ⁻¹).1.mulVec m) i : ℝ)) := by ext i; simp
          rw [hv, hg, hneg, Matrix.mulVec_neg, ← hcast]
          change p₁.2 = p₁.2 + p₁.1.1.mulVec (fun i => (m i : ℝ)) +
            -((p₁.1.1 * (castSL γ).1).mulVec ((castSL γ⁻¹).1.mulVec (fun i => (m i : ℝ))))
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
            show (castSL γ).1 * (castSL γ⁻¹).1 = 1 by
              have : castSL γ * castSL γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
              exact congrArg Subtype.val this,
            Matrix.mul_one]
          abel
      trans := fun {p₁ p₂ p₃} ⟨γ₁, m₁, hg₁, hv₁⟩ ⟨γ₂, m₂, hg₂, hv₂⟩ => by
        have hcast : (castSL γ₁).1.mulVec (fun i => (m₂ i : ℝ)) =
            fun i => ((γ₁.1.mulVec m₂) i : ℝ) := by
          ext i
          have hval : ∀ j, (castSL γ₁).1 i j = (γ₁.1 i j : ℝ) := fun _ => rfl
          simp [Matrix.mulVec, dotProduct, hval]
        refine ⟨γ₁ * γ₂, m₁ + γ₁.1.mulVec m₂, ?_, ?_⟩
        · rw [hg₂, hg₁, map_mul, mul_assoc]
        · have hadd : (fun i => ((m₁ + γ₁.1.mulVec m₂) i : ℝ)) =
              (fun i => (m₁ i : ℝ)) + (castSL γ₁).1.mulVec (fun i => (m₂ i : ℝ)) := by
            ext i; simp [hcast]
          rw [hv₂, hv₁, hg₁, hadd, Matrix.mulVec_add, Matrix.mulVec_mulVec]
          change p₁.2 + p₁.1.1.mulVec (fun i => (m₁ i : ℝ)) +
              (p₁.1.1 * (castSL γ₁).1).mulVec (fun i => (m₂ i : ℝ)) =
            p₁.2 + (p₁.1.1.mulVec (fun i => (m₁ i : ℝ)) +
              (p₁.1.1 * (castSL γ₁).1).mulVec (fun i => (m₂ i : ℝ)))
          abel }

/-- The space `Y_d` of unimodular grids, equipped with the quotient topology. -/
abbrev UnimodularGrid (d : ℕ) : Type := Quotient (gridSetoid d)

/-- The natural projection `π : Y_d → X_d` sending a grid `x + v` to its underlying lattice `x`. -/
def proj {d : ℕ} : UnimodularGrid d → UnimodularLattice d :=
  Quotient.lift (fun p => Quotient.mk (latticeSetoid d) p.1) fun _ _ ⟨γ, _, hg, _⟩ =>
    Quotient.sound ⟨γ, hg⟩

/-- Predicate for positive-entry diagonal matrices in `SL(d, ℝ)` (the subgroup `A`). -/
def IsPosDiag {d : ℕ} (a : SLReal d) : Prop :=
  ∃ lam : Fin d → ℝ, (∀ i, 0 < lam i) ∧ a.1 = Matrix.diagonal lam

/-- Left action of `SL(d, ℝ)` on the space of unimodular grids `Y_d`. -/
def smulGrid {d : ℕ} (a : SLReal d) : UnimodularGrid d → UnimodularGrid d :=
  Quotient.lift (fun p => Quotient.mk (gridSetoid d) (a * p.1, a.1.mulVec p.2))
    fun p₁ p₂ ⟨γ, m, hg, hv⟩ => Quotient.sound ⟨γ, m, by rw [hg, mul_assoc], by
      rw [hv, Matrix.mulVec_add, Matrix.mulVec_mulVec]; rfl⟩

/-- The `A`-orbit `{a • y | a ∈ A}` of a unimodular grid `y ∈ Y_d`. -/
def posDiagOrbit {d : ℕ} (y : UnimodularGrid d) : Set (UnimodularGrid d) :=
  {z | ∃ a : SLReal d, IsPosDiag a ∧ smulGrid a y = z}

/-- A unimodular grid `⟦(g, v)⟧` is irrational if `v` does not lie in the `ℚ`-span of the
lattice basis `g`. -/
def IsIrrationalGrid {d : ℕ} : UnimodularGrid d → Prop :=
  Quotient.lift
    (fun p => ¬ ∃ q : Fin d → ℚ, p.2 = p.1.1.mulVec (fun i => (q i : ℝ)))
    fun p₁ p₂ ⟨γ, m, hg, hv⟩ => by
      have hrat : ∀ (γ' : SLInt d) (q : Fin d → ℚ),
          (castSL γ').1.mulVec (fun i => (q i : ℝ)) =
            fun i => (((γ'.1.map (Int.castRingHom ℚ)).mulVec q) i : ℝ) := fun γ' q => by
        ext i
        have hval : ∀ j, (castSL γ').1 i j = (γ'.1 i j : ℝ) := fun _ => rfl
        simp [Matrix.mulVec, dotProduct, hval]
      apply propext
      refine not_congr ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
      · refine ⟨((γ⁻¹).1.map (Int.castRingHom ℚ)).mulVec (q + fun i => (m i : ℚ)), ?_⟩
        rw [hv, hq, hg, ← hrat γ⁻¹]
        have hadd : p₁.1.1.mulVec (fun i => (q i : ℝ)) + p₁.1.1.mulVec (fun i => (m i : ℝ)) =
            p₁.1.1.mulVec (fun i => ((q + fun j => (m j : ℚ)) i : ℝ)) := by
          rw [← Matrix.mulVec_add]; congr 1; ext i; simp
        rw [hadd]
        change p₁.1.1.mulVec (fun i => ((q + fun j => (m j : ℚ)) i : ℝ)) =
          (p₁.1.1 * (castSL γ).1).mulVec ((castSL γ⁻¹).1.mulVec
            (fun i => ((q + fun j => (m j : ℚ)) i : ℝ)))
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
          show (castSL γ).1 * (castSL γ⁻¹).1 = 1 by
            have : castSL γ * castSL γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
            exact congrArg Subtype.val this,
          Matrix.mul_one]
      · refine ⟨(γ.1.map (Int.castRingHom ℚ)).mulVec q - fun i => (m i : ℚ), ?_⟩
        have hv1 : p₁.2 = p₂.2 - p₁.1.1.mulVec (fun i => (m i : ℝ)) := by
          rw [hv]; abel
        rw [hv1, hq, hg]
        change (p₁.1.1 * (castSL γ).1).mulVec (fun i => (q i : ℝ)) -
            p₁.1.1.mulVec (fun i => (m i : ℝ)) = _
        rw [← Matrix.mulVec_mulVec, hrat γ q, ← Matrix.mulVec_sub]
        congr 1; ext i; simp

/-- For every `d ≥ 2`, there exist a unimodular lattice `x₀ ∈ X_d` and an irrational grid
`y₀ ∈ π⁻¹(x₀)` whose `A`-orbit closure does not contain the entire fiber `π⁻¹(x₀)`. -/
theorem main :
    ∀ (d : ℕ), 2 ≤ d →
      ∃ (x₀ : UnimodularLattice d) (y₀ : UnimodularGrid d),
        proj y₀ = x₀ ∧ IsIrrationalGrid y₀ ∧ ¬ (proj ⁻¹' {x₀} ⊆ closure (posDiagOrbit y₀)) := by
  sorry

end OMA.S_mo_410321
