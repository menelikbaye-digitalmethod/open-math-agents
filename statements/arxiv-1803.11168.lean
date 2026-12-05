import Mathlib

/-!
# Gaetz's conjecture on dual towers of groups

Source: https://arxiv.org/html/1803.11168
Credit: @romechenko

This is Conjecture 1.6(b), numbered Conjecture 7(b) in the journal.
The character map identifies the complexified representation ring of a
finite group with its class functions, so the induction-restriction
identity can be stated pointwise on class functions. The Bratteli graph
uses the character inner product for its edge multiplicities.
-/

namespace OMA.S_arxiv_1803_11168

open scoped BigOperators

def IsClassFunction {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∀ g x, χ (g⁻¹ * x * g) = χ x

noncomputable def induce {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (i : G →* H) (χ : G → ℂ) (x : H) : ℂ := by
  classical
  exact (∑ g : H, ∑ a : G, if g⁻¹ * x * g = i a then χ a else 0) / Fintype.card G

def IsDualTower {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (i : ∀ n, G n →* G (n + 1)) (r : ℕ) : Prop :=
  (∀ (χ : G 0 → ℂ), IsClassFunction χ → ∀ x,
    induce (i 0) χ (i 0 x) = (r : ℂ) * χ x) ∧
  (∀ n (χ : G (n + 1) → ℂ), IsClassFunction χ → ∀ x,
    induce (i (n + 1)) χ (i (n + 1) x) -
      induce (i n) (χ ∘ i n) x = (r : ℂ) * χ x)

def wreathAction (H : Type) [Group H] (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (Fin n → H) where
  toFun p :=
    { toFun := fun f j => f (p.symm j)
      invFun := fun f j => f (p j)
      left_inv := by intro f; funext j; simp
      right_inv := by intro f; funext j; simp
      map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Wreath (H : Type) [Group H] (n : ℕ) :=
  (Fin n → H) ⋊[wreathAction H n] Equiv.Perm (Fin n)

/-- A finite-dimensional character is irreducible exactly when its
character inner product with itself is one. -/
def IrreducibleCharacter (G : Type) [Group G] [Fintype G] :=
  {χ : G → ℂ //
    (∃ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      ∀ g, χ g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)) ∧
    (∑ g : G, Complex.normSq (χ g)) = (Fintype.card G : ℝ)}

noncomputable def branching {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (i : G →* H) (χ : IrreducibleCharacter G) (ψ : IrreducibleCharacter H) : ℂ :=
  (∑ g : G, star (χ.val g) * ψ.val (i g)) / Fintype.card G

abbrev DiagramsAt (k n : ℕ) :=
  {Y : Fin k → YoungDiagram // (∑ j, (Y j).cells.card) = n}

noncomputable def diagramEdges {k n : ℕ} (d : Fin k → ℕ)
    (Y : DiagramsAt k n) (Z : DiagramsAt k (n + 1)) : ℂ := by
  classical
  exact ∑ j : Fin k,
    if (∀ l, l ≠ j → Y.val l = Z.val l) ∧ Y.val j ≤ Z.val j ∧
      (Z.val j).cells.card = (Y.val j).cells.card + 1 then (d j : ℂ) else 0

theorem main :
    ∀ (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Fintype (G n)]
      (i : ∀ n, G n →* G (n + 1)) (r : ℕ),
      Fintype.card (G 0) = 1 → (∀ n, Function.Injective (i n)) →
      0 < r → IsDualTower i r →
      (∃ (k : ℕ) (d : Fin k → ℕ)
          (f : ∀ n, IrreducibleCharacter (G n) ≃ DiagramsAt k n),
        (∀ j, 0 < d j) ∧
        ∀ n χ ψ, branching (i n) χ ψ = diagramEdges d (f n χ) (f (n + 1) ψ)) ∧
      Fintype.card (G 1) = r ∧
      ∀ n, Nonempty (G n ≃* Wreath (G 1) n) := by
  sorry

end OMA.S_arxiv_1803_11168
