import Mathlib

namespace OMA.S_arxiv_2204_09129

abbrev Point (I : Type) := I → ℝ
abbrev Form (I : Type) := Point I →ₗ[ℝ] ℝ

def vertex {I : Type} (S : Set (Point I)) (x : Point I) : Prop :=
  x ∈ S ∧ ∃ f : Form I, ∀ y ∈ S, y ≠ x → f y < f x

def edge {I : Type} (S : Set (Point I)) (x y : Point I) : Prop :=
  x ≠ y ∧ vertex S x ∧ vertex S y ∧ ∃ f : Form I,
    f x = f y ∧ ∀ z ∈ S, f z ≤ f x ∧
      (f z = f x → ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ z = (1-a) • x + a • y)

def improves {I : Type} [Fintype I] (f : Form I) (x y : Point I) : Prop :=
  f x < f y ∨ (f x = f y ∧ ∃ i : Fin (Fintype.card I),
    x ((Fintype.equivFin I).symm i) < y ((Fintype.equivFin I).symm i) ∧
      ∀ j < i, x ((Fintype.equivFin I).symm j) = y ((Fintype.equivFin I).symm j))

def inLatticeBox {I : Type} (S : Set (Point I)) (k : ℕ) : Prop :=
  ∃ b : I → ℤ, ∀ x ∈ S, ∀ i, ∃ z : ℤ,
    x i = z ∧ b i ≤ z ∧ z ≤ b i + k

theorem main : ∃ C e : ℕ, ∀ (I : Type) [Fintype I] (k : ℕ) (S : Set (Point I)),
    S.Finite → inLatticeBox S k → ∀ (f : Form I) (start : Point I), vertex S start →
    ∃ (m : ℕ) (p : ℕ → Point I),
      m ≤ C * (Module.finrank ℝ (vectorSpan ℝ S) + k + 1) ^ e ∧
      p 0 = start ∧ (∀ j < m, edge S (p j) (p (j+1)) ∧ improves f (p j) (p (j+1))) ∧
      (∀ z ∈ S, ¬ improves f (p m) z) := by sorry

end OMA.S_arxiv_2204_09129
