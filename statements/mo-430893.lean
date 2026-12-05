import Mathlib

/-! # Topology types in families of real or complex varieties
https://mathoverflow.net/questions/430893

The second question, with constructible in the Zariski sense, over the reals.
-/
namespace OMA.S_mo_430893

def locus {m : ℕ} (G : Set (MvPolynomial (Fin m) ℝ)) : Set (Fin m → ℝ) :=
  {s | ∀ g ∈ G, MvPolynomial.eval s g = 0}

inductive Construct {m : ℕ} : Set (Fin m → ℝ) → Prop where
  | closed (G) : Construct (locus G)
  | compl {A} : Construct A → Construct Aᶜ
  | union {A B} : Construct A → Construct B → Construct (A ∪ B)

def fiber {n m r : ℕ} (P : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℝ) (s : Fin m → ℝ) :=
  {x : Fin n → ℝ // ∀ j, MvPolynomial.eval (Sum.elim x s) (P j) = 0}

instance fiber.topology {n m r : ℕ} (P : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℝ) (s : Fin m → ℝ) :
    TopologicalSpace (fiber P s) := TopologicalSpace.induced Subtype.val inferInstance

theorem main : ∀ (n m r : ℕ), 0 < n → 0 < m → 0 < r → ∀ P : Fin r → MvPolynomial (Fin n ⊕ Fin m) ℝ,
  ∃ (k : ℕ) (A : Fin k → Set (Fin m → ℝ)), (∀ i, Construct (A i)) ∧
    (∀ s, ∃! i, s ∈ A i) ∧ ∀ i s, s ∈ A i → ∀ t, t ∈ A i → Nonempty (fiber P s ≃ₜ fiber P t) := by sorry
end OMA.S_mo_430893
