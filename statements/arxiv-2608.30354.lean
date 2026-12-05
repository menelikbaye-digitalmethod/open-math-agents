import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Cover

namespace OMA.S_arxiv_2608_30354

def hasseGraph (P : Type) [PartialOrder P] : SimpleGraph P where
  Adj x y := x ⋖ y ∨ y ⋖ x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun hxy => (lt_irrefl _) hxy.lt)
    (fun hyx => (lt_irrefl _) hyx.lt)⟩

def FitsInLayers (P : Type) [PartialOrder P] (k : ℕ) : Prop :=
  ∀ f : Fin (k + 1) → P, ¬ StrictMono f

noncomputable def middleLayers (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powerset).filter fun F => ∃ i : Fin k, F.card = (n - k) / 2 + i.val + 1

/-- Each embedded copy is rainbow. Strong copies also reflect the order. -/
def IsRainbowColoring (P : Type) [PartialOrder P] {n q : ℕ}
    (F : Finset (Finset (Fin n))) (strong : Bool) (c : ↥F → Fin q) : Prop :=
  ∀ f : P ↪ ↥F, Monotone (fun x => (f x).val) →
    (strong = true → ∀ x y, (f x).val ⊆ (f y).val → x ≤ y) →
    Function.Injective (c ∘ f)

def WeakMiddleExponent (P : Type) [PartialOrder P] (k a : ℕ) : Prop :=
  ∃ (d D : ℝ) (N : ℕ), 0 < d ∧ 0 < D ∧ k ≤ N ∧ 0 < N ∧
    ∀ n ≥ N,
      (∀ (q : ℕ) (c : ↥(middleLayers n k) → Fin q),
        IsRainbowColoring P (middleLayers n k) false c → d * (n : ℝ) ^ a ≤ (q : ℝ)) ∧
      (∃ (q : ℕ) (c : ↥(middleLayers n k) → Fin q),
        IsRainbowColoring P (middleLayers n k) false c ∧ (q : ℝ) ≤ D * (n : ℝ) ^ a)

/-- The lower bound for finite tree posets in Conjecture 1.9. -/
theorem main :
    ∀ (P : Type) [Fintype P] [PartialOrder P] (k a : ℕ),
      (hasseGraph P).IsTree → FitsInLayers P k → ¬ Nonempty (P ≃o Fin k) →
      WeakMiddleExponent P k a →
      ∀ ε : ℝ, 0 < ε →
        ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 0 < N ∧
          ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
            ((k : ℝ) - 1 + ε) * ((Nat.choose n (n / 2) : ℕ) : ℝ) ≤ (F.card : ℝ) →
            ∀ (q : ℕ) (c : ↥F → Fin q), IsRainbowColoring P F true c →
              δ * (n : ℝ) ^ a ≤ (q : ℝ) := by
  sorry

end OMA.S_arxiv_2608_30354
