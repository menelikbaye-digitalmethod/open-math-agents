import Mathlib

namespace OMA.S_arxiv_2604_23634

/-- A pointed, monotone, submodular real-valued set function on `Fin n` (polymatroid). -/
def IsPolymatroid {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  f ∅ = 0 ∧
  (∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) ∧
  (∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B)

/-- A set function `h` does not depend on element `a`. -/
def IndepOf {n : ℕ} (a : Fin n) (h : Finset (Fin n) → ℝ) : Prop :=
  ∀ A : Finset (Fin n), h (insert a A) = h A

/-- A polymatroid `f` is `a`-reduced if in any decomposition `f = g + h` into polymatroids
where `h` does not depend on `a`, `h` is identically zero. -/
def IsReduced {n : ℕ} (a : Fin n) (f : Finset (Fin n) → ℝ) : Prop :=
  IsPolymatroid f ∧
  ∀ g h : Finset (Fin n) → ℝ,
    IsPolymatroid g → IsPolymatroid h → IndepOf a h →
    (∀ A : Finset (Fin n), f A = g A + h A) →
    ∀ A : Finset (Fin n), h A = 0

/-- The maximum singleton ratio `C_{f,a} = max_{b ∈ Fin n} f({b}) / f({a})`. -/
noncomputable def singletonRatio {n : ℕ} (f : Finset (Fin n) → ℝ) (a : Fin n) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨a, Finset.mem_univ a⟩ (fun b => f {b} / f {a})

/-- The supremum `λ_n` of `C_{f,a}` over all `a`-reduced polymatroids `f` on `Fin n`
with `f({a}) > 0`. -/
noncomputable def lambdaVal (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (a : Fin n) (f : Finset (Fin n) → ℝ),
    IsReduced a f ∧ 0 < f {a} ∧ r = singletonRatio f a }

/-- Main results of Csirmaz, "On the Supremum of Singleton Ratios in Submodular Functions"
(arXiv:2604.23634):
1. Theorem 1: For every `n ≥ 2`, `n / (2 * log₂ n) ≤ λ_n < 2^(2^n)`.
2. Lemma 2: Every polymatroid `f` with `f({a}) > 0` admits a decomposition `f = g + h`
   where `g` is `a`-reduced and `h` does not depend on `a`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (n : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ lambdaVal n ∧
      lambdaVal n < (2 : ℝ) ^ (2 ^ n)) ∧
    (∀ (n : ℕ) (a : Fin n) (f : Finset (Fin n) → ℝ),
      IsPolymatroid f → 0 < f {a} →
      ∃ g h : Finset (Fin n) → ℝ,
        IsReduced a g ∧ IsPolymatroid h ∧ IndepOf a h ∧ ∀ A, f A = g A + h A) := by
  sorry

end OMA.S_arxiv_2604_23634
