import Mathlib

/-! # The degree/diameter problem for even girth graphs starting with upper bound
Source: https://mathoverflow.net/questions/219302

The direct even analogue uses `2D` in place of `2D+1`. We test both the
bounds and the equivalence of the three extremality conditions.
-/
namespace OMA.S_mo_219302

variable {V : Type} (G : SimpleGraph V)

def CycleOfLength (k : ℕ) : Prop := 3 ≤ k ∧ ∃ f : ℕ → V,
  Set.InjOn f (Set.Iio k) ∧ (∀ i, i+1 < k → G.Adj (f i) (f (i+1))) ∧ G.Adj (f (k-1)) (f 0)

def HasGirth (g : ℕ) : Prop := CycleOfLength G g ∧ ∀ k, CycleOfLength G k → g ≤ k

def Within (d : ℕ) (x y : V) : Prop := ∃ k ≤ d, ∃ f : ℕ → V,
  f 0 = x ∧ f k = y ∧ ∀ i, i < k → G.Adj (f i) (f (i+1))

def HasDiameter (D : ℕ) : Prop := (∀ x y, Within G D x y) ∧
  ∀ d, (∀ x y, Within G d x y) → D ≤ d

def nEven (g t : ℕ) := 2 * ∑ i ∈ Finset.range (g/2), (t-1)^i

theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g D δ Δ : ℕ), Even g → HasGirth G g → HasDiameter G D →
    δ = G.minDegree → Δ = G.maxDegree →
    nEven g δ ≤ Fintype.card V ∧ Fintype.card V ≤ nEven (2*D) Δ ∧ g ≤ 2*D ∧
    (Fintype.card V = nEven g δ ↔ Fintype.card V = nEven (2*D) Δ) ∧
    (Fintype.card V = nEven (2*D) Δ ↔ g = 2*D) := by sorry

end OMA.S_mo_219302
