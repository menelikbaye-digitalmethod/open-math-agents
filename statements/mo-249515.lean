import Mathlib

/-!
# A graph spectra graph problem?
Source: https://mathoverflow.net/questions/249515

A general zig-zag spectral bound, in normalized adjacency convention.
The outer graph is encoded by its involutive rotation map on vertex-port
pairs. The inner graph is encoded by a symmetric stochastic matrix (including
normalized adjacency matrices of regular undirected graphs). The input bounds
are on vectors orthogonal to constants; for symmetric matrices these are
bounds on absolute nontrivial eigenvalues. The conclusion bounds the Rayleigh
quotient of the zig-zag product on that subspace, hence all its nontrivial
eigenvalues, by α + β + β².
-/
namespace OMA.S_mo_249515
open scoped BigOperators

def pairing {I : Type*} [Fintype I] (f g : I → ℝ) : ℝ := ∑ i, f i * g i

def energy {I : Type*} [Fintype I] (f : I → ℝ) : ℝ := ∑ i, (f i)^2

def RayleighBound {I : Type*} [Fintype I] (T : (I → ℝ) → I → ℝ) (c : ℝ) : Prop :=
  ∀ f, (∑ i, f i) = 0 → |pairing f (T f)| ≤ c * energy f

def NormBound {I : Type*} [Fintype I] (T : (I → ℝ) → I → ℝ) (c : ℝ) : Prop :=
  ∀ f, (∑ i, f i) = 0 → energy (T f) ≤ c^2 * energy f

noncomputable def outer {V P : Type*} [Fintype P] (r : V × P ≃ V × P) (f : V → ℝ) (v : V) : ℝ :=
  (∑ p : P, f (r (v,p)).1) / Fintype.card P

def cloud {V P : Type*} [Fintype P] (B : Matrix P P ℝ) (f : V × P → ℝ)
    (x : V × P) : ℝ := ∑ q, B x.2 q * f (x.1,q)

def walk {V P : Type*} [Fintype P] (r : V × P ≃ V × P) (B : Matrix P P ℝ)
    (f : V × P → ℝ) : V × P → ℝ := cloud B (cloud B f ∘ r)

theorem main :
    ∀ (V P : Type) [Fintype V] [Fintype P] [Nonempty P]
        (r : V × P ≃ V × P) (_ : Function.Involutive r) (B : Matrix P P ℝ),
        (∀ i j, B i j = B j i) → (∀ i j, 0 ≤ B i j) → (∀ i, ∑ j, B i j = 1) →
        ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → RayleighBound (outer r) α →
          NormBound B.mulVec β → RayleighBound (walk r B) (α + β + β^2) := by sorry

end OMA.S_mo_249515
