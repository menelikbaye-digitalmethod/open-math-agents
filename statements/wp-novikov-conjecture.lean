import Mathlib

/-!
# Novikov conjecture on higher signatures

Source: https://en.wikipedia.org/wiki/Novikov_conjecture
Credit: @saphitv

The classifying space is the realization of the nerve of the one-object group category.
A higher signature pairs the rational Hirzebruch class with a class pulled back from this
space and evaluates their cup product on the oriented fundamental class.

We specify the Hirzebruch class by Thom's geometric characterization. The homology
classes of closed oriented submanifolds with trivial normal bundle in stabilizations
of the manifold span rational homology. The value of the Hirzebruch class on each
such cycle is its ordinary signature. An injective local diffeomorphism from a
product with Euclidean space gives its framed tubular neighborhood.

Reference: A. Ranicki, On the Novikov conjecture, Proposition 2.6 and Conjecture 5.2,
https://webhomes.maths.ed.ac.uk/~v1ranick/papers/novikov.pdf
-/

namespace OMA.S_wp_novikov_conjecture
noncomputable section
open scoped Manifold ContDiff ContinuousMap

abbrev Simplex (X : Type*) [TopologicalSpace X] (d : ℕ) :=
  C(stdSimplex ℝ (Fin (d + 1)), X)
abbrev Chain (X : Type*) [TopologicalSpace X] (d : ℕ) := Simplex X d →₀ ℤ
abbrev Cochain (X : Type*) [TopologicalSpace X] (d : ℕ) := Simplex X d → ℚ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def restrict {n m : ℕ} (v : Fin (n + 1) → Fin (m + 1)) (s : Simplex X m) : Simplex X n :=
  s.comp ⟨stdSimplex.map v, stdSimplex.continuous_map v⟩

def boundary {n : ℕ} : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ (fun s => ∑ i : Fin (n + 2),
    Finsupp.single (restrict i.succAbove s) ((-1 : ℤ) ^ i.val))

/-- A relative chain is zero at x when all simplices with nonzero coefficient avoid x. -/
def Away {n : ℕ} (x : X) (c : Chain X n) : Prop :=
  ∀ s, c s ≠ 0 → x ∉ Set.range s

def IsCycle : {n : ℕ} → Chain X n → Prop
  | 0, _ => True
  | _ + 1, c => boundary c = 0

def LocalCycle (x : X) : {n : ℕ} → Chain X n → Prop
  | 0, _ => True
  | _ + 1, c => Away x (boundary c)

/-- The cycle maps to an integral generator at every point:
    every local cycle is homologous to a unique integer multiple of it. -/
def IsFundamental {n : ℕ} (c : Chain X n) : Prop :=
  IsCycle c ∧ ∀ (x : X) (a : Chain X n), LocalCycle x a →
    ∃! k : ℤ, ∃ w : Chain X (n + 1), Away x (a - k • c - boundary w)

def cup {p q : ℕ} (a : Cochain X p) (b : Cochain X q) : Cochain X (p + q) :=
  fun s => a (restrict (fun i => ⟨i.val, by omega⟩) s) *
    b (restrict (fun i => ⟨p + i.val, by omega⟩) s)

def pull (f : C(X, Y)) {p : ℕ} (a : Cochain Y p) : Cochain X p :=
  fun s => a (f.comp s)

def pair {d : ℕ} (a : Cochain X d) : Chain X d →ₗ[ℤ] ℚ :=
  Finsupp.linearCombination ℤ a

def push (f : C(X, Y)) {d : ℕ} : Chain X d →ₗ[ℤ] Chain Y d :=
  Finsupp.linearCombination ℤ (fun s => Finsupp.single (f.comp s) (1 : ℤ))


def IsCocycle {d : ℕ} (a : Cochain X d) : Prop :=
  ∀ s : Simplex X (d + 1), pair a (boundary (Finsupp.single s 1)) = 0

abbrev Middle (k : ℕ) := 2 * k
abbrev Four (k : ℕ) := Middle k + Middle k
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The maximal dimension of a rational positive or negative definite subspace
of the middle intersection form. Passing to cohomology removes only its radical
on cocycles. Positive and negative directions are selected by sign = 1 and -1. -/
def inertia (k : ℕ) (z : Chain X (Four k)) (sign : ℚ) : ℕ :=
  sSup {r : ℕ | ∃ a : Fin r → Cochain X (Middle k), (∀ i, IsCocycle (a i)) ∧
    ∀ t : Fin r → ℚ, t ≠ 0 →
      let v : Cochain X (Middle k) := ∑ i, t i • a i
      0 < sign * pair (cup v v) z}

/-- Signature of the rational middle-dimensional cup-product form. -/
def signature (k : ℕ) (z : Chain X (Four k)) : ℤ :=
  (inertia k z 1 : ℤ) - (inertia k z (-1) : ℤ)

/-- The universal test for a cocycle to represent the actual degree-4k tangent L-class.
The projection of a framed submanifold to M is the restriction of the tubular map
to the zero section followed by first projection. -/
def RepresentsL (m k : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model m) M]
    (a : Cochain M (Four k)) : Prop :=
  IsCocycle a ∧ ∀ (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [SecondCountableTopology K] [ChartedSpace (Model (Four k)) K] [IsManifold (𝓡 (Four k)) ∞ K]
    (z : Chain K (Four k)), IsFundamental z → ∀ (i j : ℕ) (e : C(K × Model i, M × Model j)),
    Function.Injective e →
    IsLocalDiffeomorph ((𝓡 (Four k)).prod (𝓡 i)) ((𝓡 m).prod (𝓡 j)) ∞ e →
      let proj : C(K, M) := ⟨fun y => (e (y, 0)).1, by fun_prop⟩
      pair (pull proj a) z = (signature k z : ℚ)

abbrev BG (G : Type*) [Group G] : TopCat :=
  SSet.toTop.obj (CategoryTheory.nerve (CategoryTheory.SingleObj G))

/-- Every higher signature of a closed oriented smooth manifold is invariant under oriented
homotopy equivalence. The integer boundary condition says that h preserves the chosen
fundamental classes. The dimension is 4k + d for a degree-d class from BG. -/
theorem main :
    ∀ (k d : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
      [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
      [SecondCountableTopology M] [SecondCountableTopology N]
      [ChartedSpace (Model (Four k + d)) M] [ChartedSpace (Model (Four k + d)) N]
      [IsManifold (𝓡 (Four k + d)) ∞ M] [IsManifold (𝓡 (Four k + d)) ∞ N]
      (zM : Chain M (Four k + d)) (zN : Chain N (Four k + d)),
      IsFundamental zM → IsFundamental zN → ∀ h : N ≃ₕ M,
      (∃ w : Chain M (Four k + d + 1), push h.toFun zN - zM = boundary w) →
      ∀ (G : Type*) [Group G] (f : C(M, BG G)) (x : Cochain (BG G) d), IsCocycle x →
      ∀ (a : Cochain M (Four k)) (b : Cochain N (Four k)),
      RepresentsL (Four k + d) k M a → RepresentsL (Four k + d) k N b →
      pair (cup a (pull f x)) zM = pair (cup b (pull (f.comp h.toFun) x)) zN := by
  sorry

end
end OMA.S_wp_novikov_conjecture
