import Mathlib

namespace OMA.S_arxiv_2611_16672

open FirstOrder Set
open scoped ContDiff

noncomputable section

abbrev Space (n : ℕ) := Fin n → ℝ

def unitCube (n : ℕ) : Set (Space n) :=
  {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

/-- Generators of the restricted analytic expansion of the real field, with
global exponential present when the first index is true. -/
inductive AnalyticSymbol : Bool → ℕ → Type
  | add {exp : Bool} : AnalyticSymbol exp 2
  | mul {exp : Bool} : AnalyticSymbol exp 2
  | neg {exp : Bool} : AnalyticSymbol exp 1
  | restricted {exp : Bool} {n : ℕ} (f : Space n → ℝ)
      (analytic : AnalyticOnNhd ℝ f (unitCube n)) : AnalyticSymbol exp n
  | exponential : AnalyticSymbol true 1

inductive OrderSymbol : ℕ → Type
  | lt : OrderSymbol 2

def analyticLanguage (exp : Bool) : Language where
  Functions := AnalyticSymbol exp
  Relations := OrderSymbol

instance (exp : Bool) : (analyticLanguage exp).Structure ℝ where
  funMap f x := by
    classical
    exact match f with
    | .add => x 0 + x 1
    | .mul => x 0 * x 1
    | .neg => -(x 0)
    | .restricted g _ => if x ∈ unitCube _ then g x else 0
    | .exponential => Real.exp (x 0)
  RelMap r x := match r with
    | .lt => x 0 < x 1

def DefinableSet (exp : Bool) {n : ℕ} (A : Set (Space n)) : Prop :=
  (univ : Set ℝ).Definable (analyticLanguage exp) A

def DefinableGraph (exp : Bool) {n m : ℕ} {A : Set (Space n)}
    (D : Set (Space n)) (f : A → Space m) : Prop :=
  (univ : Set ℝ).Definable (analyticLanguage exp)
    {z : Fin n ⊕ Fin m → ℝ | ∃ x : A, x.val ∈ D ∧
      (∀ i, z (.inl i) = x.val i) ∧ ∀ j, z (.inr j) = f x j}

def LocallyDefinableSet (exp : Bool) {n : ℕ} (Ω A : Set (Space n)) : Prop :=
  ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ DefinableSet exp (A ∩ Metric.ball x r)

def LocallyDefinableGraph (exp : Bool) {n m : ℕ} {A : Set (Space n)}
    (Ω : Set (Space n)) (f : A → Space m) : Prop :=
  ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ DefinableGraph exp (Metric.ball x r) f

abbrev Complex (n : ℕ) := Geometry.SimplicialComplex ℝ (Space n)

def hull {n : ℕ} (s : Finset (Space n)) : Set (Space n) :=
  convexHull ℝ (s : Set (Space n))

def LocallyFiniteOn {n : ℕ} {ι : Type} (Ω : Set (Space n))
    (A : ι → Set (Space n)) : Prop :=
  LocallyFinite (fun i => (Subtype.val : Ω → Space n) ⁻¹' A i)

/-- A smooth extension of the restriction to the whole closed simplex. For a
triangulating map its derivative must be injective on the tangents of the
relative interior. A compatible auxiliary map only needs the extension. -/
def SmoothOnFace {n m : ℕ} (K : Complex n) (s : Finset (Space n))
    (f : K.space → Space m) (immersive : Bool) : Prop :=
  ∃ U : Set (Space n), IsOpen U ∧ hull s ⊆ U ∧
    ∃ F : Space n → Space m, ContDiffOn ℝ ∞ F U ∧
      (∀ x : K.space, x.val ∈ hull s → F x.val = f x) ∧
      (immersive = true → ∀ x ∈ intrinsicInterior ℝ (hull s),
        ∀ v ∈ (affineSpan ℝ (s : Set (Space n))).direction, fderiv ℝ F x v = 0 → v = 0)

def Compatible {n : ℕ} {ι : Type} {A : Set (Space n)} (K : Complex n)
    (h : K.space ≃ₜ A) (E : ι → Set (Space n)) : Prop :=
  ∀ i s, s ∈ K.faces →
    ∀ x y : K.space,
      x.val ∈ intrinsicInterior ℝ (hull s) →
      y.val ∈ intrinsicInterior ℝ (hull s) →
      ((h x).val ∈ E i ↔ (h y).val ∈ E i)

/-- Compact version of a strong triangulation, including compatibility with
an auxiliary map when required. -/
def CompactTriangulation {n m : ℕ} {ι : Type} (A : Set (Space n))
    (E : ι → Set (Space n)) (f : A → Space m) : Prop :=
  ∃ K : Complex n, K.faces.Finite ∧ ∃ h : K.space ≃ₜ A,
    DefinableGraph true univ (fun x => (h x).val) ∧ Compatible K h E ∧
    ∀ s ∈ K.faces, SmoothOnFace K s (fun x => (h x).val) true ∧
      SmoothOnFace K s (fun x => f (h x)) false

def LocalTriangulation {n m : ℕ} {ι : Type} (A : Set (Space n))
    (E : ι → Set (Space n)) (f : A → Space m) : Prop :=
  ∃ K : Complex n, ∃ Ω : Set (Space n), IsOpen Ω ∧ K.space ⊆ Ω ∧
    LocallyFiniteOn Ω (fun s : K.faces => hull s.val) ∧
    ∃ h : K.space ≃ₜ A,
      LocallyDefinableGraph true Ω (fun x => (h x).val) ∧ Compatible K h E ∧
      ∀ s ∈ K.faces, SmoothOnFace K s (fun x => (h x).val) true ∧
        SmoothOnFace K s (fun x => f (h x)) false

def CompactInput {n : ℕ} {ι : Type} (A : Set (Space n))
    (E : ι → Set (Space n)) : Prop :=
  IsCompact A ∧ DefinableSet false A ∧ Finite ι ∧
    ∀ i, E i ⊆ A ∧ DefinableSet false (E i)

def LocalInput {n m : ℕ} {ι : Type} (A : Set (Space n))
    (E : ι → Set (Space n)) (f : A → Space m) : Prop :=
  LocallyCompactSpace A ∧ Continuous f ∧
    ∃ Ω : Set (Space n), IsOpen Ω ∧ A ⊆ Ω ∧
      LocallyDefinableSet false Ω A ∧ LocallyDefinableGraph false Ω f ∧
      LocallyFiniteOn Ω E ∧ ∀ i, E i ⊆ A ∧ LocallyDefinableSet false Ω (E i)

/-- Fernando, Ghiloni and Pawłucki, Theorem 1.10, in the four formulations
for compact and locally compact sets, with and without an auxiliary map. -/
theorem main :
    (∀ (n : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))),
      1 ≤ n → n ≤ 3 → CompactInput A (fun S : E => S.val) →
      CompactTriangulation A (fun S : E => S.val) (fun _ => (0 : Space 0))) ∧
    (∀ (n m : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))) (f : A → Space m),
      1 ≤ n → n ≤ 2 → CompactInput A (fun S : E => S.val) →
      Continuous f → DefinableGraph false univ f →
      CompactTriangulation A (fun S : E => S.val) f) ∧
    (∀ (n : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))),
      1 ≤ n → n ≤ 3 → LocalInput A (fun S : E => S.val) (fun _ => (0 : Space 0)) →
      LocalTriangulation A (fun S : E => S.val) (fun _ => (0 : Space 0))) ∧
    (∀ (n m : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))) (f : A → Space m),
      1 ≤ n → n ≤ 2 → LocalInput A (fun S : E => S.val) f →
      LocalTriangulation A (fun S : E => S.val) f) := by
  sorry

end

end OMA.S_arxiv_2611_16672
