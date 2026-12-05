import Mathlib

namespace OMA.S_wp_volume_conjecture

open CategoryTheory Filter Set
open scoped BigOperators Topology

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := OnePoint Space
abbrev Word := List (ℕ × Bool)
abbrev Laurent := LaurentPolynomial ℂ

/-- The radial coordinate and height of one braid strand during one generator. -/
def strandStep (move : Option (ℕ × Bool)) (j : ℕ) (t : ℝ) : ℝ × ℝ :=
  match move with
  | none => (j, 0)
  | some (i, positive) =>
    let h := (if positive then 1 else -1) * Real.sin (Real.pi * t)
    if j = i then ((j : ℝ) + t, h)
    else if j = i + 1 then ((j : ℝ) - t, -h)
    else (j, 0)

/-- Annular geometric closure, with the last step giving an interval without crossings. -/
def braidClosure (strands : ℕ) (word : Word) : Set Sphere :=
  {x | ∃ (k : Fin (word.length + 1)) (j : Fin strands) (t : ℝ), t ∈ Icc 0 1 ∧
    let u := strandStep word[k.val]? j.val t
    let angle := 2 * Real.pi * ((k.val : ℝ) + t) / (word.length + 1 : ℕ)
    let p : Space := WithLp.toLp 2
      ![(u.1 + 1) * Real.cos angle, (u.1 + 1) * Real.sin angle, u.2]
    x = (p : Sphere)}

/-- Replace each crossing by two crossing blocks of parallel strands. -/
def cableWord (copies : ℕ) (word : Word) : Word :=
  word.flatMap fun (i, positive) =>
    (List.range copies).flatMap fun j =>
      (List.range copies).reverse.map fun k => (i * copies + j + k, positive)

abbrev State (word : Word) := Fin word.length → Bool
abbrev StrandEnds (strands : ℕ) (word : Word) := Fin (word.length + 1) × Fin strands

/-- The smoothing graph connects the top and bottom of the braid and implements both local resolutions. -/
def adjacentEnds {strands : ℕ} {word : Word} (state : State word)
    (x y : StrandEnds strands word) : Prop :=
  (x.1 = Fin.last word.length ∧ y.1.val = 0 ∧ x.2 = y.2) ∨
  ∃ k : Fin word.length,
    let i := (word.get k).1
    let vertical := x.1 = k.castSucc ∧ y.1 = k.succ ∧ x.2 = y.2
    if state k then
      (vertical ∧ x.2.val ≠ i ∧ x.2.val ≠ i + 1) ∨
      (x.2.val = i ∧ y.2.val = i + 1 ∧
        ((x.1 = k.castSucc ∧ y.1 = k.castSucc) ∨ (x.1 = k.succ ∧ y.1 = k.succ)))
    else vertical

def smoothingCircles (strands : ℕ) (word : Word) (state : State word) : ℕ :=
  let R := adjacentEnds (strands := strands) state
  Nat.card (Quotient (Relation.EqvGen.setoid R))

def loopValue : Laurent := -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)

def smoothingWeight {word : Word} (state : State word) (k : Fin word.length) : Laurent :=
  LaurentPolynomial.T (if state k = (word.get k).2 then -1 else 1)

/-- Kauffman bracket with the empty link equal to one and each circle contributing loopValue. -/
def bracket (strands : ℕ) (word : Word) : Laurent :=
  ∑ state : State word,
    (∏ k, smoothingWeight state k) * loopValue ^ smoothingCircles strands word state

/-- Decorate the knot with the Chebyshev polynomial of degree color minus one. -/
def decoratedBracket (strands : ℕ) (word : Word) (color : ℕ) : Laurent :=
  (Polynomial.Chebyshev.S ℤ ((color : ℤ) - 1)).sum fun m a =>
    LaurentPolynomial.C (a : ℂ) * bracket (m * strands) (cableWord m word)

/-- Divide by the unknot before specializing the Laurent polynomial to a root of unity. -/
def IsReducedJones (strands : ℕ) (word : Word) (color : ℕ) (J : Laurent) : Prop :=
  decoratedBracket strands word color = J * decoratedBracket 1 [] color

def bracketRoot (color : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (-(Real.pi : ℂ) * Complex.I / (2 * (color : ℂ))))
    (Complex.exp_ne_zero _)

def jonesGrowth (J : Laurent) (color : ℕ) : ℝ :=
  ‖LaurentPolynomial.eval₂ (RingHom.id ℂ) (bracketRoot color) J‖ ^ (1 / (color : ℝ))

abbrev TubeDomain := Circle × ↥(Metric.ball (0 : ℂ) 2)

def coreImage (tube : TubeDomain → Sphere) : Set Sphere :=
  range fun z : Circle => tube (z, ⟨0, by simp⟩)

def tubeImage (tube : TubeDomain → Sphere) (P : ℂ → Prop) : Set Sphere :=
  tube '' {z | P z.2.val}

abbrev Exterior (tube : TubeDomain → Sphere) :=
  {x : Sphere // x ∉ tubeImage tube (fun z => ‖z‖ < 1)}

def exteriorBoundary (tube : TubeDomain → Sphere) : Set (Exterior tube) :=
  {x | x.val ∈ tubeImage tube (fun z => ‖z‖ = 1)}

abbrev Simplex (n : ℕ) := SimplexCategory.toTop₀.obj (SimplexCategory.mk n)
abbrev SingularChains (R : Type) [Zero R] (X : TopCat) (n : ℕ) := (Simplex n ⟶ X) →₀ R

def chainBoundary {R : Type} [CommRing R] {X : TopCat} {n : ℕ}
    (z : SingularChains R X (n + 1)) : SingularChains R X n :=
  z.sum fun σ a => ∑ i : Fin (n + 2),
    Finsupp.single (SimplexCategory.toTop₀.map (SimplexCategory.δ i) ≫ σ)
      ((-1 : R) ^ i.val * a)

def SupportedIn {R : Type} [Zero R] {X : TopCat} (B : Set X) {n : ℕ}
    (z : SingularChains R X n) : Prop :=
  ∀ σ : Simplex n ⟶ X, z σ ≠ 0 → range σ ⊆ B

def RelativeCycle {R : Type} [CommRing R] {X : TopCat} (B : Set X)
    (z : SingularChains R X 3) : Prop :=
  SupportedIn B (chainBoundary (n := 2) z)

def RelativeHomologous {R : Type} [CommRing R] {X : TopCat} (B : Set X)
    (z w : SingularChains R X 3) : Prop :=
  ∃ (b : SingularChains R X 4) (c : SingularChains R X 3),
    SupportedIn B c ∧ z - w = chainBoundary (n := 3) b + c

/-- A generator of integral top-dimensional homology relative to the boundary. -/
def IsFundamental {X : TopCat} (B : Set X) (z : SingularChains ℤ X 3) : Prop :=
  RelativeCycle B z ∧
    ∀ w : SingularChains ℤ X 3, RelativeCycle B w →
      ∃! m : ℤ, RelativeHomologous B w (m • z)

/-- The real l1 seminorm of the image of the integral fundamental class. -/
def simplicialVolume {X : TopCat} (B : Set X) (z : SingularChains ℤ X 3) : ℝ :=
  let zReal : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
  sInf {v | ∃ w : SingularChains ℝ X 3, RelativeHomologous B w zReal ∧
    v = w.sum (fun _ a => |a|)}

/-- The volume of the regular ideal tetrahedron from the Lobachevsky function. -/
def regularIdealTetrahedronVolume : ℝ :=
  -3 * ∫ t in (0 : ℝ)..(Real.pi / 3), Real.log (2 * Real.sin t)

/-- The Murakami–Murakami volume conjecture for knots, in exponential form. -/
theorem main :
    ∀ (strands : ℕ) (word : Word), 0 < strands →
      (∀ crossing ∈ word, crossing.1 + 1 < strands) →
      ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
        coreImage tube = braidClosure strands word →
      ∀ z : SingularChains ℤ (TopCat.of (Exterior tube)) 3,
        IsFundamental (exteriorBoundary tube) z →
      ∃ J : ℕ → Laurent,
        (∀ n, IsReducedJones strands word (n + 2) (J n)) ∧
        Tendsto (fun n => jonesGrowth (J n) (n + 2)) atTop
          (𝓝 (Real.exp (regularIdealTetrahedronVolume *
            simplicialVolume (exteriorBoundary tube) z / (2 * Real.pi)))) := by
  sorry

end

end OMA.S_wp_volume_conjecture
