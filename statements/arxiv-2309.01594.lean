import Mathlib

/-!
# The proposed vertical-tensor homotopy for the horizontal differential

David Saunders, *Lepage Equivalents and the Variational Bicomplex*,
arXiv:2309.01594v3, Sections 6 and 8.

The proposed series for P must satisfy P dₕ θ = θ on every 1-contact form of
horizontal degree zero. Specialize to the trivial scalar bundle over ℝ²,
with the smooth symmetric connection whose only nonzero Christoffel symbol
is Γ⁰₁₁ = x₀. The formalization evaluates this required identity on the
contact generators θ_I at the origin. These generators, the connection
coefficients, and all successive operations have rational polynomial
coefficients in x₀, so the coefficient calculations are exact over ℚ.

The vertical operation is the coordinate formula of Section 6, with
connection jets computed by symmetrizing the lower indices. Contraction on
symmetric tensors sums over vector slots. Each successive vertical operation
lowers contact jet order by at least one, so the series stops after order I
plus one terms when applied to dₕ θ_I. The disproof works for arbitrary
scalar weights in the series, including the weights displayed in Section 8.
-/

namespace OMA.S_arxiv_2309_01594

abbrev Index := ℕ × ℕ
abbrev PolynomialTerms := List (ℕ × ℚ)

def directions : List Bool := [false, true]

def Index.unit (j : Bool) : Index := if j then (0, 1) else (1, 0)

def Index.count (I : Index) (j : Bool) : ℕ := if j then I.2 else I.1

def Index.add (I J : Index) : Index := (I.1 + J.1, I.2 + J.2)

def Index.sub (I J : Index) : Index := (I.1 - J.1, I.2 - J.2)

def Index.order (I : Index) : ℕ := I.1 + I.2

def derivative (p : PolynomialTerms) : PolynomialTerms :=
  p.filterMap fun (n, a) => if n = 0 then none else some (n - 1, n * a)

/-- Multiplication by the connection coefficient `Γʰⱼₖ`. Only `Γ⁰₁₁ = x₀` is nonzero. -/
def christoffel (h j k : Bool) (p : PolynomialTerms) : PolynomialTerms :=
  if !h && j && k then p.map (fun (n, a) => (n + 1, a)) else []

/-- Symmetrized connection jets for covectors, with `s + 1` lower indices. -/
def connectionJet : ℕ → Bool → Index → PolynomialTerms
  | 0, h, K => if K = Index.unit h then [(0, 1)] else []
  | s + 1, h, K => directions.flatMap fun j =>
      if K.count j = 0 then [] else
        let lower := K.sub (Index.unit j)
        let d := if j then [] else derivative (connectionJet s h lower)
        let transport := directions.flatMap fun k => christoffel h j k (connectionJet s k lower)
        (d ++ transport).map fun (n, a) => (n, a * (K.count j : ℚ) / (s + 2 : ℕ))

/-- A monomial `a x₀^n e^K dxʲ ∧ θ_I` in the trivial scalar jet bundle.
The horizontal degree is zero when `horizontal = none`.
The symmetric tensor powers are written as monomials in the coordinate vectors. -/
structure Term where
  contact : Index
  tensor : Index
  horizontal : Option Bool
  power : ℕ
  coefficient : ℚ

def vertical (w : List Term) : List Term :=
  w.flatMap fun t =>
    (List.range (t.contact.1 + 1)).flatMap fun a =>
      (List.range (t.contact.2 + 1)).flatMap fun b =>
        let K : Index := (a, b)
        if K.order = 0 then [] else directions.flatMap fun h =>
          (connectionJet (K.order - 1) h K).map fun (n, c) =>
            { t with contact := t.contact.sub K, tensor := t.tensor.add (Index.unit h)
                     power := t.power + n
                     coefficient := t.coefficient * (t.contact.1.choose a : ℚ) *
                       (t.contact.2.choose b : ℚ) * c }

def contract (w : List Term) : List Term :=
  w.filterMap fun t => t.horizontal.bind fun j =>
    if t.tensor.count j = 0 then none else
    some { t with tensor := t.tensor.sub (Index.unit j), horizontal := none
                  coefficient := t.coefficient * (t.tensor.count j : ℚ) }

/-- The covariant horizontal differential from degree zero to degree one. -/
def horizontalDifferential (w : List Term) : List Term :=
  w.flatMap fun t => directions.flatMap fun j =>
    let p := { t with horizontal := some j }
    let jetShift := { p with contact := t.contact.add (Index.unit j) }
    let dx := if j then [] else
      (derivative [(t.power, t.coefficient)]).map fun (n, a) =>
        { p with power := n, coefficient := a }
    let transport := directions.flatMap fun k =>
      if t.tensor.count k = 0 then [] else directions.flatMap fun h =>
        (christoffel h j k [(t.power, t.coefficient)]).map fun (n, a) =>
          { p with tensor := (t.tensor.sub (Index.unit k)).add (Index.unit h)
                   power := n, coefficient := a * (t.tensor.count k : ℚ) }
    jetShift :: (dx ++ transport)

def atOrigin (w : List Term) (I : Index) : ℚ :=
  ((w.filter fun t => t.contact == I && t.power == 0).map Term.coefficient).sum

/-- The coefficient of `θ_J` at the origin in the term with index `r` in
the proposed series, applied to the horizontal differential of `θ_I`. -/
def coefficient (I J : Index) (r : ℕ) : ℚ :=
  let dθ := horizontalDifferential [⟨I, (0, 0), none, 0, 1⟩]
  let contracted := contract ((vertical^[r + 1]) dθ)
  atOrigin (((contract ∘ horizontalDifferential)^[r]) contracted) J

def proposedWeight (r : ℕ) : ℚ :=
  (-1 : ℚ) ^ r / ((r + 2 : ℕ) * r.factorial : ℕ)

def IsHomotopyOnContactGenerators (a : ℕ → ℚ) : Prop :=
  ∀ I J : Index,
    ((List.range (I.order + 1)).map (fun r => a r * coefficient I J r)).sum =
      (if I = J then 1 else 0)

theorem main : IsHomotopyOnContactGenerators proposedWeight := by
  sorry

end OMA.S_arxiv_2309_01594
