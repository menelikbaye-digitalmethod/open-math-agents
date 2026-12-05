import Mathlib

/-!
# Braided lobsters

Source: https://mathoverflow.net/questions/327635 (Joseph Van Name, April 2019; no answers)
Credit: @sullibar

## The question, as the source states it
If (X, m) is a median algebra, then for each x in X define y ∧ₓ z = m(x, y, z); this is a
meet-semilattice with least element x, with ordering y ≤ₓ z iff y = m(x, y, z). An unrooted
lobster is a median algebra (X, m) where, for all x, y in X, the interval ([x, y], ≤ₓ) is a
linear ordering. A median algebra (X, m) is non-linear if there is no linear ordering ≤ on X
with m(x, y, z) = (x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z) for all x, y, z. A left lobster group is a group
G with a median operation m making (G, m) a lobster and with
r · m(x, y, z) = m(r · x, r · y, r · z) for all r, x, y, z.

Can the braid group Bₙ, for n > 2 with n a natural number or ∞, be endowed with a ternary
operation m so that (Bₙ, m) is a non-linear left lobster group?

## What this file states
There is a ternary operation m on the infinite braid group B_∞ such that (B_∞, m) is a lobster,
m is non-linear, and m is invariant under left multiplication. This is the n = ∞ case of the
first question of the post. A disproof (no such m exists) answers it just as well.

Only n = ∞ is stated because finite n appears to be settled, negatively, by a short argument:
if a group G has a central element z with z² ≠ 1, then every left-invariant lobster on G is
linear. (Sketch: with p = m(z⁻¹, 1, z) and w = z or z², one gets p ∈ [w⁻¹p, wp]; by
centrality and invariance g ∈ [w⁻¹g, wg] for every g; if some c = m(x, y, t) were none of
x, y, t, one of them, say x, lies in a direction at c containing neither wc nor w⁻¹c, which
forces c = m(w⁻¹x, x, wx) = x. So every median is one of its arguments, and such a lobster is
the median of a linear order.) For finite n > 2 the centre of Bₙ is infinite cyclic, generated
by the full twist Δ². The centre of B_∞ is trivial, so the argument does not apply. This
argument is a hand proof by the submitter, not machine-checked and not from the source.

The post asks three further questions, which are NOT stated here: the same with two-sided
invariance, and both versions for the pure braid groups.

## Modelling choices
* Median algebra: a ternary operation with m(x, y, y) = y, m(x, y, z) = m(z, x, y),
  m(x, y, z) = m(x, z, y) and m(m(x, w, y), w, z) = m(x, w, m(y, w, z)). These are the usual
  axioms (majority, symmetry, associativity). The post does not list axioms.
* Interval: [x, y] = {z | m(x, y, z) = z}, the usual interval of a median algebra. The post
  uses the notation without defining it.
* Linear ordering of ([x, y], ≤ₓ): any two u, v in [x, y] are comparable, that is
  u = m(x, u, v) or v = m(x, v, u). That ≤ₓ is a partial order holds in every median algebra.
* Non-linear: there is no linear order on the underlying set for which m is the lattice median
  max (max (min x y) (min x z)) (min y z).
* Braid group Bₙ: generators σ₁, σ₂, … with index below n, and Artin's relations
  σᵢ σᵢ₊₁ σᵢ = σᵢ₊₁ σᵢ σᵢ₊₁ and σᵢ σⱼ = σⱼ σᵢ for j ≥ i + 2. The generator σᵢ₊₁ is the natural
  number i with i + 1 < n (in `ℕ∞`), so n = 3 gives two generators and n = ∞ gives one for
  every natural number, which is the usual B_∞ (the union of the Bₙ).
* B_∞ is `BraidGroup ⊤`; the definition is kept for general `n : ℕ∞`.
-/

namespace OMA.S_mo_327635

/-- The axioms of a median algebra for a ternary operation m: majority, the two symmetries
that generate all permutations of the arguments, and associativity. -/
def IsMedian {X : Type} (m : X → X → X → X) : Prop :=
  (∀ x y : X, m x y y = y) ∧ (∀ x y z : X, m x y z = m z x y) ∧
    (∀ x y z : X, m x y z = m x z y) ∧
    ∀ x w y z : X, m (m x w y) w z = m x w (m y w z)

/-- An (unrooted) lobster: a median algebra in which every interval
[x, y] = {z | m(x, y, z) = z} is linearly ordered by u ≤ₓ v iff u = m(x, u, v). -/
def IsLobster {X : Type} (m : X → X → X → X) : Prop :=
  IsMedian m ∧
    ∀ x y u v : X, m x y u = u → m x y v = v → (u = m x u v ∨ v = m x v u)

/-- m is the median operation of some linear order on X. -/
def IsLinearMedian {X : Type} (m : X → X → X → X) : Prop :=
  ∃ L : LinearOrder X, letI := L
    ∀ x y z : X, m x y z = max (max (min x y) (min x z)) (min y z)

/-- The index type of the Artin generators of Bₙ: the natural number i stands for σᵢ₊₁,
and it is a generator when i + 1 < n. -/
abbrev Gen (n : ℕ∞) : Type := {i : ℕ // (i : ℕ∞) + 1 < n}

/-- Artin's relators: the braid relation for neighbours and commutation for indices at
distance at least 2. -/
def braidRels (n : ℕ∞) : Set (FreeGroup (Gen n)) :=
  {w | ∃ i j : Gen n,
    (i.1 + 1 = j.1 ∧ w = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) ∨
      (i.1 + 2 ≤ j.1 ∧ w = FreeGroup.of i * FreeGroup.of j *
        (FreeGroup.of j * FreeGroup.of i)⁻¹)}

/-- The braid group Bₙ on n strands, for n a natural number or ∞. -/
abbrev BraidGroup (n : ℕ∞) : Type := PresentedGroup (braidRels n)

/-- MathOverflow 327635, first question, case n = ∞: the infinite braid group B_∞ carries a
ternary operation making it a non-linear left lobster group. A disproof is an equally valid
answer. -/
theorem main :
    ∃ m : BraidGroup ⊤ → BraidGroup ⊤ → BraidGroup ⊤ → BraidGroup ⊤,
      IsLobster m ∧ ¬ IsLinearMedian m ∧
        ∀ r x y z : BraidGroup ⊤, r * m x y z = m (r * x) (r * y) (r * z) := by
  sorry

end OMA.S_mo_327635
