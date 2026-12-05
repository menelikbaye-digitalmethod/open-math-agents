import Mathlib

/-!
# Invariants and subgroups

Source: https://mathoverflow.net/questions/288187
Credit: @pankajarm

What is stated: the question is: an affine algebraic group G over an algebraically closed field K
acts on an affine variety X with closed orbits, H is a closed subgroup of G, X' is an H-stable closed
subvariety of X such that every G-orbit of X meets X' in exactly one H-orbit; is the (injective)
restriction map K[X]^G -> K[X']^H surjective, i.e. is the G-invariant extension of an H-invariant
regular function on X' always polynomial, and if not what is a counterexample? The answer is no,
and `main` is a counterexample over every algebraically closed field K:
X = {(s, y, z) : y^2 = z^3} in affine 3-space, G = the additive group (K, +) acting by
t . (s, y, z) = (s + t, y, z), H = the trivial subgroup, X' = {(s, s^3, s^2)}.
The five conjuncts of `main` say, in order: X' is contained in X; G maps X to X; the orbit of
(s, y, z) is the line {(s', y, z)} (so all orbits are Zariski closed); every G-orbit in X meets X'
in exactly one point (one orbit of the trivial group H); and the regular function (s, y, z) -> s
on X' (trivially H-invariant) is not the restriction of any polynomial P in K[s, y, z] that is
G-invariant on X. So K[X]^G -> K[X']^H is not surjective.
Reading choices: varieties are given by their K-points inside K^3 (K is algebraically closed and
X, X' are reduced, so regular functions are polynomial functions on the points); a G-invariant
regular function on X is a polynomial P with P(t . v) = P(v) for all t in K and v in X; X' is closed
since it is cut out by the equations y = s^3, z = s^2; the correction in the question (orbits of G
in X are closed) is included as the third conjunct.
Asks left out: whether surjectivity can be rescued when G or H (or both) are reductive (here H is
trivial, hence reductive, but G is the additive group, which is not).
How it is settled: refuted by the explicit counterexample above; a G-invariant P restricted to X'
equals P(0, s^3, s^2), a polynomial in s with zero coefficient of s, so it cannot be s.
-/

namespace OMA.S_mo_288187

/-- The affine variety `X = {(s, y, z) : y ^ 2 = z ^ 3}`, as a set of `K`-points. -/
def X (K : Type*) [Field K] : Set (Fin 3 → K) := {v | v 1 ^ 2 = v 2 ^ 3}

/-- The closed subvariety `X' = {(s, s ^ 3, s ^ 2)}` of `X`. -/
def X' (K : Type*) [Field K] : Set (Fin 3 → K) := {v | v 1 = v 0 ^ 3 ∧ v 2 = v 0 ^ 2}

/-- The action of the additive group `G = (K, +)`: translation of the first coordinate. -/
def act {K : Type*} [Field K] (t : K) (v : Fin 3 → K) : Fin 3 → K := ![v 0 + t, v 1, v 2]

theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K],
    X' K ⊆ X K ∧
    (∀ t : K, ∀ v ∈ X K, act t v ∈ X K) ∧
    (∀ v w : Fin 3 → K, (∃ t : K, w = act t v) ↔ (w 1 = v 1 ∧ w 2 = v 2)) ∧
    (∀ v ∈ X K, ∃! w, w ∈ X' K ∧ ∃ t : K, w = act t v) ∧
    ¬ ∃ P : MvPolynomial (Fin 3) K,
        (∀ t : K, ∀ v ∈ X K, MvPolynomial.eval (act t v) P = MvPolynomial.eval v P) ∧
        (∀ v ∈ X' K, MvPolynomial.eval v P = v 0) := by sorry

end OMA.S_mo_288187
