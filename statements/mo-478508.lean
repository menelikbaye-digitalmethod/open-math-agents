import Mathlib

/-!
# Values of a 3-cocycle on Z/3 that determine its cohomology class

Source: https://mathoverflow.net/questions/478508
Credit: @t1c1

The asker evaluates a cocycle phi in Z^n(G, U(1)) (trivial action) at k input tuples and asks for
the least k such that the class [phi] is determined; the case of most interest is n = 3, G = Z_m.
`main` settles the case n = 3, G = Z/3 (as `ZMod 3`): the least such k is 2. U(1) is identified
with R/Z, so a cochain is encoded by a real-valued lift and an identity in U(1) is an identity in
R up to an integer. Cochains are inhomogeneous with the standard coboundary, written additively.
-/

namespace OMA.S_mo_478508

/-- The coboundary of a 2-cochain `ν` on an additive group `G` (inhomogeneous cochains):
`(d ν)(a, b, c) = ν(b, c) - ν(a + b, c) + ν(a, b + c) - ν(a, b)`. -/
def cob2 {G : Type*} [Add G] (ν : G → G → ℝ) (a b c : G) : ℝ :=
  ν b c - ν (a + b) c + ν a (b + c) - ν a b

/-- A real-valued 3-cochain `φ` is a 3-cocycle with values in `U(1) = ℝ/ℤ`: its coboundary
`(d φ)(a, b, c, d)` is an integer at every point. -/
def IsCocycle3 {G : Type*} [Add G] (φ : G → G → G → ℝ) : Prop :=
  ∀ a b c d : G, ∃ z : ℤ,
    φ b c d - φ (a + b) c d + φ a (b + c) d - φ a b (c + d) + φ a b c = z

/-- Two 3-cochains are cohomologous with values in `U(1) = ℝ/ℤ`: they differ by the
coboundary of a 2-cochain, up to an integer at every point. -/
def Cohomologous {G : Type*} [Add G] (φ ψ : G → G → G → ℝ) : Prop :=
  ∃ ν : G → G → ℝ, ∀ a b c : G, ∃ z : ℤ, φ a b c - ψ a b c = cob2 ν a b c + z

/-- The values of a 3-cocycle at the input triples in `S` determine its cohomology class:
two cocycles with the same values in `U(1)` on `S` are cohomologous. -/
def Determines {G : Type*} [Add G] (S : Finset (G × G × G)) : Prop :=
  ∀ φ ψ : G → G → G → ℝ, IsCocycle3 φ → IsCocycle3 ψ →
    (∀ s ∈ S, ∃ z : ℤ, φ s.1 s.2.1 s.2.2 - ψ s.1 s.2.1 s.2.2 = z) → Cohomologous φ ψ

/-- The least number of input triples whose values determine the class of every 3-cocycle of
`ZMod 3` with values in `U(1)` is 2. -/
theorem main :
    sInf {k : ℕ | ∃ S : Finset (ZMod 3 × ZMod 3 × ZMod 3), S.card = k ∧ Determines S} = 2 := by
  sorry

end OMA.S_mo_478508
