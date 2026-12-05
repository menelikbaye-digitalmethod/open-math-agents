import Mathlib

namespace OMA.S_arxiv_2105_15160

/-- Truth values `f, u, t` of weak Kleene logic. -/
inductive K3 | f | u | t
  deriving DecidableEq

/-- Weak Kleene conjunction: `u` is absorbing, otherwise classical. -/
def K3.and : K3 → K3 → K3
  | .u, _ => .u
  | _, .u => .u
  | .t, .t => .t
  | _, _ => .f

/-- Weak Kleene disjunction: `u` is absorbing, otherwise classical. -/
def K3.or : K3 → K3 → K3
  | .u, _ => .u
  | _, .u => .u
  | .f, .f => .f
  | _, _ => .t

/-- Ferguson's nine-valued matrix `NC`: values `K × K`, `¬⟨v₀, v₁⟩ = ⟨v₁, v₀⟩`, designated values
`{t} × K`. The second coordinate behaves as a falsity value, so
`⟨v₀, v₁⟩ ∧ ⟨v₀', v₁'⟩ = ⟨v₀ ∧ v₀', v₁ ∨ v₁'⟩` and `⟨v₀, v₁⟩ ∨ ⟨v₀', v₁'⟩ = ⟨v₀ ∨ v₀', v₁ ∧ v₁'⟩`
(weak Kleene). These are the truth tables of `NC` printed in Tables 2 and 3 of the paper (for
example `ff ∧ ft = ft` and `ff ∨ ft = ff`); the displayed componentwise formulas in its
Section 1 have `∧`/`∨` in the second coordinate the wrong way round, and with them the stated
epimorphism would not exist. -/
abbrev NC := K3 × K3

def NC.neg (x : NC) : NC := (x.2, x.1)
def NC.and (x y : NC) : NC := (K3.and x.1 y.1, K3.or x.2 y.2)
def NC.or (x y : NC) : NC := (K3.or x.1 y.1, K3.and x.2 y.2)
def NC.des (x : NC) : Prop := x.1 = .t

/-- Belnap–Dunn values `B, T, F, N` of FDE (`B` both, `N` neither). -/
inductive FDE | B | T | F | N
  deriving DecidableEq

def FDE.neg : FDE → FDE
  | .B => .B
  | .T => .F
  | .F => .T
  | .N => .N

/-- FDE conjunction: the meet of the De Morgan lattice `F < B, N < T` with `B, N` incomparable. -/
def FDE.and : FDE → FDE → FDE
  | .T, y => y
  | x, .T => x
  | .F, _ => .F
  | _, .F => .F
  | .B, .B => .B
  | .N, .N => .N
  | _, _ => .F

/-- FDE disjunction: the join of the same lattice. -/
def FDE.or : FDE → FDE → FDE
  | .F, y => y
  | x, .F => x
  | .T, _ => .T
  | _, .T => .T
  | .B, .B => .B
  | .N, .N => .N
  | _, _ => .T

def FDE.des (x : FDE) : Prop := x = .B ∨ x = .T

/-- The four values `b, t, f, n` of Fine's matrix `AC₂`. -/
inductive AC2 | b | t | f | n
  deriving DecidableEq

def AC2.neg : AC2 → AC2
  | .b => .b
  | .t => .f
  | .f => .t
  | .n => .n

/-- `∧` and `∨` of `AC₂` coincide: `b` is absorbing, `n` is neutral, `t ∧ f = b`. -/
def AC2.and : AC2 → AC2 → AC2
  | .n, y => y
  | x, .n => x
  | .t, .t => .t
  | .f, .f => .f
  | _, _ => .b

def AC2.des (x : AC2) : Prop := x = .f ∨ x = .n

/-- Fine's sixteen-valued matrix `FC = FDE × AC₂` (direct product: all connectives and
designation componentwise). -/
abbrev FC := FDE × AC2

def FC.neg (x : FC) : FC := (FDE.neg x.1, AC2.neg x.2)
def FC.and (x y : FC) : FC := (FDE.and x.1 y.1, AC2.and x.2 y.2)
def FC.or (x y : FC) : FC := (FDE.or x.1 y.1, AC2.and x.2 y.2)
def FC.des (x : FC) : Prop := FDE.des x.1 ∧ AC2.des x.2

/-- Main result of Zach, *An epimorphism between Fine and Ferguson's matrices for Angell's AC*
(arXiv:2105.15160): Ferguson's nine-valued matrix `NC` is an epimorphic image of Fine's
sixteen-valued matrix `FC`, i.e. there is a surjective strong homomorphism `FC → NC`
(it commutes with `¬, ∧, ∨` and a value is designated iff its image is). -/
theorem main :
    ∃ h : FC → NC, Function.Surjective h ∧
      (∀ x, h (FC.neg x) = NC.neg (h x)) ∧
      (∀ x y, h (FC.and x y) = NC.and (h x) (h y)) ∧
      (∀ x y, h (FC.or x y) = NC.or (h x) (h y)) ∧
      (∀ x, FC.des x ↔ NC.des (h x)) := by
  sorry

end OMA.S_arxiv_2105_15160
