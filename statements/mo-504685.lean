import Mathlib
/-! # Solving a large system of polynomial equations over F₂
https://mathoverflow.net/questions/504685

Sparse input: an equation is an arbitrary-length sum of monomials.
The solver substitutes into the polynomials at each branch and prunes
inconsistent constant equations without constructing a SAT instance.
-/
namespace OMA.S_mo_504685
abbrev Mon (n : Nat) := List (Fin n)
abbrev F2Poly (n : Nat) := List (Mon n)
variable {n : Nat}
def valM (x : Fin n → ZMod 2) (m : Mon n) := (m.map x).prod
def valP (x : Fin n → ZMod 2) (p : F2Poly n) := (p.map (valM x)).sum
def cutM (b : ZMod 2) : Mon (n+1) → Option (Mon n)
  | [] => some []
  | i :: t => Fin.cases (if b = 0 then none else cutM b t) (fun j => (cutM b t).map (j :: ·)) i
def cutP (b : ZMod 2) (p : F2Poly (n+1)) := p.filterMap (cutM b)
def solve : (n : Nat) → List (F2Poly n) → Bool → Option (Fin n → ZMod 2)
  | 0, s, used => if used && s.all (fun p => decide (valP Fin.elim0 p = 0)) then some Fin.elim0 else none
  | n+1, s, used => if s.contains [[]] then none else
      match solve n (s.map (cutP 0)) used with
      | some x => some (Fin.cons 0 x)
      | none => (solve n (s.map (cutP 1)) true).map (Fin.cons 1)
def Good (s : List (F2Poly n)) (x : Fin n → ZMod 2) := x ≠ 0 ∧ ∀ p ∈ s, valP x p = 0
theorem main : ∀ n (s : List (F2Poly n)),
    (∀ x, solve n s false = some x → Good s x) ∧
    (solve n s false = none ↔ ¬ ∃ x, Good s x) := by sorry
end OMA.S_mo_504685
