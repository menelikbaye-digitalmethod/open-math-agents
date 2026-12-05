import Mathlib

/-! # About monotonicity of parabolic Kazhdan Lusztig polynomials
Source: https://mathoverflow.net/questions/339122

We formulate the proposed inequality on the type-A2 Coxeter system.
A disproof on this system disproves the proposed inequality for Coxeter systems.
We use Deodhar's right-descent recurrence for the type-q parabolic R polynomials
and the degree and duality characterization of the parabolic KL polynomials.
-/
namespace OMA.S_mo_339122

open Polynomial
abbrev W := Equiv.Perm (Fin 3)
abbrev Q := Polynomial ℤ

def s : W := Equiv.swap 0 1
def t : W := Equiv.swap 1 2
def gen (i : Bool) : W := if i then t else s

def words : List (List Bool) := [[], [false], [true], [false,true], [true,false], [false,true,false], [true,false,true]]
def value (a : List Bool) : W := (a.map gen).prod
def len (x : W) : ℕ := if x = 1 then 0 else if x = s ∨ x = t then 1 else if x = s*t ∨ x = t*s then 2 else 3

def br (x y : W) : Prop := words.any (fun b => value b == y &&
  words.any (fun a => value a == x && decide (a.Sublist b))) = true
instance (x y : W) : Decidable (br x y) := inferInstanceAs (Decidable (_ = true))
def minRep (x : W) : Prop := len x < len (s*x)
instance (x : W) : Decidable (minRep x) := inferInstanceAs (Decidable (_ < _))

/-- The defining equations, restricted to the minimal representatives for I = {s}.
The last identity is q^(l(y)-l(x)) P_xy(q⁻¹) = ∑ R_xz(q) P_zy(q). -/
def IsKL (R P : W → W → Q) : Prop :=
  (∀ x y, minRep x → minRep y → ¬ br x y → R x y = 0 ∧ P x y = 0) ∧
  (∀ x, minRep x → R x x = 1 ∧ P x x = 1) ∧
  (∀ x y i, minRep x → minRep y → br x y → x ≠ y →
    len (y * gen i) < len y →
    R x y = if len (x * gen i) < len x then R (x * gen i) (y * gen i)
      else if minRep (x * gen i) then (X-1) * R x (y * gen i) + X * R (x * gen i) (y * gen i)
      else -R x (y * gen i)) ∧
  (∀ x y, minRep x → minRep y → br x y → x ≠ y →
    (∀ k : ℕ, len y - len x ≤ 2*k → (P x y).coeff k = 0) ∧
    (∑ j ∈ Finset.range (len y - len x + 1), monomial (len y - len x - j) ((P x y).coeff j)) =
      ∑ z : W, if minRep z ∧ br x z ∧ br z y then R x z * P z y else 0)

theorem main : ∀ R P : W → W → Q, IsKL R P →
  ∀ u v w, minRep u → minRep v → minRep w → br u v → br v w →
    ∀ k : ℕ, (P v w).coeff k ≤ (P u w).coeff k := by sorry
end OMA.S_mo_339122
