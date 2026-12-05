import Mathlib.Tactic

/-!
# Internal cutting planes through the vertices of a row of cubes
Source: https://oeis.org/A347753 (Scott R. Shannon, September 2021)
Credit: @NOELOO6

The row occupies [0,n] × [0,1] × [0,1]. Its vertices have integral
first coordinate and the other two coordinates in {0,1}. A real affine
plane must contain three noncollinear vertices and have vertices
strictly on both sides. The type being counted consists of actual
sets of real points, so different equations of the same plane count
only once. The catalogue conjecture concerns the number of planes.
-/
namespace OMA.S_oeis_a347753
abbrev Corner := Fin 4
abbrev Point := ℝ × ℝ × ℝ
abbrev Vertex (n : ℕ) := Fin (n+1) × Corner

def cy : Corner → ℝ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1
def cz : Corner → ℝ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1

def point {n : ℕ} (u : Vertex n) : Point := (u.1.val,cy u.2,cz u.2)

def noncollinear (u v w : Point) : Prop :=
  (v.2.1-u.2.1)*(w.2.2-u.2.2)≠(w.2.1-u.2.1)*(v.2.2-u.2.2) ∨
  (v.1-u.1)*(w.2.1-u.2.1)≠(w.1-u.1)*(v.2.1-u.2.1) ∨
  (v.1-u.1)*(w.2.2-u.2.2)≠(w.1-u.1)*(v.2.2-u.2.2)

def linearValue (a b c : ℝ) (q : Point) := a*q.1+b*q.2.1+c*q.2.2

def Cutting (n : ℕ) (P : Set Point) : Prop := ∃ a b c d : ℝ,
  (a≠0 ∨ b≠0 ∨ c≠0) ∧ P={q | linearValue a b c q=d} ∧
  (∃ u v w : Vertex n,point u∈P ∧ point v∈P ∧ point w∈P ∧
    noncollinear (point u) (point v) (point w)) ∧
  (∃ u v : Vertex n,linearValue a b c (point u)<d ∧ d<linearValue a b c (point v))

theorem main : ∀ n : ℕ, 0<n →
    Nat.card {P : Set Point // Cutting n P}=(n+1)*(2*(n+1)^2-1) := by
  sorry

end OMA.S_oeis_a347753
