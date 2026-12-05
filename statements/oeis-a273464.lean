import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Equilateral triangle tilings with fixed numbers of lozenges

Source: https://oeis.org/A273464 and https://arxiv.org/abs/1909.06336
Credit: @NOELOO6

With side n=m+2, the downward unit triangles have barycentric integer
coordinates adding to m. A lozenge joins one such triangle to one
upward neighbor. A set of lozenges with disjoint endpoints determines
the tiling, since every remaining unit triangle is a singleton tile.

The fifth column is Mathar's Conjecture 1. His paper also gives the
sixth column as Conjecture 2. Its first expression fixes the missing
plus sign between the quadratic and linear terms in the expansion.
The fourth column was proved previously by Dresden and Sijaric.
The last two difference claims in the catalogue have counterexamples
at k=3. The stated constant and vanishing do hold eventually.
-/
namespace OMA.S_oeis_a273464
open Finset Polynomial
noncomputable section
open scoped Classical
abbrev Pos := ℤ × ℤ × ℤ
inductive Facing | down | up deriving DecidableEq, Repr
abbrev Vtx := Facing × Pos
abbrev Edge := Vtx × Vtx

def dirs : Fin 3 → Pos
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (0,0,1)
def points (m : ℕ) : Finset Pos := (range (m+1)).biUnion fun (a : ℕ) =>
  (range (m-a+1)).image fun (b : ℕ) => ((a:ℤ),(b:ℤ),((m-a-b:ℕ):ℤ))
def lozenges (m : ℕ) : Finset Edge := (points m).biUnion fun p =>
  univ.image fun i : Fin 3 => ((Facing.down,p),(Facing.up,p+dirs i))
def board : ℕ → Finset Edge
  | 0 => ∅
  | 1 => ∅
  | m+2 => lozenges m

def uses (e : Edge) (v : Vtx) := e.1=v ∨ e.2=v
def admissible (s : Finset Edge) :=
  ∀ e∈s, ∀ f∈s, e≠f → ¬uses f e.1 ∧ ¬uses f e.2
def placements (n : ℕ) := (board n).powerset.filter admissible
def T (n k : ℕ) : ℚ := (((placements n).filter fun s => s.card=k).card:ℚ)

def poly4 (n : ℚ) := 3*(n-2)*(n-3)*(9*n^6+9*n^5-135*n^4-81*n^3+670*n^2+104*n-1216)/128
def poly5 (n : ℚ) := 3*(n-3)*(n+3)*(27*n^8-135*n^7-387*n^6+2835*n^5-168*n^4-18732*n^3+19568*n^2+36992*n-56320)/1280
def poly6 (n : ℚ) := (81*n^12-486*n^11-2835*n^10+21870*n^9+26775*n^8-384786*n^7+131751*n^6+3275730*n^5-3798716*n^4-13254088*n^3+22481984*n^2+19678080*n-42024960)/5120

def D (k d n : ℕ) : ℚ := ∑ s∈range (d+1), (-1:ℚ)^s*d.choose s*T (n-s) k
def S (k : ℕ) : ℚ := ∏ i∈range k, (6*(i:ℚ)+3)

theorem main :
    (∀ n≥2, T n 4=poly4 n) ∧ (∀ n≥3, T n 5=poly5 n) ∧ (∀ n≥3, T n 6=poly6 n) ∧
    (D 3 7 8=2 ∧ D 3 6 7=403 ∧ S 3=405) ∧
    (∀ k, ∃ N, ∀ n≥N, D k (2*k+1) n=0 ∧ D k (2*k) n=S k) ∧
    (∀ k : ℕ, ∃ (P : ℚ[X]) (N : ℕ), P.natDegree=2*k ∧
      P.leadingCoeff=(3/2:ℚ)^k/k.factorial ∧ ∀ n≥N, T n k=P.eval (n:ℚ)) ∧
    T 1 1=0 ∧ (∀ m : ℕ,
      (∀ s∈placements (m+2), 2*s.card≤(m+1)*(m+2)) ∧
      ∃ s∈placements (m+2), 2*s.card=(m+1)*(m+2)) := by
  sorry

end
end OMA.S_oeis_a273464
