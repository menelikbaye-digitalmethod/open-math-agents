import Mathlib

/-!
# The seven-term downward lattice recurrence

Source: https://mathoverflow.net/questions/126796
Credit: @strickvl

Read the last predecessor as (i-1,j-1,k-1), completing the seven nonempty
subsets of the coordinates. A single boundary function covers edges and
corners shared by the three coordinate planes. The first-hit formula specializes
to the probability of reaching a boundary point labelled one.
-/

namespace OMA.S_mo_126796

namespace GridWalk
noncomputable section
open Finset

abbrev Point := ℕ × ℕ × ℕ

inductive Move | x | y | z | xy | xz | yz | xyz deriving DecidableEq

instance : Fintype Move :=
  ⟨{.x,.y,.z,.xy,.xz,.yz,.xyz},by intro m; cases m <;> simp⟩

def step : Move → Point
  | .x => (1,0,0) | .y => (0,1,0) | .z => (0,0,1)
  | .xy => (1,1,0) | .xz => (1,0,1) | .yz => (0,1,1) | .xyz => (1,1,1)

def retreat (s : Point) (m : Move) : Point :=
  (s.1-(step m).1,s.2.1-(step m).2.1,s.2.2-(step m).2.2)

def interior (s : Point) : Prop := 0<s.1 ∧ 0<s.2.1 ∧ 0<s.2.2

instance (s : Point) : Decidable (interior s) := by unfold interior; infer_instance

def height (s : Point) := s.1+s.2.1+s.2.2

def IsSolution (p : Point → Move → ℝ) (b f : Point → ℝ) : Prop :=
  (∀ s, ¬interior s → f s=b s) ∧ (∀ s, interior s → f s=∑ m,p s m*f (retreat s m))

def value (p : Point → Move → ℝ) (b : Point → ℝ) : ℕ → Point → ℝ
  | 0,s => b s
  | N+1,s => if interior s then ∑ m,p s m*value p b N (retreat s m) else b s

def solution (p : Point → Move → ℝ) (b : Point → ℝ) (s : Point) := value p b (height s) s

def next (s : Point) (m : Move) : Point := if interior s then retreat s m else s

def coefficient (p : Point → Move → ℝ) (s : Point) (m : Move) : ℝ :=
  if interior s then p s m else if m=.x then 1 else 0

def endpoint : (N : ℕ) → Point → (Fin N → Move) → Point
  | 0,s,_ => s
  | N+1,s,w => endpoint N (next s (w 0)) (Fin.tail w)

def weight (p : Point → Move → ℝ) : (N : ℕ) → Point → (Fin N → Move) → ℝ
  | 0,_,_ => 1
  | N+1,s,w => coefficient p s (w 0)*weight p N (next s (w 0)) (Fin.tail w)

def exits (s : Point) : Finset Point := univ.image (endpoint (height s) s)

def hit (p : Point → Move → ℝ) (s z : Point) : ℝ :=
  ∑ w : Fin (height s) → Move,if endpoint (height s) s w=z then weight p (height s) s w else 0

end
end GridWalk

namespace GridGreen
noncomputable section
open GridWalk Finset Classical

abbrev Polynomial := AddMonoidAlgebra ℝ Point

def stepPolynomial (p : Move → ℝ) : Polynomial :=
  ∑ m, AddMonoidAlgebra.single (step m) (p m)

def displacement (k : Move → ℕ) : Point := ∑ m, k m • step m

def weight (p : Move → ℝ) (k : Move → ℕ) : ℝ :=
  (Nat.multinomial univ k : ℝ) * ∏ m, p m ^ k m

def green (p : Move→ℝ) (d : Point) : ℝ :=
  ∑ j ∈ range (height d+1), (stepPolynomial p^j).coeff d

def lastStep (p : Move → ℝ) (b : Point → ℝ) (s : Point) : ℝ :=
  if interior s then ∑ m, p m * (if interior (retreat s m) then 0 else b (retreat s m)) else 0

end
end GridGreen

namespace GridMatrix
noncomputable section
open GridWalk Finset
open scoped Matrix

abbrev Cell (top : Point) := {s : Point // s∈Finset.Icc (1,1,1) top}

def transition (top : Point) (p : Point → Move → ℝ) : Matrix (Cell top) (Cell top) ℝ :=
  Matrix.of fun s t => ∑ m : Move, if retreat s m=t.val then p s m else 0

def boundaryTerm (top : Point) (p : Point → Move → ℝ) (b : Point → ℝ) (s : Cell top) :=
  ∑ m : Move, if interior (retreat s m) then 0 else p s m*b (retreat s m)

end
end GridMatrix

namespace GridAffine
noncomputable section
open GridWalk

def affine (c : ℝ) (a : ℝ × ℝ × ℝ) (s : Point) : ℝ :=
  c + a.1*s.1 + a.2.1*s.2.1 + a.2.2*s.2.2

def inBox (top s : Point) := GridWalk.interior s ∧ s.1 ≤ top.1 ∧ s.2.1 ≤ top.2.1 ∧ s.2.2 ≤ top.2.2

def corner (top s : Point) := (s.1=1 ∨ s.1=top.1) ∧
  (s.2.1=1 ∨ s.2.1=top.2.1) ∧ (s.2.2=1 ∨ s.2.2=top.2.2)

end
end GridAffine

open Finset GridWalk
open scoped Matrix

theorem main :
    (∀ (p : Point → Move → ℝ) (b : Point → ℝ), ∃! f, IsSolution p b f) ∧
    (∀ (p : Point → Move → ℝ) (b f : Point → ℝ), IsSolution p b f → ∀ s,
      f s = ∑ w : Fin (height s) → Move, weight p (height s) s w * b (endpoint (height s) s w) ∧
      f s = ∑ z ∈ exits s, hit p s z * b z ∧
      (fun u : GridMatrix.Cell s => f u.val) =
        (1-GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b) ∧
    (∀ (p : Point → Move → ℝ), (∀ s, GridWalk.interior s → ∀ m, 0≤p s m) →
      (∀ s, GridWalk.interior s → ∑ m,p s m=1) → ∀ s,
      (∀ z, 0≤hit p s z) ∧ (∑ z ∈ exits s,hit p s z)=1 ∧
      (∀ z ∈ exits s, ¬GridWalk.interior z) ∧
      ∀ b : Point → ℝ, (∀ z, ¬GridWalk.interior z → 0≤b z ∧ b z≤1) →
        0 ≤ solution p b s ∧ solution p b s≤1) ∧
    (∀ (p : Move → ℝ) (b f : Point → ℝ), IsSolution (fun _ => p) b f →
      ∀ s, GridWalk.interior s →
        f s = ∑ d ∈ Iic s, GridGreen.green p d * GridGreen.lastStep p b (s-d)) ∧
    (∀ (p : Move → ℝ) (j : ℕ) (d : Point),
      (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
        if GridGreen.displacement k = d then GridGreen.weight p k else 0) ∧
    (∀ (c : ℝ) (a : ℝ × ℝ × ℝ), (∀ s, GridWalk.interior s →
      0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) → a=(0,0,0)) ∧
    (∀ (top : Point), GridWalk.interior top → ∀ (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ),
      (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
      (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h)) := by
  sorry

end OMA.S_mo_126796
