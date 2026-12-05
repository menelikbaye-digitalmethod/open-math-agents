import Mathlib

namespace OMA.S_arxiv_1912_11002

abbrev Vec (d : ℕ) := Fin d → ℝ

abbrev Exponent (d r : ℕ) :=
  {a : Fin d → Fin (r+1) // (∑ i, (a i).val) ≤ r}

abbrev Atom (d r : ℕ) := Exponent d r × Fin d
abbrev Field (d r : ℕ) := Atom d r → ℝ

noncomputable def evaluate {d r : ℕ} (c : Field d r) (x : Vec d)
    (leading : Bool := false) : Vec d := fun j =>
  ∑ a : Exponent d r, if leading = false ∨ (∑ i, (a.val i).val) = r then
    c (a,j) * ∏ i, x i ^ (a.val i).val else 0

def dot {d : ℕ} (u v : Vec d) : ℝ := ∑ i, u i * v i

/-- Vanishing of the radial contraction of the homogeneous degree-r part.
In three dimensions a two-form is represented by its three flux components. -/
def trimmedCondition {d r : ℕ} (two : Bool) (c : Field d r) : Prop :=
  ∀ x : Vec d, if two then
    ∀ i j, x i * evaluate c x true j = x j * evaluate c x true i
  else dot x (evaluate c x true) = 0

/-- Trace vanishes on the hyperplane with normal v and offset b. -/
def zeroOnFace {d r : ℕ} (two : Bool) (c : Field d r) (v : Vec d) (b : ℝ) : Prop :=
  ∀ x : Vec d, dot v x = b →
    if two then dot v (evaluate c x) = 0
    else ∀ t : Vec d, dot v t = 0 → dot (evaluate c x) t = 0

def triVertex : Fin 3 → Vec 2 := ![![0,0], ![1,0], ![0,1]]

def tetVertex : Fin 4 → Vec 3 :=
  ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

def triSpace {r : ℕ} (trim interior : Bool) (c : Field 2 r) : Prop :=
  (trim = true → trimmedCondition false c) ∧
  (interior = true → zeroOnFace false c ![1,0] 0 ∧
    zeroOnFace false c ![0,1] 0 ∧ zeroOnFace false c ![1,1] 1)

def tetSpace {r : ℕ} (two trim interior : Bool) (c : Field 3 r) : Prop :=
  (trim = true → trimmedCondition two c) ∧
  (interior = true → ∀ i, zeroOnFace two c (tetVertex i) (-1))

def isBasisFor {d r : ℕ} {ι : Type} (B : ι → Field d r) (P : Field d r → Prop) : Prop :=
  LinearIndependent ℝ B ∧ ∀ v, v ∈ Submodule.span ℝ (Set.range B) ↔ P v

/-- Pullback by every affine permutation of the three vertices. -/
def triangleBasis (r : ℕ) (trim interior : Bool) : Prop :=
  ∃ (ι : Type) (B : ι → Field 2 r), isBasisFor B (triSpace trim interior) ∧
    ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Vec 2) (σ : Equiv.Perm (Fin 3)),
      (∀ j, A.mulVec (triVertex j) + b = triVertex (σ j)) →
      ∀ i, ∃ (j : ι) (neg : Bool), ∀ x : Vec 2,
        A.transpose.mulVec (evaluate (B i) (A.mulVec x + b)) =
          if neg then -evaluate (B j) x else evaluate (B j) x

def rename {d r : ℕ} (p : Equiv.Perm (Fin d)) (u : Atom d r) : Atom d r :=
  (⟨fun j => u.1.val (p.symm j), by
    exact (p.symm.sum_comp (fun i => (u.1.val i).val)).le.trans u.1.property⟩, p u.2)

/-- Pulling back a coordinate monomial form permutes its exponent and
component. Axis sign changes multiply each coordinate and differential;
a flux component also picks up the orientation sign. -/
def signBit {r : ℕ} (two : Bool) (p : Equiv.Perm (Fin 3)) (e : Fin 3 → Bool)
    (u : Atom 3 r) : Bool :=
  decide (((∑ j, if e j then (u.1.val j).val else 0) +
    (if e u.2 then 1 else 0) + (if two ∧ p.sign = -1 then 1 else 0)) % 2 = 1)

def tetrahedronBasis (r : ℕ) (two trim interior : Bool) : Prop :=
  ∃ (ι : Type) (B : ι → Field 3 r), isBasisFor B (tetSpace two trim interior) ∧
    ∀ (p : Equiv.Perm (Fin 3)) (e : Fin 3 → Bool),
      Even ((Finset.univ.filter (fun j => e j = true)).card) →
      ∀ i, ∃ (j : ι) (neg : Bool), ∀ u,
        (if signBit two p e u then -(B i u) else B i u) =
          if neg then -(B j (rename p u)) else B j (rename p u)

def triangleDegrees (r : ℕ) (trim interior : Bool) : Prop :=
  if trim then r % 3 ≠ 2 else r % 3 ≠ 0 ∨ (interior = true ∧ r = 0)

def tetrahedronDegrees (r : ℕ) (two trim interior : Bool) : Prop :=
  if two then
    if trim then r ∈ ([0,1,2,3,4,6,7,10] : List ℕ) else r ∈ ([0,1,2,4,5,8] : List ℕ)
  else if interior then
    if trim then r ∈ ([0,1,2,3,4,5,7,8,11] : List ℕ)
    else r ∈ ([0,1,2,3,4,5,6,8,9,12] : List ℕ)
  else if trim then r ∈ ([0,1,3,4,7] : List ℕ) else r ∈ ([0,1,2,4,5,8] : List ℕ)

theorem main :
    (∀ r trim interior, triangleBasis r trim interior → triangleDegrees r trim interior) ∧
    (∀ r two trim interior, tetrahedronBasis r two trim interior →
      tetrahedronDegrees r two trim interior) := by sorry

end OMA.S_arxiv_1912_11002
