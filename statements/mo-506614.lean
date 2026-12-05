import Mathlib

/-! # Relationship between detection in generalized homology and ordinary homology
https://mathoverflow.net/questions/506614

We use the spectrum version and cellular coordinates. The target is the wedge of
sphere spectra in degrees 1 and 2. A subwedge has the cells in `s`. With no
attaching maps the cellular differential is zero, so its ordinary homology is
the group of coefficient vectors on the cells of the specified degree. In these
coordinates a subwedge inclusion extends vectors by zero. It suffices to test
these actual maps: a class working for all maps would work for them. The
generalized theory is integral homology plus integral homology shifted by one.
-/
namespace OMA.S_mo_506614

inductive Cell | circle | sphere deriving DecidableEq

def deg : Cell → ℤ | .circle => 1 | .sphere => 2

abbrev H (s : Set Cell) (k : ℤ) (R : Type) := {c : Cell // c ∈ s ∧ deg c = k} → R

noncomputable def incl {R : Type} [Zero R] {k : ℤ} (s : Set Cell) (y : H s k R) : H Set.univ k R := by
  classical
  exact fun c => if h : c.val ∈ s then y ⟨c.val,h,c.property.2⟩ else 0

abbrev A (s : Set Cell) := H s 1 ℤ × H s 2 ℤ
noncomputable def aIncl (s : Set Cell) (y : A s) : A Set.univ := (incl s y.1, incl s y.2)
def x : A Set.univ := (fun _ => 1, fun _ => 1)

theorem main : ¬ ∃ (k : ℤ) (R : Type) (_ : AddCommGroup R) (z : H Set.univ k R),
    ∀ s : Set Cell, x ∈ Set.range (aIncl s) ↔ z ∈ Set.range (incl s) := by sorry
end OMA.S_mo_506614
