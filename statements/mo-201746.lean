import Mathlib
/-! # Loop weights and character of the fundamental sl₂ evaluation representation
https://mathoverflow.net/questions/201746

Generator coordinates: the three tags are E,F,H. Tensor coordinates are the two rows of coefficients in the ordered pure tensor basis ++,+−,−+,−−. The actions of the modes are a^r times the indicated operators. The two coordinate basis eigenvectors give the character with multiplicities.
-/
namespace OMA.S_mo_201746
abbrev V := ℂ × ℂ
abbrev T := V × V
inductive Gen | E | F | H
open Gen
def act : Gen → V → V
| E,(x,y) => (y,0)
| F,(x,y) => (0,x)
| H,(x,y) => (x,-y)
def tens : Gen → T → T
| E,((x,y),(z,w)) => ((y+z,w),(w,0))
| F,((x,y),(z,w)) => ((0,x),(x,y+z))
| H,((x,y),(z,w)) => ((2*x,0),(0,-2*w))
def stable {M : Type} [AddCommGroup M] [Module ℂ M] (a : ℂ) (op : Gen → M → M) (S : Submodule ℂ M) := ∀ g (r : ℤ) v, v ∈ S → a^r • op g v ∈ S
def simplePart {M : Type} [AddCommGroup M] [Module ℂ M] (a : ℂ) (op : Gen → M → M) (S : Submodule ℂ M) := S ≠ ⊥ ∧ stable a op S ∧ ∀ U ≤ S, stable a op U → U = ⊥ ∨ U = S
theorem main : ∀ a : ℂ, a ≠ 0 → Module.finrank ℂ V = 2 ∧ simplePart a act ⊤ ∧ (∀ r : ℤ, a^r • act E (1,0) = 0) ∧ (∀ r : ℤ, a^r • act H (1,0) = a^r • ((1,0):V) ∧ a^r • act H (0,1) = (-a^r) • ((0,1):V)) ∧ ¬ simplePart a tens ⊤ ∧ ∃ S A : Submodule ℂ T, IsCompl S A ∧ simplePart a tens S ∧ simplePart a tens A := by sorry
end OMA.S_mo_201746
