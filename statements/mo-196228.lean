import Mathlib

/-! # Homology of derivations of a differential graded Lie algebra
https://mathoverflow.net/questions/196228

The natural evaluation action descends to homology. We state descent on
representatives: cycles evaluate to cycles, and changing either cycle by a
boundary changes its value by a boundary.
-/
namespace OMA.S_mo_196228

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def sign (n : ℤ) : ℚ := if n % 2 = 0 then 1 else -1

structure DGLA (V : Type*) [AddCommGroup V] [Module ℚ V] where
  g : ℤ → Submodule ℚ V
  grading : DirectSum.IsInternal g
  br : V →ₗ[ℚ] V →ₗ[ℚ] V
  graded : ∀ i j x y, x ∈ g i → y ∈ g j → br x y ∈ g (i+j)
  skew : ∀ i j x y, x ∈ g i → y ∈ g j → br x y = -(sign (i*j)) • br y x
  jacobi : ∀ i j x y z, x ∈ g i → y ∈ g j → br x (br y z) = br (br x y) z + sign (i*j) • br y (br x z)
  d : V →ₗ[ℚ] V
  lower : ∀ i x, x ∈ g i → d x ∈ g (i-1)
  sq : ∀ x, d (d x) = 0
  leib : ∀ i x y, x ∈ g i → d (br x y) = br (d x) y + sign i • br x (d y)

structure Der (L : DGLA V) (n : ℤ) where
  op : V →ₗ[ℚ] V
  graded : ∀ i x, x ∈ L.g i → op x ∈ L.g (i+n)
  rule : ∀ i x y, x ∈ L.g i → op (L.br x y) = L.br (op x) y + sign (n*i) • L.br x (op y)

def comm (L : DGLA V) {n : ℤ} (f : Der L n) (x : V) : V := L.d (f.op x) - sign n • f.op (L.d x)

def Cycle (L : DGLA V) (i : ℤ) (x : V) := x ∈ L.g i ∧ L.d x = 0

def Homologous (L : DGLA V) (i : ℤ) (x y : V) := ∃ z ∈ L.g (i+1), x-y = L.d z

/-- Evaluation defines an action of derivation homology on the homology of L. -/
theorem main : ∀ (L : DGLA V) (n i : ℤ) (f f' : Der L n)
    (_ : ∀ a, comm L f a = 0) (_ : ∀ a, comm L f' a = 0)
    (x y : V), Cycle L i x → Cycle L i y →
    Cycle L (i+n) (f.op x) ∧
    ((∃ t : Der L (n+1), ∀ a, f.op a - f'.op a = comm L t a) →
      Homologous L i x y → Homologous L (i+n) (f.op x) (f'.op y)) := by sorry

end OMA.S_mo_196228
