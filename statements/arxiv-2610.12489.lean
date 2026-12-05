import Mathlib

namespace OMA.S_arxiv_2610_12489

/-!
# No left-symmetric superalgebra structure on osp(1|2)

arXiv:2610.12489 (J. Loza), On the non-existence of a left-symmetric structure on osp(1|2)
in any characteristic. Burde showed that sl_2(K), for a field K of characteristic p > 2,
admits compatible left-symmetric algebra structures if and only if p = 3; the paper asks
whether such structures extend to the Lie superalgebra osp(1|2), whose even part is sl_2(K),
and shows that over a field of characteristic different from 2 the Lie superalgebra
osp(1|2) admits no compatible left-symmetric superalgebra structure.

We use the graded basis E, F, H (even) and T₊, T₋ (odd) of osp(1|2) by 3 × 3 matrices,
Eqs. (2.5) and (2.7) of the paper. A vector `v : Fin 5 → K` stands for the element
`v 0 • E + v 1 • F + v 2 • H + v 3 • T₊ + v 4 • T₋`, and the Lie superbracket of osp(1|2) is
the supercommutator `[a, b] = a b - (-1)^(|a| |b|) b a` of these matrices in gl(1|2).

A compatible left-symmetric superalgebra structure (Definitions 2.1 and 2.13) is a bilinear
product that maps homogeneous elements of parities `d` and `e` to elements of parity `d + e`,
whose associator `(a, b, c) = (a b) c - a (b c)` satisfies
`(a, b, c) = (-1)^(|a| |b|) (b, a, c)` for homogeneous `a, b, c`, and whose supercommutator
`a b - (-1)^(|a| |b|) b a` is the Lie superbracket of osp(1|2).
-/

universe u

variable (K : Type*) [Field K]

/-- The even generator `E` of osp(1|2). -/
def matE : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- The even generator `F` of osp(1|2). -/
def matF : Matrix (Fin 3) (Fin 3) K := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- The even generator `H` of osp(1|2). -/
def matH : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

/-- The odd generator `T₊` of osp(1|2). -/
def matTp : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 0, 0; 0, 1, 0]

/-- The odd generator `T₋` of osp(1|2). -/
def matTm : Matrix (Fin 3) (Fin 3) K := !![0, 0, 0; 0, 0, -1; 1, 0, 0]

/-- The element of osp(1|2) with coordinates `v` in the basis `E, F, H, T₊, T₋`. -/
def embed (v : Fin 5 → K) : Matrix (Fin 3) (Fin 3) K :=
  v 0 • matE K + v 1 • matF K + v 2 • matH K + v 3 • matTp K + v 4 • matTm K

/-- The parity of the basis vectors: `E, F, H` are even, `T₊, T₋` are odd. -/
def parity : Fin 5 → ZMod 2 := ![0, 0, 0, 1, 1]

/-- `v` is homogeneous of parity `d`. -/
def IsHomogeneous (d : ZMod 2) (v : Fin 5 → K) : Prop :=
  ∀ i, parity i ≠ d → v i = 0

/-- The sign `(-1)^(d e)`. -/
def superSign (d e : ZMod 2) : K := if d = 1 ∧ e = 1 then -1 else 1

/-- `mul` is a compatible left-symmetric superalgebra structure on osp(1|2). -/
def IsCompatibleLSSA (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K)) : Prop :=
  (∀ (d e : ZMod 2) (x y : Fin 5 → K), IsHomogeneous K d x → IsHomogeneous K e y →
      IsHomogeneous K (d + e) (mul x y)) ∧
  (∀ (d e : ZMod 2) (x y : Fin 5 → K), IsHomogeneous K d x → IsHomogeneous K e y →
      embed K (mul x y - superSign K d e • mul y x) =
        embed K x * embed K y - superSign K d e • (embed K y * embed K x)) ∧
  (∀ (d e f : ZMod 2) (x y z : Fin 5 → K), IsHomogeneous K d x → IsHomogeneous K e y →
      IsHomogeneous K f z →
      mul (mul x y) z - mul x (mul y z) = superSign K d e • (mul (mul y x) z - mul y (mul x z)))

/-- Over a field of characteristic different from 2, osp(1|2) admits no compatible
left-symmetric superalgebra structure. -/
theorem main : ∀ (K : Type u) [Field K], ringChar K ≠ 2 →
    ¬ ∃ mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K), IsCompatibleLSSA K mul := by
  sorry

end OMA.S_arxiv_2610_12489
