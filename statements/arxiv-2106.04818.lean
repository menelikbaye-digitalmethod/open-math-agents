import Mathlib

/-!
# The matrices x = diag(ζ, 1), y = diag(1, ζ), z = antidiag(1, 1) in GL(2, q), q ≡ 1 (mod 4)

Source: https://arxiv.org/abs/2106.04818 (Damiano Rossi, Benjamin Sambale, Restrictions of
characters in p-solvable groups, proof of Proposition 11 (TeX label dihedral), Case 2:
G = GL(2, q) with q ≡ 1 (mod 4))

> In this case P = ⟨x,y,z | x^{2^n}=y^{2^n}=z^2=[x,y]=1, x^z=y⟩ ≅ C_{2^n} ≀ C_2, where
> 2^n=(q−1)_2. This group can be realized conveniently by x=diag(ζ,1), y=diag(1,ζ) and
> z=(0 1; 1 0) where ζ ∈ F_q^× has order 2^n. Note that xy ∈ Z(P) ≤ Z(G) and z is conjugate to
> x^{2^{n−1}} in G. Moreover, xz has order 2^{n+1} and is conjugate to (xz)^{2^n+1}=−xz.

What is stated: exactly these matrix facts, for every finite field F_q with q ≡ 1 (mod 4), with
2^n the exact power of 2 dividing q − 1 and ζ ∈ F_q of multiplicative order 2^n: (1) xy is central
(it commutes with every 2×2 matrix, in particular xy ∈ Z(G) and xy ∈ Z(P)); (2) z is conjugate to
x^{2^{n−1}} in G = GL(2, q); (3) xz has order 2^{n+1}; (4) (xz)^{2^n+1} = −xz; (5) xz is
conjugate to −xz in GL(2, q). The group-theoretic description of P as a wreath product is not
stated.

Conventions: F_q is a finite field `F` with q = `Fintype.card F`; (q − 1)_2 = 2^n means
2^n ∣ q − 1 and 2^(n+1) ∤ q − 1. Matrices are `Matrix (Fin 2) (Fin 2) F`, written row by row
(`!![a, b; c, d]` is (a b; c d)); x, y, z are `xm ζ`, `ym ζ`, `zm`. GL(2, q) is
`Matrix.GeneralLinearGroup (Fin 2) F` (units of the matrix ring, coerced to matrices), and
conjugacy of A and B in G means ∃ g ∈ GL(2, q), g A g⁻¹ = B. The order of xz is `orderOf` in the
monoid of 2×2 matrices, which for an invertible matrix is its order as an element of GL(2, q).
-/

namespace OMA.S_arxiv_2106_04818

/-- x = diag(ζ, 1). -/
def xm {F : Type*} [Field F] (ζ : F) : Matrix (Fin 2) (Fin 2) F := !![ζ, 0; 0, 1]

/-- y = diag(1, ζ). -/
def ym {F : Type*} [Field F] (ζ : F) : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, ζ]

/-- z = (0 1; 1 0). -/
def zm {F : Type*} [Field F] : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]

theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (ζ : F),
      Fintype.card F % 4 = 1 → 2 ^ n ∣ Fintype.card F - 1 → ¬ 2 ^ (n + 1) ∣ Fintype.card F - 1 →
      orderOf ζ = 2 ^ n →
      (∀ g : Matrix (Fin 2) (Fin 2) F, xm ζ * ym ζ * g = g * (xm ζ * ym ζ)) ∧
      (∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        (g : Matrix (Fin 2) (Fin 2) F) * zm * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) = xm ζ ^ (2 ^ (n - 1))) ∧
      orderOf (xm ζ * zm) = 2 ^ (n + 1) ∧
      (xm ζ * zm) ^ (2 ^ n + 1) = -(xm ζ * zm) ∧
      (∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        (g : Matrix (Fin 2) (Fin 2) F) * (xm ζ * zm) * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) = -(xm ζ * zm)) := by
  sorry

end OMA.S_arxiv_2106_04818
