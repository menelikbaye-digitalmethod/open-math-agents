import Mathlib

/-!
# Monogenic suborders of irreducible cubic orders

Source: https://mathoverflow.net/questions/326914 (0x123, 28 Mar 2019)

## The problem (as the source states it)

By an order of rank $n$ we mean a unital ring $R$ which is isomorphic to $\mathbb{Z}^n$.
An order $R$ is irreducible if it is isomorphic to a subring of a degree $n$ number field $K$
and the fraction field of $R$ is equal to $K$. An order $R$ is monogenic if it is of the form
$\mathbb{Z}[\alpha]$ for some $\alpha \in R$.

Let $R$ be an irreducible cubic order. Then the famous Delone-Faddeev correspondence states that
$R$ is canonically associated with the $\mathrm{GL}_2(\mathbb{Z})$-equivalence class of an
integral binary cubic form $F_R$.

We then have the following theorem: Let $p$ be a prime. Then an irreducible cubic order $R$
contains a monogenic suborder of index $p$ if and only if $p$ is representable by the form
$F_R$.

What is the corresponding statement for composite $m$? Is it still true that representation by
$F_R$ characterizes the existence of monogenic suborders of index $m$?

## Formalization notes

* $K$ is a degree-$3$ number field (`[Field K] [NumberField K]`, `Module.finrank ℚ K = 3`), and
  $R$ is a subring of $K$ whose additive group is isomorphic to $\mathbb{Z}^3$
  (`Nonempty (R ≃+ (Fin 3 → ℤ))`) with fraction field $K$.
* A normal basis of $R$ is a $\mathbb{Z}$-basis $(1, \omega_1, \omega_2)$ satisfying
  $\omega_1 \omega_2 \in \mathbb{Z} \cdot 1$; its Delone-Faddeev binary cubic form is
  $F(x, y) = a x^3 + b x^2 y + c x y^2 + d y^3$ where $\omega_1^2 \equiv b \omega_1 - a \omega_2$
  and $\omega_2^2 \equiv d \omega_1 - c \omega_2 \pmod{\mathbb{Z} \cdot 1}$.
* The theorem establishes both that every irreducible cubic order $R$ admits a normal basis and
  that for every normal basis of $R$ and every positive integer $m \ge 1$ (prime or composite),
  $R$ contains a monogenic suborder $\mathbb{Z}[\alpha]$ of index $m$ if and only if $m$ is
  represented by $F(x, y)$ over $\mathbb{Z}$.
-/

namespace OMA.S_mo_326914

/-- A normal `ℤ`-basis `(1, ω₁, ω₂)` of a cubic order `R`, satisfying `ω₁ * ω₂ ∈ ℤ · 1`. -/
structure NormalBasis (R : Type*) [CommRing R] where
  basis : Module.Basis (Fin 3) ℤ R
  zero_eq_one : basis 0 = 1
  prod_mem_Z : ∃ n : ℤ, basis 1 * basis 2 = (n : R)

/-- The Delone-Faddeev integral binary cubic form associated with a normal basis `(1, ω₁, ω₂)`
of `R`. -/
noncomputable def dfForm {R : Type*} [CommRing R] (nb : NormalBasis R) (x y : ℤ) : ℤ :=
  let a : ℤ := -(nb.basis.repr (nb.basis 1 ^ 2) 2)
  let b : ℤ := nb.basis.repr (nb.basis 1 ^ 2) 1
  let c : ℤ := -(nb.basis.repr (nb.basis 2 ^ 2) 2)
  let d : ℤ := nb.basis.repr (nb.basis 2 ^ 2) 1
  a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3

/-- Every irreducible cubic order `R` admits a normal `ℤ`-basis, and for every normal basis of `R`
and every positive integer `m`, `R` contains a monogenic suborder `ℤ[α]` of index `m` if and only
if `m` is represented by the associated Delone-Faddeev binary cubic form. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
    ∀ (R : Subring K), Nonempty (R ≃+ (Fin 3 → ℤ)) →
      (∀ x : K, ∃ a b : R, (b : K) ≠ 0 ∧ x = (a : K) / (b : K)) →
      Nonempty (NormalBasis R) ∧
        ∀ (nb : NormalBasis R) (m : ℕ), 0 < m →
          ((∃ α : R, (Algebra.adjoin ℤ {α}).toSubring.toAddSubgroup.index = m) ↔
            (∃ x y : ℤ, dfForm nb x y = (m : ℤ))) := by
  sorry

end OMA.S_mo_326914
