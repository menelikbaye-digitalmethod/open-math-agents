import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

namespace OMA.S_arxiv_2505_18108

/-- The common ADO relations at level `m`, with `c` the color of
the distinguished strand and `j.val + 1` the weight index. -/
def adoRelations {R : Type} [CommRing R] {l N : ℕ}
    (u x : Fin l → Rˣ) (y : Rˣ) (w : Fin l × Fin (N - 1) → R)
    (c : Fin l) (m : ℕ) : Ideal R :=
  Ideal.span
    (Set.range (fun i => (u i : R) - (x i ^ (1 - (m : ℤ)) : Rˣ).val) ∪
      {(y : R) * ((x c ^ (m : ℤ) : Rˣ).val - (x c ^ (-(m : ℤ)) : Rˣ).val) -
        ((x c : R) - (x c ^ (-1 : ℤ) : Rˣ).val)} ∪
      Set.range (fun i => w i - if i.2.val + 1 < m then 1 else 0))

/-- The common ideal after adjoining one relation in the variable `d`
at each specialization level from 1 to `N`. -/
def adoIdeal {R : Type} [CommRing R] {N : ℕ}
    (relations : ℕ → Ideal R) (d : Rˣ) (relation : ℕ → Polynomial ℤ) : Ideal R :=
  ⨅ m : Set.Icc 1 N, relations m.val ⊔
    Ideal.span {Polynomial.eval₂ (Int.castRingHom R) (d : R) (relation m.val)}

/-- Anghel, Lemma 9.17. The refined ADO ideal is contained in the
specialization ideal, and the induced map of quotient rings is surjective.
The Laurent variables are represented by units of the coefficient ring. -/
theorem main :
    ∀ (R : Type) [CommRing R] (l N : ℕ) (u x : Fin l → Rˣ) (y d : Rˣ)
      (w : Fin l × Fin (N - 1) → R) (c : Fin l),
    let refined := adoIdeal (N := N) (adoRelations u x y w c) d
      (fun m => Polynomial.X ^ (2 * m) - 1)
    let specialized := adoIdeal (N := N) (adoRelations u x y w c) d
      (fun m => Polynomial.cyclotomic (2 * m) ℤ)
    ∃ h : refined ≤ specialized, Function.Surjective (Ideal.Quotient.factor h) := by sorry

end OMA.S_arxiv_2505_18108
