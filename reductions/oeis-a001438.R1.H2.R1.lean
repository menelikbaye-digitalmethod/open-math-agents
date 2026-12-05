import OMAReductions.R_oeis_a001438_R1

/-!
Gill and Wanless, Pairs of MOLS of order ten satisfying non-trivial relations
(arXiv:2204.10996), ruled out extending any pair with a nontrivial binary relation.
The remaining search can use common transversals of a relation-free pair:
each symbol of a third square cuts out a transversal, and its ten symbols partition the board.
-/

namespace OMA.R_oeis_a001438_R1_H2_R1

open OMA.S_oeis_a001438

/-- The Gill–Wanless obstruction: in an extendible pair, a binary relation is
constant on each of the four parallel classes (rows, columns, and the two symbol classes). -/
def H1 : Prop :=
  ∀ L : Fin 3 → Fin 10 → Fin 10 → Fin 10,
    (∀ a, IsLatin (L a)) → (∀ a b, a ≠ b → Orthogonal (L a) (L b)) →
    ∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (L 0 i j) + v (L 1 i j) = 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0

/-- The residual exact-cover problem. For each label t, col t records the column
chosen in each row. Disjoint transversals have distinct columns at every fixed row. -/
def H2 : Prop :=
  ∀ A B : Fin 10 → Fin 10 → Fin 10, IsLatin A → IsLatin B → Orthogonal A B →
    (∀ r c u v : Fin 10 → ZMod 2,
      (∀ i j, r i + c j + u (A i j) + v (B i j) = 0) →
      ∀ k, r k = r 0 ∧ c k = c 0 ∧ u k = u 0 ∧ v k = v 0) →
    ¬ ∃ col : Fin 10 → Fin 10 → Fin 10,
      (∀ t, Function.Injective (col t)) ∧
      (∀ i, Function.Injective (fun t => col t i)) ∧
      (∀ t, Function.Injective (fun i => A i (col t i))) ∧
      (∀ t, Function.Injective (fun i => B i (col t i)))

theorem main : H1 → H2 → OMA.R_oeis_a001438_R1.H2 := by
  rintro hRel hCover ⟨L, lat, orth⟩
  apply hCover (L 0) (L 1) (lat 0) (lat 1) (orth 0 1 (by decide)) (hRel L lat orth)
  let row (i : Fin 10) := Equiv.ofBijective (L 2 i) ((lat 2).1 i)
  let col (t i : Fin 10) := (row i).symm t
  have symbol (t i : Fin 10) : L 2 i (col t i) = t := (row i).apply_symm_apply t
  have visits (a : Fin 3) (ha : a ≠ 2) (t : Fin 10) :
      Function.Injective (fun i => L a i (col t i)) := by
    intro i j hij
    have eqCells : (i, col t i) = (j, col t j) :=
      orth a 2 ha (Prod.ext hij ((symbol t i).trans (symbol t j).symm))
    exact congrArg Prod.fst eqCells
  refine ⟨col, ?_, fun i => (row i).symm.injective, visits 0 (by decide), visits 1 (by decide)⟩
  intro t i j hij
  apply ((lat 2).2 (col t j)).injective
  calc
    L 2 i (col t j) = L 2 i (col t i) := congrArg (L 2 i) hij.symm
    _ = t := symbol t i
    _ = L 2 j (col t j) := (symbol t j).symm

end OMA.R_oeis_a001438_R1_H2_R1
