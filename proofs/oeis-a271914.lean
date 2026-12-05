import OMAStatements.S_oeis_a271914
import Mathlib

/-!
# OEIS A271914: 17 points of the 6 × 12 grid with no isosceles triangle

The statement is a conjunction of four conjectures from the OEIS entry. The fourth one says that
`T(n,k) ≤ n + k - 2` whenever `n` is even and `k ≥ 2n`. This file refutes it for `n = 6`, `k = 12`:
the set `S` below has 17 points of the 6 × 12 grid and no three of them form an isosceles
triangle (checked by the kernel), so `T(6,12) ≥ 17 > 16`.

The set is row 0 without the columns 0, 8 and 11, together with the rows 1, 2, 4, 5 of the
columns 0 and 11:

    . X X X X X X X . X X .
    X . . . . . . . . . . X
    X . . . . . . . . . . X
    . . . . . . . . . . . .
    X . . . . . . . . . . X
    X . . . . . . . . . . X

Remark (not verified in Lean): the b-file of the OEIS entry lists `T(6,12) = 17`, in agreement
with this set.
-/

namespace A271914Grid6x12

open OMA.S_oeis_a271914

theorem card_le_T {n k : ℕ} (A : Finset (Fin n × Fin k)) (hA : Good A) : A.card ≤ T n k := by
  classical
  have h : A.card ≤
      ((Finset.univ : Finset (Finset (Fin n × Fin k))).filter Good).sup Finset.card :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
  unfold T
  convert h

instance {n k : ℕ} (p q r : Fin n × Fin k) : Decidable (collinear p q r) := by
  unfold collinear; infer_instance

/-- The 17 points. -/
def S : Finset (Fin 6 × Fin 12) :=
  {(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(0,10),
   (1,0),(1,11),(2,0),(2,11),(4,0),(4,11),(5,0),(5,11)}

theorem S_card : S.card = 17 := by decide

theorem S_good : Good S := by decide +kernel

theorem seventeen_le_T : 17 ≤ T 6 12 := by
  have := card_le_T S S_good
  rwa [S_card] at this

end A271914Grid6x12

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271914.main) := by
  intro h
  have h4 := h.2.2.2 6 12 (by norm_num) (by decide) (by norm_num)
  have h17 := A271914Grid6x12.seventeen_le_T
  omega
