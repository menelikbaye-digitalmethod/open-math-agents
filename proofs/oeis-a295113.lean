import OMAStatements.S_oeis_a295113
import Mathlib

/-!
Disproof: the congruence fails at `p = 11`. There `a 11 = 31943961`, while the right-hand side is
`24 + 10·(-1) - 18·1 - 9·(-1) = 5`, using `(-1/11) = -1`, `(3/11) = 1` and `(11/3) = -1`. And
`31943961 - 5 = 31943956 ≡ 77 (mod 121)`.

(It also fails at `p = 3`, `13`, `17`, … while holding at `p = 5, 7`. The differences are multiples
of `p` but not of `p²`.)
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a295113.main) := by
  intro h
  obtain ⟨z, hz, hcong⟩ := h.2 11 (by norm_num) (by norm_num)
  have ha : OMA.S_oeis_a295113.a 11 = 31943961 := by
    norm_num [OMA.S_oeis_a295113.a, OMA.S_oeis_a295113.A295112, Finset.sum_range_succ,
      Nat.choose]
  rw [ha] at hz
  have hz' : z = 31943961 := by exact_mod_cast hz.symm
  subst hz'
  norm_num [Int.ModEq] at hcong
