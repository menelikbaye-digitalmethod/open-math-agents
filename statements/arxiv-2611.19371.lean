import Mathlib

/-!
# Maximal Rothe cells and maximal inversions

Eric Marberg, Alejandro H. Morales, and Tianyi Yu,
*Bumpless pipe dreams for involutions and shifted plane partitions*, Lemma 2.14.
https://arxiv.org/abs/2611.19371

The lexicographically greatest cell (q,p) in the Rothe diagram corresponds
to the lexicographically greatest inversion (q,w⁻¹(p)). Although the
correspondence between all diagram cells and inversions need not preserve
lexicographic order, the permutation is increasing after the final
inversion row, so it preserves order within that row.
-/

namespace OMA.S_arxiv_2611_19371

def rothe {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (Fin n ×ₗ Fin n) :=
  {a | (ofLex a).2 < w (ofLex a).1 ∧ (ofLex a).1 < w.symm (ofLex a).2}

def inversions {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (Fin n ×ₗ Fin n) :=
  {a | (ofLex a).1 < (ofLex a).2 ∧ w (ofLex a).2 < w (ofLex a).1}

theorem main : ∀ (n : ℕ) (w : Equiv.Perm (Fin n)) (q p : Fin n),
    IsGreatest (rothe w) (toLex (q, p)) ↔
      IsGreatest (inversions w) (toLex (q, w.symm p)) := by
  sorry

end OMA.S_arxiv_2611_19371
