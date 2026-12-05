import Mathlib

/-!
# A possible measure-theoretic pathology

Source: https://mathoverflow.net/questions/454528
Credit: @joaonevess

> Can there be, for some $S$, a set $W \subset X$ with $|W| = 1$ but $|N(W)| = 0$?

Here $X=Y=(0,1)$. The source requires $S$ to be nonempty and closed in
the open unit square. Its shadow property means that each axis-aligned
open square meeting $S$ has positive Lebesgue measure in both coordinate
projections of its intersection with $S$. The side length is the same
positive number in both intervals. The set $N(W)$ consists of those
second coordinates paired by $S$ with a first coordinate in $W$.

The answer using the graph of a strictly increasing continuous cumulative
distribution function settles the question. The proof constructs a
non-atomic probability charging every open subinterval of $(0,1)$ and
concentrated on the null set of Liouville numbers there. It uses the
complement of that null set in $(0,1)$ for $W$.
-/

namespace OMA.S_mo_454528

open Set MeasureTheory

def unitOpen : Set ℝ := Ioo 0 1

def HasShadows (S : Set (ℝ × ℝ)) : Prop :=
  ∀ a b r : ℝ, 0 < r →
    let C := Ioo a (a + r) ×ˢ Ioo b (b + r)
    (S ∩ C).Nonempty → 0 < volume (Prod.fst '' (S ∩ C)) ∧ 0 < volume (Prod.snd '' (S ∩ C))

def neighbors (S : Set (ℝ × ℝ)) (W : Set ℝ) : Set ℝ :=
  {y | ∃ x ∈ W, (x, y) ∈ S}

theorem main :
    ∃ S : Set (ℝ × ℝ), S.Nonempty ∧ S ⊆ unitOpen ×ˢ unitOpen ∧
      IsClosed (Subtype.val ⁻¹' S : Set ↥(unitOpen ×ˢ unitOpen)) ∧ HasShadows S ∧
      ∃ W : Set ℝ, W ⊆ unitOpen ∧ volume W = 1 ∧ volume (neighbors S W) = 0 := by
  sorry

end OMA.S_mo_454528
