import Mathlib

/-!
# Six-column rectangle-free matrices

Zhiwei Chen, Yannan Chen, and Liqun Qi, *Is the Signed Zarankiewicz
Number the Same as the Recursive-line Zarankiewicz Number?*,
equation (5) and the one-edge graph in Theorem 3.1.
https://arxiv.org/abs/2609.20071

Rows are subsets of six columns, and a rectangle is a column pair
repeated in distinct rows. The two bounds in the paper follow from
counting the available column pairs. For at least fifteen rows the
first bound is attained by using every pair once and filling the
extra rows with singletons.
-/

namespace OMA.S_arxiv_2609_20071

def RectangleFree {m : ℕ} (S : Fin m → Finset (Fin 6)) : Prop :=
  ∀ ⦃i j : Fin m⦄, i ≠ j → ((S i) ∩ (S j)).card ≤ 1

theorem main :
    (∀ m : ℕ, ∀ S : Fin m → Finset (Fin 6), RectangleFree S →
      (∑ i, (S i).card) ≤ m + 15 ∧ 2 * (∑ i, (S i).card) ≤ 3 * m + 15) ∧
    ∀ q : ℕ, ∃ S : Fin (15 + q) → Finset (Fin 6),
      RectangleFree S ∧ (∑ i, (S i).card) = 15 + q + 15 := by
  sorry

end OMA.S_arxiv_2609_20071
