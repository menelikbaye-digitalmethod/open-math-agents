import Mathlib

/-!
# Toggle balance implies antichain cardinality homomesy

Sam Hopkins, *Minuscule doppelgängers, the coincidental down-degree
expectations property, and rowmotion*, Lemma 4.8.
https://arxiv.org/abs/1902.07301

If the order-ideal lattice of a finite poset has the toggle coincidental
down-degree expectations property with density δ, the average cardinality
of an ideal’s maximal antichain along every rowmotion orbit is δ.
The toggle condition is expressed in homogeneous form using nonnegative weights.
-/

open scoped BigOperators Function

namespace OMA.S_arxiv_1902_07301

def row {P : Type} [PartialOrder P] (I : LowerSet P) : LowerSet P :=
  lowerClosure {p | Minimal (· ∉ I) p}

noncomputable def enter {P : Type} [PartialOrder P] (p : P) (I : LowerSet P) : ℝ :=
  open Classical in if Minimal (· ∉ I) p then 1 else 0

noncomputable def leave {P : Type} [PartialOrder P] (p : P) (I : LowerSet P) : ℝ :=
  open Classical in if Maximal (· ∈ I) p then 1 else 0

noncomputable def downDegree {P : Type} [PartialOrder P] [Fintype P]
    (I : LowerSet P) : ℝ := ∑ p, leave p I

def ToggleCDE {P : Type} [PartialOrder P] [Fintype P]
    (δ : ℝ) : Prop :=
  ∀ w : LowerSet P → ℝ, (∀ I, 0 ≤ w I) →
    (∀ p, (∑ I, w I * enter p I) = ∑ I, w I * leave p I) →
    (∑ I, w I * downDegree I) = δ * ∑ I, w I

theorem main : ∀ (P : Type) [PartialOrder P] [Fintype P]
    (δ : ℝ), ToggleCDE (P := P) δ →
    ∀ (I : LowerSet P) (k : ℕ), 0 < k → (row^[k]) I = I →
      (∑ i ∈ Finset.range k, downDegree ((row^[i]) I)) = (k : ℝ) * δ := by
  sorry

end OMA.S_arxiv_1902_07301
