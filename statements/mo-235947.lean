import Mathlib

namespace OMA.S_mo_235947

open Matrix Finset Equiv

def reverseArc {E : Type*} : E ⊕ E → E ⊕ E := Sum.swap

def follows {E V : Type*} (u v : E → V) (a b : E ⊕ E) : Prop :=
  Sum.elim v u a = Sum.elim u v b ∧ b ≠ reverseArc a

noncomputable def edgeMatrix {E V : Type*} (u v : E → V) :
    Matrix (E ⊕ E) (E ⊕ E) ℤ := by
  classical
  exact fun a b => if follows u v a b then 1 else 0

noncomputable def coverSum {E V : Type*} [Fintype E] [DecidableEq E]
    (u v : E → V) (k : ℕ) : ℤ := by
  classical
  exact (-1)^k * ∑ S ∈ (univ : Finset (E ⊕ E)).powersetCard k,
    ∑ σ : Perm S, if ∀ a : S, follows u v (σ a).val a.val then (Perm.sign σ : ℤ) else 0

theorem main :
    (∀ (E V : Type) [Fintype E] [DecidableEq E] (u v : E → V) (k : ℕ),
      Fintype.card E < k → k ≤ 2 * Fintype.card E →
      (edgeMatrix u v).charpolyRev.coeff k = coverSum u v k) ∧
    (∀ (n : ℕ) [NeZero n], 3 ≤ n →
      (edgeMatrix (id : ZMod n → ZMod n) (fun t => t + 1)).charpolyRev.coeff (2*n) = 1) := by
  sorry

end OMA.S_mo_235947
