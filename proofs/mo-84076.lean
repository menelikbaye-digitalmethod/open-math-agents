import OMAStatements.S_mo_84076
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Problem: 2^n real zeros of a sum of squares (MathOverflow 84076)
-- Upstream: formal-conjectures statements/mo-84076.lean (declaration OMA.S_mo_84076.main)
-- Credit: @yhay81
-- A sum of squares vanishes iff every term does, and x^2 - x = 0 iff x = 0 or x = 1, so the
-- zero set is the image of the injective map {0,1}^n -> R^n.

namespace OMA.P84076

theorem term_zero (t : ℝ) : t ^ 2 - t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have : t * (t - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> subst h <;> norm_num

noncomputable def emb (n : ℕ) (b : Fin n → Bool) : Fin n → ℝ := fun i => if b i then 1 else 0

theorem emb_inj (n : ℕ) : Function.Injective (emb n) := by
  intro b c h
  funext i
  have := congrFun h i
  unfold emb at this
  cases hb : b i <;> cases hc : c i <;> simp_all

theorem set_eq (n : ℕ) :
    {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0} = Set.range (emb n) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro h
    have hall : ∀ i ∈ Finset.univ, (x i ^ 2 - x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h
    have h01 : ∀ i, x i = 0 ∨ x i = 1 := by
      intro i
      have := hall i (Finset.mem_univ i)
      exact (term_zero (x i)).1 (pow_eq_zero_iff (by norm_num) |>.1 this)
    refine ⟨fun i => decide (x i = 1), ?_⟩
    funext i
    unfold emb
    rcases h01 i with h | h
    · simp [h]
    · simp [h]
  · rintro ⟨b, rfl⟩
    apply Finset.sum_eq_zero
    intro i _
    unfold emb
    split_ifs <;> norm_num

end OMA.P84076

open OMA.P84076 in
theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  intro n
  rw [set_eq, Set.ncard_range_of_injective (emb_inj n), Nat.card_eq_fintype_card]
  simp
