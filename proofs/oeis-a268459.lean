import OMAStatements.S_oeis_a268459
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a268459 Finset PowerSeries

def I (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def F (a b c d e : ℕ) : ℤ := 1 - (I (a+1=b ∧ c=a) + I (a+1=b ∧ d=a ∧ c=b) + I (a+1=b ∧ e=a ∧ d=b)
  + I (b+1=c ∧ d=b) + I (b+1=c ∧ e=b ∧ d=c) + I (c+1=d ∧ e=c)) + 2 * I (a+1=b ∧ c=a ∧ d=b ∧ e=a)
  + I (a+1=b ∧ b+1=c ∧ d=b ∧ e=a)

set_option maxHeartbeats 0 in
lemma A (n : ℕ) : a (n+1) = (n+1:ℤ)^5+5*(n+1)^4+7*(n+1)^3+(n+1)^2+2*(n+1) := by
  classical
  have P (w : Fin 5 → Fin (n+2)) : (if ∀ i j : Fin 4, i < j → ¬ reversed w i j then 1 else 0 : ℤ) =
      F (w 0) (w 1) (w 2) (w 3) (w 4) := by
    simp only [F, I, Fin.forall_fin_succ, reversed, Fin.ext_iff]
    simp
    generalize (w 0 : ℕ) = a, (w 1 : ℕ) = b, (w 2 : ℕ) = c, (w 3 : ℕ) = d, (w 4 : ℕ) = e
    by_cases a + 1 = b <;> by_cases b + 1 = c <;> by_cases c + 1 = d <;> simp [*] <;> split_ifs <;> omega
  have G : ∀ m (f g : ℕ → ℤ) (p : ℕ → Prop) (_ : DecidablePred p), (∀ x < m, p x) →
      ∑ x ∈ range m, (if p x then f x else g x) = ∑ x ∈ range m, f x :=
    fun _ _ _ _ _ h => sum_congr rfl fun x hx => if_pos (h x (mem_range.1 hx))
  have E : ∀ m (f : (Fin (m+1) → Fin (n+2)) → ℤ), ∑ w, f w = ∑ x, ∑ y, f (Matrix.vecCons x y) :=
    fun _ f => by rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]; rfl
  rw [a, if_neg n.succ_ne_zero, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  push_cast
  simp (disch := (intros; omega)) only [P, E, Matrix.cons_val, Fintype.sum_unique,
    sum_fin_eq_sum_range, dite_eq_ite, G]
  simp [F, I, sum_add_distrib, sum_sub_distrib, ite_and, sum_ite_eq, sum_ite_eq', ← mul_sum]
  simp (disch := (intros; omega)) [sum_range_succ, G]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a268459.main := by
  have z : a 0 = 0 := if_pos rfl
  refine ⟨?_, fun n h => ?_⟩
  · rw [show (1 - X : ℤ⟦X⟧)^6 = 1 - C 6 * X^1 + C 15 * X^2 - C 20 * X^3 + C 15 * X^4 - C 6 * X^5 + X^6 by simp; ring,
      show (4 * X * (4 + 20 * X + 9 * X ^ 2 - 4 * X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
        C 16 * X^1 + C 80 * X^2 + C 36 * X^3 - C 16 * X^4 + C 4 * X^5 by simp; ring]
    ext n
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | _ | m <;> simp [z, A] <;> ring
  · rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | simp [A]; ring
