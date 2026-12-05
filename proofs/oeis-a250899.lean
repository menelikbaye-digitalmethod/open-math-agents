import OMAStatements.S_oeis_a250899
import Mathlib

open OMA.S_oeis_a250899 PowerSeries

namespace P250899

abbrev Col := Fin 2 → Fin 3

abbrev q : Col := ![0, 0]
abbrev r : Col := ![0, 1]
abbrev s : Col := ![0, 2]
abbrev t : Col := ![1, 0]
abbrev u : Col := ![1, 1]
abbrev v : Col := ![1, 2]
abbrev w : Col := ![2, 0]
abbrev x : Col := ![2, 1]
abbrev y : Col := ![2, 2]

def ok (c d : Col) : Prop := CellOK ((c 0 : ℕ) : ℤ) ((d 0 : ℕ) : ℤ) ((c 1 : ℕ) : ℤ) ((d 1 : ℕ) : ℤ)

instance (c d : Col) : Decidable (ok c d) := by unfold ok CellOK; infer_instance

def V (m : ℕ) (f : Fin (m + 1) → Col) : Prop := ∀ j : Fin m, ok (f j.castSucc) (f j.succ)

instance (m : ℕ) (f : Fin (m + 1) → Col) : Decidable (V m f) := by unfold V; infer_instance

def e (n : ℕ) : {x : Fin 2 → Fin (n + 1) → Fin 3 // ∀ i : Fin 1, ∀ j : Fin n,
    CellOK ((x i.castSucc j.castSucc : ℕ) : ℤ) ((x i.castSucc j.succ : ℕ) : ℤ) ((x i.succ j.castSucc : ℕ) : ℤ) ((x i.succ j.succ : ℕ) : ℤ)} ≃
    {y : Fin (n + 1) → Col // V n y} :=
  Equiv.subtypeEquiv (Equiv.piComm _) (fun x => by
    constructor
    · intro h j
      exact h 0 j
    · intro h i j
      fin_cases i
      exact h j)

theorem card_eq (n : ℕ) : a n = ∑ f : Fin (n + 1) → Col, if V n f then 1 else 0 := by
  rw [a, Nat.card_congr (e n), Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem V_cons (m : ℕ) (r : Col) (y : Fin (m + 1) → Col) :
    V (m + 1) (Fin.cons r y : Fin (m + 2) → Col) ↔ ok r (y 0) ∧ V m y := by
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Col) → ℕ) :
    ∑ f, F f = ∑ x : Col, ∑ g : Fin n → Col, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ => Col)).sum_comp, Fintype.sum_prod_type]
  rfl

def H (m : ℕ) (r : Col) : ℕ :=
  ∑ y : Fin m → Col, if V m (Fin.cons r y : Fin (m + 1) → Col) then 1 else 0

theorem H_succ (m : ℕ) (r : Col) :
    H (m + 1) r = ∑ s, if ok r s then H m s else 0 := by
  rw [H, sum_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ok r s
  · rw [if_pos hs, H]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [V_cons, Fin.cons_zero, hs, true_and]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [V_cons, Fin.cons_zero, hs]

theorem H0 (r : Col) : H 0 r = 1 := by
  rw [H, Fintype.sum_unique, if_pos]
  intro i
  exact i.elim0

theorem sumC (g : Col → ℕ) : ∑ s, g s = g q + g r + g s + g t + g u + g v + g w + g x + g y := by
  have e : ∀ a b : Fin 3, (piFinTwoEquiv fun _ => Fin 3).symm (a, b) = ![a, b] := by
    intro a b; funext i; fin_cases i <;> rfl
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, e]
  ring

theorem Hs (m : ℕ) :
    H (m + 1) q = H m q + H m r + H m s + H m u + H m v + H m y ∧
    H (m + 1) r = H m r + H m s + H m v ∧
    H (m + 1) s = H m s ∧
    H (m + 1) t = H m r + H m s + H m t + H m v + H m x ∧
    H (m + 1) u = H m q + H m r + H m s + H m u + H m v + H m y ∧
    H (m + 1) v = H m r + H m s + H m v ∧
    H (m + 1) w = H m s + H m w ∧
    H (m + 1) x = H m r + H m s + H m t + H m v + H m x ∧
    H (m + 1) y = H m q + H m r + H m s + H m u + H m v + H m y := by
  simp [H_succ, sumC, ok, CellOK]

theorem Hf (m : ℕ) :
    (H m q : ℚ) = (1 / 2 : ℚ) + (-4 : ℚ) * (2 : ℚ) ^ m + (9 / 2 : ℚ) * (3 : ℚ) ^ m ∧
    (H m r : ℚ) = (-1 : ℚ) + (2 : ℚ) * (2 : ℚ) ^ m ∧
    (H m s : ℚ) = (1 : ℚ) ∧
    (H m t : ℚ) = (1 : ℚ) + (2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m u : ℚ) = (1 / 2 : ℚ) + (-4 : ℚ) * (2 : ℚ) ^ m + (9 / 2 : ℚ) * (3 : ℚ) ^ m ∧
    (H m v : ℚ) = (-1 : ℚ) + (2 : ℚ) * (2 : ℚ) ^ m ∧
    (H m w : ℚ) = (1 : ℚ) + (1 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m x : ℚ) = (1 : ℚ) + (2 : ℚ) * (m : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (H m y : ℚ) = (1 / 2 : ℚ) + (-4 : ℚ) * (2 : ℚ) ^ m + (9 / 2 : ℚ) * (3 : ℚ) ^ m := by
  induction m with
  | zero => simp only [H0]; norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := Hs m
    rw [g0, g1, g2, g3, g4, g5, g6, g7, g8]
    push_cast
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem aS (n : ℕ) : a n = H n q + H n r + H n s + H n t + H n u + H n v + H n w + H n x + H n y := by
  rw [card_eq, sum_cons, sumC]
  rfl

theorem aval (n : ℕ) : (a n : ℚ) = (7 - 2 ^ (4 + n) + 3 ^ (3 + n) + (2 + 2 ^ (3 + n)) * (n : ℚ)) / 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Hf n
  rw [aS]
  push_cast
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

end P250899

open P250899 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250899.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega, show k + 6 - 3 = k + 3 by omega, show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [aval]
    push_cast
    ring
  · have hm : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - PowerSeries.X) ^ 2 * (1 - 2 * PowerSeries.X) ^ 2 * (1 - 3 * PowerSeries.X)) = PowerSeries.X * (37 - 206 * PowerSeries.X + 407 * PowerSeries.X ^ 2 - 348 * PowerSeries.X ^ 3 + 108 * PowerSeries.X ^ 4) := by
      have hq : ∀ F : PowerSeries ℚ, F * ((1 - PowerSeries.X) ^ 2 * (1 - 2 * PowerSeries.X) ^ 2 * (1 - 3 * PowerSeries.X)) = F - C (9 : ℚ) * (F * X ^ 1) + C (31 : ℚ) * (F * X ^ 2) - C (51 : ℚ) * (F * X ^ 3) + C (40 : ℚ) * (F * X ^ 4) - C (12 : ℚ) * (F * X ^ 5) := by
        intro F; simp only [map_ofNat, map_one, pow_one, map_neg]; ring
      have hr : (PowerSeries.X * (37 - 206 * PowerSeries.X + 407 * PowerSeries.X ^ 2 - 348 * PowerSeries.X ^ 3 + 108 * PowerSeries.X ^ 4) : PowerSeries ℚ) = C (37 : ℚ) * X ^ 1 - C (206 : ℚ) * X ^ 2 + C (407 : ℚ) * X ^ 3 - C (348 : ℚ) * X ^ 4 + C (108 : ℚ) * X ^ 5 := by
        simp only [map_ofNat, map_one, pow_one, map_neg]; ring
      rw [hq, hr]
      ext n
      simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C, coeff_X_pow, coeff_one]
      by_cases hn : n < 6
      · interval_cases n <;> simp [aval] <;> norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 3 ≤ m + 6 by omega, show 4 ≤ m + 6 by omega, show 5 ≤ m + 6 by omega, show m + 6 ≠ 0 by omega, show m + 6 ≠ 1 by omega, show m + 6 ≠ 2 by omega, show m + 6 ≠ 3 by omega, show m + 6 ≠ 4 by omega, show m + 6 ≠ 5 by omega, show m + 6 ≠ 0 by omega, show m + 5 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_true, if_false, aval]
        push_cast
        ring
    have hd : constantCoeff ((1 - PowerSeries.X) ^ 2 * (1 - 2 * PowerSeries.X) ^ 2 * (1 - 3 * PowerSeries.X) : PowerSeries ℚ) ≠ 0 := by simp
    rw [G, ← hm, mul_assoc, PowerSeries.mul_inv_cancel _ hd, mul_one]
  · intro n _
    rw [aval]
