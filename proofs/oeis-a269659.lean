import OMAStatements.S_oeis_a269659
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_oeis_a269659 PowerSeries
open scoped Classical BigOperators

private abbrev Word (n : ℕ) := Fin 6 → Fin (n + 1)

private def valid {n : ℕ} (w : Word n) : Prop := ∀ i j : Fin 5, i < j → ¬ repeated w i j
private noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

private lemma indicators {n : ℕ} (w : Word n) :
    ind (valid w) = 1 -
      (ind (repeated w 0 2) + ind (repeated w 0 3) + ind (repeated w 0 4) +
       ind (repeated w 1 3) + ind (repeated w 1 4) + ind (repeated w 2 4)) +
      2 * ind (repeated w 0 2 ∧ repeated w 0 4) + ind (repeated w 0 3 ∧ repeated w 1 4) := by
  have hv : valid w ↔ ¬ (repeated w 0 2 ∨ repeated w 0 3 ∨ repeated w 0 4 ∨
      repeated w 1 3 ∨ repeated w 1 4 ∨ repeated w 2 4) := by
    constructor
    · rintro h (r | r | r | r | r | r)
      · exact h 0 2 (by decide) r
      · exact h 0 3 (by decide) r
      · exact h 0 4 (by decide) r
      · exact h 1 3 (by decide) r
      · exact h 1 4 (by decide) r
      · exact h 2 4 (by decide) r
    · intro h i j hij hr
      by_cases hadj : j.val = i.val + 1
      · have hs : i.succ = j.castSucc := Fin.ext (by simp [hadj])
        rcases hr with ⟨hr1, hr2, _⟩; rw [hs, ← hr2] at hr1; omega
      · fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  have hov :
      (repeated w 0 2 ∧ repeated w 0 4 ↔ repeated w 0 2 ∧ repeated w 2 4) ∧
      (repeated w 0 2 ∧ repeated w 0 4 ↔ repeated w 0 4 ∧ repeated w 2 4) ∧
      ¬ (repeated w 0 2 ∧ repeated w 0 3) ∧ ¬ (repeated w 0 2 ∧ repeated w 1 3) ∧
      ¬ (repeated w 0 2 ∧ repeated w 1 4) ∧ ¬ (repeated w 0 3 ∧ repeated w 0 4) ∧
      ¬ (repeated w 0 3 ∧ repeated w 1 3) ∧ ¬ (repeated w 0 3 ∧ repeated w 2 4) ∧
      ¬ (repeated w 0 4 ∧ repeated w 1 3) ∧ ¬ (repeated w 0 4 ∧ repeated w 1 4) ∧
      ¬ (repeated w 1 3 ∧ repeated w 1 4) ∧ ¬ (repeated w 1 3 ∧ repeated w 2 4) ∧
      ¬ (repeated w 1 4 ∧ repeated w 2 4) := by
    simp [repeated, Fin.ext_iff]; omega
  simp only [ind, hv]
  by_cases h02 : repeated w 0 2 <;> by_cases h03 : repeated w 0 3 <;>
    by_cases h04 : repeated w 0 4 <;> by_cases h13 : repeated w 1 3 <;>
    by_cases h14 : repeated w 1 4 <;> by_cases h24 : repeated w 2 4 <;>
    simp_all

private lemma repeat_card (n : ℕ) (i j : Fin 5) (p : Fin 6 → Fin 6)
    (hp : Function.Bijective p)
    (h0 : p 0 = i.castSucc) (h1 : p 1 = i.succ) (h2 : p 2 = j.castSucc) (h3 : p 3 = j.succ) :
    Nat.card {w : Word n // repeated w i j} = n * (n + 1) ^ 2 := by
  let q := Equiv.ofBijective p hp
  let e : {w : Word n // repeated w i j} ≃ Fin n × Fin (n + 1) × Fin (n + 1) := {
    toFun := fun w => (⟨(w.1 (p 0)).val, by
      have := w.2.1; rw [← h0, ← h1] at this; have := (w.1 (p 1)).isLt; omega⟩, w.1 (p 4), w.1 (p 5))
    invFun := fun t => ⟨fun k => match q.symm k with
      | ⟨0, _⟩ | ⟨2, _⟩ => t.1.castSucc
      | ⟨1, _⟩ | ⟨3, _⟩ => t.1.succ
      | ⟨4, _⟩ => t.2.1
      | ⟨5, _⟩ => t.2.2, by
      change ((match q.symm i.castSucc with | _ => _) : Fin (n + 1)).val + 1 = _ ∧ _ = _ ∧ _ = _
      have s0 : q.symm i.castSucc = 0 := by rw [← h0]; exact q.symm_apply_apply 0
      have s1 : q.symm i.succ = 1 := by rw [← h1]; exact q.symm_apply_apply 1
      have s2 : q.symm j.castSucc = 2 := by rw [← h2]; exact q.symm_apply_apply 2
      have s3 : q.symm j.succ = 3 := by rw [← h3]; exact q.symm_apply_apply 3
      simp [s0, s1, s2, s3]⟩
    left_inv := fun w => Subtype.ext <| funext fun k => by
      dsimp only
      have hk : p (q.symm k) = k := q.apply_symm_apply k
      have hr1 := w.2.1; have hr2 := w.2.2.1; have hr3 := w.2.2.2
      rw [← h0, ← h1] at hr1; rw [← h0, ← h2] at hr2; rw [← h1, ← h3] at hr3
      generalize hqk : q.symm k = m at hk ⊢
      rw [← hk]
      fin_cases m <;> simp [Fin.ext_iff] at hr1 hr2 hr3 ⊢ <;> omega
    right_inv := fun ⟨x, y, z⟩ => by
      have s0 : q.symm (p 0) = 0 := q.symm_apply_apply 0
      have s4 : q.symm (p 4) = 4 := q.symm_apply_apply 4
      have s5 : q.symm (p 5) = 5 := q.symm_apply_apply 5
      simp [s0, s4, s5] }
  rw [Nat.card_congr e]; simp [pow_two]

private lemma triple_card (n : ℕ) :
    Nat.card {w : Word n // repeated w 0 2 ∧ repeated w 0 4} = n := by
  let e : {w : Word n // repeated w 0 2 ∧ repeated w 0 4} ≃ Fin n := {
    toFun := fun w => ⟨(w.1 0).val, by
      have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1
      have := (w.1 1).isLt; omega⟩
    invFun := fun x => ⟨fun k => if k.val % 2 = 0 then x.castSucc else x.succ,
      ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
    left_inv := fun w => Subtype.ext <| funext fun j => by
      have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1
      have h2 : w.1 0 = w.1 2 := w.2.1.2.1
      have h3 : w.1 1 = w.1 3 := w.2.1.2.2
      have h4 : w.1 0 = w.1 4 := w.2.2.2.1
      have h5 : w.1 1 = w.1 5 := w.2.2.2.2
      fin_cases j <;> simp [Fin.ext_iff] at h1 h2 h3 h4 h5 ⊢ <;> omega
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]; simp

private lemma double_card (n : ℕ) :
    Nat.card {w : Word n // repeated w 0 3 ∧ repeated w 1 4} = n - 1 := by
  let e : {w : Word n // repeated w 0 3 ∧ repeated w 1 4} ≃ Fin (n - 1) := {
    toFun := fun w => ⟨(w.1 0).val, by
      have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1
      have h2 : (w.1 1).val + 1 = (w.1 2).val := w.2.2.1
      have := (w.1 2).isLt; omega⟩
    invFun := fun x => ⟨fun k => ⟨x.val + k.val % 3, by have := x.isLt; omega⟩,
      ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
    left_inv := fun w => Subtype.ext <| funext fun j => by
      have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1
      have h2 : (w.1 1).val + 1 = (w.1 2).val := w.2.2.1
      have h3 : w.1 0 = w.1 3 := w.2.1.2.1
      have h4 : w.1 1 = w.1 4 := w.2.1.2.2
      have h5 : w.1 2 = w.1 5 := w.2.2.2.2
      fin_cases j <;> simp [Fin.ext_iff] at h1 h2 h3 h4 h5 ⊢ <;> omega
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]; simp

private lemma a_poly (n : ℕ) :
    a n = (n : ℤ) ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 14 * n ^ 3 + 3 * n ^ 2 + 3 * n := by
  by_cases hn : n = 0
  · subst n; simp [a]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word n))) rfl (fun w _ => indicators w)
  have hsi : ∀ p : Word n → Prop, (∑ w, ind (p w)) = (Nat.card {w // p w} : ℤ) := fun p => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact Finset.sum_boole p _
  have c02 := repeat_card n 0 2 ![0, 1, 2, 3, 4, 5] (by decide) rfl rfl rfl rfl
  have c03 := repeat_card n 0 3 ![0, 1, 3, 4, 2, 5] (by decide) rfl rfl rfl rfl
  have c04 := repeat_card n 0 4 ![0, 1, 4, 5, 2, 3] (by decide) rfl rfl rfl rfl
  have c13 := repeat_card n 1 3 ![1, 2, 3, 4, 0, 5] (by decide) rfl rfl rfl rfl
  have c14 := repeat_card n 1 4 ![1, 2, 4, 5, 0, 3] (by decide) rfl rfl rfl rfl
  have c24 := repeat_card n 2 4 ![2, 3, 4, 5, 0, 1] (by decide) rfl rfl rfl rfl
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsi,
    c02, c03, c04, c13, c14, c24, triple_card, double_card, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fin] at h
  rw [a, if_neg hn]
  change (Nat.card {w : Word n // valid w} : ℤ) = _
  rw [h]
  push_cast [Int.ofNat_sub (show 1 ≤ n by omega)]
  ring

private lemma rec7 (n : ℕ) (hn : 7 ≤ n) :
    a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
      35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  simp only [a_poly, Int.natCast_sub (show 1 ≤ n by omega), Int.natCast_sub (show 2 ≤ n by omega),
    Int.natCast_sub (show 3 ≤ n by omega), Int.natCast_sub (show 4 ≤ n by omega),
    Int.natCast_sub (show 5 ≤ n by omega), Int.natCast_sub (show 6 ≤ n by omega),
    Int.natCast_sub hn, Nat.cast_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269659.main := by
  refine ⟨?_, fun n hn => rec7 n (by omega)⟩
  rw [show ((1 - X) : PowerSeries ℤ) ^ 7 =
        1 - C 7 * X ^ 1 + C 21 * X ^ 2 - C 35 * X ^ 3 + C 35 * X ^ 4 -
          C 21 * X ^ 5 + C 7 * X ^ 6 - X ^ 7 by norm_num; ring,
      show (2 : PowerSeries ℤ) * X * (21 + 166 * X + 158 * X ^ 2 + 17 * X ^ 4 - 2 * X ^ 5) =
        C 42 * X ^ 1 + C 332 * X ^ 2 + C 316 * X ^ 3 + C 34 * X ^ 5 - C 4 * X ^ 6 by norm_num; ring]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [a_poly]
  · simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 5 by omega, show n ≠ 6 by omega, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have := rec7 n (by omega); omega
