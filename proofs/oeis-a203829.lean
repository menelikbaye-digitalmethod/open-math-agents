import OMAStatements.S_oeis_a203829
import Mathlib

/-!
# A two-state recurrence for Hardin's ternary arrays

Classify a row by whether its first and third entries agree. The numbers of compatible
successors of the two types are (5, 6) and (3, 4). Thus all 27 row counts are obtained from
two counts, and the transition matrix has characteristic polynomial X² − 9X + 2.

Proof credits: R. H. Hardin introduced the sequence and its empirical recurrence, and
Colin Barker supplied the generating function and closed form. The contributor physbuzz
registered the Lean statement and proved it. Gabe Upton shortened the earlier proof.
This version adapts their list counting, generating-function and closed-form arguments:
https://github.com/lefttosolve2/open-math-agents/pull/27822
https://github.com/lefttosolve2/open-math-agents/pull/48476

OpenAI Codex (gpt-6.1-sol), working for @follperson, developed and formalized the
two-state proof. OpenAI Codex (gpt-6.2-astra) reviewed and verified the submission.
-/
namespace OMA.P_oeis_a203829

open OMA.S_oeis_a203829 Real

abbrev R := Fin 3 → Fin 3

lemma sumk {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = ∑ y0 : Fin 3, ∑ y1 : Fin 3, ∑ y2 : Fin 3, g ![y0, y1, y2] := by
  let e : Fin 3 × Fin 3 × Fin 3 ≃ R :=
    ⟨fun p => ![p.1, p.2.1, p.2.2], fun f => (f 0, f 1, f 2), fun p => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def adj (r s : R) : Prop := ∀ j : Fin 2, r j.castSucc = s j.succ ∨ r j.succ = s j.castSucc

instance (r s : R) : Decidable (adj r s) := by unfold adj; infer_instance

open Classical

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n+1 => (Finset.univ ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih => cases l <;> simp [LL, ih]

lemma card_cons (n : ℕ) (Q : List R → Prop) [DecidablePred Q] :
    ((LL (n+1)).filter Q).card = ∑ r : R, ((LL n).filter (fun l => Q (r::l))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ (by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.card_filter]

noncomputable def f (n : ℕ) (r : R) : ℕ :=
  ((LL n).filter fun l => (r::l).IsChain adj).card

lemma a_eq (n : ℕ) : a n = ∑ r : R, f n r := by
  have e : {l : List R // l.length = n+1 ∧ IsSolution l} ≃
      {l // l ∈ (LL (n+1)).filter (fun l => l.IsChain adj)} :=
    Equiv.subtypeEquivRight (fun l => by simp only [Finset.mem_filter, mem_LL]; rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons]
  rfl

lemma f_zero (r : R) : f 0 r = 1 := by simp [f, LL, Finset.filter_singleton]

lemma f_succ (n : ℕ) (r : R) :
    f (n+1) r = ∑ s : R, if adj r s then f n s else 0 := by
  rw [f, card_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : adj r s <;> simp [List.isChain_cons_cons, h, f]

/-- Continuation counts when the current row has equal or distinct endpoints. -/
def state : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => (5*(state n).1+6*(state n).2, 3*(state n).1+4*(state n).2)

/-- Number of compatible next rows in each endpoint class. -/
lemma count_classes (r : R) :
    ((Finset.univ.filter fun s : R => adj r s ∧ s 0 = s 2).card,
     (Finset.univ.filter fun s : R => adj r s ∧ s 0 ≠ s 2).card) =
      if r 0 = r 2 then (5,6) else (3,4) := by
  revert r
  decide +kernel

lemma transition (r : R) (u v : ℕ) :
    (∑ s : R, if adj r s then (if s 0 = s 2 then u else v) else 0) =
      if r 0 = r 2 then 5*u+6*v else 3*u+4*v := by
  have split (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P then (if Q then u else v) else 0) =
        (if P ∧ Q then u else 0)+(if P ∧ ¬ Q then v else 0) := by
    split_ifs <;> simp_all
  simp only [split, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h := count_classes r
  by_cases hr : r 0 = r 2 <;> simp [hr, Prod.ext_iff] at h ⊢ <;> rw [h.1,h.2]

lemma f_state (n : ℕ) (r : R) : f n r = if r 0 = r 2 then (state n).1 else (state n).2 := by
  induction n generalizing r with
  | zero => simp [f_zero, state]
  | succ n ih => simp only [f_succ, ih, transition, state]

lemma a_state (n : ℕ) : a n = 9*(state n).1+18*(state n).2 := by
  rw [a_eq]
  simp only [f_state, sumk, Fin.sum_univ_three]
  simp
  ring

theorem a_rec (n : ℕ) : (a (n+2) : ℤ) = 9*(a (n+1):ℤ)+(-2)*(a (n+0):ℤ) := by
  simp only [a_state, state, Nat.add_zero]
  push_cast
  ring

lemma a0 : (a 0 : ℤ) = 27 := by norm_num [a_state, state]
lemma a1 : (a 1 : ℤ) = 225 := by norm_num [a_state, state]
lemma a2 : (a 2 : ℤ) = 1971 := by norm_num [a_state, state]

lemma zA (n : ℕ) : (2 : ℝ) ^ (-1 - (n : ℤ)) = (1 / 2) * (1 / 2) ^ n := by
  rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [pow_succ, mul_inv, one_div, inv_pow, mul_comm]

lemma dv (x : ℝ) : x / √73 = x * √73 / 73 := by
  have h : (√73) ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h0 : √73 ≠ 0 := by positivity
  field_simp
  linear_combination (-x) * h

noncomputable def S (n : ℕ) : ℝ := 9 * (2 : ℝ) ^ (-1 - (n : ℤ)) * ((9 - √73) ^ n * (-23 + 3 * √73) + (9 + √73) ^ n * (23 + 3 * √73)) / √73

lemma hs : (√73) ^ 2 = 73 := Real.sq_sqrt (by norm_num)

lemma S_rec (n : ℕ) : S (n + 2) = (9 : ℝ) * S (n + 1) + (-2 : ℝ) * S (n + 0) := by
  unfold S
  simp only [zA, dv]
  linear_combination (27*((1 / 2 : ℝ) ^ n)*((9 - √73) ^ n)*(√73)^2/584 - 207*((1 / 2 : ℝ) ^ n)*((9 - √73) ^ n)*(√73)/584 + 27*((1 / 2 : ℝ) ^ n)*((9 + √73) ^ n)*(√73)^2/584 + 207*((1 / 2 : ℝ) ^ n)*((9 + √73) ^ n)*(√73)/584) * hs

lemma S1 : S 1 = 225 := by
  unfold S
  simp only [zA, dv]
  linear_combination (225/73) * hs

lemma S2 : S 2 = 1971 := by
  unfold S
  simp only [zA, dv]
  linear_combination (27*(√73)^2/292 + 27) * hs


theorem binet (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) = S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> first | (rw [S1]; exact_mod_cast a1) | (rw [S2]; exact_mod_cast a2)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hr' : ((a (m + 1 + 2) : ℤ) : ℝ) = ((9 * a (m + 1 + 1) + -2 * a (m + 1 + 0) : ℤ) : ℝ) :=
        congrArg _ (a_rec (m + 1))
      push_cast at hr'
      rw [hr', show m + 3 = (m + 1) + 2 by omega, S_rec]
      rw [ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]

open PowerSeries in
theorem full : type_of% @OMA.S_oeis_a203829.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => binet n hn⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have := a_rec (m + 1)
    simp at this ⊢
    linarith
  · have hX : (PowerSeries.mk fun n => (a (n + 1) : ℚ)) * (1 - 9 * X + 2 * X ^ 2) =
        PowerSeries.mk (fun n => (a (n + 1) : ℚ)) + C (-9 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 1) + C (2 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 2) := by
      simp only [map_neg, map_ofNat, neg_mul]; ring
    rw [hX, show (9 * (25 - 6 * X) : PowerSeries ℚ) = C (225 : ℚ) * X ^ 0 + C (-54 : ℚ) * X ^ 1 by
      simp only [map_neg, map_ofNat, neg_mul, pow_zero, mul_one]; ring]
    ext c
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c <;> simp [show (a 1 : ℚ) = 225 by exact_mod_cast a1, show (a 2 : ℚ) = 1971 by exact_mod_cast a2]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
      have hq : ((a (m + 1 + 2) : ℤ) : ℚ) = ((9 * a (m + 1 + 1) + -2 * a (m + 1 + 0) : ℤ) : ℚ) :=
        congrArg _ (a_rec (m + 1))
      push_cast at hq
      simp
      linarith

end OMA.P_oeis_a203829

theorem OMA.solution : type_of% @OMA.S_oeis_a203829.main := OMA.P_oeis_a203829.full
