import OMAStatements.S_oeis_a183635
import Mathlib

namespace OMA.P_oeis_a183635

open OMA.S_oeis_a183635

abbrev R := Fin 3 → Fin 4

lemma sumk (g : R → ℚ) : ∑ s : R, g s = ∑ y0 : Fin 4, ∑ y1 : Fin 4, ∑ y2 : Fin 4, g ![y0, y1, y2] := by
  simp [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  rfl

def adj (r s : R) : Prop := ∀ j : Fin 2, (r j.castSucc : ℕ) + r j.succ + s j.castSucc + s j.succ = 6

instance (r s : R) : Decidable (adj r s) := by unfold adj; infer_instance

open Classical

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset R) ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l <;> cases l <;> simp [LL, *]

lemma card_cons (n : ℕ) (Q : List R → Prop) [DecidablePred Q] :
    ((LL (n + 1)).filter Q).card = ∑ s : R, ((LL n).filter (fun m => Q (s :: m))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ fun p q => by simp [Prod.ext_iff],
    Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.card_filter]

noncomputable def f (n : ℕ) (r : R) : ℕ := ((LL n).filter (fun l => IsSolution (r :: l))).card

lemma a_eq (n : ℕ) : a n = ∑ r : R, f n r := by
  have e : {l : List R // l.length = n + 1 ∧ IsSolution l} ≃
      {l // l ∈ (LL (n + 1)).filter IsSolution} :=
    Equiv.subtypeEquivRight (by simp [mem_LL])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons]
  rfl

lemma f_succ (n : ℕ) (r : R) :
    f (n + 1) r = ∑ s : R, if adj r s then f n s else 0 := by
  unfold f
  rw [card_cons]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp_all [IsSolution, adj]

def B : Fin 4 → Fin 4 → Fin 4 → ℚ :=
  ![![![1,1,1,1],![2,2,2,1],![3,3,2,1],![4,3,2,1]],![![1,2,2,2],![2,3,3,2],![3,4,3,2],![3,3,2,1]],
    ![![1,2,3,3],![2,3,4,3],![2,3,3,2],![2,2,2,1]],![![1,2,3,4],![1,2,3,3],![1,2,2,2],![1,1,1,1]]]

set_option maxHeartbeats 40000000 in
theorem f_closed (n : ℕ) : ∀ (i0 i1 i2 : Fin 4), (f n ![i0, i1, i2] : ℚ) = B i0 i1 i2 ^ n := by
  induction n with
  | zero => simp [f, LL, Finset.filter_singleton, IsSolution]
  | succ n ih =>
    intro i0 i1 i2
    rw [f_succ]; push_cast
    simp only [sumk, Fin.sum_univ_four]
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp +decide only [if_true, if_false, add_zero, zero_add] <;>
      simp [ih, B] <;> ring

set_option maxHeartbeats 4000000 in
theorem a_closed (n : ℕ) : (a n : ℚ) = 18 + 3 * 2 ^ (3 + n) + 2 * 3 ^ (2 + n) + 4 ^ (1 + n) := by
  rw [a_eq]; push_cast
  simp [sumk, Fin.sum_univ_four, f_closed, B]
  ring

open PowerSeries in
theorem full : type_of% @main := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => a_closed n⟩
  · rcases n with _|_|_|_|_|m
    all_goals simp at hn ⊢
    qify
    simp [a_closed]; ring
  · ext c
    rw [show (1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) = (1 - C 10 * X + C 35 * X^2 - C 50 * X^3 + C 24 * X^4 : ℚ⟦X⟧) by simp only [map_ofNat]; ring,
      show 4 * (34 - 255 * X + 578 * X ^ 2 - 384 * X ^ 3) = (C 136 - C 1020 * X + C 2312 * X^2 - C 1536 * X^3 : ℚ⟦X⟧) by simp only [map_ofNat]; ring]
    rcases c with _|_|_|_|m <;> simp [mul_add, mul_sub, ← mul_assoc, mul_comm _ (C _), coeff_mul_X_pow', a_closed, coeff_C] <;> ring

end OMA.P_oeis_a183635

theorem OMA.solution : type_of% @OMA.S_oeis_a183635.main := OMA.P_oeis_a183635.full
