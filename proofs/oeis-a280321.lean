import OMAStatements.S_oeis_a280321
import Mathlib

open Finset
-- Credit: @AkiRA-COM-FP

namespace OMAProofA280321

def Z (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter (fun p => p.1 * p.2 = 0)

lemma Z_eq (n : ℕ) : Z n = ({0} ×ˢ range (n + 1)) ∪ (Icc 1 n ×ˢ {0}) := by
  ext ⟨x, y⟩
  simp [Z, mul_eq_zero]
  omega

lemma Z_card (n : ℕ) : (Z n).card = 2 * n + 1 := by
  rw [Z_eq, card_union_of_disjoint]
  · simp
    omega
  · rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp at h1 h2
    omega

lemma key (n : ℕ) (hn : 1 < n) (a b c d : ℕ) :
    ((a : ℤ) * d - b * c = n * (a * d + b * c)) ↔ (a * d = 0 ∧ b * c = 0) := by
  constructor
  · intro h
    have hX : (0 : ℤ) ≤ a * d := by positivity
    have hY : (0 : ℤ) ≤ b * c := by positivity
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have : (a : ℤ) * d = 0 ∧ (b : ℤ) * c = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hn') hX, mul_nonneg (sub_nonneg.mpr hn') hY]
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    simp only [← Nat.cast_mul, h1, h2]
    simp

lemma a_eq (n : ℕ) (hn : 1 < n) : OMA.S_oeis_a280321.a n = (Z n ×ˢ Z n).card := by
  unfold OMA.S_oeis_a280321.a
  apply card_nbij' (fun t => ((t.1, t.2.2.2), (t.2.1, t.2.2.1)))
    (fun p => (p.1.1, p.2.1, p.2.2, p.1.2))
  iterate 2 · intro _ h; simp only [mem_coe, mem_filter, mem_product, mem_range, Z, key n hn] at h ⊢; tauto
  all_goals intro _ _; rfl

lemma closed (n : ℕ) (hn : 1 < n) : OMA.S_oeis_a280321.a n = (1 + 2 * n) ^ 2 := by
  rw [a_eq n hn, card_product, Z_card]
  ring

end OMAProofA280321

theorem OMA.solution : type_of% @OMA.S_oeis_a280321.main := by
  refine ⟨OMAProofA280321.closed, ?_⟩
  intro n hn
  simp (disch := omega) only [OMAProofA280321.closed, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul, Nat.cast_sub, Nat.cast_ofNat]
  ring
