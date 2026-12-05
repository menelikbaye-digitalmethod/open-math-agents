import OMAStatements.S_oeis_a287548
import Mathlib

/-! Proof. `finishes l h` counts ballot paths, so `finishes (l+1) (h+1) = finishes l h +
finishes l (h+2)` expresses every `finishes (2m) h` (h even) as an integer combination of
`finishes (2m + 2t) 0`. The ballot formula `finishes l (l - 2j) = C(l, j) - C(l, j - 1)` gives
`finishes (2k) 0 = catalan k`. The profiles of the columns `r = 4, 5` are computed by `decide`,
and both identities become linear identities between Catalan numbers. -/

namespace OMA.P_a287548
open OMA.S_oeis_a287548

lemma fin_succ (l h : ℕ) : finishes (l + 1) (h + 1) = finishes l h + finishes l (h + 2) := rfl

lemma fin_rec' (l a : ℕ) :
    (finishes l (a + 2) : ℤ) = finishes (l + 1) (a + 1) - finishes l a := by
  rw [fin_succ]; push_cast; ring

lemma fin_zero : ∀ l h : ℕ, l < h → finishes l h = 0
  | 0, 0, hh => absurd hh (by omega)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, hh => absurd hh (by omega)
  | l + 1, h + 1, hh => by
    rw [fin_succ, fin_zero l h (by omega), fin_zero l (h + 2) (by omega)]

/-- The ballot number `C(l, j) - C(l, j - 1)` (with `C(l, -1) = 0`). -/
def bal (l j : ℕ) : ℤ := (Nat.choose l j : ℤ) - (if j = 0 then 0 else (Nat.choose l (j - 1) : ℤ))

lemma bal_pascal (l i : ℕ) : bal l (i + 1) + bal l i = bal (l + 1) (i + 1) := by
  cases i with
  | zero => simp [bal, Nat.choose_succ_succ]
  | succ i =>
    simp only [bal, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel,
      Nat.choose_succ_succ]
    push_cast
    ring

lemma bal_mid (i : ℕ) : bal (2 * i + 1) i = bal (2 * i + 2) (i + 1) := by
  have hs : Nat.choose (2 * i + 1) (i + 1) = Nat.choose (2 * i + 1) i :=
    Nat.choose_symm_of_eq_add (by omega)
  have h1 : Nat.choose (2 * i + 2) (i + 1) =
      Nat.choose (2 * i + 1) i + Nat.choose (2 * i + 1) (i + 1) := Nat.choose_succ_succ _ _
  cases i with
  | zero => simp [bal]
  | succ i =>
    have h2 : Nat.choose (2 * (i + 1) + 2) (i + 1) =
        Nat.choose (2 * (i + 1) + 1) i + Nat.choose (2 * (i + 1) + 1) (i + 1) :=
      Nat.choose_succ_succ _ _
    simp only [bal, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    rw [h1, h2, hs]
    push_cast
    ring

lemma ballot : ∀ l j : ℕ, 2 * j ≤ l → (finishes l (l - 2 * j) : ℤ) = bal l j := by
  intro l
  induction l with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [bal, finishes]
  | succ l ih =>
    intro j hj
    by_cases h0 : l + 1 - 2 * j = 0
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      obtain rfl : l = 2 * i + 1 := by omega
      rw [h0]
      have e1 : finishes (2 * i + 1 + 1) 0 = finishes (2 * i + 1) 1 := rfl
      have e2 : (finishes (2 * i + 1) 1 : ℤ) = bal (2 * i + 1) i := by
        have := ih i (by omega)
        rwa [show 2 * i + 1 - 2 * i = 1 by omega] at this
      rw [e1, e2, bal_mid]
    · obtain ⟨h', hh'⟩ : ∃ h', l + 1 - 2 * j = h' + 1 := ⟨l - 2 * j, by omega⟩
      rw [hh', fin_succ]
      push_cast
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        rw [fin_zero l (h' + 2) (by omega)]
        have := ih 0 (by omega)
        rw [show l - 2 * 0 = h' by omega] at this
        rw [this]
        simp [bal]
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have a1 := ih (i + 1) (by omega)
        have a2 := ih i (by omega)
        rw [show l - 2 * (i + 1) = h' by omega] at a1
        rw [show l - 2 * i = h' + 2 by omega] at a2
        rw [a1, a2, bal_pascal]

lemma cat_bal (k : ℕ) : bal (2 * k) k = catalan k := by
  cases k with
  | zero => simp [bal]
  | succ i =>
    have hc := succ_mul_catalan_eq_centralBinom (i + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at hc
    have hr := Nat.choose_succ_right_eq (2 * (i + 1)) i
    rw [show 2 * (i + 1) - i = i + 2 by omega] at hr
    simp only [bal, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    have hc' : ((i : ℤ) + 1 + 1) * catalan (i + 1) = Nat.choose (2 * (i + 1)) (i + 1) := by
      exact_mod_cast hc
    have hr' : (Nat.choose (2 * (i + 1)) (i + 1) : ℤ) * ((i : ℤ) + 1) =
        Nat.choose (2 * (i + 1)) i * ((i : ℤ) + 2) := by
      exact_mod_cast hr
    have hpos : ((i : ℤ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    linear_combination hr' - hc'

lemma cat_eq (m t : ℕ) : (finishes (2 * m + 2 * t) 0 : ℤ) = catalan (m + t) := by
  have := ballot (2 * (m + t)) (m + t) le_rfl
  rw [Nat.sub_self, cat_bal] at this
  rw [show 2 * m + 2 * t = 2 * (m + t) by ring]
  exact this

lemma prof4 : profile 4 = [0, 0, 10, 0, 12, 0, 6, 0, 1] := by decide +kernel

lemma prof5 : profile 5 = [0, 0, 24, 0, 36, 0, 24, 0, 8, 0, 1] := by decide +kernel

theorem part4 (m : ℕ) :
    entry (m + 4) 4 + catalan (m + 3) + 3 * catalan (m + 2) + 3 * catalan m = catalan (m + 4) := by
  have he : entry (m + 4) 4 = 10 * finishes (2 * m) 2 + 12 * finishes (2 * m) 4 + 6 * finishes (2 * m) 6 + finishes (2 * m) 8 := by
    unfold entry
    rw [prof4, show 2 * (m + 4 - 4) = 2 * m by omega]
    simp [countCompletions]
    ring
  have e0_2 : (finishes (2 * m + 0) 2 : ℤ) = finishes (2 * m + 1) 1 - finishes (2 * m + 0) 0 := fin_rec' (2 * m + 0) 0
  have e0_4 : (finishes (2 * m + 0) 4 : ℤ) = finishes (2 * m + 1) 3 - finishes (2 * m + 0) 2 := fin_rec' (2 * m + 0) 2
  have e1_3 : (finishes (2 * m + 1) 3 : ℤ) = finishes (2 * m + 2) 2 - finishes (2 * m + 1) 1 := fin_rec' (2 * m + 1) 1
  have e2_2 : (finishes (2 * m + 2) 2 : ℤ) = finishes (2 * m + 3) 1 - finishes (2 * m + 2) 0 := fin_rec' (2 * m + 2) 0
  have e0_6 : (finishes (2 * m + 0) 6 : ℤ) = finishes (2 * m + 1) 5 - finishes (2 * m + 0) 4 := fin_rec' (2 * m + 0) 4
  have e1_5 : (finishes (2 * m + 1) 5 : ℤ) = finishes (2 * m + 2) 4 - finishes (2 * m + 1) 3 := fin_rec' (2 * m + 1) 3
  have e2_4 : (finishes (2 * m + 2) 4 : ℤ) = finishes (2 * m + 3) 3 - finishes (2 * m + 2) 2 := fin_rec' (2 * m + 2) 2
  have e3_3 : (finishes (2 * m + 3) 3 : ℤ) = finishes (2 * m + 4) 2 - finishes (2 * m + 3) 1 := fin_rec' (2 * m + 3) 1
  have e4_2 : (finishes (2 * m + 4) 2 : ℤ) = finishes (2 * m + 5) 1 - finishes (2 * m + 4) 0 := fin_rec' (2 * m + 4) 0
  have e0_8 : (finishes (2 * m + 0) 8 : ℤ) = finishes (2 * m + 1) 7 - finishes (2 * m + 0) 6 := fin_rec' (2 * m + 0) 6
  have e1_7 : (finishes (2 * m + 1) 7 : ℤ) = finishes (2 * m + 2) 6 - finishes (2 * m + 1) 5 := fin_rec' (2 * m + 1) 5
  have e2_6 : (finishes (2 * m + 2) 6 : ℤ) = finishes (2 * m + 3) 5 - finishes (2 * m + 2) 4 := fin_rec' (2 * m + 2) 4
  have e3_5 : (finishes (2 * m + 3) 5 : ℤ) = finishes (2 * m + 4) 4 - finishes (2 * m + 3) 3 := fin_rec' (2 * m + 3) 3
  have e4_4 : (finishes (2 * m + 4) 4 : ℤ) = finishes (2 * m + 5) 3 - finishes (2 * m + 4) 2 := fin_rec' (2 * m + 4) 2
  have e5_3 : (finishes (2 * m + 5) 3 : ℤ) = finishes (2 * m + 6) 2 - finishes (2 * m + 5) 1 := fin_rec' (2 * m + 5) 1
  have e6_2 : (finishes (2 * m + 6) 2 : ℤ) = finishes (2 * m + 7) 1 - finishes (2 * m + 6) 0 := fin_rec' (2 * m + 6) 0
  have o1 : (finishes (2 * m + 1) 1 : ℤ) = finishes (2 * m + 2) 0 := rfl
  have o3 : (finishes (2 * m + 3) 1 : ℤ) = finishes (2 * m + 4) 0 := rfl
  have o5 : (finishes (2 * m + 5) 1 : ℤ) = finishes (2 * m + 6) 0 := rfl
  have o7 : (finishes (2 * m + 7) 1 : ℤ) = finishes (2 * m + 8) 0 := rfl
  have c0 : (finishes (2 * m + 0) 0 : ℤ) = catalan (m + 0) := cat_eq m 0
  have c1 : (finishes (2 * m + 2) 0 : ℤ) = catalan (m + 1) := cat_eq m 1
  have c2 : (finishes (2 * m + 4) 0 : ℤ) = catalan (m + 2) := cat_eq m 2
  have c3 : (finishes (2 * m + 6) 0 : ℤ) = catalan (m + 3) := cat_eq m 3
  have c4 : (finishes (2 * m + 8) 0 : ℤ) = catalan (m + 4) := cat_eq m 4
  have heZ : (entry (m + 4) 4 : ℤ) = 10 * (finishes (2 * m + 0) 2 : ℤ) + 12 * (finishes (2 * m + 0) 4 : ℤ) + 6 * (finishes (2 * m + 0) 6 : ℤ) + (finishes (2 * m + 0) 8 : ℤ) := by
    rw [he]; push_cast; rfl
  have cm : (catalan m : ℤ) = catalan (m + 0) := rfl
  have goal : (entry (m + 4) 4 : ℤ) + (catalan (m + 3) : ℤ) + 3 * (catalan (m + 2) : ℤ) + 3 * (catalan m : ℤ) = (catalan (m + 4) : ℤ) := by
    linarith
  exact_mod_cast goal

theorem part5 (m : ℕ) :
    entry (m + 5) 5 + catalan (m + 4) + 4 * catalan (m + 3) + 5 * catalan (m + 1) + 5 * catalan m = catalan (m + 5) + catalan (m + 2) := by
  have he : entry (m + 5) 5 = 24 * finishes (2 * m) 2 + 36 * finishes (2 * m) 4 + 24 * finishes (2 * m) 6 + 8 * finishes (2 * m) 8 + finishes (2 * m) 10 := by
    unfold entry
    rw [prof5, show 2 * (m + 5 - 5) = 2 * m by omega]
    simp [countCompletions]
    ring
  have e0_2 : (finishes (2 * m + 0) 2 : ℤ) = finishes (2 * m + 1) 1 - finishes (2 * m + 0) 0 := fin_rec' (2 * m + 0) 0
  have e0_4 : (finishes (2 * m + 0) 4 : ℤ) = finishes (2 * m + 1) 3 - finishes (2 * m + 0) 2 := fin_rec' (2 * m + 0) 2
  have e1_3 : (finishes (2 * m + 1) 3 : ℤ) = finishes (2 * m + 2) 2 - finishes (2 * m + 1) 1 := fin_rec' (2 * m + 1) 1
  have e2_2 : (finishes (2 * m + 2) 2 : ℤ) = finishes (2 * m + 3) 1 - finishes (2 * m + 2) 0 := fin_rec' (2 * m + 2) 0
  have e0_6 : (finishes (2 * m + 0) 6 : ℤ) = finishes (2 * m + 1) 5 - finishes (2 * m + 0) 4 := fin_rec' (2 * m + 0) 4
  have e1_5 : (finishes (2 * m + 1) 5 : ℤ) = finishes (2 * m + 2) 4 - finishes (2 * m + 1) 3 := fin_rec' (2 * m + 1) 3
  have e2_4 : (finishes (2 * m + 2) 4 : ℤ) = finishes (2 * m + 3) 3 - finishes (2 * m + 2) 2 := fin_rec' (2 * m + 2) 2
  have e3_3 : (finishes (2 * m + 3) 3 : ℤ) = finishes (2 * m + 4) 2 - finishes (2 * m + 3) 1 := fin_rec' (2 * m + 3) 1
  have e4_2 : (finishes (2 * m + 4) 2 : ℤ) = finishes (2 * m + 5) 1 - finishes (2 * m + 4) 0 := fin_rec' (2 * m + 4) 0
  have e0_8 : (finishes (2 * m + 0) 8 : ℤ) = finishes (2 * m + 1) 7 - finishes (2 * m + 0) 6 := fin_rec' (2 * m + 0) 6
  have e1_7 : (finishes (2 * m + 1) 7 : ℤ) = finishes (2 * m + 2) 6 - finishes (2 * m + 1) 5 := fin_rec' (2 * m + 1) 5
  have e2_6 : (finishes (2 * m + 2) 6 : ℤ) = finishes (2 * m + 3) 5 - finishes (2 * m + 2) 4 := fin_rec' (2 * m + 2) 4
  have e3_5 : (finishes (2 * m + 3) 5 : ℤ) = finishes (2 * m + 4) 4 - finishes (2 * m + 3) 3 := fin_rec' (2 * m + 3) 3
  have e4_4 : (finishes (2 * m + 4) 4 : ℤ) = finishes (2 * m + 5) 3 - finishes (2 * m + 4) 2 := fin_rec' (2 * m + 4) 2
  have e5_3 : (finishes (2 * m + 5) 3 : ℤ) = finishes (2 * m + 6) 2 - finishes (2 * m + 5) 1 := fin_rec' (2 * m + 5) 1
  have e6_2 : (finishes (2 * m + 6) 2 : ℤ) = finishes (2 * m + 7) 1 - finishes (2 * m + 6) 0 := fin_rec' (2 * m + 6) 0
  have e0_10 : (finishes (2 * m + 0) 10 : ℤ) = finishes (2 * m + 1) 9 - finishes (2 * m + 0) 8 := fin_rec' (2 * m + 0) 8
  have e1_9 : (finishes (2 * m + 1) 9 : ℤ) = finishes (2 * m + 2) 8 - finishes (2 * m + 1) 7 := fin_rec' (2 * m + 1) 7
  have e2_8 : (finishes (2 * m + 2) 8 : ℤ) = finishes (2 * m + 3) 7 - finishes (2 * m + 2) 6 := fin_rec' (2 * m + 2) 6
  have e3_7 : (finishes (2 * m + 3) 7 : ℤ) = finishes (2 * m + 4) 6 - finishes (2 * m + 3) 5 := fin_rec' (2 * m + 3) 5
  have e4_6 : (finishes (2 * m + 4) 6 : ℤ) = finishes (2 * m + 5) 5 - finishes (2 * m + 4) 4 := fin_rec' (2 * m + 4) 4
  have e5_5 : (finishes (2 * m + 5) 5 : ℤ) = finishes (2 * m + 6) 4 - finishes (2 * m + 5) 3 := fin_rec' (2 * m + 5) 3
  have e6_4 : (finishes (2 * m + 6) 4 : ℤ) = finishes (2 * m + 7) 3 - finishes (2 * m + 6) 2 := fin_rec' (2 * m + 6) 2
  have e7_3 : (finishes (2 * m + 7) 3 : ℤ) = finishes (2 * m + 8) 2 - finishes (2 * m + 7) 1 := fin_rec' (2 * m + 7) 1
  have e8_2 : (finishes (2 * m + 8) 2 : ℤ) = finishes (2 * m + 9) 1 - finishes (2 * m + 8) 0 := fin_rec' (2 * m + 8) 0
  have o1 : (finishes (2 * m + 1) 1 : ℤ) = finishes (2 * m + 2) 0 := rfl
  have o3 : (finishes (2 * m + 3) 1 : ℤ) = finishes (2 * m + 4) 0 := rfl
  have o5 : (finishes (2 * m + 5) 1 : ℤ) = finishes (2 * m + 6) 0 := rfl
  have o7 : (finishes (2 * m + 7) 1 : ℤ) = finishes (2 * m + 8) 0 := rfl
  have o9 : (finishes (2 * m + 9) 1 : ℤ) = finishes (2 * m + 10) 0 := rfl
  have c0 : (finishes (2 * m + 0) 0 : ℤ) = catalan (m + 0) := cat_eq m 0
  have c1 : (finishes (2 * m + 2) 0 : ℤ) = catalan (m + 1) := cat_eq m 1
  have c2 : (finishes (2 * m + 4) 0 : ℤ) = catalan (m + 2) := cat_eq m 2
  have c3 : (finishes (2 * m + 6) 0 : ℤ) = catalan (m + 3) := cat_eq m 3
  have c4 : (finishes (2 * m + 8) 0 : ℤ) = catalan (m + 4) := cat_eq m 4
  have c5 : (finishes (2 * m + 10) 0 : ℤ) = catalan (m + 5) := cat_eq m 5
  have heZ : (entry (m + 5) 5 : ℤ) = 24 * (finishes (2 * m + 0) 2 : ℤ) + 36 * (finishes (2 * m + 0) 4 : ℤ) + 24 * (finishes (2 * m + 0) 6 : ℤ) + 8 * (finishes (2 * m + 0) 8 : ℤ) + (finishes (2 * m + 0) 10 : ℤ) := by
    rw [he]; push_cast; rfl
  have cm : (catalan m : ℤ) = catalan (m + 0) := rfl
  have goal : (entry (m + 5) 5 : ℤ) + (catalan (m + 4) : ℤ) + 4 * (catalan (m + 3) : ℤ) + 5 * (catalan (m + 1) : ℤ) + 5 * (catalan m : ℤ) = (catalan (m + 5) : ℤ) + (catalan (m + 2) : ℤ) := by
    linarith
  exact_mod_cast goal

theorem result : type_of% @OMA.S_oeis_a287548.main :=
  ⟨fun m _ => part4 m, fun m _ => part5 m⟩

end OMA.P_a287548

theorem OMA.solution : type_of% @OMA.S_oeis_a287548.main := OMA.P_a287548.result
