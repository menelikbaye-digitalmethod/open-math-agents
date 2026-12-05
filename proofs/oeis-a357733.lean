import OMAStatements.S_oeis_a357733
import Mathlib

namespace OMA.A357733proof

open OMA.S_oeis_a357733 PowerSeries

def X' (t : ℕ) : ℤ := (pell (2 * t + 1)).1
def Y' (t : ℕ) : ℤ := (pell (2 * t + 1)).2
def P' (t : ℕ) : ℤ := X' t * Y' t

lemma pell_succ (n : ℕ) : pell (n + 1) = (2 * (pell n).1 + 3 * (pell n).2, (pell n).1 + 2 * (pell n).2) :=
  rfl

lemma XY_succ (t : ℕ) : X' (t + 1) = 7 * X' t + 12 * Y' t ∧ Y' (t + 1) = 4 * X' t + 7 * Y' t := by
  unfold X' Y'
  rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, pell_succ (2 * t + 1 + 1), pell_succ (2 * t + 1)]
  constructor <;> simp only <;> ring

lemma Xrec (t : ℕ) : X' (t + 2) = 14 * X' (t + 1) - X' t := by
  obtain ⟨h1, h2⟩ := XY_succ (t + 1)
  obtain ⟨h3, h4⟩ := XY_succ t
  rw [h1, h3, h4]; ring

lemma Prec (t : ℕ) : P' (t + 2) = 194 * P' (t + 1) - P' t := by
  unfold P'
  obtain ⟨h1, h2⟩ := XY_succ (t + 1)
  obtain ⟨h3, h4⟩ := XY_succ t
  rw [h1, h2, h3, h4]; ring

lemma mods (t : ℕ) : X' t % 4 = 2 ∧ Y' t % 2 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => obtain ⟨h1, h2⟩ := XY_succ t; rw [h1, h2]; omega

lemma side_odd (t : ℕ) : 4 * side (2 * t + 1) = 3 * P' t - X' t := by
  rw [side]
  simp only [show 2 * t / 2 = t by omega, show 2 * t % 2 = 0 by omega, if_true]
  obtain ⟨h1, h2⟩ := mods t
  have hd : (4 : ℤ) ∣ (pell (2 * t + 1)).1 * (3 * (pell (2 * t + 1)).2 + -1) := by
    obtain ⟨a, ha⟩ : ∃ a, X' t = 4 * a + 2 := ⟨X' t / 4, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, Y' t = 2 * b + 1 := ⟨Y' t / 2, by omega⟩
    unfold X' at ha; unfold Y' at hb
    rw [ha, hb]; exact ⟨(2 * a + 1) * (3 * b + 1), by ring⟩
  rw [Int.mul_ediv_cancel' hd]
  unfold P' X' Y'; ring

lemma side_even (t : ℕ) : 4 * side (2 * t + 2) = 3 * P' t + X' t := by
  rw [show 2 * t + 2 = (2 * t + 1) + 1 by ring, side]
  simp only [show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega,
    show (1 : ℕ) ≠ 0 by norm_num, if_false]
  obtain ⟨h1, h2⟩ := mods t
  have hd : (4 : ℤ) ∣ (pell (2 * t + 1)).1 * (3 * (pell (2 * t + 1)).2 + 1) := by
    obtain ⟨a, ha⟩ : ∃ a, X' t = 4 * a + 2 := ⟨X' t / 4, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, Y' t = 2 * b + 1 := ⟨Y' t / 2, by omega⟩
    unfold X' at ha; unfold Y' at hb
    rw [ha, hb]; exact ⟨(2 * a + 1) * (3 * b + 2), by ring⟩
  rw [Int.mul_ediv_cancel' hd]
  unfold P' X' Y'; ring

lemma rec_side (n : ℕ) (hn : 8 < n) :
    side n = 208*side (n-2) - 2718*side (n-4) + 208*side (n-6) - side (n-8) := by
  have L : ∀ t, X' (t+4) - 208 * X' (t+3) + 2718 * X' (t+2) - 208 * X' (t+1) + X' t = 0 := fun t => by
    linear_combination Xrec (t + 2) - 194 * Xrec (t + 1) + Xrec t
  have M : ∀ t, P' (t+4) - 208 * P' (t+3) + 2718 * P' (t+2) - 208 * P' (t+1) + P' t = 0 := fun t => by
    linear_combination Prec (t + 2) - 14 * Prec (t + 1) + Prec t
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 5 := ⟨m - 5, by omega⟩
    rw [show 2 * (t + 5) = 2 * (t + 4) + 2 by ring, show 2 * (t + 4) + 2 - 2 = 2 * (t + 3) + 2 by omega,
      show 2 * (t + 4) + 2 - 4 = 2 * (t + 2) + 2 by omega, show 2 * (t + 4) + 2 - 6 = 2 * (t + 1) + 2 by omega,
      show 2 * (t + 4) + 2 - 8 = 2 * t + 2 by omega]
    have h4 : 4 * (side (2 * (t + 4) + 2) - (208*side (2 * (t + 3) + 2) - 2718*side (2 * (t + 2) + 2)
        + 208*side (2 * (t + 1) + 2) - side (2 * t + 2))) = 0 := by
      linear_combination side_even (t + 4) - 208 * side_even (t + 3) + 2718 * side_even (t + 2)
        - 208 * side_even (t + 1) + side_even t + 3 * M t + L t
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
    rw [show 2 * (t + 4) + 1 - 2 = 2 * (t + 3) + 1 by omega,
      show 2 * (t + 4) + 1 - 4 = 2 * (t + 2) + 1 by omega, show 2 * (t + 4) + 1 - 6 = 2 * (t + 1) + 1 by omega,
      show 2 * (t + 4) + 1 - 8 = 2 * t + 1 by omega]
    have h4 : 4 * (side (2 * (t + 4) + 1) - (208*side (2 * (t + 3) + 1) - 2718*side (2 * (t + 2) + 1)
        + 208*side (2 * (t + 1) + 1) - side (2 * t + 1))) = 0 := by
      linear_combination side_odd (t + 4) - 208 * side_odd (t + 3) + 2718 * side_odd (t + 2)
        - 208 * side_odd (t + 1) + side_odd t + 3 * M t - L t
    omega

lemma vals : side 0 = 0 ∧ side 1 = 1 ∧ side 2 = 2 ∧ side 3 = 286 ∧ side 4 = 299 ∧ side 5 = 56653 ∧
    side 6 = 56834 ∧ side 7 = 11006686 ∧ side 8 = 11009207 := by decide

lemma gf : mk side * ((X^2+4*X+1)*(X^2-4*X+1)*(X^2-14*X+1)*(X^2+14*X+1) : PowerSeries ℤ) =
    X*(1+X)*(X^6+X^5+77*X^4-194*X^3+77*X^2+X+1) := by
  rw [show mk side * ((X^2+4*X+1)*(X^2-4*X+1)*(X^2-14*X+1)*(X^2+14*X+1) : PowerSeries ℤ) =
      mk side - C 208 * (X ^ 2 * mk side) + C 2718 * (X ^ 4 * mk side) - C 208 * (X ^ 6 * mk side)
        + X ^ 8 * mk side by simp only [map_ofNat]; ring,
    show (X*(1+X)*(X^6+X^5+77*X^4-194*X^3+77*X^2+X+1) : PowerSeries ℤ) =
      X ^ 1 + C 2 * X ^ 2 + C 78 * X ^ 3 - C 117 * X ^ 4 - C 117 * X ^ 5 + C 78 * X ^ 6
        + C 2 * X ^ 7 + X ^ 8 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := vals
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have h1 : ∀ j, j ≤ 9 → (j ≤ m + 9 ↔ True) := fun j hj => by simp; omega
    have h2 : ∀ j, j ≤ 8 → (m + 9 = j ↔ False) := fun j hj => by simp; omega
    have h3 : ∀ j, j ≤ 9 → m + 9 - j = m + (9 - j) := fun j hj => by omega
    have r := rec_side (m + 9) (by omega)
    simp (disch := omega) only [h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero,
      sub_zero, add_zero] at r ⊢
    linear_combination r

theorem a357733 : type_of% @OMA.S_oeis_a357733.main := ⟨rec_side, gf⟩

end OMA.A357733proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357733.main := OMA.A357733proof.a357733
