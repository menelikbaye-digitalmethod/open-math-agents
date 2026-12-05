import OMAStatements.S_oeis_a385590
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.S_oeis_a385590
open Finset

lemma fib_id (t : ℕ) :
    (Nat.fib t : ℤ) * Nat.fib (t + 2) - (Nat.fib (t + 1) : ℤ) ^ 2 = (t % 2 : ℕ) - ((t + 1) % 2 : ℕ) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hf : (Nat.fib (t + 2) : ℤ) = Nat.fib t + Nat.fib (t + 1) := by exact_mod_cast Nat.fib_add_two (n := t)
    rw [show (t + 2) % 2 = t % 2 by omega, Nat.fib_add_two (n := t + 1)]
    simp only [Nat.cast_add, hf] at ih ⊢; linarith only [ih]

lemma start_step (t : ℕ) : start (t + 1) = start t + Nat.fib (t + 1) * Nat.fib (t + 2) := by
  have hf : (Nat.fib (t + 2) : ℤ) = Nat.fib t + Nat.fib (t + 1) := by exact_mod_cast Nat.fib_add_two (n := t)
  have hz : (Nat.fib (t + 2) : ℤ) ^ 2 + ((t + 1) % 2 : ℕ) =
      (Nat.fib (t + 1) : ℤ) ^ 2 + (t % 2 : ℕ) + Nat.fib (t + 1) * Nat.fib (t + 2) := by
    have := fib_id t; simp only [hf] at this ⊢; linarith only [this]
  exact_mod_cast hz

lemma canonical (a b u v : ℕ) (hb : 0 < b) : ∃ r j, r < b ∧ a * u + b * v = a * r + b * j :=
  ⟨u % b, v + a * (u / b), Nat.mod_lt _ hb, by nlinarith only [congrArg (a * ·) (Nat.mod_add_div u b)]⟩

lemma canonical_unique {a b r s j k : ℕ} (hc : a.Coprime b) (hr : r < b) (hs : s < b)
    (h : a * r + b * j = a * s + b * k) : r = s ∧ j = k := by
  have hm : a * r ≡ a * s [MOD b] := by simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % b) h
  have hrs : r = s := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using hm.cancel_left_of_coprime hc.symm
  subst s; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel h)⟩

def Tail (t v : ℕ) : Prop := ∃ u w, v = start t + Nat.fib t * u + Nat.fib (t + 1) * w

lemma tail_next (t v : ℕ) : Tail (t + 1) v ↔ ∃ r j, r < Nat.fib (t + 1) ∧ v = entry t r (width t r + j) := by
  have hb : 0 < Nat.fib (t + 1) := Nat.fib_pos.mpr (by omega)
  constructor
  · rintro ⟨u, w, he⟩
    obtain ⟨r, j, hr, hj⟩ := canonical (Nat.fib (t + 2)) (Nat.fib (t + 1)) w u hb
    refine ⟨r, j, hr, ?_⟩; unfold entry width; rw [he, start_step]
    change start t + Nat.fib (t + 1) * Nat.fib (t + 2) + Nat.fib (t + 1) * u + Nat.fib (t + 2) * w = _
    rw [Nat.fib_add_two (n := t)] at hj ⊢; nlinarith only [hj]
  · rintro ⟨r, j, _, he⟩; refine ⟨j, r, ?_⟩; rw [he, start_step]; unfold entry width
    change _ = start t + Nat.fib (t + 1) * Nat.fib (t + 2) + Nat.fib (t + 1) * j + Nat.fib (t + 2) * r
    rw [Nat.fib_add_two (n := t)]; ring

lemma tail_anti {i j v : ℕ} (h : i ≤ j) (hj : Tail j v) : Tail i v := by
  induction h with
  | refl => exact hj
  | step _ ih => obtain ⟨r, k, _, he⟩ := (tail_next _ _).1 hj; exact ih ⟨r, width _ r + k, he⟩

lemma cell_not_next (x : Cell) : ¬ Tail (x.block + 1) (value x) := by
  intro h; obtain ⟨r, j, hr, he⟩ := (tail_next _ _).1 h; unfold value entry at he
  obtain ⟨hh, hj⟩ := canonical_unique (Nat.fib_coprime_fib_succ x.block) x.row.isLt hr
    (Nat.add_left_cancel (n := start x.block) (by simpa [Nat.add_assoc] using he))
  have := x.column.isLt; rw [← hh] at hj; omega

lemma covers (v : ℕ) (hv : 0 < v) : ∃ x : Cell, value x = v := by
  have h0 : Tail 0 v := ⟨0, v - 1, by simp [start]; omega⟩
  have hend : ¬ Tail (v + 5) v := by
    rintro ⟨u, w, he⟩
    have b := Nat.le_fib_self (n := v + 5 + 1) (by omega)
    have b' : Nat.fib (v + 5 + 1) ≤ (Nat.fib (v + 5 + 1)) ^ 2 := Nat.le_self_pow (by decide) _
    unfold start at he; omega
  suffices ∀ t, ¬ Tail t v → ∃ x : Cell, value x = v from this _ hend
  intro t; induction t with
  | zero => exact fun h => (h h0).elim
  | succ t ih =>
    intro hn; by_cases ha : Tail t v
    · obtain ⟨u, w, he⟩ := ha
      obtain ⟨r, j, hr, hj⟩ := canonical (Nat.fib t) (Nat.fib (t + 1)) u w (Nat.fib_pos.mpr (by omega))
      have hentry : v = entry t r j := by unfold entry; rw [he]; omega
      have hb : j < width t r := by
        by_contra! hg; exact hn ((tail_next t v).2 ⟨r, j - width t r, hr, by simpa [Nat.add_sub_of_le hg] using hentry⟩)
      exact ⟨⟨t, ⟨r, hr⟩, ⟨j, hb⟩⟩, hentry.symm⟩
    · exact ih ha

lemma value_injective : Function.Injective value := by
  intro x y he
  have hxy : x.block = y.block := le_antisymm
    (by by_contra! h; exact cell_not_next y (tail_anti h (he ▸ ⟨x.row, x.column, rfl⟩)))
    (by by_contra! h; exact cell_not_next x (tail_anti h (he.symm ▸ ⟨y.row, y.column, rfl⟩)))
  obtain ⟨t, r, j⟩ := x; obtain ⟨u, s, k⟩ := y; change t = u at hxy; subst u
  unfold value entry at he; simp only at he; rw [Nat.add_assoc, Nat.add_assoc] at he
  obtain ⟨hrs, hjk⟩ := canonical_unique (Nat.fib_coprime_fib_succ t) r.isLt s.isLt (Nat.add_left_cancel he)
  cases Fin.ext hrs; cases Fin.ext hjk; rfl

lemma affine_alt (m : ℕ) (hm : 0 < m) (A B : ℤ) :
    (∑ j ∈ range (m + 2), (-1 : ℤ) ^ (j + 1) * ((m + 1).choose j : ℤ) * (A + B * j)) = 0 := by
  have hw : (∑ j ∈ range (m + 2), (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (j : ℤ)) = 0 := by
    rw [sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
    calc _ = ∑ j ∈ range (m + 1), -((m + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ j * (m.choose j : ℤ)) := by
          refine sum_congr rfl fun j _ => ?_
          have h := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m j)
          push_cast at h ⊢; rw [pow_succ]; linear_combination -((-1 : ℤ) ^ j) * h.symm
      _ = 0 := by rw [← mul_sum, Int.alternating_sum_range_choose_of_ne (by omega : m ≠ 0), mul_zero]
  calc _ = ∑ j ∈ range (m + 2), ((-A) * ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)) +
        (-B) * ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (j : ℤ))) := sum_congr rfl fun j _ => by rw [pow_succ]; ring
    _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw, Int.alternating_sum_range_choose_of_ne (by omega : m + 1 ≠ 0)]; ring

lemma row_identity (t r : ℕ) (hr : r < Nat.fib (t + 1)) :
    rowSum t r = if width t r < 3 then (-1 : ℤ) ^ (width t r) else 0 := by
  match t with
  | 0 =>
    have h : r = 0 := by simpa using hr
    subst r; decide
  | 1 =>
    have h : r = 0 := by simpa using hr
    subst r; decide
  | t + 2 =>
    have h3 : 3 ≤ width (t + 2) r := by
      have hf := Nat.fib_mono (by omega : 4 ≤ t + 2 + 2)
      change 3 ≤ Nat.fib (t + 2 + 2) at hf
      unfold width; omega
    rw [if_neg (by omega)]
    let m := width (t + 2) r - 2
    have hm : 0 < m := by dsimp [m]; omega
    unfold rowSum; rw [show width (t + 2) r = m + 2 by dsimp [m]; omega, show m + 2 - 1 = m + 1 by omega]
    convert affine_alt m hm ((start (t + 2) : ℤ) + (Nat.fib (t + 2) : ℤ) * r) (Nat.fib (t + 3) : ℤ) using 1
    exact sum_congr rfl fun j _ => by unfold entry; push_cast; ring

end OMA.S_oeis_a385590

open OMA.S_oeis_a385590 in
theorem OMA.solution : type_of% @OMA.S_oeis_a385590.main :=
  ⟨⟨fun x => by have := Nat.fib_pos.mpr (by omega : 0 < x.block + 1); unfold value entry start; positivity,
    fun v hv => let ⟨x, hx⟩ := covers v hv; ⟨x, hx, fun _ hy => value_injective (hy.trans hx.symm)⟩⟩,
   row_identity⟩
