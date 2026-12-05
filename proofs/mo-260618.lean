import OMAStatements.S_mo_260618
import Mathlib

open OMA.S_mo_260618

theorem OMA.solution : type_of% @OMA.S_mo_260618.main := by
  classical
  intro A ⟨q, _, hd⟩ n
  let B := (n + 2) * q
  obtain ⟨N, hN, hD⟩ := hd (q * B ^ n + 1)
  let s : Finset (Fin N) := Finset.univ.filter fun j => (j.val : ℤ) + 1 ∈ A
  have hDs : N ≤ q * s.card := by simpa [initialCount, s] using hD
  have hc : B ^ n < s.card := Nat.lt_of_mul_lt_mul_left ((Nat.lt_of_succ_le hN).trans_le hDs)
  have hsz : Fintype.card (Fin n → Fin ((n + 2) * N)) < Fintype.card (Fin (n + 1) → s) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    calc ((n + 2) * N) ^ n ≤ (B * s.card) ^ n := Nat.pow_le_pow_left (by dsimp [B]; nlinarith) _
      _ < s.card ^ (n + 1) := by rw [mul_pow, pow_succ']; exact Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) _)
  let lab (x : Fin (n + 1) → s) (i : Fin n) : Fin ((n + 2) * N) :=
    ⟨(x i.succ).1.1 + (i.1 + 2) * (N - (x 0).1.1), by
      have := (x i.succ).1.2
      have : (i.1 + 2) * (N - (x 0).1.1) ≤ (n + 1) * N := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      linarith⟩
  obtain ⟨x, y, hl, hxy⟩ := Function.not_injective_iff.mp (Fintype.not_injective_of_card_lt lab hsz)
  have hL (i : Fin n) : (x i.succ).1.1 + (i.1 + 2) * (N - (x 0).1.1) =
      (y i.succ).1.1 + (i.1 + 2) * (N - (y 0).1.1) := congrArg (fun w => (w i).1) hl
  have h0 : (x 0).1.1 ≠ (y 0).1.1 := fun h => hxy <| funext <| Fin.cases (Subtype.ext (Fin.ext h)) fun i =>
    Subtype.ext <| Fin.ext (by simpa [h] using hL i)
  have hm (a : s) : (a.1.1 : ℤ) + 1 ∈ A := (Finset.mem_filter.mp a.2).2
  refine ⟨(x 0).1.1 - (y 0).1.1, sub_ne_zero.mpr (by exact_mod_cast h0), fun k hk hkn => ?_⟩
  rcases eq_or_ne k 1 with rfl | hk1
  · exact ⟨_, hm (x 0), _, hm (y 0), by ring⟩
  · let i : Fin n := ⟨k - 2, by omega⟩
    refine ⟨_, hm (x i.succ), _, hm (y i.succ), ?_⟩
    have hi := congrArg (Nat.cast : ℕ → ℤ) (hL i)
    push_cast [Nat.cast_sub (x 0).1.2.le, Nat.cast_sub (y 0).1.2.le] at hi
    rw [show (k : ℤ) = (i.1 : ℤ) + 2 by exact_mod_cast (show k = i.1 + 2 by dsimp [i]; omega)]
    linear_combination hi
