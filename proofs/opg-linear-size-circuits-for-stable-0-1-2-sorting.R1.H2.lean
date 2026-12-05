import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases

namespace OMA.StableSortSmall

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting

private def target (x : List (Fin 3)) : List Bool :=
  enc (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2)))

private def pushBit (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (p.1 ||| (b.toNat <<< p.2), p.2 + 1)

private theorem shifted_bit (b : Bool) (i k : ℕ) :
    (b.toNat <<< k).testBit i = (decide (i = k) && b) := by
  cases b
  · simp
  · rw [show true.toNat <<< k = 2 ^ k by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow]
    simp [eq_comm]

private theorem getD_snoc (xs : List Bool) (b : Bool) (i : ℕ) :
    (xs ++ [b]).getD i false = (xs.getD i false || (decide (i = xs.length) && b)) := by
  by_cases h : i < xs.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, Nat.ne_of_lt h]
  · have hge : xs.length ≤ i := Nat.le_of_not_lt h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hge, List.getElem?_eq_none_iff.mpr hge]
    have hzero : i - xs.length = 0 ↔ i = xs.length := by omega
    by_cases he : i - xs.length = 0
    · simp [hzero.mp he]
    · cases hh : i - xs.length with
      | zero => exact (he hh).elim
      | succ t => simp [hzero.not.mp he]

private def agrees (p : ℕ × ℕ) (xs : List Bool) : Prop :=
  p.2 = xs.length ∧ ∀ i, p.1.testBit i = xs.getD i false

private theorem agrees_push {p : ℕ × ℕ} {xs : List Bool} (h : agrees p xs) (b : Bool) :
    agrees (pushBit p b) (xs ++ [b]) := by
  refine ⟨by simp [pushBit, h.1], fun i => ?_⟩
  simp only [pushBit, Nat.testBit_or, shifted_bit, getD_snoc, h.1, h.2]

private theorem agrees_input (xs : List Bool) :
    agrees (xs.foldl pushBit (0, 0)) xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ => by simp⟩
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact agrees_push ih b

private def packedStep (p : ℕ × ℕ) (g : Op × ℕ × ℕ) : ℕ × ℕ :=
  let a := p.1.testBit g.2.1
  let b := p.1.testBit g.2.2
  pushBit p (match g.1 with | .and => a && b | .or => a || b | .not => !a)

private theorem agrees_run (gates : List (Op × ℕ × ℕ)) (xs : List Bool) (p : ℕ × ℕ)
    (h : agrees p xs) : agrees (gates.foldl packedStep p) (gates.foldl step xs) := by
  induction gates generalizing p xs with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    unfold packedStep step
    rw [h.2, h.2]
    exact agrees_push h _

private def packedEval (C : Circuit) (xs : List Bool) : List Bool :=
  let p := C.gates.foldl packedStep (xs.foldl pushBit (0, 0))
  C.outs.map p.1.testBit

private theorem packedEval_eq (C : Circuit) (xs : List Bool) : packedEval C xs = C.eval xs := by
  unfold packedEval Circuit.eval
  apply List.map_congr_left
  intro i _
  exact (agrees_run C.gates xs _ (agrees_input xs)).2 i


-- In the two-bit encoding, the high bit marks a 2 and the low bit marks a 1.
-- The insertion network sends 2s right, preserving the order of the other symbols.

private def circuit0 : Circuit := ⟨[
    ], []⟩

private theorem computes0 : ∀ x : Fin 0 → Fin 3,
    packedEval circuit0 (enc (List.ofFn x)) = target (List.ofFn x) := by
  decide +kernel

private def circuit1 : Circuit := ⟨[
    ], [0, 1]⟩

private theorem computes1 : ∀ x : Fin 1 → Fin 3,
    packedEval circuit1 (enc (List.ofFn x)) = target (List.ofFn x) := by
  decide +kernel

private def circuit2 : Circuit := ⟨[
    (Op.and, 0, 2), (Op.or, 0, 2), (Op.and, 0, 3), (Op.or, 1, 6),
    (Op.not, 0, 0), (Op.and, 3, 8)], [4, 7, 5, 9]⟩

private theorem computes2 : ∀ x : Fin 2 → Fin 3,
    packedEval circuit2 (enc (List.ofFn x)) = target (List.ofFn x) := by
  decide +kernel

private def circuit3 : Circuit := ⟨[
    (Op.and, 0, 2), (Op.or, 0, 2), (Op.and, 0, 3), (Op.or, 1, 8),
    (Op.not, 0, 0), (Op.and, 3, 10), (Op.and, 7, 4), (Op.or, 7, 4),
    (Op.and, 7, 5), (Op.or, 11, 14), (Op.not, 7, 0), (Op.and, 5, 16),
    (Op.and, 6, 12), (Op.or, 6, 12), (Op.and, 6, 15), (Op.or, 9, 20),
    (Op.not, 6, 0), (Op.and, 15, 22)], [18, 21, 19, 23, 13, 17]⟩

private theorem computes3 : ∀ x : Fin 3 → Fin 3,
    packedEval circuit3 (enc (List.ofFn x)) = target (List.ofFn x) := by
  decide +kernel

private def circuit4 : Circuit := ⟨[
    (Op.and, 0, 2), (Op.or, 0, 2), (Op.and, 0, 3), (Op.or, 1, 10),
    (Op.not, 0, 0), (Op.and, 3, 12), (Op.and, 9, 4), (Op.or, 9, 4),
    (Op.and, 9, 5), (Op.or, 13, 16), (Op.not, 9, 0), (Op.and, 5, 18),
    (Op.and, 8, 14), (Op.or, 8, 14), (Op.and, 8, 17), (Op.or, 11, 22),
    (Op.not, 8, 0), (Op.and, 17, 24), (Op.and, 15, 6), (Op.or, 15, 6),
    (Op.and, 15, 7), (Op.or, 19, 28), (Op.not, 15, 0), (Op.and, 7, 30),
    (Op.and, 21, 26), (Op.or, 21, 26), (Op.and, 21, 29), (Op.or, 25, 34),
    (Op.not, 21, 0), (Op.and, 29, 36), (Op.and, 20, 32), (Op.or, 20, 32),
    (Op.and, 20, 35), (Op.or, 23, 40), (Op.not, 20, 0), (Op.and, 35, 42)], [38, 41, 39, 43, 33, 37, 27, 31]⟩

private theorem computes4 : ∀ x : Fin 4 → Fin 3,
    packedEval circuit4 (enc (List.ofFn x)) = target (List.ofFn x) := by
  decide +kernel

private def circuit5 : Circuit := ⟨[
    (Op.and, 0, 2), (Op.or, 0, 2), (Op.and, 0, 3), (Op.or, 1, 12),
    (Op.not, 0, 0), (Op.and, 3, 14), (Op.and, 11, 4), (Op.or, 11, 4),
    (Op.and, 11, 5), (Op.or, 15, 18), (Op.not, 11, 0), (Op.and, 5, 20),
    (Op.and, 10, 16), (Op.or, 10, 16), (Op.and, 10, 19), (Op.or, 13, 24),
    (Op.not, 10, 0), (Op.and, 19, 26), (Op.and, 17, 6), (Op.or, 17, 6),
    (Op.and, 17, 7), (Op.or, 21, 30), (Op.not, 17, 0), (Op.and, 7, 32),
    (Op.and, 23, 28), (Op.or, 23, 28), (Op.and, 23, 31), (Op.or, 27, 36),
    (Op.not, 23, 0), (Op.and, 31, 38), (Op.and, 22, 34), (Op.or, 22, 34),
    (Op.and, 22, 37), (Op.or, 25, 42), (Op.not, 22, 0), (Op.and, 37, 44),
    (Op.and, 29, 8), (Op.or, 29, 8), (Op.and, 29, 9), (Op.or, 33, 48),
    (Op.not, 29, 0), (Op.and, 9, 50), (Op.and, 35, 46), (Op.or, 35, 46),
    (Op.and, 35, 49), (Op.or, 39, 54), (Op.not, 35, 0), (Op.and, 49, 56),
    (Op.and, 41, 52), (Op.or, 41, 52), (Op.and, 41, 55), (Op.or, 45, 60),
    (Op.not, 41, 0), (Op.and, 55, 62), (Op.and, 40, 58), (Op.or, 40, 58),
    (Op.and, 40, 61), (Op.or, 43, 66), (Op.not, 40, 0), (Op.and, 61, 68)], [64, 67, 65, 69, 59, 63, 53, 57, 47, 51]⟩

private theorem computes5 : ∀ x : Fin 5 → Fin 3,
    packedEval circuit5 (enc (List.ofFn x)) = target (List.ofFn x) := by
  decide +kernel

private def circuit6 : Circuit := ⟨[
    (Op.and, 0, 2), (Op.or, 0, 2), (Op.and, 0, 3), (Op.or, 1, 14),
    (Op.not, 0, 0), (Op.and, 3, 16), (Op.and, 13, 4), (Op.or, 13, 4),
    (Op.and, 13, 5), (Op.or, 17, 20), (Op.not, 13, 0), (Op.and, 5, 22),
    (Op.and, 12, 18), (Op.or, 12, 18), (Op.and, 12, 21), (Op.or, 15, 26),
    (Op.not, 12, 0), (Op.and, 21, 28), (Op.and, 19, 6), (Op.or, 19, 6),
    (Op.and, 19, 7), (Op.or, 23, 32), (Op.not, 19, 0), (Op.and, 7, 34),
    (Op.and, 25, 30), (Op.or, 25, 30), (Op.and, 25, 33), (Op.or, 29, 38),
    (Op.not, 25, 0), (Op.and, 33, 40), (Op.and, 24, 36), (Op.or, 24, 36),
    (Op.and, 24, 39), (Op.or, 27, 44), (Op.not, 24, 0), (Op.and, 39, 46),
    (Op.and, 31, 8), (Op.or, 31, 8), (Op.and, 31, 9), (Op.or, 35, 50),
    (Op.not, 31, 0), (Op.and, 9, 52), (Op.and, 37, 48), (Op.or, 37, 48),
    (Op.and, 37, 51), (Op.or, 41, 56), (Op.not, 37, 0), (Op.and, 51, 58),
    (Op.and, 43, 54), (Op.or, 43, 54), (Op.and, 43, 57), (Op.or, 47, 62),
    (Op.not, 43, 0), (Op.and, 57, 64), (Op.and, 42, 60), (Op.or, 42, 60),
    (Op.and, 42, 63), (Op.or, 45, 68), (Op.not, 42, 0), (Op.and, 63, 70),
    (Op.and, 49, 10), (Op.or, 49, 10), (Op.and, 49, 11), (Op.or, 53, 74),
    (Op.not, 49, 0), (Op.and, 11, 76), (Op.and, 55, 72), (Op.or, 55, 72),
    (Op.and, 55, 75), (Op.or, 59, 80), (Op.not, 55, 0), (Op.and, 75, 82),
    (Op.and, 61, 78), (Op.or, 61, 78), (Op.and, 61, 81), (Op.or, 65, 86),
    (Op.not, 61, 0), (Op.and, 81, 88), (Op.and, 67, 84), (Op.or, 67, 84),
    (Op.and, 67, 87), (Op.or, 71, 92), (Op.not, 67, 0), (Op.and, 87, 94),
    (Op.and, 66, 90), (Op.or, 66, 90), (Op.and, 66, 93), (Op.or, 69, 98),
    (Op.not, 66, 0), (Op.and, 93, 100)], [96, 99, 97, 101, 91, 95, 85, 89, 79, 83, 73, 77]⟩

private theorem computes6 : ∀ x : Fin 6 → Fin 3,
    packedEval circuit6 (enc (List.ofFn x)) = target (List.ofFn x) := by
  decide +kernel

private theorem certificates (n : ℕ) (hn : n ≤ 6) :
    ∃ C : Circuit, C.gates.length ≤ 15 * n + 15 ∧
      ∀ x : Fin n → Fin 3, C.eval (enc (List.ofFn x)) = target (List.ofFn x) := by
  interval_cases n
  · exact ⟨circuit0, by decide, fun x => (packedEval_eq _ _).symm.trans (computes0 x)⟩
  · exact ⟨circuit1, by decide, fun x => (packedEval_eq _ _).symm.trans (computes1 x)⟩
  · exact ⟨circuit2, by decide, fun x => (packedEval_eq _ _).symm.trans (computes2 x)⟩
  · exact ⟨circuit3, by decide, fun x => (packedEval_eq _ _).symm.trans (computes3 x)⟩
  · exact ⟨circuit4, by decide, fun x => (packedEval_eq _ _).symm.trans (computes4 x)⟩
  · exact ⟨circuit5, by decide, fun x => (packedEval_eq _ _).symm.trans (computes5 x)⟩
  · exact ⟨circuit6, by decide, fun x => (packedEval_eq _ _).symm.trans (computes6 x)⟩

end OMA.StableSortSmall

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting OMA.StableSortSmall in
theorem OMA.solution : OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1.H2 := by
  refine ⟨15, fun n hn => ?_⟩
  obtain ⟨C, hsize, hcompute⟩ := certificates n hn
  refine ⟨C, hsize, fun x hx => ?_⟩
  subst n
  simpa only [List.ofFn_get, target] using hcompute x.get
