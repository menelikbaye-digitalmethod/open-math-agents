import OMAStatements.S_oeis_a072893
import Mathlib

-- Disproof of conjecture (2): the terms start 1, 2, 6, 8, 9, so a 5 - a 4 = 1.
-- x is a term iff the pair orbit of (1, x) reaches the fixed pair (1, 1); the non-terms 3, 4, 5, 7
-- stay in a finite step-closed list of pairs avoiding (1, 1).

namespace OMA.P_oeis_a072893
open OMA.S_oeis_a072893 Filter

theorem mem (x : ℤ) (T : ℕ) (h : step^[T] (1, x) = (1, 1)) (hx : 1 ≤ x) : InSeq x :=
  ⟨hx, eventually_atTop.2 ⟨T + 1, fun k hk => by
    rw [show k = k - 1 + 1 by omega, show k - 1 = (k - 1 - T) + T by omega]
    change (step^[_ + T] _).1 = 1
    rw [Function.iterate_add_apply, h, Function.iterate_fixed (by decide : step (1, 1) = (1, 1))]⟩⟩

def L : List (ℤ × ℤ) := [3, 4, 5, 7].flatMap fun x => (List.range 20).map fun n => step^[n] (1, x)

theorem out (x : ℤ) (hx : (1, x) ∈ L) : ¬ InSeq x := by
  rintro ⟨-, hev⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have hL : ∀ p ∈ L, step p ∈ L := by decide +kernel
  have : ∀ n, step^[n] (1, x) ∈ L := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hL _ ih
  have h1 : (step^[K] (1, x)).1 = 1 := hK (K + 1) (by omega)
  have h2 : (step^[K + 1] (1, x)).1 = 1 := hK (K + 2) (by omega)
  rw [Function.iterate_succ_apply'] at h2
  have e : step^[K] (1, x) = (1, 1) := Prod.ext h1 (by unfold step at h2; split_ifs at h2 <;> exact h2)
  have := this K
  rw [e] at this
  revert this
  decide +kernel

end OMA.P_oeis_a072893

open OMA.S_oeis_a072893 OMA.P_oeis_a072893 Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072893.main) := by
  rintro ⟨-, h, -⟩
  have := h 4 (by norm_num)
  have o0 : ¬ InSeq 0 := fun h => by simpa using h.1
  have c : Nat.count (fun m : ℕ => InSeq m) 8 = 3 := by
    simp [Nat.count_succ, o0, mem 1 0 (by decide +kernel) (by norm_num), mem 2 5 (by decide +kernel) (by norm_num),
      out 3 (by decide), out 4 (by decide), out 5 (by decide), mem 6 11 (by decide +kernel) (by norm_num),
      out 7 (by decide)]
  have i8 : InSeq 8 := mem 8 10 (by decide +kernel) (by norm_num)
  have i9 : InSeq 9 := mem 9 29 (by decide +kernel) (by norm_num)
  have c9 : Nat.count (fun m : ℕ => InSeq m) 9 = 4 := by rw [Nat.count_succ, c]; simp [i8]
  have a4 : a 4 = 8 := by have := Nat.nth_count (p := fun m : ℕ => InSeq m) i8; rwa [c] at this
  have a5 : a 5 = 9 := by have := Nat.nth_count (p := fun m : ℕ => InSeq m) i9; rwa [c9] at this
  rw [a4, a5] at this
  revert this
  decide
