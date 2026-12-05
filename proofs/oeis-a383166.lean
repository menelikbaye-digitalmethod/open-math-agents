import OMAStatements.S_oeis_a383166
import Mathlib
-- Problem oeis-a383166 (Bala: A383165 is eventually periodic modulo every m), shorter proof
-- Credit: @yongukpark
-- Proof: m divides the Stirling number [k,2] for k >= 2m+1, so modulo m only the columns k <= 2m of
-- 2^(n-k) S(n,k) matter; they form a state vector over ZMod m that moves by a fixed map, so it is
-- eventually periodic by pigeonhole.

namespace OMA383166Aux

theorem z (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 2 * m + 1 ≤ k) : (Nat.stirlingFirst k 2 : ZMod m) = 0 := by
  have f : ∀ j, m ≤ j → (j.factorial : ZMod m) = 0 :=
    fun j h => (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hm h)
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨r, hr⟩ : ∃ r, 2 * m = r + 1 := ⟨2 * m - 1, by omega⟩
    have : ((r + 1 : ℕ) : ZMod m) = 0 := by rw [← hr]; simp
    push_cast at this
    rw [hr, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_one_right]
    push_cast
    rw [this, f r (by omega)]
    ring
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_one_right]
    push_cast at ih ⊢
    rw [ih, f j (by omega)]
    ring

theorem z3 (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 3 * m + 1 ≤ k) : (Nat.stirlingFirst k 3 : ZMod m) = 0 := by
  have f : ∀ j, m ≤ j → (j.factorial : ZMod m) = 0 :=
    fun j h => (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hm h)
  induction k, hk using Nat.le_induction with
  | base =>
    have hz2 := z m hm (3 * m) (by omega)
    have h3 : ((3 * m : ℕ) : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 ⟨3, mul_comm _ _⟩
    rw [show 3 * m + 1 = (3 * m) + 1 from rfl, Nat.stirlingFirst_succ_succ]
    push_cast
    push_cast at h3
    rw [hz2, h3]
    ring
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.stirlingFirst_succ_succ]
    have hz2 := z m hm (j + 1) (by omega)
    push_cast at ih ⊢
    rw [ih, hz2]
    ring

variable (m : ℕ)

def V (n : ℕ) : Fin (3 * m + 1) → ZMod m := fun k => 2 ^ (n - k) * Nat.stirlingSecond n k

theorem V_succ (n : ℕ) : V m (n + 1) = fun k =>
    if k.val = 0 then 0 else 2 * k.val * V m n k + V m n ⟨k - 1, by omega⟩ := by
  funext ⟨k, hk⟩
  rcases k with _ | j
  · simp [V]
  simp only [V, Nat.stirlingSecond_succ_succ]
  rcases Nat.lt_or_ge n (j + 1) with h | h
  · simp [Nat.stirlingSecond_eq_zero_of_lt h, show n + 1 - (j + 1) = n - j by omega]
  · simp [show n + 1 - (j + 1) = n - (j + 1) + 1 by omega, show n - j = n - (j + 1) + 1 by omega,
      pow_succ]
    ring

end OMA383166Aux

open OMA383166Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a383166.main := by
  intro m hm
  have : NeZero m := ⟨by omega⟩
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (V m)
  wlog hl : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  have per : ∀ d, V m (i + d + (j - i)) = V m (i + d) := by
    intro d
    induction d with
    | zero => simp [show i + (j - i) = j by omega, h]
    | succ d ih => rw [← add_assoc, add_right_comm, V_succ, ih, V_succ]
  have am : ∀ n, 3 * m ≤ n → ((OMA.S_oeis_a383166.a n : ℤ) : ZMod m) =
      ∑ k : Fin (3 * m + 1), V m n k * (((-1) ^ (k.val + 3) * Nat.stirlingFirst k 3 : ℤ) : ZMod m) := by
    intro n hn
    unfold OMA.S_oeis_a383166.a
    push_cast
    rw [← Finset.sum_range_add_sum_Ico _ (show 3 * m + 1 ≤ n + 1 by omega), Finset.sum_eq_zero
      (s := Finset.Ico _ _) fun k hk => ?_, add_zero, ← Fin.sum_univ_eq_sum_range]
    · simp only [V]
    · rw [z3 m hm k (Finset.mem_Ico.1 hk).1, mul_zero, mul_zero]
  refine ⟨i + 3 * m, j - i, by omega, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [am _ (by omega), am _ (by omega), per, sub_self]
