import OMAStatements.S_oeis_a285515
import Mathlib

/-!
Conjugacy. With `dbl` doubling every letter, `phi (dbl u) = dbl (psi u)` letter by letter
(00 -> 1111 = dbl 11, 11 -> 00110011 = dbl 0101), and `phi [0] = dbl [1]`, so
`phiIter (k + 1) = dbl (psi^[k] [1])`. The transform undoes the doubling of a word over {0, 1}, so the
transform of `phiIter (2i + 2)` is `psi^[2i+1] [1]`. On the other side `psiIter (2i + 2)` is
`psi^[2i+1] [1, 1]`, which starts with `psi^[2i+1] [1]`, a word of at least `2^(2i+1)` letters.
-/

namespace OMA.P285515

open OMA.S_oeis_a285515

/-- Doubling every letter. -/
def dbl : List ℕ → List ℕ
  | [] => []
  | x :: t => x :: x :: dbl t

lemma phi_dbl (u : List ℕ) : phi (dbl u) = dbl (psi u) := by
  induction u with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | zero =>
      show phi (0 :: 0 :: dbl t) = dbl (1 :: 1 :: psi t)
      rw [show phi (0 :: 0 :: dbl t) = 1 :: 1 :: 1 :: 1 :: phi (dbl t) from rfl, ih]; rfl
    | succ n =>
      show phi ((n + 1) :: (n + 1) :: dbl t) = dbl (0 :: 1 :: 0 :: 1 :: psi t)
      rw [show phi ((n + 1) :: (n + 1) :: dbl t) =
        0 :: 0 :: 1 :: 1 :: 0 :: 0 :: 1 :: 1 :: phi (dbl t) from rfl, ih]; rfl

lemma psi_append (u v : List ℕ) : psi (u ++ v) = psi u ++ psi v := by
  induction u with
  | nil => rfl
  | cons x t ih => cases x <;> simp [psi, ih]

lemma psi_iter_append (k : ℕ) (u v : List ℕ) : psi^[k] (u ++ v) = psi^[k] u ++ psi^[k] v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, psi_append, ih]

lemma psi_letters (u : List ℕ) : ∀ x ∈ psi u, x = 0 ∨ x = 1 := by
  induction u with
  | nil => simp [psi]
  | cons y t ih =>
    cases y with
    | zero => intro x hx; simp only [psi, List.mem_cons] at hx; rcases hx with rfl | rfl | hx <;> simp_all
    | succ n =>
      intro x hx; simp only [psi, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx <;> simp_all

lemma psi_iter_letters (k : ℕ) : ∀ x ∈ psi^[k] [1], x = 0 ∨ x = 1 := by
  cases k with
  | zero => intro x hx; simp at hx; right; exact hx
  | succ k => rw [Function.iterate_succ_apply']; exact psi_letters _

lemma tr_dbl (u : List ℕ) (hu : ∀ x ∈ u, x = 0 ∨ x = 1) : tr (dbl u) = u := by
  induction u with
  | nil => rfl
  | cons x t ih =>
    have ht : ∀ y ∈ t, y = 0 ∨ y = 1 := fun y hy => hu y (by simp [hy])
    rcases hu x (by simp) with rfl | rfl
    · show tr (0 :: 0 :: dbl t) = 0 :: t
      rw [show tr (0 :: 0 :: dbl t) = 0 :: tr (dbl t) from rfl, ih ht]
    · show tr (1 :: 1 :: dbl t) = 1 :: t
      rw [show tr (1 :: 1 :: dbl t) = 1 :: tr (dbl t) from rfl, ih ht]

lemma phiIter_succ (k : ℕ) : phiIter (k + 1) = dbl (psi^[k] [1]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold phiIter at ih ⊢
    rw [Function.iterate_succ_apply', ih, phi_dbl, ← Function.iterate_succ_apply' psi]

lemma length_psi (u : List ℕ) : 2 * u.length ≤ (psi u).length := by
  induction u with
  | nil => simp [psi]
  | cons x t ih => cases x <;> simp [psi] <;> omega

lemma length_psi_iter (k : ℕ) : 2 ^ k ≤ (psi^[k] [1]).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := length_psi (psi^[k] [1])
    omega

end OMA.P285515

open OMA.S_oeis_a285515 OMA.P285515 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285515.main := by
  intro i hi
  unfold A285515 limPsi
  rw [show 2 * i + 2 = (2 * i + 1) + 1 by ring, phiIter_succ, tr_dbl _ (psi_iter_letters _)]
  have hpsi : psiIter (2 * i + 1 + 1) = psi^[2 * i + 1] [1] ++ psi^[2 * i + 1] [1] := by
    unfold psiIter
    rw [Function.iterate_succ_apply, show psi [0] = [1] ++ [1] from rfl, psi_iter_append]
  rw [hpsi]
  have hlen : i - 1 < (psi^[2 * i + 1] [1]).length := by
    have h1 := length_psi_iter (2 * i + 1)
    have h2 : 2 * i + 1 < 2 ^ (2 * i + 1) := Nat.lt_two_pow_self
    omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
