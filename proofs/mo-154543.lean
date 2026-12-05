import OMAStatements.S_mo_154543
import Mathlib

open OMA.S_mo_154543

theorem OMA.solution : type_of% @OMA.S_mo_154543.main := by
  classical
  intro I inst e dual N A d hinv hlu hru hL hR hdual hsnake hpent hde hpos hdd hmul x
  have snake' (a b r t : I) (hb : b = dual a) (hr : r = e) (ht : t = a)
      (i : Fin (N a b r)) (j : Fin (N r a t)) : (A a b a t ⟨r, i, j⟩).1 = e := by
    subst b
    subst r
    subst t
    exact hsnake a i j
  let y := dual x
  have hy : dual y = x := hinv x
  have hsupp (s : I) (k : Fin (N x y s)) : s = e := by
    let i : Fin (N x y e) := ⟨0, by rw [hdual x]; decide⟩
    let j : Fin (N e x x) := ⟨0, by rw [hlu x]; decide⟩
    let U := A x y x x ⟨e, i, j⟩
    have hu : U.1 = e := hsnake x i j
    let V := A x U.1 y s ⟨x, U.2.2, k⟩
    have hv : V.1 = y := by
      apply hL y
      have h := Nat.zero_lt_of_lt V.2.1.isLt
      exact (congrArg (fun r => 0 < N r y V.1) hu).mp h
    have hw : (A y x y V.1 ⟨U.1, U.2.1, V.2.1⟩).1 = e :=
      snake' y x U.1 V.1 hy.symm hu hv U.2.1 V.2.1
    let T := A e x y s ⟨x, j, k⟩
    have ht : T.1 = s := (hL T.1 s (Nat.zero_lt_of_lt T.2.2.isLt)).symm
    have h := congrArg Sigma.fst (hpent x y x y s e x i j k)
    change T.1 = (A y x y V.1 ⟨U.1, U.2.1, V.2.1⟩).1 at h
    exact ht.symm.trans (h.trans hw)
  have hz (s : I) (h : s ≠ e) : N x y s = 0 := by
    by_contra hn
    exact h (hsupp s ⟨0, Nat.pos_of_ne_zero hn⟩)
  have hm := hmul x y
  rw [Finset.sum_eq_single e] at hm
  · rw [show N x y e = 1 from hdual x, Nat.cast_one, one_mul, hde, show d y = d x from hdd x] at hm
    nlinarith [hpos x]
  · intro s _ hs
    rw [hz s hs, Nat.cast_zero, zero_mul]
  · simp
