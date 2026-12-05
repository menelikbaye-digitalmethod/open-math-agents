import OMAStatements.S_oeis_a289077
import Mathlib

/-!
Proof of the length formula for the binary replacement word of A289077.

The rewrite cuts in front of each of the blocks 1, 101, 1001, 10001, 100101, 10000101,
100001001 (numbered 0 to 6) when the next letter is 1, and maps them to the block lists
0, 2, 3 0, 5, 3 1 0, 6 1 0, 6 4 (the block system of the merged proof of A289076).
The finite words end with a tail 10, 100, 1000 or 1000010 (numbered 7 to 10), with
10 -> 100 -> 1000 -> 1000010 -> (block 6) 10. With the head 0010100100011001001,
`word (k + 6) = head ++ flat (E k)` where `E 0 = 0 3 4 0 5 3 7` and
`E (k + 1) = 0 3 4 ++ tau (E k)`.

`F m i` is the length of the m-th image of letter i, so the length of `flat (E k)` is a
linear form in `F 0 i`, and `Ls (E (k + 1)) m = Ls [0, 3, 4] m + Ls (E k) (m + 1)`.
Four linear relations among the `F m i` hold for every m (they hold at m = 0 and are
preserved by one substitution step); together with the letter counts of `E 0` to `E 7`
they give the order-7 recurrence of `reference` for all lengths from `word 6` on.
-/

namespace OMA.Helpers

open OMA.S_oeis_a289077

def tok : ℕ → List Bool
  | 0 => [true]
  | 1 => [true, false, true]
  | 2 => [true, false, false, true]
  | 3 => [true, false, false, false, true]
  | 4 => [true, false, false, true, false, true]
  | 5 => [true, false, false, false, false, true, false, true]
  | 6 => [true, false, false, false, false, true, false, false, true]
  | 7 => [true, false]
  | 8 => [true, false, false]
  | 9 => [true, false, false, false]
  | _ => [true, false, false, false, false, true, false]

def tauT : ℕ → List ℕ
  | 0 => [0]
  | 1 => [2]
  | 2 => [3, 0]
  | 3 => [5]
  | 4 => [3, 1, 0]
  | 5 => [6, 1, 0]
  | 6 => [6, 4]
  | 7 => [8]
  | 8 => [9]
  | 9 => [10]
  | _ => [6, 7]

def tau (s : List ℕ) : List ℕ := s.flatMap tauT

def flat (s : List ℕ) : List Bool := s.flatMap tok

def Valid (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 6

def head : List Bool := [false, false, true, false, true, false, false, true, false, false, false,
  true, true, false, false, true, false, false, true]

def E : ℕ → List ℕ
  | 0 => [0, 3, 4, 0, 5, 3, 7]
  | k + 1 => [0, 3, 4] ++ tau (E k)

def F : ℕ → ℕ → ℤ
  | 0, i => (tok i).length
  | k + 1, i => ((tauT i).map (fun j => F k j)).sum

def Ls (s : List ℕ) (m : ℕ) : ℤ := (s.map (fun i => F m i)).sum

theorem Ls_append (s t : List ℕ) (m : ℕ) : Ls (s ++ t) m = Ls s m + Ls t m := by
  simp [Ls]

theorem Ls_tau (s : List ℕ) (m : ℕ) : Ls (tau s) m = Ls s (m + 1) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [show tau (a :: s) = tauT a ++ tau s by simp [tau], Ls_append, ih]
    simp [Ls, F]

theorem len_flat (s : List ℕ) : ((flat s).length : ℤ) = Ls s 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [flat, List.flatMap_cons, List.length_append, Nat.cast_add] at ih ⊢
    rw [ih]
    simp [Ls, F]

theorem Ls_E_succ (k m : ℕ) : Ls (E (k + 1)) m = Ls [0, 3, 4] m + Ls (E k) (m + 1) := by
  rw [E, Ls_append, Ls_tau]

theorem inv (m : ℕ) : F m 1 - F m 3 - F m 4 + F m 5 = 0 ∧ F m 1 + F m 2 - 2 * F m 3 - F m 4 + F m 6 = 0 ∧
    F m 1 - F m 3 - F m 7 + F m 9 = 0 ∧ F m 1 + F m 2 - F m 3 - F m 4 - F m 8 + F m 10 = 0 := by
  induction m with
  | zero => simp [F, tok]
  | succ m ih =>
    simp only [F, tauT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Ls_count (s : List ℕ) (hs : ∀ x ∈ s, x ≤ 10) (m : ℕ) :
    Ls s m = ((s.count 0 : ℕ) : ℤ) * F m 0 + ((s.count 1 : ℕ) : ℤ) * F m 1 + ((s.count 2 : ℕ) : ℤ) * F m 2 + ((s.count 3 : ℕ) : ℤ) * F m 3 + ((s.count 4 : ℕ) : ℤ) * F m 4 + ((s.count 5 : ℕ) : ℤ) * F m 5 + ((s.count 6 : ℕ) : ℤ) * F m 6 + ((s.count 7 : ℕ) : ℤ) * F m 7 + ((s.count 8 : ℕ) : ℤ) * F m 8 + ((s.count 9 : ℕ) : ℤ) * F m 9 + ((s.count 10 : ℕ) : ℤ) * F m 10 := by
  induction s with
  | nil => simp [Ls]
  | cons a s ih =>
    have ha : a ≤ 10 := hs a (by simp)
    rw [show Ls (a :: s) m = F m a + Ls s m by simp [Ls], ih (fun x hx => hs x (by simp [hx]))]
    interval_cases a <;> simp <;> ring

theorem base (m : ℕ) : -Ls (E 0) m + 2 * Ls (E 1) m - Ls (E 2) m - 2 * Ls (E 3) m + 4 * Ls (E 4) m
    - Ls (E 5) m - 2 * Ls (E 6) m + Ls (E 7) m = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := inv m
  rw [Ls_count (E 0) (by decide +kernel) m]
  rw [Ls_count (E 1) (by decide +kernel) m]
  rw [Ls_count (E 2) (by decide +kernel) m]
  rw [Ls_count (E 3) (by decide +kernel) m]
  rw [Ls_count (E 4) (by decide +kernel) m]
  rw [Ls_count (E 5) (by decide +kernel) m]
  rw [Ls_count (E 6) (by decide +kernel) m]
  rw [Ls_count (E 7) (by decide +kernel) m]
  have t0 : -((E 0).count 0 : ℤ) + 2 * ((E 1).count 0 : ℤ) - ((E 2).count 0 : ℤ) - 2 * ((E 3).count 0 : ℤ) + 4 * ((E 4).count 0 : ℤ) - ((E 5).count 0 : ℤ) - 2 * ((E 6).count 0 : ℤ) + ((E 7).count 0 : ℤ) = 0 := by decide +kernel
  have t1 : -((E 0).count 1 : ℤ) + 2 * ((E 1).count 1 : ℤ) - ((E 2).count 1 : ℤ) - 2 * ((E 3).count 1 : ℤ) + 4 * ((E 4).count 1 : ℤ) - ((E 5).count 1 : ℤ) - 2 * ((E 6).count 1 : ℤ) + ((E 7).count 1 : ℤ) = -3 := by decide +kernel
  have t2 : -((E 0).count 2 : ℤ) + 2 * ((E 1).count 2 : ℤ) - ((E 2).count 2 : ℤ) - 2 * ((E 3).count 2 : ℤ) + 4 * ((E 4).count 2 : ℤ) - ((E 5).count 2 : ℤ) - 2 * ((E 6).count 2 : ℤ) + ((E 7).count 2 : ℤ) = -3 := by decide +kernel
  have t3 : -((E 0).count 3 : ℤ) + 2 * ((E 1).count 3 : ℤ) - ((E 2).count 3 : ℤ) - 2 * ((E 3).count 3 : ℤ) + 4 * ((E 4).count 3 : ℤ) - ((E 5).count 3 : ℤ) - 2 * ((E 6).count 3 : ℤ) + ((E 7).count 3 : ℤ) = 5 := by decide +kernel
  have t4 : -((E 0).count 4 : ℤ) + 2 * ((E 1).count 4 : ℤ) - ((E 2).count 4 : ℤ) - 2 * ((E 3).count 4 : ℤ) + 4 * ((E 4).count 4 : ℤ) - ((E 5).count 4 : ℤ) - 2 * ((E 6).count 4 : ℤ) + ((E 7).count 4 : ℤ) = 0 := by decide +kernel
  have t5 : -((E 0).count 5 : ℤ) + 2 * ((E 1).count 5 : ℤ) - ((E 2).count 5 : ℤ) - 2 * ((E 3).count 5 : ℤ) + 4 * ((E 4).count 5 : ℤ) - ((E 5).count 5 : ℤ) - 2 * ((E 6).count 5 : ℤ) + ((E 7).count 5 : ℤ) = 3 := by decide +kernel
  have t6 : -((E 0).count 6 : ℤ) + 2 * ((E 1).count 6 : ℤ) - ((E 2).count 6 : ℤ) - 2 * ((E 3).count 6 : ℤ) + 4 * ((E 4).count 6 : ℤ) - ((E 5).count 6 : ℤ) - 2 * ((E 6).count 6 : ℤ) + ((E 7).count 6 : ℤ) = -2 := by decide +kernel
  have t7 : -((E 0).count 7 : ℤ) + 2 * ((E 1).count 7 : ℤ) - ((E 2).count 7 : ℤ) - 2 * ((E 3).count 7 : ℤ) + 4 * ((E 4).count 7 : ℤ) - ((E 5).count 7 : ℤ) - 2 * ((E 6).count 7 : ℤ) + ((E 7).count 7 : ℤ) = 3 := by decide +kernel
  have t8 : -((E 0).count 8 : ℤ) + 2 * ((E 1).count 8 : ℤ) - ((E 2).count 8 : ℤ) - 2 * ((E 3).count 8 : ℤ) + 4 * ((E 4).count 8 : ℤ) - ((E 5).count 8 : ℤ) - 2 * ((E 6).count 8 : ℤ) + ((E 7).count 8 : ℤ) = 1 := by decide +kernel
  have t9 : -((E 0).count 9 : ℤ) + 2 * ((E 1).count 9 : ℤ) - ((E 2).count 9 : ℤ) - 2 * ((E 3).count 9 : ℤ) + 4 * ((E 4).count 9 : ℤ) - ((E 5).count 9 : ℤ) - 2 * ((E 6).count 9 : ℤ) + ((E 7).count 9 : ℤ) = -3 := by decide +kernel
  have t10 : -((E 0).count 10 : ℤ) + 2 * ((E 1).count 10 : ℤ) - ((E 2).count 10 : ℤ) - 2 * ((E 3).count 10 : ℤ) + 4 * ((E 4).count 10 : ℤ) - ((E 5).count 10 : ℤ) - 2 * ((E 6).count 10 : ℤ) + ((E 7).count 10 : ℤ) = -1 := by decide +kernel
  linear_combination F m 0 * t0 + F m 1 * t1 + F m 2 * t2 + F m 3 * t3 + F m 4 * t4 + F m 5 * t5 + F m 6 * t6 + F m 7 * t7 + F m 8 * t8 + F m 9 * t9 + F m 10 * t10 + 3 * h1 - 2 * h2 - 3 * h3 - h4

theorem tok_cut (k : ℕ) (hk : k ≤ 6) (w : List Bool) :
    rewrite (tok k ++ true :: w) = flat (tauT k) ++ rewrite (true :: w) := by
  interval_cases k <;> simp [tok, tauT, flat, rewrite]

theorem tail_rw (t : ℕ) (h1 : 7 ≤ t) (h2 : t ≤ 10) : rewrite (tok t) = flat (tauT t) := by
  interval_cases t <;> simp [tok, tauT, flat, rewrite]

theorem head_cut (w : List Bool) :
    rewrite (head ++ true :: w) = head ++ flat [0, 3, 4] ++ rewrite (true :: w) := by
  simp [head, rewrite, flat, tok]

theorem word5 : word 5 = head ++ [true, true, false, false, false, true, true, false, false,
    true, false] := by
  simp [word, rewrite, head]

theorem word6 : word (0 + 6) = head ++ flat (E 0) := by
  rw [show 0 + 6 = 5 + 1 from rfl, word, word5]
  simp [rewrite, head, flat, tok, E]

theorem tok_head (k : ℕ) : ∃ r, tok k = true :: r := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> exact ⟨_, rfl⟩

theorem flat_cons (k : ℕ) (B : List ℕ) : flat (k :: B) = tok k ++ flat B := by
  simp [flat]

theorem flat_append (B C : List ℕ) : flat (B ++ C) = flat B ++ flat C := by
  simp [flat]

theorem tau_append (B C : List ℕ) : tau (B ++ C) = tau B ++ tau C := by
  simp [tau]

theorem flat_cons_true (B : List ℕ) (w : List Bool) : ∃ r, flat B ++ true :: w = true :: r := by
  cases B with
  | nil => exact ⟨w, rfl⟩
  | cons k B =>
    obtain ⟨r, hr⟩ := tok_head k
    exact ⟨r ++ flat B ++ true :: w, by rw [flat_cons, hr]; simp⟩

theorem step_flat (B : List ℕ) (hB : Valid B) (w : List Bool) :
    rewrite (flat B ++ true :: w) = flat (tau B) ++ rewrite (true :: w) := by
  induction B with
  | nil => rfl
  | cons k B ih =>
    have hk : k ≤ 6 := hB k (by simp)
    have hB' : Valid B := fun x hx => hB x (by simp [hx])
    obtain ⟨r, hr⟩ := flat_cons_true B w
    rw [flat_cons, List.append_assoc, hr, tok_cut k hk, ← hr, ih hB',
      show tau (k :: B) = tauT k ++ tau B by simp [tau], flat_append, List.append_assoc]

theorem tau_valid (B : List ℕ) (hB : Valid B) : Valid (tau B) := by
  intro x hx
  simp only [tau, List.mem_flatMap] at hx
  obtain ⟨k, hk, hx⟩ := hx
  have := hB k hk
  interval_cases k <;> simp [tauT] at hx <;> omega

theorem E_form (k : ℕ) : ∃ B t, E k = B ++ [t] ∧ Valid B ∧ 7 ≤ t ∧ t ≤ 10 := by
  induction k with
  | zero => exact ⟨[0, 3, 4, 0, 5, 3], 7, rfl, by intro x hx; simp at hx; omega, le_rfl,
      by norm_num⟩
  | succ k ih =>
    obtain ⟨B, t, hE, hB, h1, h2⟩ := ih
    have hv : Valid ([0, 3, 4] ++ tau B) := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · simp at h; omega
      · exact tau_valid B hB x h
    have e : E (k + 1) = [0, 3, 4] ++ tau B ++ tauT t := by
      rw [E, hE, tau_append, List.append_assoc]
      simp [tau]
    interval_cases t
    · exact ⟨_, 8, e, hv, by norm_num, by norm_num⟩
    · exact ⟨_, 9, e, hv, by norm_num, by norm_num⟩
    · exact ⟨_, 10, e, hv, by norm_num, by norm_num⟩
    · refine ⟨[0, 3, 4] ++ tau B ++ [6], 7, by rw [e]; simp [tauT], ?_, le_rfl, by norm_num⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hv x h
      · simp at h; omega

theorem word_E (k : ℕ) : word (k + 6) = head ++ flat (E k) := by
  induction k with
  | zero => exact word6
  | succ k ih =>
    obtain ⟨B, t, hE, hB, h1, h2⟩ := E_form k
    obtain ⟨r, hr⟩ := tok_head t
    obtain ⟨r', hr'⟩ := flat_cons_true B r
    rw [show k + 1 + 6 = (k + 6) + 1 by ring]
    show rewrite (word (k + 6)) = _
    rw [ih, hE, flat_append, show flat [t] = tok t by simp [flat], hr, hr', head_cut, ← hr',
      step_flat B hB r, ← hr, tail_rw t h1 h2, E, hE, tau_append, flat_append, flat_append]
    simp [tau]

theorem len_word (k : ℕ) : ((word (k + 6)).length : ℤ) = 19 + Ls (E k) 0 := by
  rw [word_E, List.length_append, Nat.cast_add, len_flat]
  rfl

theorem rec (k : ℕ) : ∀ m, -Ls (E k) m + 2 * Ls (E (k + 1)) m - Ls (E (k + 2)) m
    - 2 * Ls (E (k + 3)) m + 4 * Ls (E (k + 4)) m - Ls (E (k + 5)) m - 2 * Ls (E (k + 6)) m
    + Ls (E (k + 7)) m = 0 := by
  induction k with
  | zero => intro m; simpa using base m
  | succ k ih =>
    intro m
    have e : ∀ j, Ls (E (k + 1 + j)) m = Ls [0, 3, 4] m + Ls (E (k + j)) (m + 1) := fun j => by
      rw [show k + 1 + j = (k + j) + 1 by ring]
      exact Ls_E_succ _ _
    rw [Ls_E_succ k m, e 1, e 2, e 3, e 4, e 5, e 6, e 7]
    linarith [ih (m + 1)]

theorem len (n : ℕ) : ((word n).length : ℤ) = reference n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => simp [word, rewrite, reference]
    | 2, _ => simp [word, rewrite, reference]
    | 3, _ => simp [word, rewrite, reference]
    | 4, _ => simp [word, rewrite, reference]
    | 5, _ => rw [word5]; rfl
    | 6, _ => rw [show (6 : ℕ) = 0 + 6 from rfl, word_E]; decide +kernel
    | 7, _ => rw [show (7 : ℕ) = 1 + 6 from rfl, word_E]; decide +kernel
    | 8, _ => rw [show (8 : ℕ) = 2 + 6 from rfl, word_E]; decide +kernel
    | 9, _ => rw [show (9 : ℕ) = 3 + 6 from rfl, word_E]; decide +kernel
    | 10, _ => rw [show (10 : ℕ) = 4 + 6 from rfl, word_E]; decide +kernel
    | 11, _ => rw [show (11 : ℕ) = 5 + 6 from rfl, word_E]; decide +kernel
    | 12, _ => rw [show (12 : ℕ) = 6 + 6 from rfl, word_E]; decide +kernel
    | k + 13, ih =>
      have h12 := ih (k + 12) (by omega)
      have h11 := ih (k + 11) (by omega)
      have h10 := ih (k + 10) (by omega)
      have h9 := ih (k + 9) (by omega)
      have h8 := ih (k + 8) (by omega)
      have h7 := ih (k + 7) (by omega)
      have h6 := ih (k + 6) (by omega)
      have l13 : ((word (k + 13)).length : ℤ) = 19 + Ls (E (k + 7)) 0 := len_word (k + 7)
      have l12 : ((word (k + 12)).length : ℤ) = 19 + Ls (E (k + 6)) 0 := len_word (k + 6)
      have l11 : ((word (k + 11)).length : ℤ) = 19 + Ls (E (k + 5)) 0 := len_word (k + 5)
      have l10 : ((word (k + 10)).length : ℤ) = 19 + Ls (E (k + 4)) 0 := len_word (k + 4)
      have l9 : ((word (k + 9)).length : ℤ) = 19 + Ls (E (k + 3)) 0 := len_word (k + 3)
      have l8 : ((word (k + 8)).length : ℤ) = 19 + Ls (E (k + 2)) 0 := len_word (k + 2)
      have l7 : ((word (k + 7)).length : ℤ) = 19 + Ls (E (k + 1)) 0 := len_word (k + 1)
      have l6 : ((word (k + 6)).length : ℤ) = 19 + Ls (E k) 0 := len_word k
      have hr : reference (k + 13) = 2 * reference (k + 12) + reference (k + 11)
          - 4 * reference (k + 10) + 2 * reference (k + 9) + reference (k + 8)
          - 2 * reference (k + 7) + reference (k + 6) := by
        show reference (k + 3 + 10) = _
        rw [reference]
      have := rec k 0
      linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a289077.main := OMA.Helpers.len
