import OMAStatements.S_oeis_a307744
import Mathlib

namespace OMA.S_oeis_a307744

theorem Arel (x : ℕ) : A094373 (x + (if x = 0 then 0 else 1)) + 1 = 2 * A094373 x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [A094373]
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp only [A094373]
    have h1 : (2 ^ (y + 1 + 1) - 0 ^ (y + 1 + 1)) / 2 = 2 ^ (y + 1) := by
      simp [pow_succ]
    have h2 : (2 ^ (y + 1) - 0 ^ (y + 1)) / 2 = 2 ^ y := by
      simp [pow_succ]
    simp only [Nat.succ_ne_zero, if_false, h1, h2]
    rw [pow_succ]; omega

noncomputable def SS (g : ℤ → ℕ) (M : ℕ) : ℕ := ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g n

theorem SS_succ (g : ℤ → ℕ) (M : ℕ) : SS g (M + 1) = SS g M + g (-(M : ℤ) - 1) + g (M : ℤ) := by
  unfold SS
  have : Finset.Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
      insert (-(M : ℤ) - 1) (insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ))) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
  rw [this, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  ring

theorem key (a : ℤ → ℕ)
    (h1 : a 1 = 0)
    (h3 : ∀ m : ℤ, 0 ≤ m → a (3 * m) = 1)
    (hl : ∀ m : ℤ, 1 ≤ m → a (3 * m - 1) = a (m - 1) + (if a (m - 1) = 0 then 0 else 1))
    (hr : ∀ m : ℤ, 1 ≤ m → a (3 * m + 1) = a (m + 1) + (if a (m + 1) = 0 then 0 else 1))
    (hneg : ∀ n : ℤ, a (-n) = a n) (m : ℕ) :
    SS (fun n => A094373 (a n)) (3 * m) = 4 * SS (fun n => A094373 (a n)) m := by
  set g : ℤ → ℕ := fun n => A094373 (a n) with hg
  induction m with
  | zero => simp [SS]
  | succ m ih =>
    have e3 : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
    rw [e3, SS_succ, SS_succ, SS_succ, SS_succ g m]
    -- values
    have gA : g ((3 * m + 2 : ℕ) : ℤ) + 1 = 2 * g (m : ℤ) := by
      have := hl ((m : ℤ) + 1) (by omega)
      rw [show 3 * ((m : ℤ) + 1) - 1 = ((3 * m + 2 : ℕ) : ℤ) by push_cast; ring,
        show (m : ℤ) + 1 - 1 = (m : ℤ) by ring] at this
      simp only [hg]
      rw [this]; exact Arel _
    have gB : g (((3 * m + 1 : ℕ) : ℤ)) + 1 = 2 * g ((m : ℤ) + 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have e : g (((3 * 0 + 1 : ℕ) : ℤ)) = 1 := by
          simp only [hg]; norm_num [h1, A094373]
        have e2 : g (((0 : ℕ) : ℤ) + 1) = 1 := by
          simp only [hg]; norm_num [h1, A094373]
        rw [e, e2]
      · have := hr (m : ℤ) (by omega)
        rw [show 3 * (m : ℤ) + 1 = ((3 * m + 1 : ℕ) : ℤ) by push_cast; ring] at this
        simp only [hg]
        rw [this]
        exact Arel _
    have g0 : g (((3 * m : ℕ) : ℤ)) = 2 := by
      simp only [hg]; rw [show ((3 * m : ℕ) : ℤ) = 3 * (m : ℤ) by push_cast; ring, h3 _ (by omega)]
      norm_num [A094373]
    have g3 : g (-(((3 * m + 1 + 1 : ℕ) : ℤ)) - 1) = 2 := by
      simp only [hg]
      rw [show -(((3 * m + 1 + 1 : ℕ) : ℤ)) - 1 = -(3 * ((m : ℤ) + 1)) by push_cast; ring, hneg,
        h3 _ (by omega)]
      norm_num [A094373]
    have gneg1 : g (-((3 * m : ℕ) : ℤ) - 1) = g (((3 * m + 1 : ℕ) : ℤ)) := by
      simp only [hg]
      rw [show -((3 * m : ℕ) : ℤ) - 1 = -(((3 * m + 1 : ℕ) : ℤ)) by push_cast; ring, hneg]
    have gneg2 : g (-(((3 * m + 1 : ℕ) : ℤ)) - 1) = g (((3 * m + 2 : ℕ) : ℤ)) := by
      simp only [hg]
      rw [show -(((3 * m + 1 : ℕ) : ℤ)) - 1 = -(((3 * m + 2 : ℕ) : ℤ)) by push_cast; ring, hneg]
    have gm : g (-(m : ℤ) - 1) = g ((m : ℤ) + 1) := by
      simp only [hg]
      rw [show -(m : ℤ) - 1 = -((m : ℤ) + 1) by ring, hneg]
    have c1 : ((3 * m + 1 + 1 : ℕ) : ℤ) = ((3 * m + 2 : ℕ) : ℤ) := by push_cast; ring
    have c0 : ((3 * m + 1 : ℕ) : ℤ) = ((3 * m + 1 : ℕ) : ℤ) := rfl
    rw [gneg1, gneg2, g3, c1, gm]
    have : (3 * m + 1 + 1 + 1 : ℕ) = 3 * m + 2 + 1 := by ring
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul] at *
    omega

end OMA.S_oeis_a307744

theorem OMA.solution : type_of% @OMA.S_oeis_a307744.main := by
  intro a h1 h3 hl hr hneg
  have h2 : ∀ m : ℕ, ∑ n ∈ Finset.Ico (-(3 * (m : ℤ))) (3 * (m : ℤ)), OMA.S_oeis_a307744.A094373 (a n) =
      4 * ∑ n ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), OMA.S_oeis_a307744.A094373 (a n) := by
    intro m
    have := OMA.S_oeis_a307744.key a h1 h3 hl hr hneg m
    unfold OMA.S_oeis_a307744.SS at this
    push_cast at this
    exact this
  refine ⟨?_, h2⟩
  intro k
  induction k with
  | zero =>
    have e : Finset.Ico (-1 : ℤ) 1 = {-1, 0} := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    have a0 : a 0 = 1 := by simpa using h3 0 (le_refl _)
    have am : a (-1) = 0 := by rw [hneg]; exact h1
    simp only [pow_zero, Nat.cast_one, neg_zero, zero_mul, Finset.Ico_self, e]
    rw [Finset.sum_pair (by norm_num), a0, am]
    norm_num [OMA.S_oeis_a307744.A094373]
  | succ k ih =>
    have := h2 (3 ^ k)
    push_cast at this
    rw [pow_succ, show (3:ℤ) ^ k * 3 = 3 * 3 ^ k by ring, this, ih]
    ring
