import OMAStatements.S_oeis_a245697
import Mathlib

namespace OMA.S_oeis_a245697

theorem key (j k : ℕ) : A (j + 1) k ↔ ∃ m, k = (j + 1) * m ∧ B j.factorial m := by
  have hf : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hd : (j + 1) ∣ k := (Nat.dvd_add_right (Dvd.intro _ hf.symm)).1 h1
    obtain ⟨m, rfl⟩ := hd
    refine ⟨m, rfl, ?_⟩
    rw [hf, ← Nat.mul_add, Nat.mul_div_cancel_left _ (Nat.succ_pos j)] at h2
    rw [hf, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (Nat.succ_pos j)] at h5
    rw [hf] at h3
    exact ⟨h2, Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos j), h5⟩
  · rintro ⟨m, rfl, h2, h3, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hf, ← Nat.mul_add]; exact Dvd.intro _ rfl
    · rw [hf, ← Nat.mul_add, Nat.mul_div_cancel_left _ (Nat.succ_pos j)]; exact h2
    · rw [hf]; exact Nat.mul_le_mul_left _ h3
    · rw [hf, ← Nat.mul_sub]; exact Dvd.intro _ rfl
    · rw [hf, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (Nat.succ_pos j)]; exact h5

theorem least (j k : ℕ) :
    IsLeast {k | A (j + 1) k} k ↔ ∃ m, k = (j + 1) * m ∧ IsLeast {m | B j.factorial m} m := by
  constructor
  · rintro ⟨hk, hmin⟩
    obtain ⟨m, rfl, hm⟩ := (key j k).1 hk
    refine ⟨m, rfl, hm, fun m' hm' => ?_⟩
    have := hmin ((key j _).2 ⟨m', rfl, hm'⟩)
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos j)
  · rintro ⟨m, rfl, hm, hmin⟩
    refine ⟨(key j _).2 ⟨m, rfl, hm⟩, fun k' hk' => ?_⟩
    obtain ⟨m', rfl, hm'⟩ := (key j k').1 hk'
    exact Nat.mul_le_mul_left _ (hmin hm')

end OMA.S_oeis_a245697

open OMA.S_oeis_a245697 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245697.main := by
  constructor
  · intro n hn k
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact least j k
  · intro hG n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have hN : 2 ≤ j.factorial := le_trans (by omega) (Nat.self_le_factorial j)
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (j.factorial + j.factorial) (by omega) ⟨j.factorial, rfl⟩
    have hne : {m | B j.factorial m}.Nonempty := by
      rcases Nat.le_total p q with hle | hle
      · refine ⟨q - j.factorial, ?_, by omega, ?_⟩
        · rw [show j.factorial + (q - j.factorial) = q by omega]; exact hq
        · rw [show j.factorial - (q - j.factorial) = p by omega]; exact hp
      · refine ⟨p - j.factorial, ?_, by omega, ?_⟩
        · rw [show j.factorial + (p - j.factorial) = p by omega]; exact hp
        · rw [show j.factorial - (p - j.factorial) = q by omega]; exact hq
    exact ⟨(j + 1) * sInf {m | B j.factorial m},
      (least j _).2 ⟨_, rfl, Nat.sInf_mem hne, fun x hx => Nat.sInf_le hx⟩⟩
