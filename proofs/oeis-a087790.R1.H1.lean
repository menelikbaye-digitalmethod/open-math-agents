import OMAReductions.R_oeis_a087790_R1
import Mathlib

-- Step oeis-a087790.R1.H1: hypothesis H1 of reduction oeis-a087790.R1
-- Credit: @ehsanmok

namespace OMA.A087790H1

open OMA.S_oeis_a087790

theorem step_nat (n : ℕ) : step (n : ℚ) = 4 / 3 * (n : ℚ) := by
  simp [step]

theorem step_ceil (x : ℚ) : step (⌈x⌉ : ℚ) = step x := by
  simp [step]

theorem ceil_val (n : ℕ) (h : ¬ 3 ∣ n) :
    ⌈(4 / 3 * (n : ℚ))⌉ = (((4 * n + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    have e : (4 * (3 * q + 1) + 2) / 3 = 4 * q + 2 := by omega
    rw [e]
    push_cast
    constructor <;> linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    have e : (4 * (3 * q + 2) + 2) / 3 = 4 * q + 3 := by omega
    rw [e]
    push_cast
    constructor <;> linarith

theorem not_int (n : ℕ) (h : ¬ 3 ∣ n) (z : ℤ) : 4 / 3 * (n : ℚ) ≠ (z : ℚ) := by
  intro hz
  have h1 : ((4 * n : ℤ) : ℚ) = ((3 * z : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : (4 * n : ℤ) = 3 * z := by exact_mod_cast h1
  omega

theorem iter_shift (n : ℕ) (h : ¬ 3 ∣ n) (j : ℕ) :
    step^[j + 2] (n : ℚ) = step^[j + 1] (((4 * n + 2) / 3 : ℕ) : ℚ) := by
  have e : step (step (n : ℚ)) = step (((4 * n + 2) / 3 : ℕ) : ℚ) := by
    rw [← step_ceil (step (n : ℚ)), step_nat, ceil_val n h, Int.cast_natCast]
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e,
    ← Function.iterate_succ_apply]

theorem find_shift {p q : ℕ → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    (hp0 : ¬ p 0) (hk : ∀ k, p (k + 1) ↔ q k) (hq : ∃ k, q k) (hp : ∃ k, p k) :
    Nat.find hp = Nat.find hq + 1 := by
  rw [Nat.find_eq_iff]
  constructor
  · exact (hk _).2 (Nat.find_spec hq)
  · intro k hlt hpk
    rcases k with _ | k
    · exact hp0 hpk
    · exact Nat.find_min hq (by omega) ((hk k).1 hpk)

theorem find_one {p : ℕ → Prop} {_ : DecidablePred p}
    (hp0 : ¬ p 0) (hp1 : p 1) (hp : ∃ k, p k) : Nat.find hp = 1 := by
  rw [Nat.find_eq_iff]
  refine ⟨hp1, ?_⟩
  intro k hk hpk
  rcases k with _ | k
  · exact hp0 hpk
  · omega

theorem h1_proof : OMA.R_oeis_a087790_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold b
    split_ifs with h
    · omega
    · exact le_rfl
  · intro n hn
    obtain ⟨q, rfl⟩ := hn
    have hs : step^[1] ((3 * q : ℕ) : ℚ) = ((4 * q : ℤ) : ℚ) := by
      rw [Function.iterate_one, step_nat]
      push_cast
      ring
    have hP : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] ((3 * q : ℕ) : ℚ) = (m : ℚ) :=
      ⟨1, le_rfl, 4 * q, hs⟩
    unfold b
    rw [dif_pos hP, find_one (fun h => absurd h.1 (by omega)) ⟨le_rfl, 4 * q, hs⟩ hP]
    rfl
  · intro n hn
    have key : ∀ k : ℕ, (1 ≤ k + 1 ∧ ∃ z : ℤ, step^[k + 1] (n : ℚ) = (z : ℚ)) ↔
        (1 ≤ k ∧ ∃ z : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (z : ℚ)) := by
      intro k
      rcases k with _ | j
      · rw [zero_add, Function.iterate_one, step_nat]
        constructor
        · rintro ⟨_, z, hz⟩
          exact absurd hz (not_int n hn z)
        · rintro ⟨h0, _⟩
          omega
      · rw [iter_shift n hn j]
        constructor
        · rintro ⟨_, z, hz⟩
          exact ⟨by omega, z, hz⟩
        · rintro ⟨_, z, hz⟩
          exact ⟨by omega, z, hz⟩
    have hn0 : ¬ (1 ≤ 0 ∧ ∃ z : ℤ, step^[0] (n : ℚ) = (z : ℚ)) := by
      rintro ⟨h0, _⟩
      omega
    have hex : (∃ k : ℕ, 1 ≤ k ∧ ∃ z : ℤ, step^[k] (n : ℚ) = (z : ℚ)) ↔
        (∃ k : ℕ, 1 ≤ k ∧ ∃ z : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (z : ℚ)) := by
      constructor
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · exact absurd hk hn0
        · exact ⟨k, (key k).1 hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, (key k).2 hk⟩
    unfold b
    by_cases hM : ∃ k : ℕ, 1 ≤ k ∧ ∃ z : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (z : ℚ)
    · rw [dif_pos (hex.2 hM), dif_pos hM, find_shift hn0 key hM (hex.2 hM)]
      rw [if_neg (by omega)]
      push_cast
      ring
    · rw [dif_neg (fun h => hM (hex.1 h)), dif_neg hM, if_pos rfl]

end OMA.A087790H1

theorem OMA.solution : OMA.R_oeis_a087790_R1.H1 := OMA.A087790H1.h1_proof
