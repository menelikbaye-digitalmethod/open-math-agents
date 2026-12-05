import OMAReductions.R_oeis_a401368_R1

namespace OMA.A401368Window

open OMA.S_oeis_a401368

private instance (p : ℕ) : Decidable (IsTwinPrime p) := by
  unfold IsTwinPrime; infer_instance

private instance (p : ℕ) : Decidable (IsCousinPrime p) := by
  unfold IsCousinPrime; infer_instance

private def Claim (n : ℕ) : Prop :=
  ∃ p q : ℕ, IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n

private theorem block3 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 18) : Claim n := by
  interval_cases n
  · refine ⟨3, 3, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 3, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 7, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 7, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 11, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 13, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 13, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 17, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 19, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 19, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 23, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 23, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 23, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 19, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 23, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 23, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block19 (n : ℕ) (hl : 19 ≤ n) (hu : n ≤ 34) : Claim n := by
  interval_cases n
  · refine ⟨19, 19, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 37, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 37, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 41, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 43, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 43, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 47, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 47, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 47, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 43, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 47, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 47, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 43, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 47, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 47, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 37, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block35 (n : ℕ) (hl : 35 ≤ n) (hu : n ≤ 50) : Claim n := by
  interval_cases n
  · refine ⟨3, 67, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 67, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 71, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 71, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 71, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 67, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 79, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 79, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 83, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 83, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 83, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 79, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 83, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 83, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 79, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 97, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block51 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 66) : Claim n := by
  interval_cases n
  · refine ⟨5, 97, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 101, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 103, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 103, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 107, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 109, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 109, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 113, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 113, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 113, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 109, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 113, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 113, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 109, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 127, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 127, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block67 (n : ℕ) (hl : 67 ≤ n) (hu : n ≤ 82) : Claim n := by
  interval_cases n
  · refine ⟨3, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 127, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 127, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 109, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 113, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 127, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 127, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 103, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block83 (n : ℕ) (hl : 83 ≤ n) (hu : n ≤ 98) : Claim n := by
  interval_cases n
  · refine ⟨3, 163, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 163, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 167, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 167, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 167, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 163, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 167, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 167, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 163, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 167, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 167, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 127, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨59, 131, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 163, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 163, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 193, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block99 (n : ℕ) (hl : 99 ≤ n) (hu : n ≤ 114) : Claim n := by
  interval_cases n
  · refine ⟨5, 193, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 193, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 193, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨109, 109, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨107, 113, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 193, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 193, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 223, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 223, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block115 (n : ℕ) (hl : 115 ≤ n) (hu : n ≤ 130) : Claim n := by
  interval_cases n
  · refine ⟨3, 227, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 223, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 227, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 229, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block131 (n : ℕ) (hl : 131 ≤ n) (hu : n ≤ 146) : Claim n := by
  interval_cases n
  · refine ⟨29, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 223, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 227, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨151, 127, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 277, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 277, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 281, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 281, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 281, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 277, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 281, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block147 (n : ℕ) (hl : 147 ≤ n) (hu : n ≤ 162) : Claim n := by
  interval_cases n
  · refine ⟨13, 281, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 277, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 281, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 281, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨73, 229, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨71, 233, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 277, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 277, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 307, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 307, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 311, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 317, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block163 (n : ℕ) (hl : 163 ≤ n) (hu : n ≤ 178) : Claim n := by
  interval_cases n
  · refine ⟨13, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 307, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 311, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 307, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 349, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 349, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 353, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block179 (n : ℕ) (hl : 179 ≤ n) (hu : n ≤ 194) : Claim n := by
  interval_cases n
  · refine ⟨5, 353, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 353, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 349, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 353, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 353, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 349, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 353, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 353, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨59, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 349, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 349, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 379, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 379, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 383, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 383, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block195 (n : ℕ) (hl : 195 ≤ n) (hu : n ≤ 210) : Claim n := by
  interval_cases n
  · refine ⟨7, 383, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 379, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 383, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 383, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 379, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 401, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block211 (n : ℕ) (hl : 211 ≤ n) (hu : n ≤ 226) : Claim n := by
  interval_cases n
  · refine ⟨43, 379, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 383, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 401, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨241, 193, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨239, 197, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 397, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 439, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 439, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 443, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 443, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 443, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 439, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block227 (n : ℕ) (hl : 227 ≤ n) (hu : n ≤ 242) : Claim n := by
  interval_cases n
  · refine ⟨11, 443, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 443, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 439, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 457, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 457, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 461, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 463, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 463, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 463, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 463, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 467, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block243 (n : ℕ) (hl : 243 ≤ n) (hu : n ≤ 258) : Claim n := by
  interval_cases n
  · refine ⟨19, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 457, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 487, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 487, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 487, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨3, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨5, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨7, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨11, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨13, 503, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block259 (n : ℕ) (hl : 259 ≤ n) (hu : n ≤ 274) : Claim n := by
  interval_cases n
  · refine ⟨19, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨17, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨19, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 463, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨59, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨29, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨31, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨73, 463, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨71, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨41, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨43, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 487, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block275 (n : ℕ) (hl : 275 ≤ n) (hu : n ≤ 290) : Claim n := by
  interval_cases n
  · refine ⟨59, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨241, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨239, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨59, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨59, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨61, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨103, 463, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨101, 467, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨71, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨73, 499, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨71, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨73, 503, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨139, 439, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨137, 443, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem block291 (n : ℕ) (hl : 291 ≤ n) (hu : n ≤ 300) : Claim n := by
  interval_cases n
  · refine ⟨139, 443, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨271, 313, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨269, 317, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨101, 487, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨103, 487, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨101, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨103, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨109, 487, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨107, 491, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨101, 499, ?_, ?_, ?_⟩ <;> decide +kernel

theorem solve : OMA.R_oeis_a401368_R1.H1 := by
  intro n hn hlo
  by_cases h3 : n ≤ 18
  · exact block3 n (by omega) h3
  by_cases h19 : n ≤ 34
  · exact block19 n (by omega) h19
  by_cases h35 : n ≤ 50
  · exact block35 n (by omega) h35
  by_cases h51 : n ≤ 66
  · exact block51 n (by omega) h51
  by_cases h67 : n ≤ 82
  · exact block67 n (by omega) h67
  by_cases h83 : n ≤ 98
  · exact block83 n (by omega) h83
  by_cases h99 : n ≤ 114
  · exact block99 n (by omega) h99
  by_cases h115 : n ≤ 130
  · exact block115 n (by omega) h115
  by_cases h131 : n ≤ 146
  · exact block131 n (by omega) h131
  by_cases h147 : n ≤ 162
  · exact block147 n (by omega) h147
  by_cases h163 : n ≤ 178
  · exact block163 n (by omega) h163
  by_cases h179 : n ≤ 194
  · exact block179 n (by omega) h179
  by_cases h195 : n ≤ 210
  · exact block195 n (by omega) h195
  by_cases h211 : n ≤ 226
  · exact block211 n (by omega) h211
  by_cases h227 : n ≤ 242
  · exact block227 n (by omega) h227
  by_cases h243 : n ≤ 258
  · exact block243 n (by omega) h243
  by_cases h259 : n ≤ 274
  · exact block259 n (by omega) h259
  by_cases h275 : n ≤ 290
  · exact block275 n (by omega) h275
  exact block291 n (by omega) hn

end OMA.A401368Window

theorem OMA.solution : OMA.R_oeis_a401368_R1.H1 :=
  OMA.A401368Window.solve
