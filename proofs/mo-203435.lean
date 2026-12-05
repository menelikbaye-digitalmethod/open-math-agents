import OMAStatements.S_mo_203435
import Mathlib

namespace OMA.Helper_mo_203435

def s : ℕ → ℕ × ℕ
  | 0 => (5, 1)
  | n + 1 => (55 * (s n).1 + 252 * (s n).2, 12 * (s n).1 + 55 * (s n).2)

lemma s_eq (n : ℕ) : (s n).1 ^ 2 = 21 * (s n).2 ^ 2 + 4 ∧ 0 < (s n).1 ∧ 0 < (s n).2 := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    obtain ⟨h, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [s]; nlinarith [h]
    · simp only [s]; omega
    · simp only [s]; omega

lemma s_mono : StrictMono (fun n => (s n).2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨_, h1, h2⟩ := s_eq n
  simp only [s]
  omega

end OMA.Helper_mo_203435

open OMA.Helper_mo_203435 in
theorem OMA.solution : type_of% @OMA.S_mo_203435.main := by
  have hinj : Function.Injective (fun n => ((s n).1, (s n).2, (s n).2)) := by
    intro a b hab
    have : (s a).2 = (s b).2 := by simpa using congrArg (fun p => p.2.1) hab
    exact s_mono.injective this
  refine Set.infinite_of_injective_forall_mem hinj ?_
  intro n
  obtain ⟨h, h1, h2⟩ := s_eq n
  refine ⟨h1, h2, rfl, ?_⟩
  simp only
  nlinarith [h]
