import OMAReductions.R_oeis_a112695_R1
import Mathlib

namespace A112695W
open OMA.S_oeis_a112695

def chk : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => n == 1 || chk f (collatz n)

lemma chk_sound : ∀ f n, chk f n = true → ∃ k, collatz^[k] n = 1 := by
  intro f
  induction f with
  | zero => intro n h; simp [chk] at h
  | succ f ih =>
    intro n h
    simp only [chk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

lemma all_chk : ∀ n < 1000, 1 ≤ n → chk 200 n = true := by decide +kernel

end A112695W

open A112695W in
theorem OMA.solution : OMA.R_oeis_a112695_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := chk_sound 200 n (all_chk n h2 h1)
  exact ⟨k, by rw [hk]; right; right; rfl⟩
