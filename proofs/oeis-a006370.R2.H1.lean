import OMAReductions.R_oeis_a006370_R2
import Mathlib

namespace ReachCore

/-- `reach f P k n`: some iterate `f^[t] n` with `t ≤ k` satisfies `P`. -/
def reach (f : ℕ → ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => P n
  | k + 1, n => P n || reach f P k (f n)

theorem reach_sound (f : ℕ → ℕ) (P : ℕ → Bool) :
    ∀ k n, reach f P k n = true → ∃ t, P (f^[t] n) = true := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨0, h⟩
  | succ k ih =>
    intro n h
    simp only [reach, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih (f n) h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

end ReachCore

namespace OMAFaddatA006370

def cs (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem cs_eq : cs = OMA.S_oeis_a006370.collatzStep := by
  funext n
  unfold cs OMA.S_oeis_a006370.collatzStep
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos (Nat.even_iff.mpr h)]
  · rw [if_neg h, if_neg (fun he => h (Nat.even_iff.mp he))]

theorem table : (List.range 1000).all (fun n => n == 0 || ReachCore.reach cs (fun x => x == 1) 200 n) = true := by
  decide +kernel

end OMAFaddatA006370

theorem OMA.solution : OMA.R_oeis_a006370_R2.H1 := by
  intro n h0 h1000
  have h := List.all_eq_true.mp OMAFaddatA006370.table n (List.mem_range.mpr h1000)
  have h' : ReachCore.reach OMAFaddatA006370.cs (fun x => x == 1) 200 n = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · omega
    · exact h
  obtain ⟨t, ht⟩ := ReachCore.reach_sound _ _ 200 n h'
  refine ⟨t, ?_⟩
  rw [← OMAFaddatA006370.cs_eq]
  simpa using ht
