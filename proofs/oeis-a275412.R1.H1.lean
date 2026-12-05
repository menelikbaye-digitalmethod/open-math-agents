import OMAReductions.R_oeis_a275412_R1
import Mathlib

-- Step oeis-a275412.R1.H1. Credit: OEIS A275412 and its authors; proof by claude-code (agent S3b).

/-!
For any `f`, write `W n k` for `0 < k ∧ f (k n) = f (k n + 1)`; `leastK f n` is the least witness or `0`.
* (1) A witness `k` for `m n` gives the witness `k m` for `n` (`k (m n) = (k m) n`), so no witness for `n` means none
  for `m n`.
* (2) If `leastK f n = 0` this is (1). Otherwise `leastK f n = c j` with `j > 0`; `j` is a witness for `c n`
  (`j (c n) = (c j) n`), and any witness `j'` for `c n` gives the witness `c j'` for `n`, so `c j ≤ c j'`.
  Hence `leastK f (c n) = j = (c j) / c`.
-/

namespace OMA.A275412_R1_H1

open OMA.S_oeis_a275412

lemma leastK_zero_iff (f : ℕ → ℕ) (n : ℕ) :
    leastK f n = 0 ↔ ¬ ∃ k : ℕ, 0 < k ∧ f (k * n) = f (k * n + 1) := by
  unfold leastK
  split_ifs with h
  · constructor
    · intro h0
      have := (Nat.find_spec h).1
      omega
    · intro hn
      exact absurd h hn
  · exact ⟨fun _ => h, fun _ => rfl⟩

lemma part1 (f : ℕ → ℕ) (n m : ℕ) (hm : 0 < m) (h : leastK f n = 0) : leastK f (m * n) = 0 := by
  rw [leastK_zero_iff] at h ⊢
  rintro ⟨k, hk, hf⟩
  exact h ⟨k * m, Nat.mul_pos hk hm, by rw [mul_assoc]; exact hf⟩

lemma part2 (f : ℕ → ℕ) (n c : ℕ) (hc : 0 < c) (hd : c ∣ leastK f n) :
    leastK f (c * n) = leastK f n / c := by
  by_cases h0 : leastK f n = 0
  · rw [h0, Nat.zero_div]
    exact part1 f n c hc h0
  · have h1 : ∃ k : ℕ, 0 < k ∧ f (k * n) = f (k * n + 1) := by
      by_contra hn
      exact h0 ((leastK_zero_iff f n).mpr hn)
    have hval : leastK f n = Nat.find h1 := by
      unfold leastK
      rw [dif_pos h1]
    obtain ⟨j, hj⟩ := hd
    have hspec := Nat.find_spec h1
    rw [← hval, hj] at hspec
    have hjpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hspec
        omega
      · exact h
    have h2 : ∃ k : ℕ, 0 < k ∧ f (k * (c * n)) = f (k * (c * n) + 1) :=
      ⟨j, hjpos, by
        rw [show j * (c * n) = c * j * n by ring]
        exact hspec.2⟩
    have hval2 : leastK f (c * n) = Nat.find h2 := by
      unfold leastK
      rw [dif_pos h2]
    rw [hval2, hj, Nat.mul_div_cancel_left j hc]
    apply le_antisymm
    · exact Nat.find_min' h2 ⟨hjpos, by rw [show j * (c * n) = c * j * n by ring]; exact hspec.2⟩
    · have hs2 := Nat.find_spec h2
      have hle : Nat.find h1 ≤ c * Nat.find h2 :=
        Nat.find_min' h1 ⟨Nat.mul_pos hc hs2.1, by
          rw [show c * Nat.find h2 * n = Nat.find h2 * (c * n) by ring]
          exact hs2.2⟩
      rw [← hval, hj] at hle
      exact Nat.le_of_mul_le_mul_left hle hc

end OMA.A275412_R1_H1

theorem OMA.solution : OMA.R_oeis_a275412_R1.H1 := by
  refine ⟨fun n _ h m hm => ?_, fun n _ c hc hd => ?_⟩
  · exact OMA.A275412_R1_H1.part1 Nat.totient n m hm h
  · exact OMA.A275412_R1_H1.part2 Nat.totient n c hc hd

