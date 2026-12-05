import OMAReductions.R_OeisA237720_conjecture_1_R1
import Mathlib

/-!
Cover the range from 6 through 4000 with intervals on which both the
witness prime and the square root after subtracting that prime are fixed.
The table stores only the two primes for each interval.
-/

namespace OMA.PrimeSquareRootCover

private def segments : List (ℕ × ℕ) := [
  (2, 2), (2, 3), (7, 3), (11, 3), (2, 5),
  (13, 5), (23, 5), (7, 7), (19, 7), (31, 7),
  (43, 7), (53, 7), (59, 7), (2, 11), (23, 11),
  (43, 11), (17, 13), (43, 13), (67, 13), (89, 13),
  (113, 13), (19, 17), (53, 17), (13, 19), (47, 19),
  (83, 19), (193, 17), (151, 19), (19, 23), (61, 23),
  (107, 23), (151, 23), (197, 23), (241, 23), (283, 23),
  (17, 29), (73, 29), (11, 31), (73, 31), (131, 31),
  (193, 31), (251, 31), (313, 31), (373, 31), (23, 37),
  (97, 37), (167, 37), (241, 37), (3, 41), (83, 41),
  (163, 41), (73, 43), (157, 43), (241, 43), (491, 41),
  (43, 47), (137, 47), (229, 47), (317, 47), (409, 47),
  (503, 47), (593, 47), (83, 53), (181, 53), (283, 53),
  (389, 53), (491, 53), (593, 53), (23, 59), (139, 59),
  (17, 61), (139, 61), (257, 61)
]

/-- A segment starting at `s` ends just before `p + (k + 1)^2`. -/
private def cover (s : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (4000 < s)
  | (p, k) :: rest =>
    decide (p.Prime ∧ k.Prime ∧ 2 * p ≤ s + 1 ∧ p + k ^ 2 ≤ s) &&
      cover (p + (k + 1) ^ 2) rest

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem segments_cover : cover 6 segments = true := by
  decide +kernel

private lemma witness_for (xs : List (ℕ × ℕ)) (s n : ℕ) (hs : s ≤ n) (hn : n ≤ 4000)
    (hc : cover s xs = true) :
    ∃ p : ℕ, p.Prime ∧ p ≤ (n + 1) / 2 ∧ (Nat.sqrt (n - p)).Prime := by
  induction xs generalizing s with
  | nil =>
    simp only [cover, decide_eq_true_eq] at hc
    omega
  | cons pair rest ih =>
    obtain ⟨p, k⟩ := pair
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hp, hk, hhalf, hlo⟩, hrest⟩ := hc
    by_cases he : n < p + (k + 1) ^ 2
    · have hsqrt : k = Nat.sqrt (n - p) := Nat.eq_sqrt'.mpr ⟨by omega, by omega⟩
      exact ⟨p, hp, by omega, hsqrt ▸ hk⟩
    · exact ih _ (by omega) hrest

end OMA.PrimeSquareRootCover

open OMA.PrimeSquareRootCover in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_1_R1.H1 := by
  intro n hlo hhi
  obtain ⟨p, hp, hpB, hsqrt⟩ := witness_for segments 6 n hlo hhi segments_cover
  have hmem : p ∈ Finset.Icc 1 ((n + 1) / 2) :=
    Finset.mem_Icc.mpr ⟨hp.pos, hpB⟩
  have hle := Finset.single_le_sum
    (f := fun q : ℕ => if q.Prime ∧ (Nat.sqrt (n - q)).Prime then (1 : ℕ) else 0)
    (fun q _ => Nat.zero_le _) hmem
  have hgood : p.Prime ∧ (Nat.sqrt (n - p)).Prime := ⟨hp, hsqrt⟩
  rw [if_pos hgood] at hle
  exact hle
