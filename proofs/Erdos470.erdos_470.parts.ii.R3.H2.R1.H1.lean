import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R1

/-!
# Erdos470.erdos_470.parts.ii.R3.H2.R1.H1: the subset-sum gap estimate

Put `p = 2M - a`, `q = 2M + b`, `S = (M - 1)(p + 1)(q + 1)` and `K = 2(u + t) + 1`.
Expanding, `S - M p q = (M - 1)(p + q + 1) - p q = (a - b - 3) M + (a - 1)(b + 1)`, and using
`a = b + 4 + 2u` and `(a - 1)(b + 1) = 2 M t + r` this equals `D = K M + r`.
In particular `M p q < S`; also `M < p`, `M < q` and `p ≠ q` since `0 < a < M`.

For the gap, let `V = i p + j q` and `s = i + j`.
* If `s ≥ u + t + 1`, then `V ≥ s (2M - a) ≥ (u + t + 1)(2M - a)`, and
  `(u + t + 1)(2M - a) > K M + r` is exactly `r + (u + t + 1) a < M`. So `V > D`.
* If `s ≤ u + t`, then `V = 2 M s - i a + j b ≤ 2 M (u + t) + (u + t) b ≤ (K - 1) M + r`,
  using `(u + t) b ≤ r`. So `V + M ≤ D`.
In both cases `V` is not in the window `(D - M, D]`.
-/

namespace OMAProof.Erdos470Gap

/-- The window estimate in the integers. -/
lemma window (M a b u t r i j : ℤ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (haM : a < M)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hbr : (u + t) * b ≤ r) (hr : r + (u + t + 1) * a < M) :
    ¬ (i * (2 * M - a) + j * (2 * M + b) ≤ (2 * (u + t) + 1) * M + r ∧
      (2 * (u + t) + 1) * M + r < i * (2 * M - a) + j * (2 * M + b) + M) := by
  rintro ⟨h1, h2⟩
  rcases le_or_gt (u + t + 1) (i + j) with hs | hs
  · nlinarith
  · nlinarith

end OMAProof.Erdos470Gap

open OMAProof.Erdos470Gap in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1.H1 := by
  intro M a b u t r h
  obtain ⟨hM, haM, hab, hrt, hbr, hr⟩ := h
  dsimp only
  have ha2 : a ≤ 2 * M := by omega
  have hid : (M - 1) * (2 * M - a + 1) * (2 * M + b + 1) =
      M * (2 * M - a) * (2 * M + b) + ((2 * (u + t) + 1) * M + r) := by
    have hrtZ : ((a : ℤ) - 1) * (b + 1) = 2 * M * t + r := by grind
    have habZ : (a : ℤ) = b + 4 + 2 * u := by exact_mod_cast hab
    zify [ha2, (show 1 ≤ M by omega)]
    linear_combination (M : ℤ) * habZ + hrtZ
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · grind
  · intro i j hwin
    rw [hid, Nat.add_sub_cancel_left] at hwin
    apply window (M : ℤ) a b u t r i j (by positivity) (by positivity) (by exact_mod_cast haM)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hbr) (by exact_mod_cast hr)
    obtain ⟨h1, h2⟩ := hwin
    constructor
    · grind
    · grind
