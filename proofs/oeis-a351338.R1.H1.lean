import OMAReductions.R_oeis_a351338_R1
import Mathlib

/-!
Both residue classes satisfy `216 ∣ n^2 + 23`. Writing `n = 2v + 1`, take
the differences of cubes for the pairs `(6u + v + 2, 6u - v + 1)` and
`(u - 18n, u + 18n)`. Their sum is `n (216u + 27 - 46655n^2) / 4`,
which equals `n` when `216u = 46655n^2 - 23`.
-/

theorem OMA.solution : OMA.R_oeis_a351338_R1.H1 := by
  intro n hn
  let t : ℤ := n
  have ht : 1 ≤ t := by
    change (1 : ℤ) ≤ n
    omega
  have hres : t % 324 = 25 ∨ t % 324 = 299 := by
    dsimp [t]
    exact_mod_cast hn
  have hdiv : (216 : ℤ) ∣ t ^ 2 + 23 := by
    rcases hres with h | h
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 324 * k + 25 := ⟨t / 324, by omega⟩
      rw [hk]
      exact ⟨486 * k ^ 2 + 75 * k + 3, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 324 * k - 25 := ⟨t / 324 + 1, by omega⟩
      rw [hk]
      exact ⟨486 * k ^ 2 - 75 * k + 3, by ring⟩
  obtain ⟨q, hq⟩ := hdiv
  let u := 216 * t ^ 2 - q
  have hu : 216 * u = 46655 * t ^ 2 - 23 := by
    dsimp [u]
    linear_combination hq
  let v := t / 2
  have hv : 2 * v + 1 = t := by
    dsimp [v]
    omega
  have hub : 18 * t ≤ u := by
    nlinarith only [hu, ht, sq_nonneg (t - 1)]
  have hx : 0 ≤ 6 * u + v + 2 := by omega
  have hy : 0 ≤ u - 18 * t := by omega
  have hz : 0 ≤ u + 18 * t := by omega
  have hzm : u + 18 * t ≤ 6 * u - v + 1 := by omega
  have hm : 0 ≤ 6 * u - v + 1 := hz.trans hzm
  refine ⟨(6 * u - v + 1).toNat, (6 * u + v + 2).toNat,
    (u - 18 * t).toNat, (u + 18 * t).toNat, Int.toNat_le_toNat hzm, ?_⟩
  change t = _
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy,
    Int.toNat_of_nonneg hz, Int.toNat_of_nonneg hm]
  have hcube : 4 * ((6 * u + v + 2) ^ 3 + (u - 18 * t) ^ 3 -
      ((u + 18 * t) ^ 3 + (6 * u - v + 1) ^ 3)) =
      t * (216 * u + 27 - 46655 * t ^ 2) := by
    rw [← hv]
    ring
  have hfactor : 216 * u + 27 - 46655 * t ^ 2 = 4 := by
    linear_combination hu
  rw [hfactor] at hcube
  linarith only [hcube]
