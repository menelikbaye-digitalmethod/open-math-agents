import FormalConjectures.OEIS.«86766»

/-! The block 1010 is the counterexample recorded in the Mersenne Forum discussion
“The conjecture in OEIS A086766 is false” (https://archive.ph/zao2Y).
Appending a 1 after r copies yields the base-100 repunit of length 2r+1.
The difference of squares gives two factors smaller than the candidate. -/

theorem OMA.disproof : ¬ (type_of% @OeisA86766.conjecture2) := by
  intro h
  refine h 1010 (by decide) (fun m hm => ?_) ?_
  · exact (by decide : ¬101 ∣ 10) ((by decide : Nat.Prime 101).dvd_of_dvd_pow
      (hm ▸ (by decide : 101 ∣ 1010)))
  simp only [OeisA86766.a, show (1010 : ℕ) ≠ 0 by decide, if_false,
    show (Nat.digits 10 1010).length = 4 by decide]
  refine Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun r ⟨hr, hp⟩ => ?_))
  let t := (100 : ℕ) ^ r
  let s := ∑ i ∈ Finset.range r, (10000 : ℕ) ^ i
  let c := 1010 * s * 10 + 1
  change c.Prime at hp
  have ht : 100 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 100) hr
  have hg : s * 9999 + 1 = t * t := by
    rw [← mul_pow]
    exact geom_sum_mul_add 9999 r
  have hf : (10*t-1) * (10*t+1) = 99*c := by
    dsimp [c]
    zify [show 1 ≤ 10*t by omega] at hg ⊢
    nlinarith only [hg]
  rcases hp.dvd_mul.mp (hf.symm ▸ dvd_mul_left c 99) with hd | hd <;>
    (have := Nat.le_of_dvd (by omega) hd
     zify [show 1 ≤ 10*t by omega] at hf this
     nlinarith)
