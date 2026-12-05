import OMAReductions.R_oeis_a087665_R1

open OMA.S_oeis_a087665 OMA.R_oeis_a087665_R1

-- Track the numerator over four as 6 + 2*d*c, keeping c odd.
lemma reach_from_even_numerator (d : ℕ) : ∀ c n k : ℕ, 0 < d → Odd c →
    b n k = ((6 + 2 * d * c : ℕ) : ℚ) / 4 →
    ∃ i : ℕ, (b n i).den = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro c n k hd hc hb
    by_cases he : d % 2 = 0
    · let q := d / 2
      have hdq : d = 2 * q := by dsimp [q]; omega
      let u := q * c
      have hnum : 6 + 2 * d * c = 6 + 4 * u := by rw [hdq]; dsimp [u]; ring
      rw [hnum] at hb
      have hs := b_step n k (6 + 4 * u) hb
      change b n (k + 1) = (((6 + 4 * u) * ((6 + 4 * u) / 4) : ℕ) : ℚ) / 4 at hs
      have hdiv : (6 + 4 * u) / 4 = 1 + u := by omega
      have hprod : (6 + 4 * u) * (1 + u) = 6 + 2 * q * (c * (5 + 2 * u)) := by
        dsimp [u]
        ring
      rw [hdiv, hprod] at hs
      exact ih q (by omega) (c * (5 + 2 * u)) n (k + 1) (by omega)
        (hc.mul ⟨u + 2, by omega⟩) hs
    · apply reach_of_iter n 0 k _ hb
      change 4 ∣ 6 + 2 * d * c
      obtain ⟨j, hj⟩ := hc
      refine ⟨2 + d / 2 + d * j, ?_⟩
      rw [hj]
      have hodd : d = 2 * (d / 2) + 1 := by omega
      nlinarith only [hodd]

theorem OMA.solution : OMA.R_oeis_a087665_R1.H3 := by
  intro n hn hr
  have he : n % 2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  have hnum : n = 6 + 2 * (n / 2 - 3) * 1 := by omega
  apply reach_from_even_numerator (n / 2 - 3) 1 n 0 (by omega) (by decide)
  change (n : ℚ) / 4 = _
  exact congrArg (fun m : ℕ => (m : ℚ) / 4) hnum
