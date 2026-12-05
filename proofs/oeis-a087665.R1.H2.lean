import OMAReductions.R_oeis_a087665_R1

-- Step oeis-a087665.R1.H2: hypothesis H2 of reduction oeis-a087665.R1
-- Credit: @braklouis
-- H2 := ∀ n : ℕ, 8 ≤ n →   n % 1024 ∈ ({89, 217, 345, 473, 601, 729, 857, 985} : Finset ℕ) →   ∃ k : ℕ, (b n k).den = 1

open OMA.S_oeis_a087665 OMA.R_oeis_a087665_R1

-- The current value exceeds 3/2 by 2^j * u, with u odd. Each
-- nonterminal step removes one factor of two from this excess.
private theorem reach (j : ℕ) : ∀ u n k : ℕ, Odd u →
    b n k = ((4 * (2 ^ j * u) + 6 : ℕ) : ℚ) / 4 →
    ∃ i : ℕ, (b n i).den = 1 := by
  induction j with
  | zero =>
    intro u n k hu hb
    simp only [pow_zero, one_mul] at hb
    have hs := b_step n k _ hb
    apply reach_of_iter n 0 (k + 1) _ hs
    change 4 ∣ (4 * u + 6) * ((4 * u + 6) / 4)
    rw [show (4 * u + 6) / 4 = u + 1 by omega]
    obtain ⟨v, hv⟩ := hu
    exact ⟨(2 * u + 3) * (v + 1), by rw [hv]; ring⟩
  | succ j ih =>
    intro u n k hu hb
    let s := 2 ^ j * u
    have hN : 4 * (2 ^ (j + 1) * u) + 6 = 8 * s + 6 := by
      dsimp [s]; rw [pow_succ]; ring
    rw [hN] at hb
    have hs := b_step n k _ hb
    change b n (k + 1) = (((8 * s + 6) * ((8 * s + 6) / 4) : ℕ) : ℚ) / 4 at hs
    have hprod : (8 * s + 6) * (2 * s + 1) = 4 * (2 ^ j * (u * (4 * s + 5))) + 6 := by
      dsimp [s]; ring
    rw [show (8 * s + 6) / 4 = 2 * s + 1 by omega, hprod] at hs
    exact ih (u * (4 * s + 5)) n (k + 1) (hu.mul ⟨2 * s + 2, by omega⟩) hs

theorem OMA.solution : OMA.R_oeis_a087665_R1.H2 := by
  intro n _ hr
  let t := n / 128
  have hn : n = 128 * t + 89 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    dsimp [t]; omega
  let q := 1024 * t ^ 2 + 1416 * t + 488
  obtain ⟨j, u, hu, hq⟩ := Nat.exists_eq_two_pow_mul_odd (show q ≠ 0 by dsimp [q]; omega)
  apply reach j u n 1 hu
  have hs := b_step n 0 n rfl
  change b n 1 = ((n * (n / 4) : ℕ) : ℚ) / 4 at hs
  have hnum : n * (n / 4) = 4 * q + 6 := by
    rw [show n / 4 = 32 * t + 22 by omega, hn]
    dsimp [q]; ring
  rwa [hnum, hq] at hs

