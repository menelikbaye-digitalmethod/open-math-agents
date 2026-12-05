import OMAReductions.R_OeisA38771_conjecture1_R1

/-! Any smaller least prime factor would divide the primorial, hence its prime sum
with the selected composite. The prime sum is strictly larger than that factor. -/

theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R1.H1 := by
  intro n
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  let S := {c : ℕ | (1 < c ∧ ¬ c.Prime) ∧ (Q + c).Prime}
  have hn : sInf S ≠ 0 := OeisA38771.a_n_exists n
  have hs : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => hn (by simp [h])
  let c := sInf S
  obtain ⟨⟨hc, hcomp⟩, hp⟩ := Nat.sInf_mem hs
  change (Nat.nth Nat.Prime n) ^ 2 ≤ c
  have hmin := Nat.minFac_prime (show c ≠ 1 by omega)
  refine (Nat.pow_le_pow_left (Nat.le_of_not_gt ?_) 2).trans
    (Nat.minFac_sq_le_self (by omega) hcomp)
  intro h
  have hd : c.minFac ∣ Q := by
    have hi := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      ((Nat.nth_count hmin).symm ▸ h)
    rw [← Nat.nth_count hmin]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  have he := (Nat.prime_dvd_prime_iff_eq hmin hp).mp (dvd_add hd (Nat.minFac_dvd c))
  have hle := Nat.minFac_le (show 0 < c by omega)
  grind
