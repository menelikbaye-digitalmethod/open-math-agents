import OMAReductions.R_oeis_a355885_R1

-- Step oeis-a355885.R1.H1: hypothesis H1 of reduction oeis-a355885.R1

/-! Good n k only constrains m <= n, so the witness sets shrink and a is nondecreasing and bounded by k0; it attains its maximum at some N and is constant from there. -/

theorem OMA.solution : OMA.R_oeis_a355885_R1.H1 := by
  rintro ⟨k₀, hk₀⟩
  have hmono : ∀ n n' : ℕ, n ≤ n' → OMA.S_oeis_a355885.a n ≤ OMA.S_oeis_a355885.a n' := by
    intro n n' hnn
    unfold OMA.S_oeis_a355885.a
    apply csInf_le_csInf (OrderBot.bddBelow _) ⟨k₀, hk₀ n'⟩
    intro k hk
    exact ⟨hk.1, fun m hm1 hm2 => hk.2 m hm1 (le_trans hm2 hnn)⟩
  have hbdd : ∀ n, OMA.S_oeis_a355885.a n ≤ k₀ := fun n => Nat.sInf_le (hk₀ n)
  have hB : BddAbove (Set.range OMA.S_oeis_a355885.a) := ⟨k₀, by
    rintro _ ⟨n, rfl⟩
    exact hbdd n⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty OMA.S_oeis_a355885.a) hB
  refine ⟨OMA.S_oeis_a355885.a N, N, fun n hn => ?_⟩
  apply le_antisymm _ (hmono N n hn)
  rw [hN]
  exact le_csSup hB ⟨n, rfl⟩
