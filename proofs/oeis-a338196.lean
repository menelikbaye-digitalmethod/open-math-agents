import OMAStatements.S_oeis_a338196

open OMA.S_oeis_a338196

theorem OMA.solution : type_of% @OMA.S_oeis_a338196.main := by
  intro h
  have hinj : Function.Injective (key h) := by
    intro x y hxy
    have hle (u v : ℕ+) (hlt : orbitMaximum h u < orbitMaximum h v) : key h u < key h v := by
      have hs : (u : ℕ) ≤ orbitMaximum h u :=
        Finset.le_sup (f := orbit u) (Finset.mem_range.mpr (Nat.succ_pos _))
      have hp : (orbitMaximum h u + 1) ^ 2 ≤ orbitMaximum h v ^ 2 := Nat.pow_le_pow_left hlt 2
      unfold key; nlinarith
    rcases lt_trichotomy (orbitMaximum h x) (orbitMaximum h y) with h1 | h1 | h1
    · exact absurd hxy (hle x y h1).ne
    · simp [key, h1] at hxy; exact hxy
    · exact absurd hxy.symm (hle y x h1).ne
  have hinf : (Set.ofPred (· ∈ Set.range (key h))).Infinite :=
    Set.infinite_range_of_injective hinj
  have hka (n : ℕ+) : key h (a h n) = Nat.nth (· ∈ Set.range (key h)) n.natPred :=
    Function.invFun_eq (Nat.nth_mem_of_infinite hinf n.natPred)
  refine ⟨fun m n hmn => PNat.natPred_injective (Nat.nth_injective hinf (by rw [← hka, ← hka, hmn])),
    fun x => ?_⟩
  obtain ⟨i, hi⟩ := (Nat.range_nth_of_infinite hinf ▸ ⟨x, rfl⟩ :
    key h x ∈ Set.range (Nat.nth (· ∈ Set.range (key h))))
  exact ⟨i.succPNat, hinj (by rw [hka, Nat.natPred_succPNat, hi])⟩
