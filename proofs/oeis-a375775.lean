import OMAStatements.S_oeis_a375775

theorem OMA.solution : type_of% @OMA.S_oeis_a375775.main := by
  intro hD K
  have hadm : ∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ i : Fin (K + 2),
      ¬ (q : ℤ) ∣ (fun _ : Fin (K + 2) => (1 : ℤ)) i * x +
        (fun j : Fin (K + 2) => (((j : ℕ) * ((j : ℕ) + 1) : ℕ) : ℤ)) i := by
    intro q hq
    have : Fact q.Prime := ⟨hq⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    have hns : ¬ Function.Surjective (fun j : ZMod q => j * (j + 1)) := by
      intro hs
      have hinj := Finite.injective_iff_surjective.mpr hs
      have h0 : (fun j : ZMod q => j * (j + 1)) 0 = (fun j : ZMod q => j * (j + 1)) (-1) := by
        simp
      have h1 := hinj h0
      exact one_ne_zero (neg_eq_zero.mp h1.symm)
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨r, hr⟩ := hns
    refine ⟨-((r.val : ℕ) : ℤ), fun i hdvd => ?_⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    push_cast at h
    rw [ZMod.natCast_zmod_val] at h
    apply hr ((i : ℕ) : ZMod q)
    linear_combination h
  obtain ⟨x, _, hx⟩ := hD (K + 2) (fun _ => 1)
    (fun j => (((j : ℕ) * ((j : ℕ) + 1) : ℕ) : ℤ)) (Nat.succ_pos _) (fun _ => one_pos) hadm 0
  have key : ∀ j : ℕ, j ≤ K + 1 → (x + j * (j + 1)).Prime := by
    intro j hj
    have h := hx ⟨j, Nat.lt_succ_of_le hj⟩
    have e : (1 * (x : ℤ) + (((j * (j + 1) : ℕ)) : ℤ)).toNat = x + j * (j + 1) := by
      rw [one_mul, ← Nat.cast_add, Int.toNat_natCast]
    dsimp only at h
    rw [e] at h
    exact h
  refine ⟨x, ?_, ?_, ?_⟩
  · simpa using key 0 (Nat.zero_le _)
  · simpa using key 1 (by omega)
  · intro i hi1 hiK
    exact key i (by omega)
