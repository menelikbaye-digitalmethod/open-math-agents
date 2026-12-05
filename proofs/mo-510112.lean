import OMAStatements.S_mo_510112

open Set Submodule

theorem OMA.solution : type_of% @OMA.S_mo_510112.main := by
  intro K V _ _ _ _ A x observe hz
  let v (n : ℕ) := (A ^ n) x
  let W (n : ℕ) := span K (v '' Iio n)
  have hmono : Monotone W := fun _ _ hab =>
    span_mono (image_mono (Iio_subset_Iio hab))
  have happ (n : ℕ) : A (v n) = v (n + 1) := by
    dsimp [v]
    rw [pow_succ']
    rfl
  have hstep : ∃ j ≤ Module.finrank K V, W j = W (j + 1) := by
    by_contra! hn
    have hdim : ∀ j ≤ Module.finrank K V + 1, j ≤ Module.finrank K (W j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have hlt : W j < W (j + 1) :=
          lt_of_le_of_ne (hmono (Nat.le_succ j)) (hn j (by omega))
        have := finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have := hdim (Module.finrank K V + 1) le_rfl
    have := Submodule.finrank_le (W (Module.finrank K V + 1))
    omega
  obtain ⟨j, hj, hstable⟩ := hstep
  have hclosed : W j ≤ (W j).comap A := by
    suffices W j ≤ (W (j + 1)).comap A by simpa only [← hstable] using this
    change span K (v '' Iio j) ≤ (W (j + 1)).comap A
    refine span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change A (v k) ∈ W (j + 1)
    rw [happ]
    exact subset_span ⟨k + 1, by simpa using Nat.succ_lt_succ hk, rfl⟩
  have hobs : W j ≤ observe.ker := by
    refine span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hz k (lt_of_lt_of_le hk hj)
  have hv : ∀ k, v k ∈ W j := by
    intro k
    induction k with
    | zero =>
      rw [hstable]
      exact subset_span ⟨0, Nat.zero_lt_succ j, rfl⟩
    | succ k ih =>
      rw [← happ k]
      exact hclosed ih
  exact fun i => hobs (hv i)
