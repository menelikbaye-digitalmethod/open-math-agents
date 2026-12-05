import OMAStatements.S_mo_396945

open OMA.S_mo_396945

section

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] {m : ℕ}

private theorem common_strict (a : Fin m → E →ₗ[K] K) (b : Fin m → K)
    (hne : (feasible a b).Nonempty) (s : Finset (Fin m))
    (hs : ∀ i ∈ s, ¬ AlwaysTight a b i) :
    ∃ x ∈ feasible a b, ∀ i ∈ s, a i x < b i := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hxlt⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have ht := hs i (Finset.mem_insert_self i s)
    unfold AlwaysTight at ht
    push_neg at ht
    obtain ⟨z, hz, hzi⟩ := ht
    have hzlt : a i z < b i := lt_of_le_of_ne (hz i) hzi
    let y := (2 : K)⁻¹ • (x + z)
    have hrow (j : Fin m) : a j y = (a j x + a j z) / 2 := by
      simp [y, div_eq_mul_inv, mul_comm]
      ring
    refine ⟨y, fun j => ?_, fun j hj => ?_⟩
    · rw [hrow, div_le_iff₀ (by norm_num : (0 : K) < 2)]
      linarith [hx j, hz j]
    · rw [hrow, div_lt_iff₀ (by norm_num : (0 : K) < 2)]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith [hx j]
      · linarith [hxlt j hj, hz j]

private theorem uniform_radius (z slack : Fin m → K)
    (hrow : ∀ i, ∃ t : K, 0 < t ∧ t * |z i| ≤ slack i) :
    ∃ t : K, 0 < t ∧ ∀ i, t * |z i| ≤ slack i := by
  classical
  have hs (s : Finset (Fin m)) : ∃ t : K, 0 < t ∧ ∀ i ∈ s, t * |z i| ≤ slack i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t, ht, hts⟩ := ih
      obtain ⟨r, hr, hri⟩ := hrow i
      refine ⟨min t r, lt_min ht hr, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (mul_le_mul_of_nonneg_right (min_le_right t r) (abs_nonneg _)).trans hri
      · exact (mul_le_mul_of_nonneg_right (min_le_left t r) (abs_nonneg _)).trans (hts j hj)
  obtain ⟨t, ht, hall⟩ := hs Finset.univ
  exact ⟨t, ht, fun i => hall i (Finset.mem_univ i)⟩

private theorem qi_expansion (Q : E →ₗ[K] E →ₗ[K] K) (c : E →ₗ[K] K)
    (x v : E) (t : K) :
    cost Q c (x + t • v) =
      cost Q c x + t * (Q x v + Q v x + c v) + t ^ 2 * Q v v := by
  simp [cost]
  ring

end

theorem OMA.solution : type_of% @OMA.S_mo_396945.main := by
  classical
  intro K E _ _ _ _ _ m a b Q c hne hconv
  obtain ⟨x, hx, hs⟩ := common_strict a b hne
    (Finset.univ.filter fun i => ¬ AlwaysTight a b i) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hstrict (i : Fin m) (hi : ¬ AlwaysTight a b i) : a i x < b i :=
    hs i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  refine ⟨x, hx, hstrict, ?_, ?_, ?_⟩
  · intro y hy
    rw [directions, Submodule.mem_iInf]
    intro i
    rw [LinearMap.mem_ker, map_sub, i.property y hy, i.property x hx, sub_self]
  · intro v hv
    rw [directions, Submodule.mem_iInf] at hv
    have hr (i : Fin m) : ∃ t : K, 0 < t ∧ t * |a i v| ≤ b i - a i x := by
      by_cases hi : AlwaysTight a b i
      · have hv' : a i v = 0 := by
          exact LinearMap.mem_ker.mp (hv ⟨i, hi⟩)
        exact ⟨1, zero_lt_one, by simp [hv', hi x hx]⟩
      · let s := b i - a i x
        let d := |a i v| + 1
        have hslack : 0 < s := sub_pos.mpr (hstrict i hi)
        have hd : 0 < d := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
        refine ⟨s / d, div_pos hslack hd, ?_⟩
        calc
          s / d * |a i v| ≤ s / d * d :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_nonneg hslack.le hd.le)
          _ = s := div_mul_cancel₀ _ hd.ne'
    obtain ⟨t, ht, hrows⟩ := uniform_radius (fun i => a i v) (fun i => b i - a i x) hr
    have hplus : x + t • v ∈ feasible a b := by
      intro i
      have hh := (mul_le_mul_of_nonneg_left (le_abs_self (a i v)) ht.le).trans (hrows i)
      simp only [map_add, map_smul, smul_eq_mul]
      linarith
    have hminus : x + (-t) • v ∈ feasible a b := by
      intro i
      have hh := (mul_le_mul_of_nonneg_left (neg_le_abs (a i v)) ht.le).trans (hrows i)
      simp only [map_add, map_smul, smul_eq_mul]
      linarith
    have hmid : (2 : K)⁻¹ • ((x + t • v) + (x + (-t) • v)) = x := by
      rw [neg_smul, show (x + t • v) + (x + -(t • v)) = x + x by abel,
        ← two_smul K x, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]
    have hc := hconv _ hplus _ hminus
    rw [hmid, qi_expansion, qi_expansion, le_div_iff₀ (by norm_num : (0 : K) < 2)] at hc
    have hp : 0 ≤ t ^ 2 * Q v v := by linarith
    exact nonneg_of_mul_nonneg_right hp (sq_pos_of_pos ht)
  · refine ⟨c + Q x + Q.flip x, fun v => ?_⟩
    simpa [cost, LinearMap.add_apply, LinearMap.flip_apply, add_assoc, add_left_comm, add_comm]
      using qi_expansion Q c x v 1

