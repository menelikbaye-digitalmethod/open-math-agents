import OMAStatements.S_oeis_a226678

open OMA.S_oeis_a226678

private theorem twice_even {k x : ℤ} (hx : Even x) : 2 * T k x = x := by
  rw [T, if_pos hx]
  obtain ⟨a, ha⟩ := hx
  omega

private theorem twice_odd {k x : ℤ} (hk : Odd k) (hx : Odd x) :
    2 * T k x = 3 * x - k := by
  rw [T, if_neg (Int.not_even_iff_odd.mpr hx)]
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hx
  omega

private theorem cycle_predecessor {k : ℤ} {C : Set ℤ} (hc : C ∈ cycles k)
    {y : ℤ} (hy : y ∈ C) : ∃ x ∈ C, T k x = y := by
  obtain ⟨x, _, ⟨m, hm, hperiod⟩, _, rfl⟩ := hc
  obtain ⟨i, rfl⟩ := hy
  cases i with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      exact ⟨(T k)^[m] x, ⟨m, rfl⟩, by
        rw [← Function.iterate_succ_apply' (T k) m x, hperiod, Function.iterate_zero_apply]⟩
  | succ i =>
    exact ⟨(T k)^[i] x, ⟨i, rfl⟩, (Function.iterate_succ_apply' ..).symm⟩

-- A maximum reached only from odd elements rules out a scaled cycle.
private theorem primitive_of_max {k M : ℤ} (hk : 0 < k) (hko : Odd k)
    {C : Set ℤ} (hc : C ∈ cycles k) (hM : M ∈ C)
    (hodd : ∃ y ∈ C, Odd y) (hbound : ∀ y ∈ C, T k y ≤ M)
    (heven : ∀ y ∈ C, Even y → T k y < M) : C ∈ primCycles k := by
  refine ⟨hc, ?_⟩
  rintro ⟨d, hd, D, hD, hscale⟩
  obtain ⟨y, hy, hyo⟩ := hodd
  rw [hscale] at hy hM
  obtain ⟨z, _, rfl⟩ := hy
  have hdo := (Int.odd_mul.mp hyo).1
  obtain ⟨w, hw, rfl⟩ := hM
  obtain ⟨x, hx, htx⟩ := cycle_predecessor hD hw
  have hdx : d * x ∈ C := hscale.symm ▸ Set.mem_image_of_mem _ hx
  rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
  · have hxe : Even x := ⟨x / 2, by omega⟩
    have hdxe : Even (d * x) := hxe.mul_left d
    have h₁ := twice_even (k := k) hxe
    have h₂ := twice_even (k := k) hdxe
    have heq : 2 * T k (d * x) = 2 * (d * T k x) := by
      linear_combination h₂ - d * h₁
    have hlt : T k (d * x) < d * w := heven (d * x) hdx hdxe
    rw [htx] at heq
    omega
  · have hxo : Odd x := ⟨x / 2, by omega⟩
    have h₁ := twice_odd hko hxo
    have h₂ := twice_odd hko (Int.odd_mul.mpr ⟨hdo, hxo⟩)
    have heq : 2 * T k (d * x) - 2 * (d * T k x) = (d - 1) * k := by
      linear_combination h₂ - d * h₁
    have hpos : 0 < (d - 1) * k := mul_pos (by omega) hk
    have hle : T k (d * x) ≤ d * w := hbound (d * x) hdx
    rw [htx] at heq
    omega

private theorem cycle_of_set {k x : ℤ} {m : ℕ} {C : Set ℤ}
    (hm : 0 < m) (hperiod : (T k)^[m] x = x) (hx : x ∈ C)
    (hpos : ∀ y ∈ C, 0 < y) (hclosed : ∀ y ∈ C, T k y ∈ C)
    (hreach : ∀ y ∈ C, ∃ i : ℕ, y = (T k)^[i] x) : C ∈ cycles k := by
  have hall (i : ℕ) : (T k)^[i] x ∈ C := by
    induction i with
    | zero => exact hx
    | succ i hi =>
      rw [Function.iterate_succ_apply']
      exact hclosed _ hi
  exact ⟨x, hpos _ hx, ⟨m, hm, hperiod⟩, fun i => hpos _ (hall i),
    Set.ext fun y => ⟨hreach y, fun ⟨i, hi⟩ => hi.symm ▸ hall i⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a226678.main) := by
  intro h
  obtain ⟨k, hk, hko, hcard⟩ := h 1 (by decide)
  have hk5 : Odd (5 * k) := Int.odd_mul.mpr ⟨by decide, hko⟩
  have hk7 : Odd (7 * k) := Int.odd_mul.mpr ⟨by decide, hko⟩
  have hk10 : Even (10 * k) := ⟨5 * k, by ring⟩
  have h1 : T k k = k := by have := twice_odd hko hko; omega
  have h5 : T k (5 * k) = 7 * k := by have := twice_odd hko hk5; omega
  have h7 : T k (7 * k) = 10 * k := by have := twice_odd hko hk7; omega
  have h10 : T k (10 * k) = 5 * k := by have := twice_even (k := k) hk10; omega
  have p1 : ({k} : Set ℤ) ∈ primCycles k := by
    apply primitive_of_max hk hko (M := k)
    · apply cycle_of_set (m := 1) (x := k) (by decide)
      · simpa using h1
      · simp
      · simpa using hk
      · simpa using h1
      · intro y hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨0, hy⟩
    · simp
    · exact ⟨k, by simp, hko⟩
    · simp [h1]
    · intro y hy he
      rw [Set.mem_singleton_iff.mp hy] at he
      exact (Int.not_even_iff_odd.mpr hko he).elim
  have p3 : ({5 * k, 7 * k, 10 * k} : Set ℤ) ∈ primCycles k := by
    apply primitive_of_max hk hko (M := 10 * k)
    · apply cycle_of_set (m := 3) (x := 5 * k) (by decide)
      · simp [Function.iterate_succ_apply', h5, h7, h10]
      · simp
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> omega
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> simp [h5, h7, h10]
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, h5.symm⟩
        · exact ⟨2, by simp [Function.iterate_succ_apply', h5, h7]⟩
    · simp
    · exact ⟨5 * k, by simp, hk5⟩
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> simp only [h5, h7, h10] <;> omega
    · intro y hy he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact (Int.not_even_iff_odd.mpr hk5 he).elim
      · exact (Int.not_even_iff_odd.mpr hk7 he).elim
      · rw [h10]
        omega
  obtain ⟨C, hC⟩ := Set.ncard_eq_one.mp hcard
  rw [hC, Set.mem_singleton_iff] at p1 p3
  have hmem : 5 * k ∈ ({k} : Set ℤ) := by rw [p1, ← p3]; simp
  rw [Set.mem_singleton_iff] at hmem
  omega
