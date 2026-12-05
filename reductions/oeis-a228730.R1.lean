import OMAStatements.S_oeis_a228730

/-!
# A228730: omitted patterns and bounded gaps

Credit: @flash631

The greedy sequence is injective because every finite prefix has an unused successor
whose sum with the last term is a palindrome. In fact, the palindromes `10^(k+1) + 1`
yield candidate successors as large as needed.

For surjectivity, suppose some number is omitted. Translating an omitted progression
together with its shift by 2 lengthens the progression by one term. After making this
progression long enough, translating it together with its shift by 11 fills both parities
on the overlap. This gives omitted intervals of any finite length, contradicting a uniform
bound on the distance to the next attained value.
-/

namespace OMA.R_oeis_a228730_R1

open OMA.S_oeis_a228730 (IsPal pre a)

/-- For each of the two shifts, a finite omitted pattern and its shifted copy can be
translated together arbitrarily far out while remaining omitted. -/
def H1 : Prop :=
  ∀ (d : ℕ), d = 2 ∨ d = 11 → ∀ (F : Finset ℕ),
    (∀ x ∈ F, ¬ (∃ i : ℕ, a i = x)) → ∀ B : ℕ,
    ∃ k ≥ B, ∀ x ∈ F,
      (¬ (∃ i : ℕ, a i = k + x)) ∧ (¬ (∃ i : ℕ, a i = k + x + d))

/-- Every interval `[n, n + L]` contains a value of the sequence, for a uniform `L`. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, ∃ j ≤ L, ∃ i : ℕ, a i = n + j

section Auxiliary

private theorem isPal_ten_pow_succ_add_one (k : ℕ) : IsPal (10 ^ (k + 1) + 1) := by
  have hd : Nat.digits 10 (10 ^ (k + 1) + 1) = 1 :: (List.replicate k 0 ++ [1]) := by
    rw [Nat.add_comm, pow_succ', Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    have h := Nat.digits_base_pow_mul (b := 10) (k := k) (m := 1) (by decide) (by decide)
    simpa using h
  unfold IsPal
  rw [hd, List.reverse_cons, List.reverse_append, List.reverse_replicate]
  rfl

private theorem exists_isPal_add_gt (x bound : ℕ) : ∃ m, bound < m ∧ IsPal (x + m) := by
  let k := (Nat.digits 10 (x + bound)).length
  have hpow : x + bound < 10 ^ k := Nat.lt_base_pow_length_digits (by decide)
  have hlarge : x + bound < 10 ^ (k + 1) + 1 := by
    rw [pow_succ]
    omega
  refine ⟨10 ^ (k + 1) + 1 - x, by omega, ?_⟩
  have hsum : x + (10 ^ (k + 1) + 1 - x) = 10 ^ (k + 1) + 1 := by omega
  rw [hsum]
  exact isPal_ten_pow_succ_add_one k

private theorem greedy_candidates_nonempty (p : List ℕ) (x : ℕ) :
    {m : ℕ | m ∉ p ∧ IsPal (x + m)}.Nonempty := by
  obtain ⟨m, hlarge, hpal⟩ := exists_isPal_add_gt x p.sum
  refine ⟨m, ?_, hpal⟩
  intro hm
  have hle : m ≤ p.sum := by
    clear hlarge
    induction p with
    | nil => simp at hm
    | cons b p ih =>
        simp only [List.mem_cons, List.sum_cons] at hm ⊢
        rcases hm with rfl | hm
        · omega
        · have := ih hm
          omega
  exact (not_lt_of_ge hle) hlarge

private theorem pre_succ_eq_append (n : ℕ) : pre (n + 1) = pre n ++ [a (n + 1)] := by
  simp [a, pre]

private theorem a_succ_eq_inf (n : ℕ) :
    a (n + 1) = sInf {m : ℕ | m ∉ pre n ∧ IsPal (a n + m)} := by
  simp [a, pre]

private theorem a_succ_spec (n : ℕ) : a (n + 1) ∉ pre n ∧ IsPal (a n + a (n + 1)) := by
  have hn := greedy_candidates_nonempty (pre n) (a n)
  have h := Nat.sInf_mem hn
  rw [← a_succ_eq_inf n] at h
  exact h

private theorem mem_pre_iff {n m : ℕ} : m ∈ pre n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero => simp [a, pre, eq_comm]
  | succ n ih =>
      rw [pre_succ_eq_append, List.mem_append, ih]
      simp only [List.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
        · exact ⟨n + 1, le_rfl, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases heq : i = n + 1
        · subst i
          exact Or.inr rfl
        · exact Or.inl ⟨i, by omega, rfl⟩

private theorem a_mem_pre_of_le {m n : ℕ} (hmn : m ≤ n) : a m ∈ pre n :=
  mem_pre_iff.mpr ⟨m, hmn, rfl⟩

private theorem a_ne_of_lt {m n : ℕ} (hmn : m < n) : a m ≠ a n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro heq
  exact (a_succ_spec n).1 (heq ▸ a_mem_pre_of_le (by omega : m ≤ n))

private theorem a_injective : Function.Injective a := by
  intro m n heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact a_ne_of_lt hlt heq
  · exact a_ne_of_lt hgt heq.symm

/-- The shift by 2 extends an omitted progression by one term. -/
private theorem exists_omitted_two_progression (hShift : H1)
    (x : ℕ) (hx : ¬ (∃ i : ℕ, a i = x)) (m : ℕ) :
    ∃ b, ∀ j < m + 1, ¬ (∃ i : ℕ, a i = b + 2 * j) := by
  induction m with
  | zero =>
      refine ⟨x, fun j hj => ?_⟩
      have : j = 0 := by omega
      simpa [this] using hx
  | succ m ih =>
      obtain ⟨b, hb⟩ := ih
      let F := (Finset.range (m + 1)).image (fun j => b + 2 * j)
      have hF : ∀ y ∈ F, ¬ (∃ i : ℕ, a i = y) := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        exact hb j (Finset.mem_range.mp hj)
      obtain ⟨k, _, hk⟩ := hShift 2 (Or.inl rfl) F hF 0
      refine ⟨k + b, fun j hj => ?_⟩
      cases j with
      | zero =>
          have hy : b + 2 * 0 ∈ F :=
            Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
          simpa using (hk (b + 2 * 0) hy).1
      | succ j =>
          have hy : b + 2 * j ∈ F :=
            Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
          have hIndex : k + b + 2 * (j + 1) = k + (b + 2 * j) + 2 := by omega
          rw [hIndex]
          exact (hk (b + 2 * j) hy).2

/-- The shift by 11 supplies the opposite parity on the overlap. -/
private theorem exists_omitted_interval (hShift : H1)
    (x : ℕ) (hx : ¬ (∃ i : ℕ, a i = x)) (L : ℕ) :
    ∃ n, ∀ j ≤ L, ¬ (∃ i : ℕ, a i = n + j) := by
  obtain ⟨b, hb⟩ := exists_omitted_two_progression hShift x hx (L + 11)
  let F := (Finset.range (L + 11 + 1)).image (fun j => b + 2 * j)
  have hF : ∀ y ∈ F, ¬ (∃ i : ℕ, a i = y) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hb j (Finset.mem_range.mp hj)
  obtain ⟨k, _, hk⟩ := hShift 11 (Or.inr rfl) F hF 0
  refine ⟨k + b + 11, fun j hj => ?_⟩
  by_cases hEven : (11 + j) % 2 = 0
  · have hy : b + 2 * ((11 + j) / 2) ∈ F :=
      Finset.mem_image.mpr ⟨(11 + j) / 2, Finset.mem_range.mpr (by omega), rfl⟩
    have hIndex : k + b + 11 + j = k + (b + 2 * ((11 + j) / 2)) := by omega
    rw [hIndex]
    exact (hk _ hy).1
  · have hy : b + 2 * (j / 2) ∈ F :=
      Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), rfl⟩
    have hIndex : k + b + 11 + j = k + (b + 2 * (j / 2)) + 11 := by omega
    rw [hIndex]
    exact (hk _ hy).2

end Auxiliary

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228730.main := by
  intro hShift hBound
  refine ⟨a_injective, ?_⟩
  intro x
  by_contra hMiss
  obtain ⟨L, hL⟩ := hBound
  obtain ⟨n, hn⟩ := exists_omitted_interval hShift x hMiss L
  obtain ⟨j, hj, i, hi⟩ := hL n
  exact hn j hj ⟨i, hi⟩

end OMA.R_oeis_a228730_R1
