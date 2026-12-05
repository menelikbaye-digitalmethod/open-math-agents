import OMAStatements.S_oeis_a365861

namespace OMA.R_oeis_a365861_R2

open OMA.S_oeis_a365861

/-- Each semiprime has infinitely many admissible neighbors of opposite parity. -/
def H1 : Prop :=
  ∀ x : ℕ, IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

/-- Every even semiprime occurs in the walk. -/
def H2 : Prop :=
  ∀ k : ℕ, IsSemi k → k % 2 = 0 → ∃ n : ℕ, (terms n).getLastD 0 = k

theorem chosen_mem (h : H1) {n : ℕ} (hn : IsSemi ((terms n).getLastD 0)) :
    (terms (n + 1)).getLastD 0 ∈ {k : ℕ | IsSemi k ∧ k ∉ terms n ∧
      IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧ IsSemi (k + (terms n).getLastD 0)} := by
  rw [terms, List.getLastD_concat]
  apply Nat.sInf_mem
  obtain ⟨k, hk, hunused⟩ := (h _ hn).exists_notMem_finset (terms n).toFinset
  exact ⟨k, hk.1, by simpa using hunused, hk.2.2.1, hk.2.2.2⟩

theorem last_isSemi (h : H1) (n : ℕ) : IsSemi ((terms n).getLastD 0) := by
  induction n with
  | zero =>
    change ((2 : ℕ) ^ 2).primeFactorsList.length = 2
    rw [Nat.prime_two.primeFactorsList_pow, List.length_replicate]
  | succ n ih => exact (chosen_mem h ih).1

theorem last_mem_terms {i j : ℕ} (hij : i ≤ j) : (terms i).getLastD 0 ∈ terms j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp [terms]
  | succ j ih =>
    rcases lt_or_eq_of_le hij with hlt | heq
    · rw [terms, List.mem_append]
      exact Or.inl (ih (by omega))
    · subst i
      simp only [terms, List.getLastD_concat, List.mem_append, List.mem_singleton, or_true]

theorem mem_terms_is_last {k n : ℕ} (hk : k ∈ terms n) :
    ∃ i ≤ n, k = (terms i).getLastD 0 := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa [terms] using hk⟩
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | hk
    · obtain ⟨i, hi, heq⟩ := ih hk
      exact ⟨i, Nat.le_succ_of_le hi, heq⟩
    · refine ⟨n + 1, le_rfl, ?_⟩
      rwa [terms, List.getLastD_concat]

theorem last_ne_of_lt (h : H1) {i j : ℕ} (hij : i < j) :
    (terms i).getLastD 0 ≠ (terms j).getLastD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro heq
    have hm := last_mem_terms (j := j) (i := i) (by omega)
    exact (chosen_mem h (last_isSemi h j)).2.1 (heq ▸ hm)

theorem last_injective (h : H1) : Function.Injective (fun n => (terms n).getLastD 0) := by
  intro i j heq
  rcases lt_trichotomy i j with hlt | hsame | hlt
  · exact False.elim (last_ne_of_lt h hlt heq)
  · exact hsame
  · exact False.elim (last_ne_of_lt h hlt heq.symm)

/-- Every odd semiprime has infinitely many visited neighbors, by even coverage. -/
theorem odd_visits (hdegree : H1) (hcover : H2) {k : ℕ}
    (hk : IsSemi k) (hodd : k % 2 = 1) :
    {n : ℕ | k % 2 ≠ ((terms n).getLastD 0) % 2 ∧
      IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧
      IsSemi (k + (terms n).getLastD 0)}.Infinite := by
  intro hfinite
  apply hdegree k hk
  refine (hfinite.image (fun n => (terms n).getLastD 0)).subset ?_
  intro x hx
  have hxeven : x % 2 = 0 := by
    have hparity := hx.2.1
    omega
  obtain ⟨n, hn⟩ := hcover x hx.1 hxeven
  refine ⟨n, ?_, hn⟩
  change k % 2 ≠ ((terms n).getLastD 0) % 2 ∧
    IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧
    IsSemi (k + (terms n).getLastD 0)
  rw [hn, Nat.dist_comm k x, add_comm k x]
  exact ⟨Ne.symm hx.2.1, hx.2.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365861.main := by
  intro hdegree hcover
  refine ⟨?_, Set.Subset.antisymm ?_ ?_⟩
  · intro i hi j hj heq
    have h := last_injective hdegree (show (terms (i - 1)).getLastD 0 =
      (terms (j - 1)).getLastD 0 from heq)
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    omega
  · rintro k ⟨n, _, rfl⟩
    exact last_isSemi hdegree (n - 1)
  · intro k hk
    by_cases heven : k % 2 = 0
    · obtain ⟨n, hn⟩ := hcover k hk heven
      exact ⟨n + 1, by simp, by simpa [a] using hn⟩
    have hodd : k % 2 = 1 := by omega
    by_contra hmissing
    have hunused : ∀ n, k ∉ terms n := by
      intro n hm
      obtain ⟨i, _, hi⟩ := mem_terms_is_last hm
      apply hmissing
      refine ⟨i + 1, by simp, ?_⟩
      simpa [a] using hi.symm
    apply (odd_visits hdegree hcover hk hodd)
    refine Set.Finite.of_injOn (f := fun n => (terms (n + 1)).getLastD 0)
      (t := Set.Iic k) ?_ ((last_injective hdegree).comp Nat.succ_injective).injOn
      (Set.finite_Iic k)
    intro n hn
    change (terms (n + 1)).getLastD 0 ≤ k
    rw [terms, List.getLastD_concat]
    exact Nat.sInf_le ⟨hk, hunused n, hn.2.1, hn.2.2⟩

end OMA.R_oeis_a365861_R2
