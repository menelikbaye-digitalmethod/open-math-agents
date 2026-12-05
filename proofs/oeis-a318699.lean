import OMAStatements.S_oeis_a318699

/-! A318699 is a permutation of ℕ: injective by construction; by pigeonhole some digit recurs at odd indices, which forces every value of matching parity containing it, and this spreads to all digits and both parities. -/

open OMA.S_oeis_a318699

theorem sd (v : ℕ) : ∃ d < 10, d ∈ digits v :=
  ⟨v % 10, by omega, by
    rw [digits]; split
    · simp [*]
    · rw [Nat.digits_def' (by omega) (by omega)]; simp⟩

theorem ls {d e : ℕ} (hd : d < 10) (he : e < 10) (s : Finset ℕ) (r : ℕ) :
    ∃ x ∉ s, x % 2 = r % 2 ∧ d ∈ digits x ∧ e ∈ digits x := by
  obtain ⟨t, ht⟩ := s.bddAbove
  refine ⟨r % 2 + 10 * (e + 10 * (d + 10 * (t + 1))), fun h => by have := ht h; omega, by omega, ?_⟩
  rw [digits, if_neg (by omega), Nat.digits_add 10 (by omega) _ _ (by omega) (.inr (by omega)),
    Nat.digits_add 10 (by omega) _ _ he (.inr (by omega)),
    Nat.digits_add 10 (by omega) _ _ hd (.inr (by omega))]
  simp

abbrev E (n : ℕ) := eligible (state n).2 (a n) (n + 1)

theorem st (n : ℕ) : E n (a (n + 1)) ∧ ∀ m, E n m → a (n + 1) ≤ m := by
  classical
  obtain ⟨d, hd, h⟩ := sd (a n)
  obtain ⟨x, hx, hp, hxd, _⟩ := ls hd hd (state n).2 n
  have h : ∃ x, E n x := ⟨x, hx, by omega, d, h, hxd⟩
  have e : a (n + 1) = Nat.find h := dif_pos h
  exact e ▸ ⟨Nat.find_spec h, fun m => Nat.find_min' h⟩

theorem si (n x : ℕ) : x ∈ (state n).2 ↔ ∃ i < n + 1, a i = x := by
  induction n with
  | zero => simp [state, a, eq_comm]
  | succ n ih =>
    rw [show (state (n + 1)).2 = insert (a (n + 1)) (state n).2 from rfl, Finset.mem_insert, ih,
      Nat.exists_lt_succ_right (n := n + 1), eq_comm, or_comm]

theorem vp : ∀ n, a n % 2 = (n + 1) % 2
  | 0 => rfl
  | n + 1 => by have := (st n).1.2.1; omega

theorem vi : a.Injective := .of_lt_imp_ne fun i j h e => by
  cases j with
  | zero => omega
  | succ n => exact (st n).1.1 ((si n _).2 ⟨i, h, e⟩)

abbrev R (p d : ℕ) := ∀ N, ∃ n ≥ N, n % 2 = p % 2 ∧ d ∈ digits (a n)

theorem re : ∃ d < 10, R 1 d := by
  by_contra! h
  choose! N hN using fun d hd => not_forall.1 (h d hd)
  obtain ⟨d, hd, h⟩ := sd (a (2 * (Finset.range 10).sup N + 1))
  have := Finset.le_sup (f := N) (Finset.mem_range.2 hd)
  exact hN d hd ⟨_, by omega, by omega, h⟩

theorem fo {p d m : ℕ} (hr : R p d) (hm : m % 2 = p % 2) (hd : d ∈ digits m) : ∃ n, a n = m := by
  by_contra! h
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 vi.nat_tendsto_atTop (m + 1)
  obtain ⟨n, hn, hp, hnd⟩ := hr N
  have := (st n).2 m ⟨by simp [si, h], by omega, d, hnd, hd⟩
  have := hN (n + 1) (by omega)
  omega

theorem sp {p d e : ℕ} (hd : d < 10) (hr : R p d) (he : e < 10) : R (p + 1) e := by
  intro N
  obtain ⟨x, hx, hp, hd, hxe⟩ := ls hd he (state N).2 p
  obtain ⟨n, rfl⟩ := fo hr hp hd
  have := vp n
  exact ⟨n, by by_contra h; exact hx ((si N _).2 ⟨n, by omega, rfl⟩), by omega, hxe⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a318699.main := by
  obtain ⟨d, hd, h⟩ := re
  refine ⟨vi, fun m => ?_⟩
  obtain ⟨e, he, hm⟩ := sd m
  obtain h' | h' := m.mod_two_eq_zero_or_one
  · exact fo (sp hd h he) h' hm
  · exact fo (sp (by omega) (sp hd h (by omega : 0 < 10)) he) h' hm
