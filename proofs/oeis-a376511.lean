import OMAStatements.S_oeis_a376511

open OMA.S_oeis_a376511

private theorem sopfr_ge_two_and_eq_three {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ sopfr m ∧ (sopfr m = 3 → m = 3) := by
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  cases hlist : m.primeFactorsList with
  | nil =>
      rw [hlist, List.prod_nil] at hprod
      omega
  | cons p ps =>
      have hp : 2 ≤ p :=
        (Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)).two_le
      rw [sopfr, hlist, List.sum_cons]
      refine ⟨by omega, ?_⟩
      intro hsum
      cases ps with
      | nil =>
          simp [hlist] at hprod
          simp at hsum
          omega
      | cons q qs =>
          have hq : 2 ≤ q :=
            (Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)).two_le
          rw [List.sum_cons] at hsum
          omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376511.main) := by
  rintro ⟨a, ⟨hstart, hstep⟩, hall⟩
  have hs : sopfr 3 = 3 := by
    rw [sopfr, Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
    rfl
  have hinvariant (n : ℕ) : 2 ≤ a n ∧ a n ≠ 3 := by
    induction n with
    | zero => simp [hstart]
    | succ n ih =>
        rcases hstep n with ⟨_, hfirst⟩ | ⟨hk, hleast⟩
        · have h := sopfr_ge_two_and_eq_three ih.1
          simpa only [hfirst] using And.intro h.1 (mt h.2 ih.2)
        · have hsum := hleast.1.2.1
          have hlarge : 4 ≤ sopfr (a (n + 1)) := by
            rw [hsum]
            change 2 * 2 ≤ _
            exact Nat.mul_le_mul hk ih.1
          constructor
          · by_contra h
            have hsmall : a (n + 1) = 0 ∨ a (n + 1) = 1 := by omega
            rcases hsmall with hval | hval <;> simp [hval, sopfr] at hlarge
          · intro hval
            rw [hval, hs] at hlarge
            omega
  obtain ⟨n, hn⟩ := hall 3 (by decide) 3 (by decide) hs
  exact (hinvariant n).2 hn
