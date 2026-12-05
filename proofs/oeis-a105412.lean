import OMAStatements.S_oeis_a105412

/-! For offset two, overlapping twin prime pairs would yield three primes
with common difference two. At most one such triple can start above two. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105412.main) := by
  intro conjecture
  let p := Nat.nth Nat.Prime
  have hp (i : ℕ) : (p i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have finite : {k : ℕ | (p k + 2).Prime ∧ (p (k + 2) - 2).Prime}.Finite := by
    refine (Set.finite_le_nat 1).subset ?_
    intro k hk
    change (p k + 2).Prime ∧ (p (k + 2) - 2).Prime at hk
    change k ≤ 1
    by_contra! hlarge
    have hab : p k < p (k + 1) := mono (by omega)
    have hbc : p (k + 1) < p (k + 2) := mono (by omega)
    have h01 : p 0 < p 1 := mono (by omega)
    have h1k : p 1 < p k := mono hlarge
    have h0 : 2 ≤ p 0 := (hp 0).two_le
    have ha3 : 3 < p k := by omega
    have oa := (hp k).eq_two_or_odd.resolve_left (by omega)
    have ob := (hp (k + 1)).eq_two_or_odd.resolve_left (by omega)
    have oc := (hp (k + 2)).eq_two_or_odd.resolve_left (by omega)
    have first : p (k + 1) = p k + 2 := by
      have upper : p (k + 1) ≤ p k + 2 := by
        by_contra! hlt
        have hle : p k + 2 ≤ p k := Nat.le_nth_of_lt_nth_succ hlt hk.1
        omega
      omega
    have second : p (k + 2) = p k + 4 := by
      have hlt : p (k + 2) - 2 < p (k + 2) := by omega
      have hle : p (k + 2) - 2 ≤ p (k + 1) :=
        Nat.le_nth_of_lt_nth_succ (k := k + 1) hlt hk.2
      omega
    have multiple : 3 ∣ p k ∨ 3 ∣ p (k + 1) ∨ 3 ∣ p (k + 2) := by
      have remainder : p k % 3 < 3 := Nat.mod_lt _ (by decide)
      have division := Nat.mod_add_div (p k) 3
      by_cases zero : p k % 3 = 0
      · exact Or.inl ⟨p k / 3, by omega⟩
      by_cases one : p k % 3 = 1
      · exact Or.inr (Or.inl ⟨p k / 3 + 1, by omega⟩)
      · exact Or.inr (Or.inr ⟨p k / 3 + 2, by omega⟩)
    rcases multiple with ha | hb | hc
    · exact Nat.not_prime_of_dvd_of_lt ha (by decide) ha3 (hp k)
    · exact Nat.not_prime_of_dvd_of_lt hb (by decide) (by omega) (hp (k + 1))
    · exact Nat.not_prime_of_dvd_of_lt hc (by decide) (by omega) (hp (k + 2))
  exact conjecture 2 (by decide) finite
