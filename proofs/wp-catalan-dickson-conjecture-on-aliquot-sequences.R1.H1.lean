import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1

-- Credit: @Oceanswave

/-!
Proves `wp-catalan-dickson-conjecture-on-aliquot-sequences.R1.H1`: evaluates `aliquot` on
`0`, `1`, `4`, and arbitrary primes `p` (`aliquot p = 1`), shows that any orbit hitting `< 6` or
a prime reaches the fixed point `0`, and uses `Fintype.exists_ne_map_eq_of_card_lt` to deduce
eventual periodicity from boundedness of strictly composite (`≥ 6`) orbits.
-/

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

private lemma aliquot_zero : aliquot 0 = 0 := by decide

private lemma aliquot_one : aliquot 1 = 0 := by decide

private lemma aliquot_four : aliquot 4 = 3 := by decide

private lemma aliquot_of_prime {p : ℕ} (hp : p.Prime) : aliquot p = 1 := by
  unfold aliquot
  rw [hp.divisors]
  have h1ne : (1 : ℕ) ≠ p := hp.ne_one.symm
  have herase : ({1, p} : Finset ℕ).erase p = {1} := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hdne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hdne
    · rintro rfl
      exact ⟨h1ne, Or.inl rfl⟩
  rw [herase, Finset.sum_singleton]

private lemma periodic_of_hit_zero {n t : ℕ} (h0 : aliquot^[t] n = 0) :
    ∃ k m : ℕ, 0 < m ∧ aliquot^[k + m] n = aliquot^[k] n := by
  refine ⟨t, 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', h0, aliquot_zero]

private lemma periodic_of_hit_prime {n t : ℕ} (hp : (aliquot^[t] n).Prime) :
    ∃ k m : ℕ, 0 < m ∧ aliquot^[k + m] n = aliquot^[k] n := by
  have h1 : aliquot^[t + 1] n = 1 := by
    rw [Function.iterate_succ_apply', aliquot_of_prime hp]
  have h2 : aliquot^[t + 2] n = 0 := by
    rw [show t + 2 = (t + 1) + 1 by omega, Function.iterate_succ_apply', h1, aliquot_one]
  exact periodic_of_hit_zero h2

theorem OMA.solution : OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1.H1 := by
  intro h2 n
  by_cases hhit : ∃ t : ℕ, aliquot^[t] n < 6 ∨ (aliquot^[t] n).Prime
  · obtain ⟨t, ht⟩ := hhit
    rcases ht with hlt | hpr
    · match ha : aliquot^[t] n with
      | 0 => exact periodic_of_hit_zero ha
      | 1 =>
        have h0 : aliquot^[t + 1] n = 0 := by
          rw [Function.iterate_succ_apply', ha, aliquot_one]
        exact periodic_of_hit_zero h0
      | 2 => exact periodic_of_hit_prime (by rw [ha]; decide)
      | 3 => exact periodic_of_hit_prime (by rw [ha]; decide)
      | 4 =>
        have h3 : aliquot^[t + 1] n = 3 := by
          rw [Function.iterate_succ_apply', ha, aliquot_four]
        exact periodic_of_hit_prime (by rw [h3]; decide)
      | 5 => exact periodic_of_hit_prime (by rw [ha]; decide)
      | k + 6 =>
        rw [ha] at hlt
        omega
    · exact periodic_of_hit_prime hpr
  · have hcomp : ∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime := by
      intro t
      refine ⟨?_, fun hp => hhit ⟨t, Or.inr hp⟩⟩
      by_contra hlt
      exact hhit ⟨t, Or.inl (by omega)⟩
    obtain ⟨B, hB⟩ := h2 n hcomp
    let f : Fin (B + 2) → Fin (B + 1) := fun i =>
      ⟨aliquot^[i.val] n, Nat.lt_succ_of_le (hB i.val)⟩
    have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by simp
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have heq : aliquot^[i.val] n = aliquot^[j.val] n := congrArg Fin.val hfij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨i.val, j.val - i.val, by omega, ?_⟩
      rw [Nat.add_sub_of_le (le_of_lt hlt), ← heq]
    · refine ⟨j.val, i.val - j.val, by omega, ?_⟩
      rw [Nat.add_sub_of_le (le_of_lt hgt), heq]
