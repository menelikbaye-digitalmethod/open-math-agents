import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

/-!
# No separate argument is needed for a centraliser of order `8`

Reduction `R2.H3.R1` of the step `R2.H3` (no centraliser of order `8` in a minimal counterexample
to the `S₃`-conjecture for solvable groups).

Zhang's proof (J. Zhang, *Finite groups with many conjugate elements*, J. Algebra 170 (1994),
608–624, Theorem 16) never excludes a centraliser of order `8`.  His final count of class lengths
uses only

* Lemma 3: no centraliser of order `2`, `3`, `4`, `5`;
* Theorems 13 and 15: no centraliser of order `6` or `10`;
* Theorem 14: no centraliser of order `9`;
* Lemma 9: no centraliser of order `3 ^ k * 5`,

and already contradicts the class equation.  So in a minimal counterexample the hypotheses of the
step are contradictory as soon as these facts are available, and the statement about `8` follows.

The count used here is a little cruder than Zhang's and needs Lemma 9 only for `15`, `45`, `135`:
the reciprocals of all divisors of a `{2,3,5}`-number sum to less than `15 / 4`, while
`1 + 1/2 + 1/3 + 1/4 + 1/5 + 1/6 + 1/9 + 1/10 + 1/15 + 1/45 + 1/135 = 1489 / 540`, and
`1 + 1489 / 540 > 15 / 4`.  The orders `1, 2, 3, 4, 5` are excluded by lemmas of the parent
reduction.

* `H1` is the statement of the sibling step on `6` and `10` (Zhang, Theorems 13 and 15).
* `H2` is the statement of the sibling step on `9` (Zhang, Theorem 14).
* `H3` is Zhang's Lemma 9 for groups with pairwise distinct class sizes.
-/

-- Credit: @CameronTofer

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1

/-- No centraliser of order `6` or `10` in a minimal counterexample of `{2,3,5}`-order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 3600 ∣ Nat.card G →
    ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 6 ∧
      Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 10

/-- No centraliser of order `9` in a minimal counterexample of `{2,3,5}`-order. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 3600 ∣ Nat.card G →
    ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 9

/-- Zhang's Lemma 9: in a finite solvable group with pairwise distinct class sizes no centraliser
has order `3 ^ k * 5` with `k ≥ 1`. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G],
    ConjugacyClassSizes.HasDistinctConjClassSizes (G := G) →
    ∀ (x : G) (k : ℕ), Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 3 ^ (k + 1) * 5

theorem main : H1 → H2 → H3 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H3 := by
  intro h1 h2 h3 G _ _ _ _ h ih hs h3600 x _
  classical
  exfalso
  obtain ⟨a, b, c, hG⟩ := hs
  have h16 : 16 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
  have hbad : ¬ Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [Nat.card_perm, Nat.card_fin] at hc
    rw [hc] at h3600
    revert h3600
    decide
  have hn0 : 2 ^ a * 3 ^ (b + 3) * 5 ^ c ≠ 0 := by positivity
  have hdvd : Nat.card G ∣ 2 ^ a * 3 ^ (b + 3) * 5 ^ c := ⟨27, by rw [hG]; ring⟩
  have h540 : 540 ∣ 2 ^ a * 3 ^ (b + 3) * 5 ^ c := by
    have h20 : 20 ∣ Nat.card G := Dvd.dvd.trans (by norm_num) h3600
    obtain ⟨t, ht⟩ := h20
    exact ⟨t, by rw [show 2 ^ a * 3 ^ (b + 3) * 5 ^ c = 27 * (2 ^ a * 3 ^ b * 5 ^ c) by ring,
      ← hG, ht]; ring⟩
  have hsub : ({1, 2, 3, 4, 5, 6, 9, 10, 15, 45, 135} : Finset ℕ) ⊆
      (2 ^ a * 3 ^ (b + 3) * 5 ^ c).divisors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Nat.mem_divisors]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Dvd.dvd.trans (by norm_num) h540, hn0⟩
  have hmiss : ∀ g : G, Nat.card (Subgroup.centralizer ({g} : Set G)) ∉
      ({1, 2, 3, 4, 5, 6, 9, 10, 15, 45, 135} : Finset ℕ) := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with e | e | e | e | e | e | e | e | e | e | e
    · have hbot := Subgroup.card_eq_one.mp e
      have hgm : g ∈ Subgroup.centralizer ({g} : Set G) :=
        Subgroup.mem_centralizer_singleton_iff.mpr rfl
      rw [hbot] at hgm
      have hg1 : g = 1 := Subgroup.mem_bot.mp hgm
      obtain ⟨y, hy⟩ := exists_ne (1 : G)
      have hyc : y ∈ Subgroup.centralizer ({g} : Set G) := by
        rw [hg1]
        exact Subgroup.mem_centralizer_singleton_iff.mpr (by rw [mul_one, one_mul])
      rw [hbot] at hyc
      exact hy (Subgroup.mem_bot.mp hyc)
    · exact hbad
        (OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.nonempty_mulEquiv_perm_three_of_card_centralizer_eq_two
          h e)
    · exact hbad
        (OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.nonempty_mulEquiv_perm_three_of_card_centralizer_eq_three
          h e)
    · obtain ⟨P, hP⟩ :=
        OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.exists_sylow_two_card_le_eight_of_centralizer_four
          h e
      have hd := P.pow_dvd_card_of_pow_dvd_card (n := 4) h16
      have hl := Nat.le_of_dvd Nat.card_pos hd
      omega
    · exact
        OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.card_centralizer_ne_prime_of_five_le
          h Nat.prime_five (by decide) g e
    · exact (h1 G h ih ⟨a, b, c, hG⟩ h3600 g).1 e
    · exact h2 G h ih ⟨a, b, c, hG⟩ h3600 g e
    · exact (h1 G h ih ⟨a, b, c, hG⟩ h3600 g).2 e
    · exact h3 G h g 0 (e.trans (by norm_num))
    · exact h3 G h g 1 (e.trans (by norm_num))
    · exact h3 G h g 2 (e.trans (by norm_num))
  have key :=
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.one_add_sum_forbidden_le
      h hn0 hdvd _ hsub hmiss
  have hsum : ∑ d ∈ ({1, 2, 3, 4, 5, 6, 9, 10, 15, 45, 135} : Finset ℕ), (1 : ℚ) / d =
      1489 / 540 := by
    norm_num [Finset.sum_insert]
  have hsig : ((ArithmeticFunction.sigma 1 (2 ^ a * 3 ^ (b + 3) * 5 ^ c) : ℕ) : ℚ) /
      ((2 ^ a * 3 ^ (b + 3) * 5 ^ c : ℕ) : ℚ) < 15 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hb :=
      OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.sigma_bound a (b + 3) c
    have h' : ((4 * ArithmeticFunction.sigma 1 (2 ^ a * 3 ^ (b + 3) * 5 ^ c) : ℕ) : ℚ) <
        ((15 * (2 ^ a * 3 ^ (b + 3) * 5 ^ c) : ℕ) : ℚ) := by
      exact_mod_cast hb
    push_cast at h' ⊢
    linarith
  rw [hsum] at key
  linarith

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1
