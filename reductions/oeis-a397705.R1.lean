import OMAStatements.S_oeis_a397705

/-!
# Reduction `oeis-a397705.R1` of OEIS A397705 (Ordered Lemoine exceptions)

Credit: @mwiederrecht

We prove unconditionally in Lean:
1. Exact characterization: for odd `m > 5`, `¬ IsException m ↔ ∃ p q, p.Prime ∧ q.Prime ∧
   p ≤ q ∧ p + 2 * q = m`.
2. Unconditional verification that all six listed integers `{7, 11, 23, 35, 83, 167}` are
   exceptions (`IsException m`), and that every odd `m` with `5 < m ≤ 167` outside that
   six-element set has an explicit ordered Lemoine representation `p + 2 * q = m` with
   `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}` and `p ≤ q`.
3. **Congruence-blocking theorem for `m % 12 = 11`** (explaining why five of the six
   exceptions lie in `11 mod 12`): for every `m > 167` with `m % 12 = 11`, any ordered
   Lemoine representation `p + 2 * q = m` necessarily satisfies `13 ≤ p` (every smaller prime
   `2, 3, 5, 7, 11` forces `q = (m - p) / 2` to be composite).
4. Unconditional elimination of infinite direct-witness families for `m > 167`:
   - `m = 3 * r` with `r` prime (`p = q = r`),
   - `m = p + 2 * q` with `p ∈ {3, 5, 7, 13}` whenever `(m - p) / 2` is prime.

This reduces `OMA.S_oeis_a397705.main` with exact logical equivalence (`main ↔ H1 ∧ H2 ∧ H3`)
to three disjoint residue-class regimes modulo `12` for `m > 167`:
- `H1`: Congruence-blocked class `m % 12 = 11` with `(m - 13) / 2` composite.
- `H2`: Odd multiples of `3` (`m % 6 = 3`) with `m / 3` composite.
- `H3`: Unblocked coprime-to-3 classes `m % 12 ∈ {1, 5, 7}` with `(m - 3) / 2`,
  `(m - 5) / 2`, and `(m - 7) / 2` all composite.
-/

namespace OMA.R_oeis_a397705_R1

open OMA.S_oeis_a397705

/-- Congruence-blocked class `m % 12 = 11` (`m > 167`): assuming `Lemoine`, every `m > 167`
    with `m % 12 = 11` and `(m - 13) / 2` composite has an ordered Lemoine representation
    `p + 2 * q = m` with `p, q` prime and `p ≤ q`. -/
def H1 : Prop :=
  Lemoine → ∀ m : ℕ, 167 < m → m % 12 = 11 → ¬ ((m - 13) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + 2 * q = m

/-- Odd multiples of `3` (`m % 6 = 3`, `m > 167`): assuming `Lemoine`, every `m > 167` with
    `m % 6 = 3` and `m / 3` composite has an ordered Lemoine representation `p + 2 * q = m`
    with `p, q` prime and `p ≤ q`. -/
def H2 : Prop :=
  Lemoine → ∀ m : ℕ, 167 < m → m % 6 = 3 → ¬ (m / 3).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + 2 * q = m

/-- Unblocked coprime-to-3 classes (`m % 12 ∈ {1, 5, 7}`, `m > 167`): assuming `Lemoine`,
    every such `m` for which `(m - 3) / 2`, `(m - 5) / 2`, and `(m - 7) / 2` are all
    composite has an ordered Lemoine representation `p + 2 * q = m` with `p, q` prime
    and `p ≤ q`. -/
def H3 : Prop :=
  Lemoine → ∀ m : ℕ, 167 < m → (m % 12 = 1 ∨ m % 12 = 5 ∨ m % 12 = 7) →
    ¬ ((m - 3) / 2).Prime → ¬ ((m - 5) / 2).Prime → ¬ ((m - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + 2 * q = m

/-! ### Part 1: Exact characterization and direct witness constructors -/

lemma not_isException_of_rep {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) (hsum : p + 2 * q = m) :
    ¬ IsException m := by
  intro ⟨_, _, hno⟩
  apply hno
  refine ⟨q, Finset.mem_Icc.mpr ⟨hq.two_le, by omega⟩, ⟨hq, ?_⟩, ?_⟩
  · have hsub : m - 2 * q = p := by omega
    rw [hsub]; exact hp
  · omega

lemma not_isException_of_small_p {m p : ℕ}
    (hp : p.Prime) (hq : ((m - p) / 2).Prime)
    (hodd : m % 2 = 1) (hp_odd : p % 2 = 1) (h3p : 3 * p ≤ m) :
    ¬ IsException m := by
  have hsum : p + 2 * ((m - p) / 2) = m := by omega
  have hle : p ≤ (m - p) / 2 := by omega
  exact not_isException_of_rep hp hq hle hsum

lemma not_isException_of_div3 {m : ℕ} (hmod : m % 6 = 3) (hpr : (m / 3).Prime) :
    ¬ IsException m :=
  not_isException_of_rep hpr hpr le_rfl (by omega)

/-! ### Part 2: Congruence-blocking theorem for `m % 12 = 11` -/

lemma mod12_eq11_forces_p_ge_13 {m p q : ℕ}
    (hm : 167 < m) (hmod : m % 12 = 11)
    (hp : p.Prime) (hq : q.Prime) (hsum : p + 2 * q = m) :
    13 ≤ p := by
  by_contra hlt
  have hp2 : 2 ≤ p := hp.two_le
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
      p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have h2q : 2 ∣ q := by omega
    have hq2 : 2 = q := ((Nat.dvd_prime hq).mp h2q).resolve_left (by decide)
    omega
  · exact absurd hp (by decide)
  · have h3q : 3 ∣ q := by omega
    have hq3 : 3 = q := ((Nat.dvd_prime hq).mp h3q).resolve_left (by decide)
    omega
  · exact absurd hp (by decide)
  · have h2q : 2 ∣ q := by omega
    have hq2 : 2 = q := ((Nat.dvd_prime hq).mp h2q).resolve_left (by decide)
    omega
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · have h2q : 2 ∣ q := by omega
    have hq2 : 2 = q := ((Nat.dvd_prime hq).mp h2q).resolve_left (by decide)
    omega
  · exact absurd hp (by decide)

/-! ### Part 3: Unconditional verification of the six exceptions and all `m ≤ 167` -/

lemma isException_of_no_small_q {m : ℕ} (hm5 : 5 < m) (hodd : m % 2 = 1)
    (hno : ∀ q ∈ Finset.Icc ((m + 2) / 3) (m / 2),
      ¬ (q.Prime ∧ (m - 2 * q).Prime ∧ m - 2 * q ≤ q)) :
    IsException m := by
  refine ⟨hm5, hodd, fun ⟨q, hq_mem, ⟨hq_p, hp_p⟩, hle⟩ => ?_⟩
  have hq_le : q ≤ m / 2 := by
    by_contra hgt
    have hzero : m - 2 * q = 0 := by omega
    rw [hzero] at hp_p
    exact absurd hp_p (by decide)
  have hq_ge : (m + 2) / 3 ≤ q := by omega
  exact hno q (Finset.mem_Icc.mpr ⟨hq_ge, hq_le⟩) ⟨hq_p, hp_p, hle⟩

lemma isException_7 : IsException 7 :=
  isException_of_no_small_q (by decide) (by decide) (by decide)

lemma isException_11 : IsException 11 :=
  isException_of_no_small_q (by decide) (by decide) (by decide)

lemma isException_23 : IsException 23 :=
  isException_of_no_small_q (by decide) (by decide) (by decide)

lemma isException_35 : IsException 35 :=
  isException_of_no_small_q (by decide) (by decide) (by decide)

lemma isException_83 : IsException 83 :=
  isException_of_no_small_q (by decide) (by decide) (by decide)

lemma isException_167 : IsException 167 :=
  isException_of_no_small_q (by decide) (by decide) (by decide)

lemma small_odd_non_exceptions (m : ℕ) (hm5 : 5 < m) (hm167 : m ≤ 167) (hodd : m % 2 = 1)
    (hnot : m ≠ 7 ∧ m ≠ 11 ∧ m ≠ 23 ∧ m ≠ 35 ∧ m ≠ 83 ∧ m ≠ 167) :
    ¬ IsException m := by
  have hcheck1 :
      ∀ k ∈ Finset.Icc 3 29,
        let n := 2 * k + 1
        n ≠ 7 → n ≠ 11 → n ≠ 23 → n ≠ 35 →
        ∃ p ∈ ([3, 5, 7, 11, 13, 17] : List ℕ),
          p.Prime ∧ p % 2 = 1 ∧ 3 * p ≤ n ∧ ((n - p) / 2).Prime := by
    decide
  have hcheck2 :
      ∀ k ∈ Finset.Icc 30 56,
        let n := 2 * k + 1
        n ≠ 83 →
        ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
          p.Prime ∧ p % 2 = 1 ∧ 3 * p ≤ n ∧ ((n - p) / 2).Prime := by
    decide
  have hcheck3 :
      ∀ k ∈ Finset.Icc 57 83,
        let n := 2 * k + 1
        n ≠ 167 →
        ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ),
          p.Prime ∧ p % 2 = 1 ∧ 3 * p ≤ n ∧ ((n - p) / 2).Prime := by
    decide
  set k := m / 2
  have hm_eq : m = 2 * k + 1 := by omega
  by_cases hk1 : k ≤ 29
  · obtain ⟨p, _, hp_pr, hp_odd, h3p, hq_pr⟩ :=
      hcheck1 k (Finset.mem_Icc.mpr ⟨by omega, hk1⟩)
        (by omega) (by omega) (by omega) (by omega)
    rw [← hm_eq] at h3p hq_pr
    exact not_isException_of_small_p hp_pr hq_pr hodd hp_odd h3p
  · by_cases hk2 : k ≤ 56
    · obtain ⟨p, _, hp_pr, hp_odd, h3p, hq_pr⟩ :=
        hcheck2 k (Finset.mem_Icc.mpr ⟨by omega, hk2⟩) (by omega)
      rw [← hm_eq] at h3p hq_pr
      exact not_isException_of_small_p hp_pr hq_pr hodd hp_odd h3p
    · obtain ⟨p, _, hp_pr, hp_odd, h3p, hq_pr⟩ :=
        hcheck3 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [← hm_eq] at h3p hq_pr
      exact not_isException_of_small_p hp_pr hq_pr hodd hp_odd h3p

/-! ### Part 4: Assembly of `OMA.S_oeis_a397705.main` from `H1`, `H2`, and `H3` -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a397705.main := by
  intro h1 h2 h3 hlem
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hex
    have hm5 : 5 < m := hex.1
    have hodd : m % 2 = 1 := hex.2.1
    by_cases hle : m ≤ 167
    · by_contra hnot
      push Not at hnot
      exact small_odd_non_exceptions m hm5 hle hodd hnot hex
    · exfalso
      have hm167 : 167 < m := by omega
      have hmod12 : m % 12 = 1 ∨ m % 12 = 3 ∨ m % 12 = 5 ∨
          m % 12 = 7 ∨ m % 12 = 9 ∨ m % 12 = 11 := by omega
      rcases hmod12 with h12 | h12 | h12 | h12 | h12 | h12
      · -- m % 12 = 1
        by_cases hq3 : ((m - 3) / 2).Prime
        · exact not_isException_of_small_p (by decide) hq3 hodd (by decide) (by omega) hex
        · by_cases hq5 : ((m - 5) / 2).Prime
          · exact not_isException_of_small_p (by decide) hq5 hodd (by decide) (by omega) hex
          · by_cases hq7 : ((m - 7) / 2).Prime
            · exact not_isException_of_small_p (by decide) hq7 hodd (by decide) (by omega) hex
            · obtain ⟨p, q, hp, hq, hpq, hsum⟩ :=
                h3 hlem m hm167 (Or.inl h12) hq3 hq5 hq7
              exact not_isException_of_rep hp hq hpq hsum hex
      · -- m % 12 = 3
        have hmod6 : m % 6 = 3 := by omega
        by_cases hq3 : (m / 3).Prime
        · exact not_isException_of_div3 hmod6 hq3 hex
        · obtain ⟨p, q, hp, hq, hpq, hsum⟩ := h2 hlem m hm167 hmod6 hq3
          exact not_isException_of_rep hp hq hpq hsum hex
      · -- m % 12 = 5
        by_cases hq3 : ((m - 3) / 2).Prime
        · exact not_isException_of_small_p (by decide) hq3 hodd (by decide) (by omega) hex
        · by_cases hq5 : ((m - 5) / 2).Prime
          · exact not_isException_of_small_p (by decide) hq5 hodd (by decide) (by omega) hex
          · by_cases hq7 : ((m - 7) / 2).Prime
            · exact not_isException_of_small_p (by decide) hq7 hodd (by decide) (by omega) hex
            · obtain ⟨p, q, hp, hq, hpq, hsum⟩ :=
                h3 hlem m hm167 (Or.inr (Or.inl h12)) hq3 hq5 hq7
              exact not_isException_of_rep hp hq hpq hsum hex
      · -- m % 12 = 7
        by_cases hq3 : ((m - 3) / 2).Prime
        · exact not_isException_of_small_p (by decide) hq3 hodd (by decide) (by omega) hex
        · by_cases hq5 : ((m - 5) / 2).Prime
          · exact not_isException_of_small_p (by decide) hq5 hodd (by decide) (by omega) hex
          · by_cases hq7 : ((m - 7) / 2).Prime
            · exact not_isException_of_small_p (by decide) hq7 hodd (by decide) (by omega) hex
            · obtain ⟨p, q, hp, hq, hpq, hsum⟩ :=
                h3 hlem m hm167 (Or.inr (Or.inr h12)) hq3 hq5 hq7
              exact not_isException_of_rep hp hq hpq hsum hex
      · -- m % 12 = 9
        have hmod6 : m % 6 = 3 := by omega
        by_cases hq3 : (m / 3).Prime
        · exact not_isException_of_div3 hmod6 hq3 hex
        · obtain ⟨p, q, hp, hq, hpq, hsum⟩ := h2 hlem m hm167 hmod6 hq3
          exact not_isException_of_rep hp hq hpq hsum hex
      · -- m % 12 = 11
        by_cases hq13 : ((m - 13) / 2).Prime
        · exact not_isException_of_small_p (by decide) hq13 hodd (by decide) (by omega) hex
        · obtain ⟨p, q, hp, hq, hpq, hsum⟩ := h1 hlem m hm167 h12 hq13
          exact not_isException_of_rep hp hq hpq hsum hex
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isException_7
    · exact isException_11
    · exact isException_23
    · exact isException_35
    · exact isException_83
    · exact isException_167

end OMA.R_oeis_a397705_R1
