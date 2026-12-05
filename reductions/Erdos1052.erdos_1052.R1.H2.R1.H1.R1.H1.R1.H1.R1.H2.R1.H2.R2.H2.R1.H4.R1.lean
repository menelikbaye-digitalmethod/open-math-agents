import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.
-- Credit: @devin (case-split analysis in scratch note h4-reduction).
--
-- The forced support F = {5,7,11,13,23,43,137,257,547} cannot be all of P: substituting
-- P = F in the balance equation gives `X * D = 2188 * prod (p+1)` with X = 2^a >= 2^262
-- and positive numeral D, a linear contradiction.  So P \ F is nonempty and has a least
-- element r.  Every odd prime factor c != 3 of r+1 is a smaller member of P (forward
-- propagation), hence forced; unique-source and the closed primes eliminate all of them
-- except possibly 5 and 13, so `r + 1 = 2^i * 3^j * d` with d squarefree over {5,13}.
-- The split is on the divisibility pattern of r+1: H1 neither, H2 only 5, H3 only 13,
-- H4 both.  Each child receives the least unforced prime and its pattern and can run a
-- specialized finite closure analysis.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1

/-- The least unforced prime consumes neither `5` nor `13`: its `{2,3}`-free part is `1`. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    ∀ r ∈ P, r ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) →
    (∀ s ∈ P, s ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) → r ≤ s) →
    ¬ 5 ∣ r + 1 → ¬ 13 ∣ r + 1 → False

/-- The least unforced prime consumes `5` but not `13`. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    ∀ r ∈ P, r ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) →
    (∀ s ∈ P, s ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) → r ≤ s) →
    5 ∣ r + 1 → ¬ 13 ∣ r + 1 → False

/-- The least unforced prime consumes `13` but not `5`. -/
def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    ∀ r ∈ P, r ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) →
    (∀ s ∈ P, s ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) → r ≤ s) →
    ¬ 5 ∣ r + 1 → 13 ∣ r + 1 → False

/-- The least unforced prime consumes both `5` and `13`. -/
def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    ∀ r ∈ P, r ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) →
    (∀ s ∈ P, s ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) → r ≤ s) →
    5 ∣ r + 1 → 13 ∣ r + 1 → False

private lemma prod_forced :
    ∏ p ∈ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ), p = 95332589587235 := by
  decide

private lemma prod_succ_forced :
    ∏ p ∈ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ), (p + 1) = 166147491299328 := by
  decide

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 a P ha262 ha16 ha48 ha112 hP0 hforced hclosed h7u hbud E
  classical
  have hPFne : P ≠ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) := by
    intro hPeq
    subst hPeq
    rw [prod_forced, prod_succ_forced, pow_succ] at E
    have hx : 2 ^ 262 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha262
    omega
  have hex : ∃ r ∈ P, r ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) := by
    by_contra h
    push_neg at h
    exact hPFne (Finset.Subset.antisymm h hforced)
  obtain ⟨r0, hr0P, hr0F⟩ := hex
  have hne2 : (P.filter (fun r => r ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ))).Nonempty :=
    ⟨r0, Finset.mem_filter.mpr ⟨hr0P, hr0F⟩⟩
  set T := P.filter (fun r => r ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ)) with hT
  have hrmem : T.min' hne2 ∈ T := Finset.min'_mem T hne2
  have hrminT : ∀ s ∈ T, T.min' hne2 ≤ s := fun s hs => Finset.min'_le T s hs
  have hrP : T.min' hne2 ∈ P := (Finset.mem_filter.mp hrmem).1
  have hrF : T.min' hne2 ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) :=
    (Finset.mem_filter.mp hrmem).2
  have hrmin : ∀ s ∈ P, s ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) →
      T.min' hne2 ≤ s := fun s hsP hsF => hrminT s (Finset.mem_filter.mpr ⟨hsP, hsF⟩)
  by_cases h5 : 5 ∣ T.min' hne2 + 1
  · by_cases h13 : 13 ∣ T.min' hne2 + 1
    · exact h4 a P ha262 ha16 ha48 ha112 hP0 hforced hclosed h7u hbud E _ hrP hrF hrmin h5 h13
    · exact h2 a P ha262 ha16 ha48 ha112 hP0 hforced hclosed h7u hbud E _ hrP hrF hrmin h5 h13
  · by_cases h13 : 13 ∣ T.min' hne2 + 1
    · exact h3 a P ha262 ha16 ha48 ha112 hP0 hforced hclosed h7u hbud E _ hrP hrF hrmin h5 h13
    · exact h1 a P ha262 ha16 ha48 ha112 hP0 hforced hclosed h7u hbud E _ hrP hrF hrmin h5 h13

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1
