import OMAReductions.R_oeis_a164734_R1

-- Proof of oeis-a164734.R1.H2: upper bound on n-digit Kaprekar 2-cycles (OEIS A164734).
-- Credit: @GusEllerm

/-!
Upper bound for OEIS A164734 (`OMA.R_oeis_a164734_R1.H2`): for every `n : ℕ`, the number `a n`
of `n`-digit 2-cycles of the unpadded base-10 Kaprekar map `kap` is at most the `n`-th
coefficient of Kimura's generating function
`x^5 + x^13 / (1 - x^2) + x^16 / ((1 - x^7)(1 - x^9)(1 - x^14))`.

Following Dolan's classification of base-10 Kaprekar 2-cycles by digit-count vectors:
- Any `n`-digit 2-cycle `{C, D}` induces mutually inverse `KapStep n cC cD` and `KapStep n cD cC`
  on the unpadded base-10 digit counts `cC, cD`.
- If `ell cC = 1` or `ell cD = 1`, the cycle belongs to Family 1 (`n = 5`).
- Otherwise `2 ≤ ell cC = ell cD`, both `cC 9 > 0` and `cD 9 > 0`, and either:
  * `minDigit cC = minDigit cD`, forcing Family 3 (`n = 16 + 7a + 9b + 14c`), or
  * `minDigit cD < minDigit cC` (or symmetrically `minDigit cC < minDigit cD`), forcing
    Family 2 (`n = 2k + 13`, `k ≥ 0`).
- Finally, each classified family injects into a finite tag set whose cardinality matches
  the `n`-th coefficient of Kimura's power series.
-/

open OMA.S_oeis_a164734

namespace H2Core

/-! ## Section 1: Locked H2Core API -/

/-- Digit multiplicity of `d` in the unpadded base-10 representation of `x`. -/
def digitCount (x d : ℕ) : ℕ :=
  (Nat.digits 10 x).count d

/-- Cumulative top/bottom prefix sums for a digit-count vector `c : ℕ → ℕ`.
    In descending order `y_0 ≥ ... ≥ y_{n-1}`:
      `y_i = u ↔ TS c u ≤ i ∧ i < TE c u`,
      `y_{n-1-i} = v ↔ BS c v ≤ i ∧ i < BE c v`. -/
def TS (c : ℕ → ℕ) (u : ℕ) : ℕ := ∑ j ∈ Finset.Ico (u + 1) 10, c j
def TE (c : ℕ → ℕ) (u : ℕ) : ℕ := ∑ j ∈ Finset.Ico u 10, c j
def BS (c : ℕ → ℕ) (v : ℕ) : ℕ := ∑ j ∈ Finset.range v, c j
def BE (c : ℕ → ℕ) (v : ℕ) : ℕ := ∑ j ∈ Finset.range (v + 1), c j

/-- Number of index positions `i` where top digit is `u` and bottom digit is `v`.
    For `u > v`, this automatically lies inside `[0, n / 2)` with NO clamping needed. -/
def pairCount (c : ℕ → ℕ) (u v : ℕ) : ℕ :=
  min (TE c u) (BE c v) - max (TS c u) (BS c v)

/-- Multiplicity `m_d(c)` of positive digit difference `d ∈ {1..9}` (0 outside). -/
def diffMult (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  if d = 0 ∨ 10 ≤ d then 0
  else ∑ v ∈ Finset.range (10 - d), pairCount c (v + d) v

/-- Number of positive digit differences `ℓ(c) = ∑_{d=1}^9 m_d(c)`. -/
def ell (c : ℕ → ℕ) : ℕ :=
  ∑ d ∈ Finset.Ico 1 10, diffMult c d

/-- Largest positive digit difference `d_1(c)` (0 if `ell c = 0`). -/
def maxDiff (c : ℕ → ℕ) : ℕ :=
  if 0 < diffMult c 9 then 9
  else if 0 < diffMult c 8 then 8
  else if 0 < diffMult c 7 then 7
  else if 0 < diffMult c 6 then 6
  else if 0 < diffMult c 5 then 5
  else if 0 < diffMult c 4 then 4
  else if 0 < diffMult c 3 then 3
  else if 0 < diffMult c 2 then 2
  else if 0 < diffMult c 1 then 1
  else 0

/-- Smallest positive digit difference `d_ℓ(c)` (0 if `ell c = 0`). -/
def minDiff (c : ℕ → ℕ) : ℕ :=
  if 0 < diffMult c 1 then 1
  else if 0 < diffMult c 2 then 2
  else if 0 < diffMult c 3 then 3
  else if 0 < diffMult c 4 then 4
  else if 0 < diffMult c 5 then 5
  else if 0 < diffMult c 6 then 6
  else if 0 < diffMult c 7 then 7
  else if 0 < diffMult c 8 then 8
  else if 0 < diffMult c 9 then 9
  else 0

/-- Smallest digit in `0..9` occurring in `c` (10 if none). -/
def minDigit (c : ℕ → ℕ) : ℕ :=
  if 0 < c 0 then 0
  else if 0 < c 1 then 1
  else if 0 < c 2 then 2
  else if 0 < c 3 then 3
  else if 0 < c 4 then 4
  else if 0 < c 5 then 5
  else if 0 < c 6 then 6
  else if 0 < c 7 then 7
  else if 0 < c 8 then 8
  else if 0 < c 9 then 9
  else 10

/-- Largest digit in `0..9` occurring in `c` (0 if none). -/
def maxDigit (c : ℕ → ℕ) : ℕ :=
  if 0 < c 9 then 9
  else if 0 < c 8 then 8
  else if 0 < c 7 then 7
  else if 0 < c 6 then 6
  else if 0 < c 5 then 5
  else if 0 < c 4 then 4
  else if 0 < c 3 then 3
  else if 0 < c 2 then 2
  else if 0 < c 1 then 1
  else 0

/-- A valid `n`-digit count vector supported on `{0..9}`. -/
structure ValidCount (n : ℕ) (c : ℕ → ℕ) : Prop where
  sum_eq : (∑ k ∈ Finset.range 10, c k) = n
  zero_above : ∀ k, 10 ≤ k → c k = 0

/-- Abstract Kaprekar step `cIn ↦ cOut` for `n`-digit numbers.
    Subtraction-free `ℕ` form of the Master Digit-Count Formula (1), valid for ALL `ℓ ≥ 1`. -/
structure KapStep (n : ℕ) (cIn cOut : ℕ → ℕ) : Prop where
  validIn : ValidCount n cIn
  validOut : ValidCount n cOut
  ell_pos : 0 < ell cIn
  ell_one_ge_two : ell cIn = 1 → 2 ≤ maxDiff cIn
  count_eq : ∀ k < 10,
    cOut k + (if k = 9 - maxDiff cIn then 1 else 0) + (if k = minDiff cIn then 1 else 0) =
      diffMult cIn k + diffMult cIn (9 - k) +
      (if k = 9 then n - 2 * ell cIn else 0) +
      (if k = 10 - maxDiff cIn then 1 else 0) +
      (if k = minDiff cIn - 1 then 1 else 0)

/-- Explicit digit-count vectors for the 3 Mayne-Shapiro-Van Cott / Dolan families. -/
def fam1CountVecA : ℕ → ℕ
  | 3 => 1 | 5 => 3 | 9 => 1 | _ => 0

def fam1CountVecB : ℕ → ℕ
  | 4 => 1 | 5 => 1 | 9 => 3 | _ => 0

def fam2CountVecA (k : ℕ) : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 3 => k + 2 | 4 => 2 | 5 => 2 | 6 => k + 3 | 9 => 2 | _ => 0

def fam2CountVecB (k : ℕ) : ℕ → ℕ
  | 0 => 1 | 2 => 3 | 3 => k + 2 | 6 => k + 2 | 7 => 2 | 8 => 2 | 9 => 1 | _ => 0

def fam3CountVec (z u v : ℕ) : ℕ → ℕ
  | 1 => z - u - v | 2 => z + v | 3 => z - v | 4 => z | 5 => z
  | 6 => z - v | 7 => z + v | 8 => z - u - v | 9 => z | _ => 0

/-- Classification target: unordered pair `{cC, cD}` belongs to Family 1, 2, or 3. -/
def InClassifiedFamily (n : ℕ) (cC cD : ℕ → ℕ) : Prop :=
  (n = 5 ∧ ((cC = fam1CountVecA ∧ cD = fam1CountVecB) ∨
            (cC = fam1CountVecB ∧ cD = fam1CountVecA))) ∨
  (∃ k : ℕ, n = 2 * k + 13 ∧
            ((cC = fam2CountVecA k ∧ cD = fam2CountVecB k) ∨
             (cC = fam2CountVecB k ∧ cD = fam2CountVecA k))) ∨
  (∃ u v z : ℕ, u < v ∧ u + v < z ∧ 9 * z = n + 2 * u + 2 * v ∧
            ((cC = fam3CountVec z u v ∧ cD = fam3CountVec z v u) ∨
             (cC = fam3CountVec z v u ∧ cD = fam3CountVec z u v)))

/-! ## Section 2: Utility Lemmas on Prefix Sums, pairCount, and diffMult -/

lemma InClassifiedFamily.symm {n : ℕ} {cC cD : ℕ → ℕ}
    (h : InClassifiedFamily n cC cD) : InClassifiedFamily n cD cC := by
  rcases h with ⟨hn, h1 | h1⟩ | ⟨k, hn, h2 | h2⟩ | ⟨u, v, z, huv, huvz, hn, h3 | h3⟩
  · exact Or.inl ⟨hn, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact Or.inl ⟨hn, Or.inl ⟨h1.2, h1.1⟩⟩
  · exact Or.inr (Or.inl ⟨k, hn, Or.inr ⟨h2.2, h2.1⟩⟩)
  · exact Or.inr (Or.inl ⟨k, hn, Or.inl ⟨h2.2, h2.1⟩⟩)
  · exact Or.inr (Or.inr ⟨u, v, z, huv, huvz, hn, Or.inr ⟨h3.2, h3.1⟩⟩)
  · exact Or.inr (Or.inr ⟨u, v, z, huv, huvz, hn, Or.inl ⟨h3.2, h3.1⟩⟩)

lemma ValidCount.sum_expand {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) :
    c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 = n := by
  have hs := h.sum_eq
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
  lia

lemma ValidCount.eq_iff {n : ℕ} {c1 c2 : ℕ → ℕ} (h1 : ValidCount n c1) (h2 : ValidCount n c2) :
    c1 = c2 ↔ ∀ k < 10, c1 k = c2 k := by
  constructor
  · rintro rfl k _
    rfl
  · intro hk
    funext k
    by_cases hlt : k < 10
    · exact hk k hlt
    · rw [h1.zero_above k (by lia), h2.zero_above k (by lia)]

lemma ell_expand (c : ℕ → ℕ) :
    ell c = diffMult c 1 + diffMult c 2 + diffMult c 3 + diffMult c 4 +
            diffMult c 5 + diffMult c 6 + diffMult c 7 + diffMult c 8 + diffMult c 9 := by
  unfold ell
  have h1 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 9) (diffMult c)
  have h2 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 8) (diffMult c)
  have h3 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 7) (diffMult c)
  have h4 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 6) (diffMult c)
  have h5 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 5) (diffMult c)
  have h6 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 4) (diffMult c)
  have h7 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 3) (diffMult c)
  have h8 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 2) (diffMult c)
  have h9 := Finset.sum_Ico_succ_top (by decide : 1 ≤ 1) (diffMult c)
  simp only [Nat.reduceAdd, Finset.Ico_self, Finset.sum_empty, zero_add] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  lia

lemma diffMult_le_ell (c : ℕ → ℕ) {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    diffMult c d ≤ ell c := by
  unfold ell
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hd1, by lia⟩)

lemma diffMult_add_le_ell (c : ℕ → ℕ) {d1 d2 : ℕ}
    (h1 : 1 ≤ d1) (h1' : d1 ≤ 9) (h2 : 1 ≤ d2) (h2' : d2 ≤ 9) (hne : d1 ≠ d2) :
    diffMult c d1 + diffMult c d2 ≤ ell c := by
  unfold ell
  have hsub : ({d1, d2} : Finset ℕ) ⊆ Finset.Ico 1 10 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Ico]; lia
  have hsum := Finset.sum_le_sum_of_subset (f := diffMult c) hsub
  rwa [Finset.sum_pair hne] at hsum

lemma TE_add_BS_eq {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {k : ℕ} (hk : k ≤ 10) :
    TE c k + BS c k = n := by
  unfold TE BS
  rw [add_comm, Finset.sum_range_add_sum_Ico c hk, h.sum_eq]

lemma TS_add_BE_eq {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {k : ℕ} (hk : k < 10) :
    TS c k + BE c k = n :=
  TE_add_BS_eq h (by lia : k + 1 ≤ 10)

lemma TE_eq_TS_add {c : ℕ → ℕ} {u : ℕ} (hu : u < 10) : TE c u = TS c u + c u := by
  unfold TE TS
  rw [Finset.sum_eq_sum_Ico_succ_bot hu, add_comm]

lemma BE_eq_BS_add {c : ℕ → ℕ} {v : ℕ} : BE c v = BS c v + c v := by
  unfold BE BS
  exact Finset.sum_range_succ c v

lemma TS_eq_TE_succ {c : ℕ → ℕ} {u : ℕ} : TS c u = TE c (u + 1) := rfl

lemma BS_zero (c : ℕ → ℕ) : BS c 0 = 0 := by simp [BS]
lemma TE_ten (c : ℕ → ℕ) : TE c 10 = 0 := by simp [TE]
lemma TS_nine (c : ℕ → ℕ) : TS c 9 = 0 := by simp [TS]

lemma BS_mono {c : ℕ → ℕ} {u v : ℕ} (h : u ≤ v) : BS c u ≤ BS c v :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma BE_mono {c : ℕ → ℕ} {u v : ℕ} (h : u ≤ v) : BE c u ≤ BE c v :=
  BS_mono (Nat.succ_le_succ h)

lemma TE_anti {c : ℕ → ℕ} {u v : ℕ} (h : u ≤ v) : TE c v ≤ TE c u :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h le_rfl)

lemma TS_anti {c : ℕ → ℕ} {u v : ℕ} (h : u ≤ v) : TS c v ≤ TS c u :=
  TE_anti (Nat.succ_le_succ h)

lemma BS_expand_succ (c : ℕ → ℕ) (v : ℕ) : BS c (v + 1) = BS c v + c v :=
  Finset.sum_range_succ c v

lemma TE_expand (c : ℕ → ℕ) :
    TE c 9 = c 9 ∧ TE c 8 = c 8 + c 9 ∧ TE c 7 = c 7 + c 8 + c 9 ∧
    TE c 6 = c 6 + c 7 + c 8 + c 9 ∧ TE c 5 = c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TE c 4 = c 4 + c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TE c 3 = c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TE c 2 = c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TE c 1 = c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TE c 0 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 := by
  have h9 : TE c 9 = c 9 := by rw [TE_eq_TS_add (by lia), TS_nine, zero_add]
  have h8 : TE c 8 = TE c 9 + c 8 := TE_eq_TS_add (by lia)
  have h7 : TE c 7 = TE c 8 + c 7 := TE_eq_TS_add (by lia)
  have h6 : TE c 6 = TE c 7 + c 6 := TE_eq_TS_add (by lia)
  have h5 : TE c 5 = TE c 6 + c 5 := TE_eq_TS_add (by lia)
  have h4 : TE c 4 = TE c 5 + c 4 := TE_eq_TS_add (by lia)
  have h3 : TE c 3 = TE c 4 + c 3 := TE_eq_TS_add (by lia)
  have h2 : TE c 2 = TE c 3 + c 2 := TE_eq_TS_add (by lia)
  have h1 : TE c 1 = TE c 2 + c 1 := TE_eq_TS_add (by lia)
  have h0 : TE c 0 = TE c 1 + c 0 := TE_eq_TS_add (by lia)
  lia

lemma BS_expand (c : ℕ → ℕ) :
    BS c 0 = 0 ∧ BS c 1 = c 0 ∧ BS c 2 = c 0 + c 1 ∧ BS c 3 = c 0 + c 1 + c 2 ∧
    BS c 4 = c 0 + c 1 + c 2 + c 3 ∧ BS c 5 = c 0 + c 1 + c 2 + c 3 + c 4 ∧
    BS c 6 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 ∧
    BS c 7 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 ∧
    BS c 8 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 ∧
    BS c 9 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 := by
  have h0 : BS c 0 = 0 := BS_zero c
  have h1 : BS c 1 = BS c 0 + c 0 := BS_expand_succ c 0
  have h2 : BS c 2 = BS c 1 + c 1 := BS_expand_succ c 1
  have h3 : BS c 3 = BS c 2 + c 2 := BS_expand_succ c 2
  have h4 : BS c 4 = BS c 3 + c 3 := BS_expand_succ c 3
  have h5 : BS c 5 = BS c 4 + c 4 := BS_expand_succ c 4
  have h6 : BS c 6 = BS c 5 + c 5 := BS_expand_succ c 5
  have h7 : BS c 7 = BS c 6 + c 6 := BS_expand_succ c 6
  have h8 : BS c 8 = BS c 7 + c 7 := BS_expand_succ c 7
  have h9 : BS c 9 = BS c 8 + c 8 := BS_expand_succ c 8
  lia

lemma TS_expand (c : ℕ → ℕ) :
    TS c 9 = 0 ∧ TS c 8 = c 9 ∧ TS c 7 = c 8 + c 9 ∧ TS c 6 = c 7 + c 8 + c 9 ∧
    TS c 5 = c 6 + c 7 + c 8 + c 9 ∧ TS c 4 = c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TS c 3 = c 4 + c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TS c 2 = c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TS c 1 = c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 ∧
    TS c 0 = c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 := by
  have := TE_expand c
  exact ⟨TS_nine c, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1,
    this.2.2.2.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1⟩

lemma BE_expand (c : ℕ → ℕ) :
    BE c 0 = c 0 ∧ BE c 1 = c 0 + c 1 ∧ BE c 2 = c 0 + c 1 + c 2 ∧
    BE c 3 = c 0 + c 1 + c 2 + c 3 ∧ BE c 4 = c 0 + c 1 + c 2 + c 3 + c 4 ∧
    BE c 5 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 ∧
    BE c 6 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 ∧
    BE c 7 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 ∧
    BE c 8 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 := by
  have := BS_expand c
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
    this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2⟩

private lemma TE_nine (c : ℕ → ℕ) : TE c 9 = c 9 := (TE_expand c).1
private lemma TE_eight (c : ℕ → ℕ) : TE c 8 = c 8 + c 9 := (TE_expand c).2.1
private lemma TE_seven (c : ℕ → ℕ) : TE c 7 = c 7 + c 8 + c 9 := (TE_expand c).2.2.1
private lemma TE_six (c : ℕ → ℕ) : TE c 6 = c 6 + c 7 + c 8 + c 9 := (TE_expand c).2.2.2.1
private lemma TE_five (c : ℕ → ℕ) : TE c 5 = c 5 + c 6 + c 7 + c 8 + c 9 := (TE_expand c).2.2.2.2.1
private lemma TS_eight (c : ℕ → ℕ) : TS c 8 = c 9 := (TS_expand c).2.1
private lemma TS_seven (c : ℕ → ℕ) : TS c 7 = c 8 + c 9 := (TS_expand c).2.2.1
private lemma TS_six (c : ℕ → ℕ) : TS c 6 = c 7 + c 8 + c 9 := (TS_expand c).2.2.2.1
private lemma TS_five (c : ℕ → ℕ) : TS c 5 = c 6 + c 7 + c 8 + c 9 := (TS_expand c).2.2.2.2.1
private lemma TS_four (c : ℕ → ℕ) : TS c 4 = c 5 + c 6 + c 7 + c 8 + c 9 := (TS_expand c).2.2.2.2.2.1
private lemma TS_three (c : ℕ → ℕ) : TS c 3 = c 4 + c 5 + c 6 + c 7 + c 8 + c 9 := (TS_expand c).2.2.2.2.2.2.1
private lemma TS_two (c : ℕ → ℕ) : TS c 2 = c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 := (TS_expand c).2.2.2.2.2.2.2.1
private lemma BS_one (c : ℕ → ℕ) : BS c 1 = c 0 := (BS_expand c).2.1
private lemma BS_two (c : ℕ → ℕ) : BS c 2 = c 0 + c 1 := (BS_expand c).2.2.1
private lemma BS_three (c : ℕ → ℕ) : BS c 3 = c 0 + c 1 + c 2 := (BS_expand c).2.2.2.1
private lemma BS_four (c : ℕ → ℕ) : BS c 4 = c 0 + c 1 + c 2 + c 3 := (BS_expand c).2.2.2.2.1
private lemma BS_five (c : ℕ → ℕ) : BS c 5 = c 0 + c 1 + c 2 + c 3 + c 4 := (BS_expand c).2.2.2.2.2.1
private lemma BE_zero (c : ℕ → ℕ) : BE c 0 = c 0 := (BE_expand c).1
private lemma BE_one (c : ℕ → ℕ) : BE c 1 = c 0 + c 1 := (BE_expand c).2.1
private lemma BE_two (c : ℕ → ℕ) : BE c 2 = c 0 + c 1 + c 2 := (BE_expand c).2.2.1
private lemma BE_three (c : ℕ → ℕ) : BE c 3 = c 0 + c 1 + c 2 + c 3 := (BE_expand c).2.2.2.1
private lemma BE_four (c : ℕ → ℕ) : BE c 4 = c 0 + c 1 + c 2 + c 3 + c 4 := (BE_expand c).2.2.2.2.1
private lemma BE_five (c : ℕ → ℕ) : BE c 5 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 := (BE_expand c).2.2.2.2.2.1

private lemma fam1CountVecA_zero_above {k : ℕ} (hk : 10 ≤ k) : fam1CountVecA k = 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | lia | rfl

private lemma fam1CountVecB_zero_above {k : ℕ} (hk : 10 ≤ k) : fam1CountVecB k = 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | lia | rfl

private lemma fam3CountVec_zero_above (z u v : ℕ) {k : ℕ} (hk : 10 ≤ k) :
    fam3CountVec z u v k = 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | lia | rfl

lemma diffMult_zero (c : ℕ → ℕ) : diffMult c 0 = 0 := by simp [diffMult]
lemma diffMult_of_ge_ten (c : ℕ → ℕ) {d : ℕ} (hd : 10 ≤ d) : diffMult c d = 0 := by
  simp [diffMult, hd]

lemma interval_inter_add (a b c x y : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (min b y - max a x) + (min c y - max b x) = min c y - max a x := by lia

lemma pairCount_add_top (c : ℕ → ℕ) {u v : ℕ} (hu : u + 1 < 10) :
    pairCount c (u + 1) v + pairCount c u v =
      min (TE c u) (BE c v) - max (TS c (u + 1)) (BS c v) := by
  unfold pairCount
  have h1 : TS c (u + 1) ≤ TE c (u + 1) := by rw [TE_eq_TS_add hu]; lia
  have h2 : TE c (u + 1) = TS c u := rfl
  have h3 : TS c u ≤ TE c u := by rw [TE_eq_TS_add (by lia)]; lia
  rw [h2]
  exact interval_inter_add (TS c (u + 1)) (TS c u) (TE c u) (BS c v) (BE c v)
    (by lia) h3

lemma pairCount_eq_zero_of_le_top {c : ℕ → ℕ} {u v : ℕ} (h : TE c u ≤ BS c v) :
    pairCount c u v = 0 := by
  unfold pairCount; lia

lemma pairCount_eq_zero_of_le_bot {c : ℕ → ℕ} {u v : ℕ} (h : BE c v ≤ TS c u) :
    pairCount c u v = 0 := by
  unfold pairCount; lia

lemma pairCount_eq_zero_of_left_zero {c : ℕ → ℕ} {u v : ℕ} (hu : u < 10) (h : c u = 0) :
    pairCount c u v = 0 := by
  unfold pairCount
  rw [TE_eq_TS_add hu, h]
  lia

lemma pairCount_eq_zero_of_right_zero {c : ℕ → ℕ} {u v : ℕ} (h : c v = 0) :
    pairCount c u v = 0 := by
  unfold pairCount
  rw [BE_eq_BS_add, h]
  lia

lemma pairCount_pos_iff {c : ℕ → ℕ} {u v : ℕ} :
    0 < pairCount c u v ↔ TS c u < BE c v ∧ BS c v < TE c u ∧ TS c u < TE c u ∧ BS c v < BE c v := by
  unfold pairCount
  rw [Nat.sub_pos_iff_lt, max_lt_iff, lt_min_iff, lt_min_iff]
  tauto

lemma pairCount_pos_iff' {c : ℕ → ℕ} {u v : ℕ} (hu : u < 10) :
    0 < pairCount c u v ↔ TS c u < BE c v ∧ BS c v < TE c u ∧ 0 < c u ∧ 0 < c v := by
  rw [pairCount_pos_iff, TE_eq_TS_add hu, BE_eq_BS_add]
  simp only [Nat.lt_add_right_iff_pos]

lemma pairCount_le_diffMult {c : ℕ → ℕ} {u v : ℕ} (hvu : v < u) (hu : u < 10) :
    pairCount c u v ≤ diffMult c (u - v) := by
  unfold diffMult
  rw [if_neg (by lia)]
  have hmem : v ∈ Finset.range (10 - (u - v)) := Finset.mem_range.mpr (by lia)
  have hle := Finset.single_le_sum (f := fun w => pairCount c (w + (u - v)) w)
    (fun _ _ => Nat.zero_le _) hmem
  rwa [show v + (u - v) = u by lia] at hle

lemma pairCount_eq_zero_of_diffMult_eq_zero {c : ℕ → ℕ} {u v : ℕ} (hvu : v < u) (hu : u < 10)
    (h : diffMult c (u - v) = 0) : pairCount c u v = 0 := by
  have hle := pairCount_le_diffMult (c := c) hvu hu
  lia

lemma pairCount_eq_zero_of_upper {c : ℕ → ℕ} {u v : ℕ} (huv : u + v < 9)
    (hS : BE c (8 - u) ≤ TS c u) : pairCount c u v = 0 :=
  pairCount_eq_zero_of_le_bot ((BE_mono (by lia : v ≤ 8 - u)).trans hS)

lemma diffMult_one (c : ℕ → ℕ) :
    diffMult c 1 = pairCount c 1 0 + pairCount c 2 1 + pairCount c 3 2 + pairCount c 4 3 +
      pairCount c 5 4 + pairCount c 6 5 + pairCount c 7 6 + pairCount c 8 7 + pairCount c 9 8 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_two (c : ℕ → ℕ) :
    diffMult c 2 = pairCount c 2 0 + pairCount c 3 1 + pairCount c 4 2 + pairCount c 5 3 +
      pairCount c 6 4 + pairCount c 7 5 + pairCount c 8 6 + pairCount c 9 7 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_three (c : ℕ → ℕ) :
    diffMult c 3 = pairCount c 3 0 + pairCount c 4 1 + pairCount c 5 2 + pairCount c 6 3 +
      pairCount c 7 4 + pairCount c 8 5 + pairCount c 9 6 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_four (c : ℕ → ℕ) :
    diffMult c 4 = pairCount c 4 0 + pairCount c 5 1 + pairCount c 6 2 + pairCount c 7 3 +
      pairCount c 8 4 + pairCount c 9 5 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_five (c : ℕ → ℕ) :
    diffMult c 5 = pairCount c 5 0 + pairCount c 6 1 + pairCount c 7 2 + pairCount c 8 3 +
      pairCount c 9 4 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_six (c : ℕ → ℕ) :
    diffMult c 6 = pairCount c 6 0 + pairCount c 7 1 + pairCount c 8 2 + pairCount c 9 3 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_seven (c : ℕ → ℕ) :
    diffMult c 7 = pairCount c 7 0 + pairCount c 8 1 + pairCount c 9 2 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_eight (c : ℕ → ℕ) :
    diffMult c 8 = pairCount c 8 0 + pairCount c 9 1 := by
  simp [diffMult, Finset.sum_range_succ]

lemma diffMult_nine (c : ℕ → ℕ) :
    diffMult c 9 = pairCount c 9 0 := by
  simp [diffMult]

/-! ## Section 3: Sorted Digit List Construction and Index-Pairing Characterization -/

/-- Ascending concatenation of `c 0` zeros, ..., `c (k - 1)` copies of `k - 1`. -/
def prefixAsc (c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => prefixAsc c k ++ List.replicate (c k) k

def sortedAscOfCount (c : ℕ → ℕ) : List ℕ := prefixAsc c 10
def sortedDescOfCount (c : ℕ → ℕ) : List ℕ := (sortedAscOfCount c).reverse

lemma length_prefixAsc (c : ℕ → ℕ) (k : ℕ) : (prefixAsc c k).length = BS c k := by
  induction k with
  | zero => simp [prefixAsc, BS]
  | succ k ih =>
    simp [prefixAsc, ih, BS, Finset.sum_range_succ]

lemma count_prefixAsc (c : ℕ → ℕ) (k d : ℕ) :
    (prefixAsc c k).count d = if d < k then c d else 0 := by
  induction k with
  | zero => simp [prefixAsc]
  | succ k ih =>
    simp only [prefixAsc, List.count_append, ih, List.count_replicate]
    by_cases hdk : d = k
    · subst hdk; simp
    · have hbeq : (k == d) = false := beq_false_of_ne (Ne.symm hdk)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
      by_cases hlt : d < k
      · rw [if_pos hlt, if_pos (by lia)]
      · rw [if_neg hlt, if_neg (by lia)]

lemma mem_prefixAsc_lt (c : ℕ → ℕ) (k x : ℕ) (hx : x ∈ prefixAsc c k) : x < k := by
  induction k with
  | zero => simp [prefixAsc] at hx
  | succ k ih =>
    simp only [prefixAsc, List.mem_append, List.mem_replicate] at hx
    rcases hx with h1 | ⟨_, hx_eq⟩
    · exact Nat.lt_succ_of_lt (ih h1)
    · rw [hx_eq]; exact Nat.lt_succ_self k

lemma pairwise_prefixAsc (c : ℕ → ℕ) (k : ℕ) : (prefixAsc c k).Pairwise (· ≤ ·) := by
  induction k with
  | zero => simp [prefixAsc]
  | succ k ih =>
    rw [prefixAsc, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]
    exact le_of_lt (mem_prefixAsc_lt c k a ha)

lemma getD_append_left {l1 l2 : List ℕ} {i : ℕ} (hi : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; lia),
      List.getElem_append_left hi,
      List.getD_eq_getElem _ _ hi]

lemma getD_append_right {l1 l2 : List ℕ} {i : ℕ} (hi : l1.length ≤ i) (hi2 : i < l1.length + l2.length) :
    (l1 ++ l2).getD i 0 = l2.getD (i - l1.length) 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; lia),
      List.getElem_append_right hi,
      List.getD_eq_getElem _ _ (by lia)]

lemma getD_prefixAsc_iff (c : ℕ → ℕ) (k i v : ℕ) (hi : i < BS c k) (hv : v < k) :
    (prefixAsc c k).getD i 0 = v ↔ BS c v ≤ i ∧ i < BE c v := by
  induction k with
  | zero => simp [BS] at hi
  | succ k ih =>
    have hlen : (prefixAsc c k).length = BS c k := length_prefixAsc c k
    have htot : (prefixAsc c k).length + (List.replicate (c k) k).length = BS c (k + 1) := by
      rw [hlen, List.length_replicate, BS_expand_succ]
    by_cases hlt : i < BS c k
    · rw [prefixAsc, getD_append_left (by lia)]
      by_cases hvk : v < k
      · exact ih hlt hvk
      · have hveq : v = k := by lia
        subst v
        constructor
        · intro heq
          have hmem : (prefixAsc c k)[i]'(by lia) ∈ prefixAsc c k := List.getElem_mem _
          have hltv := mem_prefixAsc_lt c k _ hmem
          rw [List.getD_eq_getElem _ _ (by lia)] at heq
          lia
        · intro ⟨h1, _⟩; lia
    · have hrep : (List.replicate (c k) k).length = c k := List.length_replicate
      have hBS_succ : BS c (k + 1) = BS c k + c k := BS_expand_succ c k
      rw [prefixAsc, getD_append_right (by lia) (by lia)]
      rw [List.getD_eq_getElem _ _ (by lia), List.getElem_replicate]
      constructor
      · intro hkv
        subst v
        exact ⟨by lia, by rw [BE_eq_BS_add]; lia⟩
      · intro ⟨h1, h2⟩
        by_contra hne
        have hvk : v < k := by lia
        have hle : BE c v ≤ BS c k := BS_mono (by lia : v + 1 ≤ k)
        lia

lemma length_sortedAscOfCount {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) :
    (sortedAscOfCount c).length = n := by
  rw [sortedAscOfCount, length_prefixAsc, BS, h.sum_eq]

lemma length_sortedDescOfCount {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) :
    (sortedDescOfCount c).length = n := by
  rw [sortedDescOfCount, List.length_reverse, length_sortedAscOfCount h]

lemma count_sortedAscOfCount {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (d : ℕ) :
    (sortedAscOfCount c).count d = c d := by
  rw [sortedAscOfCount, count_prefixAsc]
  by_cases hd : d < 10
  · rw [if_pos hd]
  · rw [if_neg hd, h.zero_above d (by lia)]

lemma getD_sortedAsc_lt {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i : ℕ} (hi : i < n) :
    (sortedAscOfCount c).getD i 0 < 10 := by
  have hlen : i < (sortedAscOfCount c).length := by rw [length_sortedAscOfCount h]; exact hi
  rw [List.getD_eq_getElem _ _ hlen]
  exact mem_prefixAsc_lt c 10 _ (List.getElem_mem hlen)

lemma getD_sortedDesc_eq_sortedAsc {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i : ℕ} (hi : i < n) :
    (sortedDescOfCount c).getD i 0 = (sortedAscOfCount c).getD (n - 1 - i) 0 := by
  have hlenA : (sortedAscOfCount c).length = n := length_sortedAscOfCount h
  have hlenD : (sortedDescOfCount c).length = n := length_sortedDescOfCount h
  rw [List.getD_eq_getElem _ _ (by lia : i < (sortedDescOfCount c).length),
      List.getD_eq_getElem _ _ (by lia : n - 1 - i < (sortedAscOfCount c).length)]
  simp only [sortedDescOfCount, List.getElem_reverse, hlenA]

lemma getD_sortedDesc_lt {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i : ℕ} (hi : i < n) :
    (sortedDescOfCount c).getD i 0 < 10 := by
  rw [getD_sortedDesc_eq_sortedAsc h hi]
  exact getD_sortedAsc_lt h (by lia)

lemma getD_sortedAsc_iff {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i v : ℕ}
    (hi : i < n) (hv : v < 10) :
    (sortedAscOfCount c).getD i 0 = v ↔ BS c v ≤ i ∧ i < BE c v :=
  getD_prefixAsc_iff c 10 i v (by rw [BS, h.sum_eq]; exact hi) hv

lemma getD_sortedDesc_iff {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i u : ℕ}
    (hi : i < n) (hu : u < 10) :
    (sortedDescOfCount c).getD i 0 = u ↔ TS c u ≤ i ∧ i < TE c u := by
  rw [getD_sortedDesc_eq_sortedAsc h hi, getD_sortedAsc_iff h (by lia) hu]
  have h1 := TE_add_BS_eq h (by lia : u ≤ 10)
  have h2 := TS_add_BE_eq h hu
  lia

lemma sortedAsc_mono {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) :
    (sortedAscOfCount c).getD i 0 ≤ (sortedAscOfCount c).getD j 0 := by
  have hlen : (prefixAsc c 10).length = n := length_sortedAscOfCount h
  change (prefixAsc c 10).getD i 0 ≤ (prefixAsc c 10).getD j 0
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
  have hpw := pairwise_prefixAsc c 10
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i j (by lia) (by lia) hlt

lemma sortedDesc_anti {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) :
    (sortedDescOfCount c).getD j 0 ≤ (sortedDescOfCount c).getD i 0 := by
  rw [getD_sortedDesc_eq_sortedAsc h hj, getD_sortedDesc_eq_sortedAsc h (by lia)]
  exact sortedAsc_mono h (by lia) (by lia)

lemma pairCount_eq_card_filter {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {u v : ℕ}
    (hu : u < 10) (hv : v < 10) :
    pairCount c u v =
      ((Finset.range n).filter (fun i =>
        (sortedDescOfCount c).getD i 0 = u ∧ (sortedAscOfCount c).getD i 0 = v)).card := by
  have hTE : TE c u ≤ n := by have := TE_add_BS_eq h (by lia : u ≤ 10); lia
  have hBE : BE c v ≤ n := by have := TS_add_BE_eq h hv; lia
  have hset : (Finset.range n).filter (fun i =>
      (sortedDescOfCount c).getD i 0 = u ∧ (sortedAscOfCount c).getD i 0 = v) =
      Finset.Ico (max (TS c u) (BS c v)) (min (TE c u) (BE c v)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hD, hA⟩
      rw [getD_sortedDesc_iff h hi hu] at hD
      rw [getD_sortedAsc_iff h hi hv] at hA
      lia
    · rintro ⟨h1, h2⟩
      have hi : i < n := by lia
      refine ⟨hi, ?_, ?_⟩
      · rw [getD_sortedDesc_iff h hi hu]; lia
      · rw [getD_sortedAsc_iff h hi hv]; lia
  rw [hset, Nat.card_Ico, pairCount]

lemma diffMult_eq_card_filter {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {d : ℕ}
    (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    diffMult c d =
      ((Finset.range n).filter (fun i =>
        (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0 ∧
        (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0 = d)).card := by
  unfold diffMult
  rw [if_neg (by lia)]
  have hbi :
      ((Finset.range n).filter (fun i =>
        (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0 ∧
        (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0 = d)) =
      (Finset.range (10 - d)).biUnion (fun v =>
        (Finset.range n).filter (fun i =>
          (sortedDescOfCount c).getD i 0 = v + d ∧ (sortedAscOfCount c).getD i 0 = v)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hi, hlt, hsub⟩
      have hu := getD_sortedDesc_lt h hi
      exact ⟨(sortedAscOfCount c).getD i 0, by lia, hi, by lia, rfl⟩
    · rintro ⟨v, hv, hi, hD, hA⟩
      exact ⟨hi, by lia, by lia⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    exact pairCount_eq_card_filter h (by lia) (by lia)
  · intro v1 _ v2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    exact hne (hi1.2.2.symm.trans hi2.2.2)

lemma ell_eq_card_filter {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) :
    ell c = ((Finset.range n).filter (fun i =>
      (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0)).card := by
  unfold ell
  have hbi :
      ((Finset.range n).filter (fun i =>
        (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0)) =
      (Finset.Ico 1 10).biUnion (fun d =>
        (Finset.range n).filter (fun i =>
          (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0 ∧
          (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0 = d)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hlt⟩
      have hu := getD_sortedDesc_lt h hi
      exact ⟨(sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0, by lia, hi, hlt, rfl⟩
    · rintro ⟨d, _, hi, hlt, _⟩
      exact ⟨hi, hlt⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    exact diffMult_eq_card_filter h hd.1 (by lia)
  · intro d1 _ d2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    exact hne (hi1.2.2.symm.trans hi2.2.2)

lemma filter_downward_closed_eq_range {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ i j, j ≤ i → i < n → P i → P j) :
    (Finset.range n).filter P = Finset.range ((Finset.range n).filter P).card := by
  set S := (Finset.range n).filter P
  ext i
  simp only [Finset.mem_range]
  constructor
  · intro hi
    have hsub : Finset.range (i + 1) ⊆ S := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hi' := Finset.mem_filter.mp hi
      have hin : i < n := Finset.mem_range.mp hi'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia),
        hdown i j (by lia) hin hi'.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    lia
  · intro hi
    by_contra hnot
    have hsub : S ⊆ Finset.range i := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hge
      have hj' := Finset.mem_filter.mp hj
      have hPi := hdown j i (by lia) (Finset.mem_range.mp hj'.1) hj'.2
      have hin : i < n := by have := Finset.mem_range.mp hj'.1; lia
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hPi⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    lia

lemma sortedAsc_lt_sortedDesc_iff {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i : ℕ} (hi : i < n) :
    (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0 ↔ i < ell c := by
  have hfilt : (Finset.range n).filter (fun i =>
      (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0) =
      Finset.range (ell c) := by
    rw [ell_eq_card_filter h]
    apply filter_downward_closed_eq_range
    intro a b hba ha hlt
    have h1 := sortedAsc_mono h hba ha
    have h2 := sortedDesc_anti h hba ha
    lia
  have hmem := Finset.ext_iff.mp hfilt i
  simp only [Finset.mem_filter, Finset.mem_range] at hmem
  exact ⟨fun hlt => hmem.mp ⟨hi, hlt⟩, fun hlt => (hmem.mpr hlt).2⟩

lemma two_mul_ell_le {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) : 2 * ell c ≤ n := by
  by_cases h0 : ell c = 0
  · lia
  · have hle : ell c ≤ n := by
      rw [ell_eq_card_filter h]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    set i := ell c - 1
    have hi : i < n := by lia
    have hlt : (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0 :=
      (sortedAsc_lt_sortedDesc_iff h hi).mpr (by lia)
    rw [getD_sortedDesc_eq_sortedAsc h hi] at hlt
    by_contra hgt
    have hmono := sortedAsc_mono h (by lia : n - 1 - i ≤ i) hi
    lia

lemma middle_digits_eq {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {i : ℕ}
    (h1 : ell c ≤ i) (h2 : i < n - ell c) :
    (sortedDescOfCount c).getD i 0 = (sortedAscOfCount c).getD i 0 := by
  have hi : i < n := by lia
  have hle1 : (sortedDescOfCount c).getD i 0 ≤ (sortedAscOfCount c).getD i 0 := by
    by_contra hgt
    have := (sortedAsc_lt_sortedDesc_iff h hi).mp (by lia)
    lia
  have hj : n - 1 - i < n := by lia
  have hle2 : (sortedDescOfCount c).getD (n - 1 - i) 0 ≤ (sortedAscOfCount c).getD (n - 1 - i) 0 := by
    by_contra hgt
    have := (sortedAsc_lt_sortedDesc_iff h hj).mp (by lia)
    lia
  rw [getD_sortedDesc_eq_sortedAsc h hj, show n - 1 - (n - 1 - i) = i by lia] at hle2
  rw [getD_sortedDesc_eq_sortedAsc h hi] at hle1 ⊢
  lia

lemma min_TE_BS_le_ell {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {k : ℕ} (hk : k < 10) :
    min (TE c k) (BS c k) ≤ ell c := by
  by_contra hgt
  set i := ell c
  have hTE : TE c k ≤ n := by have := TE_add_BS_eq h (by lia : k ≤ 10); lia
  have hi : i < n := by lia
  set u := (sortedDescOfCount c).getD i 0
  set v := (sortedAscOfCount c).getD i 0
  have hu : u < 10 := getD_sortedDesc_lt h hi
  have hv : v < 10 := getD_sortedAsc_lt h hi
  have hDu := (getD_sortedDesc_iff h hi hu).mp rfl
  have hAv := (getD_sortedAsc_iff h hi hv).mp rfl
  have huk : k ≤ u := by
    by_contra hlt
    have : TE c k ≤ TS c u := TE_anti (by lia : u + 1 ≤ k)
    lia
  have hvk : v < k := by
    by_contra hge
    have : BS c k ≤ BS c v := BS_mono (by lia : k ≤ v)
    lia
  have hlt : v < u := by lia
  have := (sortedAsc_lt_sortedDesc_iff h hi).mp hlt
  lia

lemma exists_midDigit {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hq : 2 * ell c < n) :
    ∃ m < 10, TS c m ≤ ell c ∧ BS c m ≤ ell c := by
  have hi : ell c < n := by lia
  set m := (sortedDescOfCount c).getD (ell c) 0
  have hm : m < 10 := getD_sortedDesc_lt h hi
  have hD := (getD_sortedDesc_iff h hi hm).mp rfl
  have heq := middle_digits_eq h le_rfl (by lia : ell c < n - ell c)
  have hA := (getD_sortedAsc_iff h hi hm).mp heq.symm
  exact ⟨m, hm, hD.1, hA.1⟩

lemma pairCount_eq_zero_of_ell_le_BS {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {u v : ℕ}
    (hvu : v < u) (hu : u < 10) (hBS : ell c ≤ BS c v) : pairCount c u v = 0 := by
  rw [pairCount_eq_card_filter h hu (by lia)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hpair
  rw [Finset.mem_range] at hi
  have hA := (getD_sortedAsc_iff h hi (by lia)).mp hpair.2
  have hlt : (sortedAscOfCount c).getD i 0 < (sortedDescOfCount c).getD i 0 := by lia
  have := (sortedAsc_lt_sortedDesc_iff h hi).mp hlt
  lia

lemma diffMult_eq_zero_of_gt_maxDiff {c : ℕ → ℕ} {d : ℕ} (hd : maxDiff c < d) :
    diffMult c d = 0 := by
  by_cases h10 : 10 ≤ d
  · exact diffMult_of_ge_ten c h10
  · unfold maxDiff at hd
    by_cases c9 : 0 < diffMult c 9
    · rw [if_pos c9] at hd; lia
    rw [if_neg c9] at hd
    by_cases hc9 : d = 9
    · subst hc9; lia
    by_cases c8 : 0 < diffMult c 8
    · rw [if_pos c8] at hd; lia
    rw [if_neg c8] at hd
    by_cases hc8 : d = 8
    · subst hc8; lia
    by_cases c7 : 0 < diffMult c 7
    · rw [if_pos c7] at hd; lia
    rw [if_neg c7] at hd
    by_cases hc7 : d = 7
    · subst hc7; lia
    by_cases c6 : 0 < diffMult c 6
    · rw [if_pos c6] at hd; lia
    rw [if_neg c6] at hd
    by_cases hc6 : d = 6
    · subst hc6; lia
    by_cases c5 : 0 < diffMult c 5
    · rw [if_pos c5] at hd; lia
    rw [if_neg c5] at hd
    by_cases hc5 : d = 5
    · subst hc5; lia
    by_cases c4 : 0 < diffMult c 4
    · rw [if_pos c4] at hd; lia
    rw [if_neg c4] at hd
    by_cases hc4 : d = 4
    · subst hc4; lia
    by_cases c3 : 0 < diffMult c 3
    · rw [if_pos c3] at hd; lia
    rw [if_neg c3] at hd
    by_cases hc3 : d = 3
    · subst hc3; lia
    by_cases c2 : 0 < diffMult c 2
    · rw [if_pos c2] at hd; lia
    rw [if_neg c2] at hd
    by_cases hc2 : d = 2
    · subst hc2; lia
    by_cases c1 : 0 < diffMult c 1
    · rw [if_pos c1] at hd; lia
    rw [if_neg c1] at hd
    by_cases hc1 : d = 1
    · subst hc1; lia
    lia

lemma maxDiff_bounds {c : ℕ → ℕ} (h : 0 < ell c) :
    1 ≤ minDiff c ∧ minDiff c ≤ maxDiff c ∧ maxDiff c ≤ 9 ∧
    0 < diffMult c (minDiff c) ∧ 0 < diffMult c (maxDiff c) := by
  have he := ell_expand c
  have hmin : 1 ≤ minDiff c ∧ minDiff c ≤ 9 ∧ 0 < diffMult c (minDiff c) := by
    by_cases h1 : 0 < diffMult c 1
    · rw [show minDiff c = 1 by unfold minDiff; rw [if_pos h1]]; exact ⟨by decide, by decide, h1⟩
    by_cases h2 : 0 < diffMult c 2
    · rw [show minDiff c = 2 by unfold minDiff; rw [if_neg h1, if_pos h2]]; exact ⟨by decide, by decide, h2⟩
    by_cases h3 : 0 < diffMult c 3
    · rw [show minDiff c = 3 by unfold minDiff; rw [if_neg h1, if_neg h2, if_pos h3]]; exact ⟨by decide, by decide, h3⟩
    by_cases h4 : 0 < diffMult c 4
    · rw [show minDiff c = 4 by unfold minDiff; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]]; exact ⟨by decide, by decide, h4⟩
    by_cases h5 : 0 < diffMult c 5
    · rw [show minDiff c = 5 by unfold minDiff; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]]; exact ⟨by decide, by decide, h5⟩
    by_cases h6 : 0 < diffMult c 6
    · rw [show minDiff c = 6 by unfold minDiff; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]]; exact ⟨by decide, by decide, h6⟩
    by_cases h7 : 0 < diffMult c 7
    · rw [show minDiff c = 7 by unfold minDiff; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]]; exact ⟨by decide, by decide, h7⟩
    by_cases h8 : 0 < diffMult c 8
    · rw [show minDiff c = 8 by unfold minDiff; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]]; exact ⟨by decide, by decide, h8⟩
    by_cases h9 : 0 < diffMult c 9
    · rw [show minDiff c = 9 by unfold minDiff; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]]; exact ⟨by decide, by decide, h9⟩
    lia
  have hmax : 1 ≤ maxDiff c ∧ maxDiff c ≤ 9 ∧ 0 < diffMult c (maxDiff c) := by
    by_cases h9 : 0 < diffMult c 9
    · rw [show maxDiff c = 9 by unfold maxDiff; rw [if_pos h9]]; exact ⟨by decide, by decide, h9⟩
    by_cases h8 : 0 < diffMult c 8
    · rw [show maxDiff c = 8 by unfold maxDiff; rw [if_neg h9, if_pos h8]]; exact ⟨by decide, by decide, h8⟩
    by_cases h7 : 0 < diffMult c 7
    · rw [show maxDiff c = 7 by unfold maxDiff; rw [if_neg h9, if_neg h8, if_pos h7]]; exact ⟨by decide, by decide, h7⟩
    by_cases h6 : 0 < diffMult c 6
    · rw [show maxDiff c = 6 by unfold maxDiff; rw [if_neg h9, if_neg h8, if_neg h7, if_pos h6]]; exact ⟨by decide, by decide, h6⟩
    by_cases h5 : 0 < diffMult c 5
    · rw [show maxDiff c = 5 by unfold maxDiff; rw [if_neg h9, if_neg h8, if_neg h7, if_neg h6, if_pos h5]]; exact ⟨by decide, by decide, h5⟩
    by_cases h4 : 0 < diffMult c 4
    · rw [show maxDiff c = 4 by unfold maxDiff; rw [if_neg h9, if_neg h8, if_neg h7, if_neg h6, if_neg h5, if_pos h4]]; exact ⟨by decide, by decide, h4⟩
    by_cases h3 : 0 < diffMult c 3
    · rw [show maxDiff c = 3 by unfold maxDiff; rw [if_neg h9, if_neg h8, if_neg h7, if_neg h6, if_neg h5, if_neg h4, if_pos h3]]; exact ⟨by decide, by decide, h3⟩
    by_cases h2 : 0 < diffMult c 2
    · rw [show maxDiff c = 2 by unfold maxDiff; rw [if_neg h9, if_neg h8, if_neg h7, if_neg h6, if_neg h5, if_neg h4, if_neg h3, if_pos h2]]; exact ⟨by decide, by decide, h2⟩
    by_cases h1 : 0 < diffMult c 1
    · rw [show maxDiff c = 1 by unfold maxDiff; rw [if_neg h9, if_neg h8, if_neg h7, if_neg h6, if_neg h5, if_neg h4, if_neg h3, if_neg h2, if_pos h1]]; exact ⟨by decide, by decide, h1⟩
    lia
  have hle : minDiff c ≤ maxDiff c := by
    by_contra hgt
    have := diffMult_eq_zero_of_gt_maxDiff (by lia : maxDiff c < minDiff c)
    lia
  exact ⟨hmin.1, hle, hmax.2.1, hmin.2.2, hmax.2.2⟩

lemma diffMult_eq_zero_of_lt_minDiff {c : ℕ → ℕ} {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < minDiff c) :
    diffMult c d = 0 := by
  unfold minDiff at hd2
  by_cases c1 : 0 < diffMult c 1
  · rw [if_pos c1] at hd2; lia
  rw [if_neg c1] at hd2
  by_cases hc1 : d = 1
  · subst hc1; lia
  by_cases c2 : 0 < diffMult c 2
  · rw [if_pos c2] at hd2; lia
  rw [if_neg c2] at hd2
  by_cases hc2 : d = 2
  · subst hc2; lia
  by_cases c3 : 0 < diffMult c 3
  · rw [if_pos c3] at hd2; lia
  rw [if_neg c3] at hd2
  by_cases hc3 : d = 3
  · subst hc3; lia
  by_cases c4 : 0 < diffMult c 4
  · rw [if_pos c4] at hd2; lia
  rw [if_neg c4] at hd2
  by_cases hc4 : d = 4
  · subst hc4; lia
  by_cases c5 : 0 < diffMult c 5
  · rw [if_pos c5] at hd2; lia
  rw [if_neg c5] at hd2
  by_cases hc5 : d = 5
  · subst hc5; lia
  by_cases c6 : 0 < diffMult c 6
  · rw [if_pos c6] at hd2; lia
  rw [if_neg c6] at hd2
  by_cases hc6 : d = 6
  · subst hc6; lia
  by_cases c7 : 0 < diffMult c 7
  · rw [if_pos c7] at hd2; lia
  rw [if_neg c7] at hd2
  by_cases hc7 : d = 7
  · subst hc7; lia
  by_cases c8 : 0 < diffMult c 8
  · rw [if_pos c8] at hd2; lia
  rw [if_neg c8] at hd2
  by_cases hc8 : d = 8
  · subst hc8; lia
  by_cases c9 : 0 < diffMult c 9
  · rw [if_pos c9] at hd2; lia
  rw [if_neg c9] at hd2
  lia

lemma minDiff_eq_of_pos_of_lt_zero {c : ℕ → ℕ} {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hpos : 0 < diffMult c d) (hzero : ∀ r, 1 ≤ r → r < d → diffMult c r = 0) :
    minDiff c = d := by
  have hell : 0 < ell c := by
    rw [ell_expand]
    interval_cases d <;> lia
  have hb := maxDiff_bounds hell
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hzero (minDiff c) hb.1 hlt
    lia
  · have := diffMult_eq_zero_of_lt_minDiff hd1 hgt
    lia

lemma maxDiff_eq_of_pos_of_gt_zero {c : ℕ → ℕ} {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hpos : 0 < diffMult c d) (hzero : ∀ r, d < r → r ≤ 9 → diffMult c r = 0) :
    maxDiff c = d := by
  have hell : 0 < ell c := by
    rw [ell_expand]
    interval_cases d <;> lia
  have hb := maxDiff_bounds hell
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := diffMult_eq_zero_of_gt_maxDiff hlt
    lia
  · have := hzero (maxDiff c) hgt hb.2.2.1
    lia

lemma exists_last_pair {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hell : 0 < ell c) :
    ∃ t b, b < t ∧ t < 10 ∧ t - b = minDiff c ∧
      TS c t < ell c ∧ ell c ≤ TE c t ∧ BS c b < ell c ∧ ell c ≤ BE c b := by
  have h2l := two_mul_ell_le h
  set i := ell c - 1
  have hi : i < n := by lia
  set t := (sortedDescOfCount c).getD i 0
  set b := (sortedAscOfCount c).getD i 0
  have ht : t < 10 := getD_sortedDesc_lt h hi
  have hb : b < 10 := getD_sortedAsc_lt h hi
  have hlt : b < t := (sortedAsc_lt_sortedDesc_iff h hi).mpr (by lia)
  have hDt := (getD_sortedDesc_iff h hi ht).mp rfl
  have hAb := (getD_sortedAsc_iff h hi hb).mp rfl
  have hmin : minDiff c = t - b := by
    apply minDiff_eq_of_pos_of_lt_zero (by lia) (by lia)
    · rw [diffMult_eq_card_filter h (by lia) (by lia)]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt, rfl⟩⟩
    · intro r hr1 hrtb
      rw [diffMult_eq_card_filter h hr1 (by lia), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hcond
      rw [Finset.mem_range] at hj
      have hjell : j < ell c := (sortedAsc_lt_sortedDesc_iff h hj).mp hcond.1
      have h1 := sortedDesc_anti h (by lia : j ≤ i) hi
      have h2 := sortedAsc_mono h (by lia : j ≤ i) hi
      lia
  exact ⟨t, b, hlt, ht, hmin.symm, by lia, by lia, by lia, by lia⟩

lemma minDigit_bounds {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hn : 0 < n) :
    minDigit c < 10 ∧ 0 < c (minDigit c) ∧ (∀ k < minDigit c, c k = 0) := by
  have hs := h.sum_expand
  by_cases h0 : 0 < c 0
  · simp [minDigit, h0]
  · by_cases h1 : 0 < c 1
    · refine ⟨by simp [minDigit, h0, h1], by simp [minDigit, h0, h1], fun k hk => ?_⟩
      simp [minDigit, h0, h1] at hk; rw [hk]; lia
    · by_cases h2 : 0 < c 2
      · refine ⟨by simp [minDigit, h0, h1, h2], by simp [minDigit, h0, h1, h2], fun k hk => ?_⟩
        simp [minDigit, h0, h1, h2] at hk; interval_cases k <;> lia
      · by_cases h3 : 0 < c 3
        · refine ⟨by simp [minDigit, h0, h1, h2, h3], by simp [minDigit, h0, h1, h2, h3], fun k hk => ?_⟩
          simp [minDigit, h0, h1, h2, h3] at hk; interval_cases k <;> lia
        · by_cases h4 : 0 < c 4
          · refine ⟨by simp [minDigit, h0, h1, h2, h3, h4], by simp [minDigit, h0, h1, h2, h3, h4], fun k hk => ?_⟩
            simp [minDigit, h0, h1, h2, h3, h4] at hk; interval_cases k <;> lia
          · by_cases h5 : 0 < c 5
            · refine ⟨by simp [minDigit, h0, h1, h2, h3, h4, h5], by simp [minDigit, h0, h1, h2, h3, h4, h5], fun k hk => ?_⟩
              simp [minDigit, h0, h1, h2, h3, h4, h5] at hk; interval_cases k <;> lia
            · by_cases h6 : 0 < c 6
              · refine ⟨by simp [minDigit, h0, h1, h2, h3, h4, h5, h6], by simp [minDigit, h0, h1, h2, h3, h4, h5, h6], fun k hk => ?_⟩
                simp [minDigit, h0, h1, h2, h3, h4, h5, h6] at hk; interval_cases k <;> lia
              · by_cases h7 : 0 < c 7
                · refine ⟨by simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7], by simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7], fun k hk => ?_⟩
                  simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7] at hk; interval_cases k <;> lia
                · by_cases h8 : 0 < c 8
                  · refine ⟨by simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7, h8], by simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7, h8], fun k hk => ?_⟩
                    simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7, h8] at hk; interval_cases k <;> lia
                  · have h9 : 0 < c 9 := by lia
                    refine ⟨by simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], by simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], fun k hk => ?_⟩
                    simp [minDigit, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hk; interval_cases k <;> lia

lemma maxDigit_bounds {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hn : 0 < n) :
    maxDigit c < 10 ∧ 0 < c (maxDigit c) ∧ (∀ k, maxDigit c < k → k < 10 → c k = 0) := by
  have hs := h.sum_expand
  by_cases h9 : 0 < c 9
  · refine ⟨by simp [maxDigit, h9], by simp [maxDigit, h9], fun k hk1 hk2 => ?_⟩
    simp [maxDigit, h9] at hk1; lia
  · by_cases h8 : 0 < c 8
    · refine ⟨by simp [maxDigit, h9, h8], by simp [maxDigit, h9, h8], fun k hk1 hk2 => ?_⟩
      simp [maxDigit, h9, h8] at hk1; interval_cases k; lia
    · by_cases h7 : 0 < c 7
      · refine ⟨by simp [maxDigit, h9, h8, h7], by simp [maxDigit, h9, h8, h7], fun k hk1 hk2 => ?_⟩
        simp [maxDigit, h9, h8, h7] at hk1; interval_cases k <;> lia
      · by_cases h6 : 0 < c 6
        · refine ⟨by simp [maxDigit, h9, h8, h7, h6], by simp [maxDigit, h9, h8, h7, h6], fun k hk1 hk2 => ?_⟩
          simp [maxDigit, h9, h8, h7, h6] at hk1; interval_cases k <;> lia
        · by_cases h5 : 0 < c 5
          · refine ⟨by simp [maxDigit, h9, h8, h7, h6, h5], by simp [maxDigit, h9, h8, h7, h6, h5], fun k hk1 hk2 => ?_⟩
            simp [maxDigit, h9, h8, h7, h6, h5] at hk1; interval_cases k <;> lia
          · by_cases h4 : 0 < c 4
            · refine ⟨by simp [maxDigit, h9, h8, h7, h6, h5, h4], by simp [maxDigit, h9, h8, h7, h6, h5, h4], fun k hk1 hk2 => ?_⟩
              simp [maxDigit, h9, h8, h7, h6, h5, h4] at hk1; interval_cases k <;> lia
            · by_cases h3 : 0 < c 3
              · refine ⟨by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3], by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3], fun k hk1 hk2 => ?_⟩
                simp [maxDigit, h9, h8, h7, h6, h5, h4, h3] at hk1; interval_cases k <;> lia
              · by_cases h2 : 0 < c 2
                · refine ⟨by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2], by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2], fun k hk1 hk2 => ?_⟩
                  simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2] at hk1; interval_cases k <;> lia
                · by_cases h1 : 0 < c 1
                  · refine ⟨by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2, h1], by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2, h1], fun k hk1 hk2 => ?_⟩
                    simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2, h1] at hk1; interval_cases k <;> lia
                  · have h0 : 0 < c 0 := by lia
                    refine ⟨by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2, h1], by simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0], fun k hk1 hk2 => ?_⟩
                    simp [maxDigit, h9, h8, h7, h6, h5, h4, h3, h2, h1] at hk1; interval_cases k <;> lia

lemma BS_minDigit {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hn : 0 < n) :
    BS c (minDigit c) = 0 := by
  obtain ⟨_, _, h0⟩ := minDigit_bounds h hn
  exact Finset.sum_eq_zero fun k hk => h0 k (Finset.mem_range.mp hk)

lemma TS_maxDigit {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hn : 0 < n) :
    TS c (maxDigit c) = 0 := by
  obtain ⟨_, _, h0⟩ := maxDigit_bounds h hn
  exact Finset.sum_eq_zero fun k hk =>
    h0 k (by have := (Finset.mem_Ico.mp hk).1; lia) (Finset.mem_Ico.mp hk).2

lemma minDigit_le_of_pos {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {k : ℕ} (hk : 0 < c k) :
    minDigit c ≤ k := by
  have hn : 0 < n := by
    have hk10 : k < 10 := by by_contra hge; have := h.zero_above k (by lia); lia
    have hs := h.sum_expand; interval_cases k <;> lia
  obtain ⟨_, _, h0⟩ := minDigit_bounds h hn
  by_contra hgt
  have := h0 k (by lia)
  lia

lemma le_maxDigit_of_pos {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {k : ℕ} (hk : 0 < c k) :
    k ≤ maxDigit c := by
  have hk10 : k < 10 := by by_contra hge; have := h.zero_above k (by lia); lia
  have hn : 0 < n := by have hs := h.sum_expand; interval_cases k <;> lia
  obtain ⟨_, _, h0⟩ := maxDigit_bounds h hn
  by_contra hgt
  have := h0 k (by lia) hk10
  lia

lemma maxDiff_eq_maxDigit_sub_minDigit {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hell : 0 < ell c) :
    maxDiff c = maxDigit c - minDigit c ∧
    diffMult c (maxDiff c) = min (c (maxDigit c)) (c (minDigit c)) := by
  have h2l := two_mul_ell_le h
  have hn : 0 < n := by lia
  obtain ⟨hs10, hspos, hs0⟩ := minDigit_bounds h hn
  obtain ⟨hM10, hMpos, hM0⟩ := maxDigit_bounds h hn
  have hBS := BS_minDigit h hn
  have hTS := TS_maxDigit h hn
  have hBE : BE c (minDigit c) = c (minDigit c) := by rw [BE_eq_BS_add, hBS, zero_add]
  have hTE : TE c (maxDigit c) = c (maxDigit c) := by rw [TE_eq_TS_add hM10, hTS, zero_add]
  have hD0 : (sortedDescOfCount c).getD 0 0 = maxDigit c :=
    (getD_sortedDesc_iff h hn hM10).mpr ⟨by lia, by lia⟩
  have hA0 : (sortedAscOfCount c).getD 0 0 = minDigit c :=
    (getD_sortedAsc_iff h hn hs10).mpr ⟨by lia, by lia⟩
  have hlt : minDigit c < maxDigit c := by
    have := (sortedAsc_lt_sortedDesc_iff h hn).mpr hell
    lia
  have hmax : maxDiff c = maxDigit c - minDigit c := by
    apply maxDiff_eq_of_pos_of_gt_zero (by lia) (by lia)
    · rw [diffMult_eq_card_filter h (by lia) (by lia)]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by lia, by lia⟩⟩
    · intro r hr1 hr9
      rw [diffMult_eq_card_filter h (by lia) hr9, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hcond
      rw [Finset.mem_range] at hj
      have h1 := sortedDesc_anti h (Nat.zero_le j) hj
      have h2 := sortedAsc_mono h (Nat.zero_le j) hj
      lia
  refine ⟨hmax, ?_⟩
  rw [hmax]
  unfold diffMult
  rw [if_neg (by lia)]
  have hmem : minDigit c ∈ Finset.range (10 - (maxDigit c - minDigit c)) :=
    Finset.mem_range.mpr (by lia)
  rw [Finset.sum_eq_single (minDigit c)]
  · rw [show minDigit c + (maxDigit c - minDigit c) = maxDigit c by lia]
    unfold pairCount
    rw [hTE, hBE, hTS, hBS]
    lia
  · intro v hv hne
    rw [Finset.mem_range] at hv
    rcases lt_or_gt_of_ne hne with hvlt | hvgt
    · exact pairCount_eq_zero_of_right_zero (hs0 v hvlt)
    · exact pairCount_eq_zero_of_left_zero (by lia) (hM0 (v + (maxDigit c - minDigit c)) (by lia) (by lia))
  · intro hnot; exact absurd hmem hnot

/-! ## Section 4: KapStep Consequences -/

lemma KapStep.B4_eq {n : ℕ} {cIn cOut : ℕ → ℕ} (h : KapStep n cIn cOut) :
    BE cOut 4 + (if maxDiff cIn = 5 then 1 else 0) =
      ell cIn + (if minDiff cIn = 5 then 1 else 0) := by
  have hb := maxDiff_bounds h.ell_pos
  have hM_le : maxDiff cIn ≤ 9 := hb.2.2.1
  have hM_ge : 1 ≤ maxDiff cIn := by lia
  have hL_le : minDiff cIn ≤ 9 := by lia
  have hL_ge : 1 ≤ minDiff cIn := hb.1
  have h0 := h.count_eq 0 (by decide)
  have h1 := h.count_eq 1 (by decide)
  have h2 := h.count_eq 2 (by decide)
  have h3 := h.count_eq 3 (by decide)
  have h4 := h.count_eq 4 (by decide)
  simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h0 h1 h2 h3 h4
  have hBE : BE cOut 4 = cOut 0 + cOut 1 + cOut 2 + cOut 3 + cOut 4 := (BE_expand cOut).2.2.2.2.1
  have hell := ell_expand cIn
  have hd0 := diffMult_zero cIn
  have hM_sum : (if 0 = 9 - maxDiff cIn then 1 else 0) + (if 1 = 9 - maxDiff cIn then 1 else 0) +
      (if 2 = 9 - maxDiff cIn then 1 else 0) + (if 3 = 9 - maxDiff cIn then 1 else 0) +
      (if 4 = 9 - maxDiff cIn then 1 else 0) =
      (if 0 = 10 - maxDiff cIn then 1 else 0) + (if 1 = 10 - maxDiff cIn then 1 else 0) +
      (if 2 = 10 - maxDiff cIn then 1 else 0) + (if 3 = 10 - maxDiff cIn then 1 else 0) +
      (if 4 = 10 - maxDiff cIn then 1 else 0) + (if maxDiff cIn = 5 then 1 else 0) := by
    interval_cases (maxDiff cIn) <;> decide
  have hL_sum : (if 0 = minDiff cIn then 1 else 0) + (if 1 = minDiff cIn then 1 else 0) +
      (if 2 = minDiff cIn then 1 else 0) + (if 3 = minDiff cIn then 1 else 0) +
      (if 4 = minDiff cIn then 1 else 0) + (if minDiff cIn = 5 then 1 else 0) =
      (if 0 = minDiff cIn - 1 then 1 else 0) + (if 1 = minDiff cIn - 1 then 1 else 0) +
      (if 2 = minDiff cIn - 1 then 1 else 0) + (if 3 = minDiff cIn - 1 then 1 else 0) +
      (if 4 = minDiff cIn - 1 then 1 else 0) := by
    interval_cases (minDiff cIn) <;> decide
  lia

lemma KapStep.T4_eq {n : ℕ} {cIn cOut : ℕ → ℕ} (h : KapStep n cIn cOut) :
    TE cOut 5 + (if minDiff cIn = 5 then 1 else 0) =
      (n - ell cIn) + (if maxDiff cIn = 5 then 1 else 0) := by
  have hB4 := h.B4_eq
  have hsum : TE cOut 5 + BE cOut 4 = n := TE_add_BS_eq h.validOut (by decide : 5 ≤ 10)
  have h2l := two_mul_ell_le h.validIn
  split_ifs at hB4 ⊢ <;> lia

lemma diffMult_eq_ell_of_maxDiff_eq_minDiff {c : ℕ → ℕ} (h : 0 < ell c)
    (heq : maxDiff c = minDiff c) : diffMult c (maxDiff c) = ell c := by
  have hb := maxDiff_bounds h
  unfold ell
  rw [Finset.sum_eq_single (maxDiff c)]
  · intro d hd hne
    rw [Finset.mem_Ico] at hd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact diffMult_eq_zero_of_lt_minDiff hd.1 (by lia)
    · exact diffMult_eq_zero_of_gt_maxDiff hgt
  · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by lia, by lia⟩) hnot

lemma KapStep.present_digits {n : ℕ} {cIn cOut : ℕ → ℕ} (h : KapStep n cIn cOut)
    (h2 : 2 ≤ ell cIn) :
    0 < cOut (maxDiff cIn) ∧ 0 < cOut (10 - maxDiff cIn) ∧
    0 < cOut (minDiff cIn - 1) ∧ 0 < cOut (9 - minDiff cIn) := by
  have hb := maxDiff_bounds h.ell_pos
  have hML_eq : maxDiff cIn = minDiff cIn → 2 ≤ diffMult cIn (maxDiff cIn) := by
    intro heq
    rw [diffMult_eq_ell_of_maxDiff_eq_minDiff h.ell_pos heq]
    exact h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := h.count_eq (maxDiff cIn) (by lia)
    by_cases hML : maxDiff cIn = minDiff cIn
    · have hge2 := hML_eq hML
      split_ifs at hc <;> lia
    · split_ifs at hc <;> lia
  · have hc := h.count_eq (10 - maxDiff cIn) (by lia)
    have hLpos := hb.2.2.2.1
    by_cases h10L : 10 - maxDiff cIn = minDiff cIn
    · have : 0 < diffMult cIn (10 - maxDiff cIn) := by rw [h10L]; exact hLpos
      split_ifs at hc <;> lia
    · split_ifs at hc <;> lia
  · have hc := h.count_eq (minDiff cIn - 1) (by lia)
    have hMpos := hb.2.2.2.2
    by_cases hLM : minDiff cIn - 1 = 9 - maxDiff cIn
    · have : 0 < diffMult cIn (9 - (minDiff cIn - 1)) := by
        rw [show 9 - (minDiff cIn - 1) = maxDiff cIn by lia]; exact hMpos
      split_ifs at hc <;> lia
    · split_ifs at hc <;> lia
  · have hc := h.count_eq (9 - minDiff cIn) (by lia)
    have h9sub : 9 - (9 - minDiff cIn) = minDiff cIn := by lia
    rw [h9sub] at hc
    split_ifs at hc
    all_goals lia

/-! ## Section 5: Bridge from `OMA.S_oeis_a164734.kap` -/

theorem kap_eq_of_digitCount_eq {x y : ℕ}
    (h : ∀ d < 10, digitCount x d = digitCount y d) : kap x = kap y := by
  have hperm : (Nat.digits 10 x).Perm (Nat.digits 10 y) := by
    rw [List.perm_iff_count]
    intro d
    by_cases hd : d < 10
    · exact h d hd
    · have hnx : d ∉ Nat.digits 10 x := fun hm =>
        absurd (Nat.digits_lt_base (by decide : 1 < 10) hm) (by lia)
      have hny : d ∉ Nat.digits 10 y := fun hm =>
        absurd (Nat.digits_lt_base (by decide : 1 < 10) hm) (by lia)
      rw [List.count_eq_zero.mpr hnx, List.count_eq_zero.mpr hny]
  have hle : (Nat.digits 10 x).insertionSort (· ≤ ·) = (Nat.digits 10 y).insertionSort (· ≤ ·) :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      (((List.perm_insertionSort (· ≤ ·) _).trans hperm).trans (List.perm_insertionSort (· ≤ ·) _).symm)
  have hge : (Nat.digits 10 x).insertionSort (· ≥ ·) = (Nat.digits 10 y).insertionSort (· ≥ ·) :=
    List.Perm.eq_of_sortedGE List.sortedGE_insertionSort List.sortedGE_insertionSort
      (((List.perm_insertionSort (· ≥ ·) _).trans hperm).trans (List.perm_insertionSort (· ≥ ·) _).symm)
  unfold kap
  rw [hle, hge]

private lemma validCount_of_digits_length {n x : ℕ} (hlen : (Nat.digits 10 x).length = n) :
    ValidCount n (digitCount x) := by
  have hzero : ∀ k, 10 ≤ k → digitCount x k = 0 := by
    intro k hk
    exact List.count_eq_zero.mpr fun hm =>
      absurd (Nat.digits_lt_base (by decide : 1 < 10) hm) (by lia)
  have hperm : (Nat.digits 10 x).Perm (sortedAscOfCount (digitCount x)) := by
    rw [List.perm_iff_count]
    intro d
    rw [sortedAscOfCount, count_prefixAsc]
    by_cases hd : d < 10
    · rw [if_pos hd]; rfl
    · rw [if_neg hd]; exact hzero d (by lia)
  refine ⟨?_, hzero⟩
  have hlen2 := hperm.length_eq
  rw [hlen, sortedAscOfCount, length_prefixAsc, BS] at hlen2
  exact hlen2.symm

private lemma digits_length_of_mem_Ico {n x : ℕ}
    (hx : x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n)) :
    1 ≤ n ∧ (Nat.digits 10 x).length = n := by
  rw [Finset.mem_Ico] at hx
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by lia
    subst hn0
    simp at hx
    lia
  have hgt : n - 1 < (Nat.digits 10 x).length :=
    (Nat.lt_digits_length_iff (b := 10) (by decide) x).mpr hx.1
  have hle : (Nat.digits 10 x).length ≤ n :=
    (Nat.digits_length_le_iff (b := 10) (by decide) x).mpr hx.2
  exact ⟨hn, by lia⟩

private lemma ofDigits_eq_sum_range (l : List ℕ) :
    ((Nat.ofDigits 10 l : ℕ) : ℤ) = ∑ i ∈ Finset.range l.length, (l.getD i 0 : ℤ) * (10 : ℤ) ^ i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih, Finset.mul_sum, List.getD_cons_zero,
      List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma ofDigits_map_nine_sub (t : List ℕ) (ht : ∀ x ∈ t, x ≤ 9) :
    ((Nat.ofDigits 10 (t.map (9 - ·)) : ℕ) : ℤ) =
      (10 : ℤ) ^ t.length - 1 - ((Nat.ofDigits 10 t : ℕ) : ℤ) := by
  induction t with
  | nil => simp
  | cons a u ih =>
    have ha : a ≤ 9 := ht a List.mem_cons_self
    have hu : ∀ x ∈ u, x ≤ 9 := fun x hx => ht x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, Nat.ofDigits_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ha]
    have ih' := ih hu
    linarith

private lemma ofDigits_replicate_nine (q : ℕ) :
    ((Nat.ofDigits 10 (List.replicate q 9) : ℕ) : ℤ) = (10 : ℤ) ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ']
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith

/-- Uniform little-endian base-10 digit list for `kap x` from positive differences `d` and middle count `q`. -/
private def kapDigitsLE (d : List ℕ) (q : ℕ) : List ℕ :=
  [10 - d.getD 0 0] ++ d.tail.map (9 - ·) ++ List.replicate q 9 ++
    [d.getD (d.length - 1) 0 - 1] ++ d.dropLast.reverse

private lemma ofDigits_kapDigitsLE (d : List ℕ) (q : ℕ) (hd : 1 ≤ d.length)
    (hbounds : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) :
    ((Nat.ofDigits 10 (kapDigitsLE d q) : ℕ) : ℤ) =
      (10 : ℤ) ^ (d.length + q) * ((Nat.ofDigits 10 d.reverse : ℕ) : ℤ) -
        ((Nat.ofDigits 10 d : ℕ) : ℤ) := by
  cases d with
  | nil => simp at hd
  | cons a t =>
    have ha : 1 ≤ a ∧ a ≤ 9 := hbounds a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≤ 9 := fun x hx => (hbounds x (List.mem_cons_of_mem a hx)).2
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    have hlast_mem : (a :: t).getLast hne ∈ (a :: t) := List.getLast_mem hne
    have hlast_ge : 1 ≤ (a :: t).getLast hne := (hbounds _ hlast_mem).1
    have hgetLast : (a :: t).getD ((a :: t).length - 1) 0 = (a :: t).getLast hne := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getLast_eq_getElem]
    have h1 : ((Nat.ofDigits 10 ([10 - a] ++ t.map (9 - ·)) : ℕ) : ℤ) =
        (10 : ℤ) ^ (a :: t).length - ((Nat.ofDigits 10 (a :: t) : ℕ) : ℤ) := by
      change ((Nat.ofDigits 10 ((10 - a) :: t.map (9 - ·)) : ℕ) : ℤ) = _
      rw [Nat.ofDigits_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
      have hm := ofDigits_map_nine_sub t ht
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by lia : a ≤ 10)]
      linarith
    have h2 : ((Nat.ofDigits 10 ([(a :: t).getLast hne - 1] ++ (a :: t).dropLast.reverse) : ℕ) : ℤ) =
        ((Nat.ofDigits 10 (a :: t).reverse : ℕ) : ℤ) - 1 := by
      have hsplit : (a :: t).dropLast ++ [(a :: t).getLast hne] = a :: t :=
        List.dropLast_append_getLast hne
      have hrev : (a :: t).reverse = (a :: t).getLast hne :: (a :: t).dropLast.reverse := by
        conv_lhs => rw [← hsplit]
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hrev]
      change ((Nat.ofDigits 10 (((a :: t).getLast hne - 1) :: (a :: t).dropLast.reverse) : ℕ) : ℤ) = _
      rw [Nat.ofDigits_cons, Nat.ofDigits_cons]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hlast_ge]
      linarith
    have hlen1 : ([10 - a] ++ t.map (9 - ·)).length = (a :: t).length := by simp
    have hkap_split : kapDigitsLE (a :: t) q =
        (([10 - a] ++ t.map (9 - ·)) ++
          (List.replicate q 9 ++ ([(a :: t).getLast hne - 1] ++ (a :: t).dropLast.reverse))) := by
      unfold kapDigitsLE
      simp only [List.getD_cons_zero, List.tail_cons, hgetLast, List.append_assoc]
    have hright : Nat.ofDigits 10 (List.replicate q 9 ++
          ([(a :: t).getLast hne - 1] ++ (a :: t).dropLast.reverse)) =
        Nat.ofDigits 10 (List.replicate q 9) +
          10 ^ q * Nat.ofDigits 10 ([(a :: t).getLast hne - 1] ++ (a :: t).dropLast.reverse) := by
      rw [Nat.ofDigits_append, List.length_replicate]
    rw [hkap_split, Nat.ofDigits_append, hlen1, hright]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1, ofDigits_replicate_nine q, h2, pow_add]
    ring

private lemma count_map_nine_sub (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 9) {k : ℕ} (hk : k < 10) :
    (l.map (9 - ·)).count k = l.count (9 - k) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ 9 := hl a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≤ 9 := fun x hx => hl x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.count_cons, ih ht]
    by_cases heq : a = 9 - k
    · have h1 : (9 - a == k) = true := beq_iff_eq.mpr (by lia)
      have h2 : (a == 9 - k) = true := beq_iff_eq.mpr heq
      rw [h1, h2]
    · have h1 : (9 - a == k) = false := beq_false_of_ne (by lia)
      have h2 : (a == 9 - k) = false := beq_false_of_ne heq
      rw [h1, h2]

private def diffListOfCount (c : ℕ → ℕ) : List ℕ :=
  (List.range (ell c)).map (fun i => (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0)

private lemma diffListOfCount_props {n : ℕ} {c : ℕ → ℕ} (hvalIn : ValidCount n c)
    (hell_pos : 0 < ell c) :
    (diffListOfCount c).length = ell c ∧
    (∀ i < ell c, (diffListOfCount c).getD i 0 =
      (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0) ∧
    (∀ r ∈ diffListOfCount c, 1 ≤ r ∧ r ≤ 9) ∧
    (∀ r, (diffListOfCount c).count r = diffMult c r) ∧
    (diffListOfCount c).getD 0 0 = maxDiff c ∧
    (diffListOfCount c).getD (ell c - 1) 0 = minDiff c := by
  have h2l : 2 * ell c ≤ n := two_mul_ell_le hvalIn
  have hdLen : (diffListOfCount c).length = ell c := by simp [diffListOfCount]
  have hdGet : ∀ i < ell c, (diffListOfCount c).getD i 0 =
      (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hdLen]; exact hi)]
    simp [diffListOfCount]
  have hdBounds : ∀ r ∈ diffListOfCount c, 1 ≤ r ∧ r ≤ 9 := by
    intro r hr
    simp only [diffListOfCount, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    have hin : i < n := by lia
    have hlt := (sortedAsc_lt_sortedDesc_iff hvalIn hin).mpr hi
    have hu := getD_sortedDesc_lt hvalIn hin
    lia
  have hdCount : ∀ r, (diffListOfCount c).count r = diffMult c r := by
    intro r
    by_cases hr : 1 ≤ r ∧ r ≤ 9
    · rw [diffMult_eq_card_filter hvalIn hr.1 hr.2]
      have hgo : ∀ m : ℕ, ((List.range m).map (fun i =>
          (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0)).count r =
          ((Finset.range m).filter (fun i =>
            (sortedDescOfCount c).getD i 0 - (sortedAscOfCount c).getD i 0 = r)).card := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, ih,
              Finset.range_add_one, Finset.filter_insert]
          by_cases heq : (sortedDescOfCount c).getD m 0 - (sortedAscOfCount c).getD m 0 = r
          · rw [if_pos heq, Finset.card_insert_of_notMem (by simp), heq]
            simp
          · rw [if_neg heq]
            have hnotmem : r ∉ [(sortedDescOfCount c).getD m 0 - (sortedAscOfCount c).getD m 0] :=
              fun hm => heq (List.mem_singleton.mp hm).symm
            rw [List.count_eq_zero.mpr hnotmem, add_zero]
      rw [show (diffListOfCount c).count r = _ from hgo (ell c)]
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, heq⟩
        have hin : i < n := by lia
        exact ⟨hin, (sortedAsc_lt_sortedDesc_iff hvalIn hin).mpr hi, heq⟩
      · rintro ⟨hin, hlt, heq⟩
        exact ⟨(sortedAsc_lt_sortedDesc_iff hvalIn hin).mp hlt, heq⟩
    · have hnot : r ∉ diffListOfCount c := fun hm => by have := hdBounds r hm; lia
      rw [List.count_eq_zero.mpr hnot]
      by_cases h0 : r = 0
      · subst h0; exact (diffMult_zero c).symm
      · exact (diffMult_of_ge_ten c (by lia)).symm
  have hd0 : (diffListOfCount c).getD 0 0 = maxDiff c := by
    rw [hdGet 0 hell_pos]
    have hmax := (maxDiff_eq_maxDigit_sub_minDigit hvalIn hell_pos).1
    have hn1 : 0 < n := by lia
    obtain ⟨hM10, hMpos, _⟩ := maxDigit_bounds hvalIn hn1
    obtain ⟨hs10, hspos, _⟩ := minDigit_bounds hvalIn hn1
    have hD0 : (sortedDescOfCount c).getD 0 0 = maxDigit c :=
      (getD_sortedDesc_iff hvalIn hn1 hM10).mpr ⟨by rw [TS_maxDigit hvalIn hn1],
        by rw [TE_eq_TS_add hM10, TS_maxDigit hvalIn hn1]; lia⟩
    have hA0 : (sortedAscOfCount c).getD 0 0 = minDigit c :=
      (getD_sortedAsc_iff hvalIn hn1 hs10).mpr ⟨by rw [BS_minDigit hvalIn hn1],
        by rw [BE_eq_BS_add, BS_minDigit hvalIn hn1]; lia⟩
    rw [hD0, hA0, hmax]
  have hdLast : (diffListOfCount c).getD (ell c - 1) 0 = minDiff c := by
    rw [hdGet (ell c - 1) (by lia)]
    obtain ⟨t, b, hlt, ht10, htb, hT1, hT2, hB1, hB2⟩ := exists_last_pair hvalIn hell_pos
    have hi : ell c - 1 < n := by lia
    have hDt : (sortedDescOfCount c).getD (ell c - 1) 0 = t :=
      (getD_sortedDesc_iff hvalIn hi ht10).mpr ⟨by lia, by lia⟩
    have hAb : (sortedAscOfCount c).getD (ell c - 1) 0 = b :=
      (getD_sortedAsc_iff hvalIn hi (by lia)).mpr ⟨by lia, by lia⟩
    rw [hDt, hAb, htb]
  exact ⟨hdLen, hdGet, hdBounds, hdCount, hd0, hdLast⟩

private lemma ofDigits_sortedAsc_sub_sortedDesc {n : ℕ} {c : ℕ → ℕ}
    (hvalIn : ValidCount n c) (hell_pos : 0 < ell c) :
    ((Nat.ofDigits 10 (sortedAscOfCount c) : ℕ) : ℤ) -
      ((Nat.ofDigits 10 (sortedDescOfCount c) : ℕ) : ℤ) =
      ((Nat.ofDigits 10 (kapDigitsLE (diffListOfCount c) (n - 2 * ell c)) : ℕ) : ℤ) := by
  have h2l : 2 * ell c ≤ n := two_mul_ell_le hvalIn
  obtain ⟨hdLen, hdGet, hdBounds, _, _, _⟩ := diffListOfCount_props hvalIn hell_pos
  set L := ell c
  set q := n - 2 * L
  rw [ofDigits_eq_sum_range (sortedAscOfCount c), ofDigits_eq_sum_range (sortedDescOfCount c),
      length_sortedAscOfCount hvalIn, length_sortedDescOfCount hvalIn,
      ← Finset.sum_sub_distrib]
  have hf : ∀ i, ((sortedAscOfCount c).getD i 0 : ℤ) * (10 : ℤ) ^ i -
      ((sortedDescOfCount c).getD i 0 : ℤ) * (10 : ℤ) ^ i =
      (((sortedAscOfCount c).getD i 0 : ℤ) - ((sortedDescOfCount c).getD i 0 : ℤ)) * (10 : ℤ) ^ i :=
    fun i => by ring
  simp_rw [hf]
  rw [← Finset.sum_range_add_sum_Ico _ (by lia : n - L ≤ n),
      ← Finset.sum_range_add_sum_Ico _ (by lia : L ≤ n - L)]
  have hmid : ∑ i ∈ Finset.Ico L (n - L),
      (((sortedAscOfCount c).getD i 0 : ℤ) - ((sortedDescOfCount c).getD i 0 : ℤ)) * (10 : ℤ) ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [middle_digits_eq hvalIn hi.1 hi.2]
    ring
  rw [hmid, add_zero]
  have hlow : ∑ i ∈ Finset.range L,
      (((sortedAscOfCount c).getD i 0 : ℤ) - ((sortedDescOfCount c).getD i 0 : ℤ)) * (10 : ℤ) ^ i =
      -((Nat.ofDigits 10 (diffListOfCount c) : ℕ) : ℤ) := by
    rw [ofDigits_eq_sum_range (diffListOfCount c), hdLen, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hdGet i hi]
    have hlt := (sortedAsc_lt_sortedDesc_iff hvalIn (by lia)).mpr hi
    simp only [Nat.cast_sub (le_of_lt hlt)]
    ring
  have hhigh : ∑ i ∈ Finset.Ico (n - L) n,
      (((sortedAscOfCount c).getD i 0 : ℤ) - ((sortedDescOfCount c).getD i 0 : ℤ)) * (10 : ℤ) ^ i =
      (10 : ℤ) ^ (L + q) * ((Nat.ofDigits 10 (diffListOfCount c).reverse : ℕ) : ℤ) := by
    rw [ofDigits_eq_sum_range (diffListOfCount c).reverse, List.length_reverse, hdLen, Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i - (n - L)) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]
      clear hvalIn hdLen hdGet hdBounds hf hmid hlow; lia
    · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_Ico] at hi1 hi2
      clear hvalIn hdLen hdGet hdBounds hf hmid hlow; lia
    · intro j hj; rw [Finset.mem_range] at hj
      have har : n - L ≤ n - L + j ∧ n - L + j < n ∧ n - L + j - (n - L) = j := by
        clear hvalIn hdLen hdGet hdBounds hf hmid hlow; lia
      exact ⟨n - L + j, Finset.mem_Ico.mpr ⟨har.1, har.2.1⟩, har.2.2⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      set j := i - (n - L)
      set k := n - 1 - i
      have harith : k < L ∧ j < L ∧ L - 1 - j = k ∧ n - 1 - k = i ∧ i < n ∧ k < n ∧ i = L + q + j := by
        clear hvalIn hdLen hdGet hdBounds hf hmid hlow
        lia
      have hrev : (diffListOfCount c).reverse.getD j 0 = (diffListOfCount c).getD k 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hdLen]; exact harith.2.1),
            List.getElem_reverse,
            List.getD_eq_getElem _ _ (by rw [hdLen]; exact harith.1)]
        have hidx : (diffListOfCount c).length - 1 - j = k := by rw [hdLen]; exact harith.2.2.1
        simp only [hidx]
      rw [hrev, hdGet k harith.1]
      have hAeq : (sortedAscOfCount c).getD i 0 = (sortedDescOfCount c).getD k 0 := by
        rw [getD_sortedDesc_eq_sortedAsc hvalIn harith.2.2.2.2.2.1, harith.2.2.2.1]
      have hDeq : (sortedDescOfCount c).getD i 0 = (sortedAscOfCount c).getD k 0 :=
        getD_sortedDesc_eq_sortedAsc hvalIn harith.2.2.2.2.1
      rw [hAeq, hDeq]
      have hlt := (sortedAsc_lt_sortedDesc_iff hvalIn harith.2.2.2.2.2.1).mpr harith.1
      simp only [Nat.cast_sub (le_of_lt hlt)]
      rw [show (10 : ℤ) ^ i = (10 : ℤ) ^ (L + q) * (10 : ℤ) ^ j by
        rw [← pow_add, harith.2.2.2.2.2.2]]
      ring
  rw [hlow, hhigh, ofDigits_kapDigitsLE (diffListOfCount c) q (by lia) hdBounds, hdLen]
  ring

private lemma digits_ofDigits_kapDigitsLE (dList : List ℕ) (q : ℕ)
    (hlen : 0 < dList.length)
    (hdBounds : ∀ r ∈ dList, 1 ≤ r ∧ r ≤ 9)
    (h1 : dList.length = 1 → 2 ≤ dList.getD 0 0) :
    Nat.digits 10 (Nat.ofDigits 10 (kapDigitsLE dList q)) = kapDigitsLE dList q := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    simp only [kapDigitsLE, List.mem_append, List.mem_singleton, List.mem_map,
      List.mem_replicate, List.mem_reverse] at hd
    rcases hd with (((hd | hd) | hd) | hd) | hd
    · rw [hd]
      have h0 := hdBounds (dList.getD 0 0) (by
        rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen)
      lia
    · rcases hd with ⟨a, ha, rfl⟩
      have := hdBounds a (List.mem_of_mem_tail ha); lia
    · rw [hd.2]; decide
    · rw [hd]
      have hlt : dList.length - 1 < dList.length := Nat.sub_lt hlen Nat.one_pos
      have hlast := hdBounds (dList.getD (dList.length - 1) 0) (by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
      lia
    · have := hdBounds d (List.mem_of_mem_dropLast hd); lia
  · intro hne
    by_cases hL1 : dList.length = 1
    · have hdl : dList.dropLast = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_dropLast, hL1]
      have hlast_eq : (kapDigitsLE dList q).getLast hne = dList.getD (dList.length - 1) 0 - 1 := by
        simp [kapDigitsLE, hdl]
      rw [hlast_eq, hL1, Nat.sub_self]
      have := h1 hL1
      lia
    · have hdl_ne : dList.dropLast ≠ [] := by
        intro he
        have := congrArg List.length he
        rw [List.length_dropLast, List.length_nil] at this
        lia
      have hrev_ne : dList.dropLast.reverse ≠ [] := by simp [hdl_ne]
      have hlast_eq : (kapDigitsLE dList q).getLast hne = dList.dropLast.reverse.getLast hrev_ne := by
        unfold kapDigitsLE
        exact List.getLast_append_of_ne_nil _ hrev_ne
      rw [hlast_eq, List.getLast_reverse]
      have hhead : dList.dropLast.head hdl_ne = dList.getD 0 0 := by
        rw [List.head_eq_getElem_zero, List.getElem_dropLast, ← List.getD_eq_getElem]
      rw [hhead]
      have h0 := hdBounds (dList.getD 0 0) (by
        rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen)
      lia

theorem kapStep_of_kap {n x : ℕ}
    (hx : x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n))
    (hy : kap x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n)) :
    KapStep n (digitCount x) (digitCount (kap x)) := by
  obtain ⟨hn, hlenX⟩ := digits_length_of_mem_Ico hx
  obtain ⟨_, hlenY⟩ := digits_length_of_mem_Ico hy
  have hvalIn : ValidCount n (digitCount x) := validCount_of_digits_length hlenX
  have hvalOut : ValidCount n (digitCount (kap x)) := validCount_of_digits_length hlenY
  set c := digitCount x
  have hpermX : (Nat.digits 10 x).Perm (sortedAscOfCount c) := by
    rw [List.perm_iff_count]
    intro d
    rw [count_sortedAscOfCount hvalIn d]; rfl
  have hsortLE : (Nat.digits 10 x).insertionSort (· ≤ ·) = sortedAscOfCount c :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort
      (List.sortedLE_iff_pairwise.mpr (pairwise_prefixAsc c 10))
      ((List.perm_insertionSort (· ≤ ·) _).trans hpermX)
  have hsortGE : (Nat.digits 10 x).insertionSort (· ≥ ·) = sortedDescOfCount c := by
    have hrev : sortedAscOfCount c = ((Nat.digits 10 x).insertionSort (· ≥ ·)).reverse :=
      List.Perm.eq_reverse_of_sortedLE_of_sortedGE
        (hpermX.symm.trans (List.perm_insertionSort (· ≥ ·) _).symm)
        (List.sortedLE_iff_pairwise.mpr (pairwise_prefixAsc c 10))
        List.sortedGE_insertionSort
    rw [show sortedDescOfCount c = (sortedAscOfCount c).reverse from rfl, hrev, List.reverse_reverse]
  have hkap : kap x = Nat.ofDigits 10 (sortedAscOfCount c) - Nat.ofDigits 10 (sortedDescOfCount c) := by
    unfold kap; rw [hsortLE, hsortGE]
  have hell_pos : 0 < ell c := by
    by_contra h0
    have he0 : ell c = 0 := by lia
    have hsEq : sortedAscOfCount c = sortedDescOfCount c := by
      apply List.ext_getElem (by rw [length_sortedAscOfCount hvalIn, length_sortedDescOfCount hvalIn])
      intro i hiA hiD
      have hi : i < n := by rw [length_sortedAscOfCount hvalIn] at hiA; exact hiA
      have hm := middle_digits_eq hvalIn (by lia : ell c ≤ i) (by lia : i < n - ell c)
      rw [List.getD_eq_getElem _ _ hiD, List.getD_eq_getElem _ _ hiA] at hm
      exact hm.symm
    rw [hsEq, Nat.sub_self] at hkap
    rw [Finset.mem_Ico] at hy
    have hpow : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    lia
  have h2l : 2 * ell c ≤ n := two_mul_ell_le hvalIn
  set L := ell c
  set q := n - 2 * L
  set dList := diffListOfCount c
  obtain ⟨hdLen, _, hdBounds, hdCount, hd0, hdLast⟩ := diffListOfCount_props hvalIn hell_pos
  change dList.length = L at hdLen
  have hZ : ((Nat.ofDigits 10 (sortedAscOfCount c) : ℕ) : ℤ) -
      ((Nat.ofDigits 10 (sortedDescOfCount c) : ℕ) : ℤ) =
      ((Nat.ofDigits 10 (kapDigitsLE dList q) : ℕ) : ℤ) :=
    ofDigits_sortedAsc_sub_sortedDesc hvalIn hell_pos
  have hkap_eq : kap x = Nat.ofDigits 10 (kapDigitsLE dList q) := by
    rw [hkap]
    clear hpermX hsortLE hsortGE hvalIn hvalOut hlenX hlenY hx hy hdLen hdBounds hdCount hd0 hdLast h2l hell_pos hn
    lia
  -- Prove ell_one_ge_two
  have hell1 : L = 1 → 2 ≤ maxDiff c := by
    intro hL1
    by_contra hlt2
    have hM1 : maxDiff c = 1 := by have := maxDiff_bounds hell_pos; lia
    have hd1 : dList = [1] := by
      apply List.ext_getElem (by rw [hdLen, hL1]; rfl)
      intro i hi1 _
      have hi0 : i = 0 := by rw [hdLen, hL1] at hi1; lia
      subst hi0
      rw [← List.getD_eq_getElem _ 0 hi1, hd0, hM1]; rfl
    have hkap1 : kapDigitsLE dList q = ([9] ++ List.replicate q 9) ++ [0] := by
      simp [kapDigitsLE, hd1]
    rw [hkap1, Nat.ofDigits_append_zero] at hkap_eq
    have hlt_pow : Nat.ofDigits 10 ([9] ++ List.replicate q 9) < 10 ^ (n - 1) := by
      have hlen_sub : ([9] ++ List.replicate q 9).length = n - 1 := by simp [q, hL1]; lia
      rw [← hlen_sub]
      apply Nat.ofDigits_lt_base_pow_length (by decide)
      intro d hd
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩ <;> decide
    rw [Finset.mem_Ico] at hy
    lia
  -- Prove Nat.digits 10 (kap x) = kapDigitsLE dList q
  have hdigs : Nat.digits 10 (kap x) = kapDigitsLE dList q := by
    rw [hkap_eq]
    exact digits_ofDigits_kapDigitsLE dList q (by rw [hdLen]; exact hell_pos) hdBounds
      (fun h1 => by rw [hd0]; exact hell1 (hdLen.symm.trans h1))
  -- Derive KapStep.count_eq by counting each digit in kapDigitsLE dList q
  refine ⟨hvalIn, hvalOut, hell_pos, hell1, ?_⟩
  intro k hk
  have hcount : digitCount (kap x) k = (kapDigitsLE dList q).count k := by
    unfold digitCount; rw [hdigs]
  rw [hcount]
  unfold kapDigitsLE
  simp only [List.count_append, List.count_reverse]
  have hd_cons : dList = dList.getD 0 0 :: dList.tail := by
    cases hdl : dList with
    | nil => rw [hdl] at hdLen; simp at hdLen; lia
    | cons a t => simp
  have htail_cnt : (dList.tail.map (9 - ·)).count k + (if k = 9 - maxDiff c then 1 else 0) =
      diffMult c (9 - k) := by
    have hmap := count_map_nine_sub dList (fun r hr => (hdBounds r hr).2) hk
    rw [hdCount (9 - k)] at hmap
    conv_rhs => rw [← hmap, hd_cons]
    rw [List.map_cons, List.count_cons, hd0]
    by_cases heq : k = 9 - maxDiff c
    · rw [if_pos heq, show (9 - maxDiff c == k) = true from beq_iff_eq.mpr heq.symm]; simp
    · rw [if_neg heq, show (9 - maxDiff c == k) = false from beq_false_of_ne (Ne.symm heq)]; simp
  have hdrop_cnt : dList.dropLast.count k + (if k = minDiff c then 1 else 0) = diffMult c k := by
    have hne : dList ≠ [] := by intro he; rw [he] at hdLen; simp at hdLen; lia
    have hsp : dList.dropLast ++ [dList.getLast hne] = dList := List.dropLast_append_getLast hne
    have hgl : dList.getLast hne = minDiff c := by
      rw [List.getLast_eq_getElem, ← List.getD_eq_getElem, hdLen, hdLast]
    have hc := congrArg (List.count k) hsp
    rw [List.count_append, List.count_singleton, hdCount k, hgl] at hc
    rw [← hc]
    by_cases heq : k = minDiff c
    · rw [if_pos heq, show (minDiff c == k) = true from beq_iff_eq.mpr heq.symm]; simp
    · rw [if_neg heq, show (minDiff c == k) = false from beq_false_of_ne (Ne.symm heq)]; simp
  have hbe1 : [10 - dList.getD 0 0].count k = if k = 10 - maxDiff c then 1 else 0 := by
    rw [hd0]
    by_cases heq : k = 10 - maxDiff c
    · rw [heq, if_pos rfl, List.count_singleton, beq_self_eq_true, if_pos rfl]
    · rw [if_neg heq, List.count_eq_zero.mpr (fun hm => heq (List.mem_singleton.mp hm))]
  have hbe2 : (List.replicate q 9).count k = if k = 9 then q else 0 := by
    by_cases heq : k = 9
    · rw [heq, if_pos rfl, List.count_replicate, beq_self_eq_true, if_pos rfl]
    · rw [if_neg heq, List.count_eq_zero.mpr (fun hm => heq (List.eq_of_mem_replicate hm))]
  have hbe3 : [dList.getD (dList.length - 1) 0 - 1].count k = if k = minDiff c - 1 then 1 else 0 := by
    rw [hdLen, hdLast]
    by_cases heq : k = minDiff c - 1
    · rw [heq, if_pos rfl, List.count_singleton, beq_self_eq_true, if_pos rfl]
    · rw [if_neg heq, List.count_eq_zero.mpr (fun hm => heq (List.mem_singleton.mp hm))]
  rw [hbe1, hbe2, hbe3]
  have hq_def : q = n - 2 * ell c := rfl
  rw [hq_def]
  linarith only [htail_cnt, hdrop_cnt]

/-! ## Section 6: Stage 1 — Structural Reductions (Lemmas 2.1 - 2.4) -/

private lemma maxDigit_eq_of {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {m : ℕ}
    (hpos : 0 < c m) (h0 : ∀ k, m < k → k < 10 → c k = 0) : maxDigit c = m := by
  have hge := le_maxDigit_of_pos h hpos
  have hm10 : m < 10 := by by_contra hge'; have := h.zero_above m (by lia); lia
  have hn : 0 < n := by have hs := h.sum_expand; interval_cases m <;> lia
  have hb := maxDigit_bounds h hn
  by_contra hne
  have := h0 (maxDigit c) (by lia) hb.1
  lia

private lemma minDigit_eq_of {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) {s : ℕ}
    (hpos : 0 < c s) (h0 : ∀ k < s, c k = 0) : minDigit c = s := by
  have hle := minDigit_le_of_pos h hpos
  have hs10 : s < 10 := by by_contra hge'; have := h.zero_above s (by lia); lia
  have hn : 0 < n := by have hs := h.sum_expand; interval_cases s <;> lia
  have hb := minDigit_bounds h hn
  by_contra hne
  have := h0 (minDigit c) (by lia)
  lia

private lemma ell_one_diffMult_eq {c : ℕ → ℕ} (h1 : ell c = 1) :
    minDiff c = maxDiff c ∧ ∀ d, diffMult c d = if d = maxDiff c then 1 else 0 := by
  have hb := maxDiff_bounds (by lia : 0 < ell c)
  have hmin : minDiff c = maxDiff c := by
    by_contra hne
    have hsum := diffMult_add_le_ell c hb.1 (by lia) (by lia) hb.2.2.1 hne
    lia
  refine ⟨hmin, fun d => ?_⟩
  by_cases hdr : d = maxDiff c
  · subst hdr; rw [if_pos rfl, diffMult_eq_ell_of_maxDiff_eq_minDiff (by lia) hmin.symm, h1]
  · rw [if_neg hdr]
    by_cases h0 : d = 0
    · subst h0; exact diffMult_zero c
    · by_cases hlt : d < maxDiff c
      · exact diffMult_eq_zero_of_lt_minDiff (by lia) (by rw [hmin]; exact hlt)
      · exact diffMult_eq_zero_of_gt_maxDiff (by lia)

private lemma TE_of_three_digits {c : ℕ → ℕ} {m a b : ℕ}
    (ha : a < 9) (hb : b < a)
    (hc : ∀ k < 10, c k = (if k = 9 then m else 0) + (if k = a then 1 else 0) + (if k = b then 1 else 0)) :
    ∀ u < 10, TE c u = m + (if u ≤ a then 1 else 0) + (if u ≤ b then 1 else 0) := by
  intro u hu
  unfold TE
  have hcongr : ∑ k ∈ Finset.Ico u 10, c k =
      ∑ k ∈ Finset.Ico u 10, ((if k = 9 then m else 0) + (if k = a then 1 else 0) + (if k = b then 1 else 0)) :=
    Finset.sum_congr rfl fun k hk => hc k (Finset.mem_Ico.mp hk).2
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]
  split_ifs <;> lia

private lemma sum_range_nine_sub_pair {d a b : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (ha5 : 5 ≤ a) (ha8 : a ≤ 8) (hb : b = 9 - a) :
    ∑ v ∈ Finset.range (10 - d), (if v + d = 9 ∧ (v = a ∨ v = b) then 1 else 0) =
      (if d = a then 1 else 0) + (if d = b then 1 else 0) := by
  have hcongr : ∑ v ∈ Finset.range (10 - d), (if v + d = 9 ∧ (v = a ∨ v = b) then 1 else 0) =
      ∑ v ∈ Finset.range (10 - d),
        (if v = 9 - d then (if 9 - d = a ∨ 9 - d = b then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> lia
  rw [hcongr, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs <;> lia

private lemma ell_of_two_diffs {c : ℕ → ℕ} {a b : ℕ} (ha5 : 5 ≤ a) (ha8 : a ≤ 8) (hb : b = 9 - a)
    (hdm : ∀ d, 1 ≤ d → d ≤ 9 → diffMult c d = (if d = a then 1 else 0) + (if d = b then 1 else 0)) :
    ell c = 2 := by
  unfold ell
  have hcongr : ∑ d ∈ Finset.Ico 1 10, diffMult c d =
      ∑ d ∈ Finset.Ico 1 10, ((if d = a then 1 else 0) + (if d = b then 1 else 0)) :=
    Finset.sum_congr rfl fun d hd => hdm d (Finset.mem_Ico.mp hd).1 (by have := (Finset.mem_Ico.mp hd).2; lia)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]
  split_ifs <;> lia

private lemma cycle_ell_one_left_ge4 {n a b : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h1 : ell cC = 1) (hn4 : n ≥ 4)
    (hab : 5 ≤ a ∧ a ≤ 8 ∧ b = 9 - a ∧ 1 ≤ b ∧ b ≤ 4)
    (ha_def : a = max (maxDiff cC - 1) (10 - maxDiff cC))
    (hcD' : ∀ k < 10, cD k = (if k = 9 then n - 2 else 0) +
      (if k = a then 1 else 0) + (if k = b then 1 else 0)) :
    InClassifiedFamily n cC cD := by
  have hD_TE : ∀ u < 10, TE cD u =
      (n - 2) + (if u ≤ a then 1 else 0) + (if u ≤ b then 1 else 0) :=
    TE_of_three_digits (by lia : a < 9) (by lia : b < a) hcD'
  have hD_BS : ∀ v < 10, BS cD v = (if b < v then 1 else 0) + (if a < v then 1 else 0) := by
    intro v hv
    have hTE := hD_TE v hv
    have hadd := TE_add_BS_eq hCD.validOut (by lia : v ≤ 10)
    by_cases hvb : v ≤ b
    · rw [if_pos (by lia : v ≤ a), if_pos hvb] at hTE
      rw [if_neg (by lia : ¬ b < v), if_neg (by lia : ¬ a < v)]; lia
    · rw [if_neg hvb] at hTE; rw [if_pos (by lia : b < v)]
      by_cases hva : v ≤ a
      · rw [if_pos hva] at hTE; rw [if_neg (by lia : ¬ a < v)]; lia
      · rw [if_neg hva] at hTE; rw [if_pos (by lia : a < v)]; lia
  have hpairD : ∀ u v, v < u → u < 10 →
      pairCount cD u v = if u = 9 ∧ (v = a ∨ v = b) then 1 else 0 := by
    intro u v hvu hu
    by_cases hu9 : u = 9
    · subst hu9
      unfold pairCount
      have hTS9 : TS cD 9 = 0 := TS_nine cD
      have hTE9 : TE cD 9 = n - 2 := by
        have := hD_TE 9 (by decide)
        rw [if_neg (by lia : ¬ 9 ≤ a), if_neg (by lia : ¬ 9 ≤ b)] at this; lia
      have hBSv := hD_BS v (by lia)
      have hBEv : BE cD v = BS cD v + cD v := BE_eq_BS_add
      have hcv := hcD' v (by lia)
      rw [if_neg (by lia : v ≠ 9), zero_add] at hcv
      rw [hTS9, hTE9, hBEv, hBSv, hcv]
      rcases lt_trichotomy v b with hltb | hvb | hgtb
      · rw [if_neg (by lia : ¬ b < v), if_neg (by lia : ¬ a < v),
            if_neg (by lia : v ≠ a), if_neg (by lia : v ≠ b),
            if_neg (by lia : ¬ (9 = 9 ∧ (v = a ∨ v = b)))]; lia
      · rw [hvb, if_neg (by lia : ¬ b < b), if_neg (by lia : ¬ a < b),
            if_neg (by lia : b ≠ a), if_pos rfl,
            if_pos ⟨rfl, Or.inr rfl⟩]; lia
      · rcases lt_trichotomy v a with hlta | hva | hgta
        · rw [if_pos hgtb, if_neg (by lia : ¬ a < v),
              if_neg (by lia : v ≠ a), if_neg (by lia : v ≠ b),
              if_neg (by lia : ¬ (9 = 9 ∧ (v = a ∨ v = b)))]; lia
        · rw [hva, if_pos (by lia : b < a), if_neg (by lia : ¬ a < a),
              if_pos rfl, if_neg (by lia : a ≠ b),
              if_pos ⟨rfl, Or.inl rfl⟩]; lia
        · rw [if_pos hgtb, if_pos hgta,
              if_neg (by lia : v ≠ a), if_neg (by lia : v ≠ b),
              if_neg (by lia : ¬ (9 = 9 ∧ (v = a ∨ v = b)))]; lia
    · rw [if_neg (show ¬ (u = 9 ∧ (v = a ∨ v = b)) by lia)]
      apply pairCount_eq_zero_of_le_bot
      have hTSu : TS cD u = TE cD (u + 1) := rfl
      have hTSu' := hD_TE (u + 1) (by lia)
      have hBEv : BE cD v = BS cD v + cD v := BE_eq_BS_add
      have hBSv := hD_BS v (by lia)
      have hcv := hcD' v (by lia)
      rw [if_neg (by lia : v ≠ 9), zero_add] at hcv
      have hb1 : (if b < v then 1 else 0) + (if v = b then 1 else 0) ≤ 1 := by
        by_cases h : b < v
        · rw [if_pos h, if_neg (by lia)]
        · rw [if_neg h]; by_cases he : v = b <;> simp [he]
      have ha1 : (if a < v then 1 else 0) + (if v = a then 1 else 0) ≤ 1 := by
        by_cases h : a < v
        · rw [if_pos h, if_neg (by lia)]
        · rw [if_neg h]; by_cases he : v = a <;> simp [he]
      lia
  have hdmD : ∀ d, 1 ≤ d → d ≤ 9 → diffMult cD d = (if d = a then 1 else 0) + (if d = b then 1 else 0) := by
    intro d hd1 hd9
    unfold diffMult
    rw [if_neg (by lia)]
    have hcongr : ∑ v ∈ Finset.range (10 - d), pairCount cD (v + d) v =
        ∑ v ∈ Finset.range (10 - d), (if v + d = 9 ∧ (v = a ∨ v = b) then 1 else 0) :=
      Finset.sum_congr rfl fun v hv => hpairD (v + d) v (by lia) (by rw [Finset.mem_range] at hv; lia)
    rw [hcongr]
    exact sum_range_nine_sub_pair hd1 hd9 hab.1 hab.2.1 hab.2.2.1
  have hellD : ell cD = 2 := ell_of_two_diffs hab.1 hab.2.1 hab.2.2.1 hdmD
  have hmaxD : maxDiff cD = a := by
    apply maxDiff_eq_of_pos_of_gt_zero (by lia) (by lia)
    · rw [hdmD a (by lia) (by lia), if_pos rfl]; lia
    · intro d hd1 hd9; rw [hdmD d (by lia) hd9, if_neg (by lia), if_neg (by lia)]
  have hminD : minDiff cD = b := by
    apply minDiff_eq_of_pos_of_lt_zero (by lia) (by lia)
    · rw [hdmD b (by lia) (by lia), if_pos rfl]; lia
    · intro d hd1 hdb; rw [hdmD d hd1 (by lia), if_neg (by lia), if_neg (by lia)]
  have hcC : ∀ k < 10, cC k = (if k = a then 2 else 0) + (if k = 9 then n - 4 else 0) +
      (if k = b + 1 then 1 else 0) + (if k = b - 1 then 1 else 0) := by
    intro k hk
    have hck := hDC.count_eq k hk
    rw [hmaxD, hminD, hellD] at hck
    have hdk : diffMult cD k = (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
      by_cases hk0 : k = 0
      · subst hk0; rw [diffMult_zero, if_neg (by lia), if_neg (by lia)]
      · exact hdmD k (by lia) (by lia)
    have hd9k : diffMult cD (9 - k) = (if 9 - k = a then 1 else 0) + (if 9 - k = b then 1 else 0) := by
      by_cases hk9 : k = 9
      · subst hk9; rw [diffMult_zero, if_neg (by lia), if_neg (by lia)]
      · exact hdmD (9 - k) (by lia) (by lia)
    rw [hdk, hd9k] at hck
    have h1a : (if k = 9 - a then 1 else 0) = (if 9 - k = a then 1 else 0) := by
      by_cases h : k = 9 - a
      · rw [if_pos h, if_pos (by lia)]
      · rw [if_neg h, if_neg (by lia)]
    have h2a : (if 9 - k = b then 1 else 0) = (if k = a then 1 else 0) := by
      by_cases h : k = a
      · rw [if_pos h, if_pos (by lia)]
      · rw [if_neg h, if_neg (by lia)]
    have h3a : (if k = 10 - a then 1 else 0) = (if k = b + 1 then 1 else 0) := by
      rw [show 10 - a = b + 1 by lia]
    have h4a : (if k = a then 1 else 0) + (if k = a then 1 else 0) = (if k = a then 2 else 0) := by
      by_cases h : k = a <;> simp [h]
    rw [h1a, h2a, h3a, show 2 * 2 = 4 from rfl] at hck
    rw [← h4a]
    lia
  by_cases hn6 : n ≥ 6
  · have hle := min_TE_BS_le_ell hCD.validIn (k := 9) (by decide)
    have hTE9 : TE cC 9 = cC 9 := by rw [TE_eq_TS_add (by decide), TS_nine, zero_add]
    have hBS9 : BS cC 9 = n - cC 9 := by have := TE_add_BS_eq hCD.validIn (by decide : 9 ≤ 10); lia
    have hcC9 := hcC 9 (by decide)
    rw [if_neg (by lia), if_pos rfl, if_neg (by lia), if_neg (by lia)] at hcC9
    lia
  · by_cases ha6 : a ≥ 6
    · have hle := min_TE_BS_le_ell hCD.validIn (k := a) (by lia)
      have hTEa : TE cC a ≥ 2 := by
        have := TE_eq_TS_add (c := cC) (u := a) (by lia)
        have hca := hcC a (by lia)
        rw [if_pos rfl] at hca; lia
      have hBSa : BS cC a ≥ 2 := by
        have hsub : ({b - 1, b + 1} : Finset ℕ) ⊆ Finset.range a := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rw [Finset.mem_range]; lia
        have hsum := Finset.sum_le_sum_of_subset (f := cC) hsub
        rw [Finset.sum_pair (by lia : b - 1 ≠ b + 1)] at hsum
        have hc1 := hcC (b - 1) (by lia)
        have hc2 := hcC (b + 1) (by lia)
        rw [if_pos rfl] at hc1; rw [if_pos rfl] at hc2
        unfold BS; lia
      lia
    · have ha5 : a = 5 := by lia
      have hb4 : b = 4 := by lia
      by_cases hn5 : n = 5
      · left
        refine ⟨hn5, Or.inl ⟨?_, ?_⟩⟩
        · funext k
          by_cases hk : k < 10
          · have hck := hcC k hk
            rw [ha5, hb4, hn5] at hck
            interval_cases k <;> simp [fam1CountVecA] at hck ⊢ <;> lia
          · rw [hCD.validIn.zero_above k (by lia), fam1CountVecA_zero_above (by lia)]
        · funext k
          by_cases hk : k < 10
          · have hdk := hcD' k hk
            rw [ha5, hb4, hn5] at hdk
            interval_cases k <;> simp [fam1CountVecB] at hdk ⊢ <;> lia
          · rw [hCD.validOut.zero_above k (by lia), fam1CountVecB_zero_above (by lia)]
      · have hn4' : n = 4 := by lia
        have hM5 : maxDigit cC = 5 := by
          apply maxDigit_eq_of hCD.validIn
          · have := hcC 5 (by decide); rw [ha5, hb4, hn4'] at this; simp at this; lia
          · intro k hk1 hk2; have := hcC k hk2; rw [ha5, hb4, hn4'] at this
            simp only [Nat.sub_self, ite_self, add_zero] at this
            rw [if_neg (by lia), if_neg (by lia), if_neg (by lia)] at this; lia
        have hs3 : minDigit cC = 3 := by
          apply minDigit_eq_of hCD.validIn
          · have := hcC 3 (by decide); rw [ha5, hb4, hn4'] at this; simp at this; lia
          · intro k hk; have := hcC k (by lia); rw [ha5, hb4, hn4'] at this
            simp only [Nat.sub_self, ite_self, add_zero] at this
            rw [if_neg (by lia), if_neg (by lia), if_neg (by lia)] at this; lia
        have hmax := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
        rw [hM5, hs3] at hmax
        lia

private lemma cycle_ell_one_left_two {a b : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep 2 cC cD) (hDC : KapStep 2 cD cC)
    (hab : 5 ≤ a ∧ a ≤ 8 ∧ b = 9 - a ∧ 1 ≤ b ∧ b ≤ 4)
    (ha_def : a = max (maxDiff cC - 1) (10 - maxDiff cC))
    (hcD' : ∀ k < 10, cD k = (if k = 9 then 2 - 2 else 0) +
      (if k = a then 1 else 0) + (if k = b then 1 else 0)) :
    False := by
  have hMD : maxDigit cD = a := by
    apply maxDigit_eq_of hCD.validOut
    · have := hcD' a (by lia); rw [if_pos rfl] at this; lia
    · intro k hk1 hk2; have := hcD' k hk2
      simp only [Nat.sub_self, ite_self, zero_add] at this
      rw [if_neg (by lia), if_neg (by lia)] at this; lia
  have hsD : minDigit cD = b := by
    apply minDigit_eq_of hCD.validOut
    · have := hcD' b (by lia); rw [if_pos rfl] at this; lia
    · intro k hk; have := hcD' k (by lia)
      simp only [Nat.sub_self, ite_self, zero_add] at this
      rw [if_neg (by lia), if_neg (by lia)] at this; lia
  have hellD : ell cD = 1 := by
    have := two_mul_ell_le hDC.validIn; have := hDC.ell_pos; lia
  have hmaxD := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).1
  rw [hMD, hsD] at hmaxD
  obtain ⟨hminD, hdmD⟩ := ell_one_diffMult_eq hellD
  have hge2 := hDC.ell_one_ge_two hellD
  have hcC : ∀ k < 10, cC k = (if k = 10 - (a - b) then 1 else 0) + (if k = a - b - 1 then 1 else 0) := by
    intro k hk
    have hck := hDC.count_eq k hk
    rw [hminD, hellD, hdmD k, hdmD (9 - k), hmaxD] at hck
    have h9d : (if k = 9 - (a - b) then 1 else 0) = (if 9 - k = a - b then 1 else 0) := by
      by_cases h : k = 9 - (a - b)
      · rw [if_pos h, if_pos (by lia)]
      · rw [if_neg h, if_neg (by lia)]
    rw [h9d, mul_one, Nat.sub_self, ite_self] at hck
    lia
  have hMC : maxDigit cC = max (10 - (a - b)) (a - b - 1) := by
    apply maxDigit_eq_of hCD.validIn
    · have := hcC (max (10 - (a - b)) (a - b - 1)) (by lia); split_ifs at this <;> lia
    · intro k hk1 hk2; have := hcC k hk2
      rw [if_neg (by lia), if_neg (by lia)] at this; lia
  have hsC : minDigit cC = min (10 - (a - b)) (a - b - 1) := by
    apply minDigit_eq_of hCD.validIn
    · have := hcC (min (10 - (a - b)) (a - b - 1)) (by lia); split_ifs at this <;> lia
    · intro k hk; have := hcC k (by lia)
      rw [if_neg (by lia), if_neg (by lia)] at this; lia
  have hmaxC := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
  rw [hMC, hsC] at hmaxC
  lia

private lemma cycle_ell_one_left_three {a b : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep 3 cC cD) (hDC : KapStep 3 cD cC) (hne : cC ≠ cD)
    (hab : 5 ≤ a ∧ a ≤ 8 ∧ b = 9 - a ∧ 1 ≤ b ∧ b ≤ 4)
    (ha_def : a = max (maxDiff cC - 1) (10 - maxDiff cC))
    (hcD' : ∀ k < 10, cD k = (if k = 9 then 3 - 2 else 0) +
      (if k = a then 1 else 0) + (if k = b then 1 else 0)) :
    False := by
  have hellD : ell cD = 1 := by
    have := two_mul_ell_le hDC.validIn; have := hDC.ell_pos; lia
  have hMD : maxDigit cD = 9 := by
    apply maxDigit_eq_of hCD.validOut
    · have := hcD' 9 (by decide); rw [if_pos rfl] at this; lia
    · intro k hk1 hk2; lia
  have hsD : minDigit cD = b := by
    apply minDigit_eq_of hCD.validOut
    · have := hcD' b (by lia); rw [if_pos rfl] at this; lia
    · intro k hk; have := hcD' k (by lia)
      rw [if_neg (by lia), if_neg (by lia), if_neg (by lia)] at this; lia
  have hmaxD := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).1
  rw [hMD, hsD] at hmaxD
  obtain ⟨hminD, hdmD⟩ := ell_one_diffMult_eq hellD
  have hcC : ∀ k < 10, cC k = (if k = 9 then 1 else 0) + (if k = 10 - a then 1 else 0) +
      (if k = a - 1 then 1 else 0) := by
    intro k hk
    have hck := hDC.count_eq k hk
    rw [hminD, hellD, hdmD k, hdmD (9 - k), show maxDiff cD = a by lia] at hck
    have h9a : (if k = 9 - a then 1 else 0) = (if 9 - k = a then 1 else 0) := by
      by_cases h : k = 9 - a
      · rw [if_pos h, if_pos (by lia)]
      · rw [if_neg h, if_neg (by lia)]
    rw [h9a, show 3 - 2 * 1 = 1 from rfl] at hck
    lia
  have hMC : maxDigit cC = 9 := by
    apply maxDigit_eq_of hCD.validIn
    · have := hcC 9 (by decide); rw [if_pos rfl] at this; lia
    · intro k hk1 hk2; lia
  have hsC : minDigit cC = min (10 - a) (a - 1) := by
    apply minDigit_eq_of hCD.validIn
    · have := hcC (min (10 - a) (a - 1)) (by lia); split_ifs at this <;> lia
    · intro k hk; have := hcC k (by lia)
      rw [if_neg (by lia), if_neg (by lia), if_neg (by lia)] at this; lia
  have hmaxC := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
  rw [hMC, hsC] at hmaxC
  by_cases ha5 : a = 5
  · apply hne
    rw [ValidCount.eq_iff hCD.validIn hCD.validOut]
    intro k hk; rw [hcC k hk, hcD' k hk, ha5, show b = 4 by lia]
  · lia

private lemma cycle_ell_one_left {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (hne : cC ≠ cD)
    (h1 : ell cC = 1) : InClassifiedFamily n cC cD := by
  have hbC := maxDiff_bounds hCD.ell_pos
  have hr2 : 2 ≤ maxDiff cC := hCD.ell_one_ge_two h1
  set r := maxDiff cC
  obtain ⟨hminC, hdmC⟩ := ell_one_diffMult_eq h1
  have hcD : ∀ k < 10, cD k = (if k = 9 then n - 2 else 0) +
      (if k = 10 - r then 1 else 0) + (if k = r - 1 then 1 else 0) := by
    intro k hk
    have hck := hCD.count_eq k hk
    rw [hminC, h1, hdmC k, hdmC (9 - k)] at hck
    have h9r : (if k = 9 - r then 1 else 0) = (if 9 - k = r then 1 else 0) := by
      by_cases hkr : k = 9 - r
      · rw [if_pos hkr, if_pos (by lia)]
      · rw [if_neg hkr, if_neg (by lia)]
    dsimp only [r] at h9r ⊢
    rw [h9r, mul_one] at hck
    lia
  set a := max (r - 1) (10 - r) with ha_def
  set b := min (r - 1) (10 - r)
  have hab : 5 ≤ a ∧ a ≤ 8 ∧ b = 9 - a ∧ 1 ≤ b ∧ b ≤ 4 := by lia
  have hcD' : ∀ k < 10, cD k = (if k = 9 then n - 2 else 0) +
      (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
    intro k hk
    rw [hcD k hk]
    by_cases hle : r - 1 ≤ 10 - r
    · have ha : a = 10 - r := by lia
      have hb : b = r - 1 := by lia
      rw [ha, hb]
    · have ha : a = r - 1 := by lia
      have hb : b = 10 - r := by lia
      rw [ha, hb]; lia
  have hn2 : 2 ≤ n := by have := two_mul_ell_le hCD.validIn; lia
  by_cases hn4 : n ≥ 4
  · exact cycle_ell_one_left_ge4 hCD hDC h1 hn4 hab ha_def hcD'
  · have hn23 : n = 2 ∨ n = 3 := by lia
    rcases hn23 with rfl | rfl
    · exact absurd (cycle_ell_one_left_two hCD hDC hab ha_def hcD') id
    · exact absurd (cycle_ell_one_left_three hCD hDC hne hab ha_def hcD') id

theorem cycle_ell_one_is_fam1 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (hne : cC ≠ cD)
    (h1 : ell cC = 1 ∨ ell cD = 1) :
    InClassifiedFamily n cC cD := by
  rcases h1 with hC1 | hD1
  · exact cycle_ell_one_left hCD hDC hne hC1
  · exact (cycle_ell_one_left hDC hCD hne.symm hD1).symm

private lemma cycle_ell_not_lt_A1 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (hC : 2 ≤ ell cC) (hstep : ell cC + 1 = ell cD)
    (hMD5 : maxDiff cD = 5) (_hLD_lt5 : minDiff cD < 5)
    (hM5 : maxDiff cC = 5) (hLC5 : minDiff cC = 5)
    (hcD0 : cD 0 = 0) (hcD1 : cD 1 = 0) (hcD2 : cD 2 = 0) (hcD3 : cD 3 = 0) : False := by
  have h2lD := two_mul_ell_le hDC.validIn
  have hdm5 : diffMult cC 5 = ell cC := by
    rw [← hM5]; exact diffMult_eq_ell_of_maxDiff_eq_minDiff hCD.ell_pos (by lia)
  have hd_lt5 : ∀ d, 1 ≤ d → d < 5 → diffMult cC d = 0 := fun d h1 h2 =>
    diffMult_eq_zero_of_lt_minDiff h1 (by lia)
  have hd_gt5 : ∀ d, 5 < d → diffMult cC d = 0 := fun d hd =>
    diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hcD_val : cD 4 = ell cC ∧ cD 5 = ell cC ∧ cD 6 = 0 ∧ cD 7 = 0 ∧ cD 8 = 0 ∧ cD 9 = n - 2 * ell cC := by
    have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
    have h6 := hCD.count_eq 6 (by decide); have h7 := hCD.count_eq 7 (by decide)
    have h8 := hCD.count_eq 8 (by decide); have h9 := hCD.count_eq 9 (by decide)
    rw [hM5, hLC5] at h4 h5 h6 h7 h8 h9
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h4 h5 h6 h7 h8 h9
    have := diffMult_zero cC
    have := hd_lt5 1 (by lia) (by lia); have := hd_lt5 2 (by lia) (by lia)
    have := hd_lt5 3 (by lia) (by lia); have := hd_lt5 4 (by lia) (by lia)
    have := hd_gt5 6 (by lia); have := hd_gt5 7 (by lia)
    have := hd_gt5 8 (by lia); have := hd_gt5 9 (by lia)
    clear hCD hDC hd_lt5 hd_gt5
    lia
  have hp0 : ∀ u v, v < u → u < 10 → ¬ (u = 9 ∧ v = 4) → ¬ (u = 9 ∧ v = 5) → ¬ (u = 5 ∧ v = 4) →
      pairCount cD u v = 0 := by
    intro u v hvu hu h1 h2 h3
    by_cases hu459 : u = 9 ∨ u = 5 ∨ u = 4
    · rcases hu459 with rfl | rfl | rfl
      · exact pairCount_eq_zero_of_right_zero (by clear hCD hDC hd_lt5 hd_gt5; interval_cases v <;> lia)
      · exact pairCount_eq_zero_of_right_zero (by clear hCD hDC hd_lt5 hd_gt5; interval_cases v <;> lia)
      · exact pairCount_eq_zero_of_right_zero (by clear hCD hDC hd_lt5 hd_gt5; interval_cases v <;> lia)
    · exact pairCount_eq_zero_of_left_zero hu (by clear hCD hDC hd_lt5 hd_gt5; interval_cases u <;> lia)
  have hp94 : pairCount cD 9 4 = min (n - 2 * ell cC) (ell cC) := by
    unfold pairCount; rw [TE_nine, TS_nine, BS_four, BE_four]
    clear hCD hDC hd_lt5 hd_gt5 hp0; lia
  have hp95 : pairCount cD 9 5 = min (n - 2 * ell cC) (2 * ell cC) - ell cC := by
    unfold pairCount; rw [TE_nine, TS_nine, BS_five, BE_five]
    clear hCD hDC hd_lt5 hd_gt5 hp0; lia
  have hp54 : pairCount cD 5 4 = ell cC - (n - 2 * ell cC) := by
    unfold pairCount; rw [TE_five, TS_five, BS_four, BE_four]
    clear hCD hDC hd_lt5 hd_gt5 hp0; lia
  have hdD1 : diffMult cD 1 = pairCount cD 5 4 := by
    rw [diffMult_one, hp0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 4 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 6 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 7 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 8 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 9 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  have hdD4 : diffMult cD 4 = pairCount cD 9 5 := by
    rw [diffMult_four, hp0 4 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 5 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 6 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 7 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  have hdD5 : diffMult cD 5 = pairCount cD 9 4 := by
    rw [diffMult_five, hp0 5 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 6 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 7 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 8 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp
  have hdD2 : diffMult cD 2 = 0 := by
    rw [diffMult_two, hp0 2 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 4 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 5 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 6 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 7 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 8 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hdD3 : diffMult cD 3 = 0 := by
    rw [diffMult_three, hp0 3 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 4 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 5 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 6 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 7 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 8 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hp0 9 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hdD6 : diffMult cD 6 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdD7 : diffMult cD 7 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdD8 : diffMult cD 8 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdD9 : diffMult cD 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have heD := ell_expand cD
  rw [hdD1, hdD2, hdD3, hdD4, hdD5, hdD6, hdD7, hdD8, hdD9, hp94, hp95, hp54] at heD
  have hqC_eq : n - 2 * ell cC = ell cC + 1 := by
    clear hCD hDC hd_lt5 hd_gt5 hp0 hp94 hp95 hp54 hdD1 hdD4 hdD5; lia
  have hdD1_0 : diffMult cD 1 = 0 := by rw [hdD1, hp54, hqC_eq]; lia
  have hdD4_1 : diffMult cD 4 = 1 := by rw [hdD4, hp95, hqC_eq]; lia
  have hdD5_l : diffMult cD 5 = ell cC := by rw [hdD5, hp94, hqC_eq]; lia
  clear hp94 hp95 hp54 hdD1 hdD4 hdD5 heD
  have hminD4 : minDiff cD = 4 := by
    apply minDiff_eq_of_pos_of_lt_zero (by decide) (by decide) (by lia)
    intro r hr1 hr4; clear hCD hDC hd_lt5 hd_gt5 hp0; interval_cases r <;> lia
  have hcC9 : 0 < cC 9 := by
    have h9 := hDC.count_eq 9 (by decide)
    rw [hMD5, hminD4] at h9
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h9
    clear hCD hDC hd_lt5 hd_gt5 hp0; lia
  have hcC3 : 0 < cC 3 := by
    have h3 := hDC.count_eq 3 (by decide)
    rw [hMD5, hminD4] at h3
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h3
    clear hCD hDC hd_lt5 hd_gt5 hp0; lia
  have hMC9 : maxDigit cC = 9 := by unfold maxDigit; simp [hcC9]
  have hsC3 : minDigit cC ≤ 3 := minDigit_le_of_pos hCD.validIn hcC3
  have hmaxC := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
  lia

private lemma cycle_ell_not_lt_A2 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (hC : 2 ≤ ell cC) (hD : 2 ≤ ell cD) (hstep : ell cC + 1 = ell cD)
    (hMD5 : maxDiff cD = 5) (hLD_lt5 : minDiff cD < 5)
    (hM6 : maxDiff cC = 6) (hLC5 : minDiff cC = 5)
    (hdm6 : diffMult cC 6 = 1)
    (hcD0 : cD 0 = 0) (hcD1 : cD 1 = 0) (hcD2 : cD 2 = 0) (hcD3 : cD 3 = 0) : False := by
  have h2lD := two_mul_ell_le hDC.validIn
  have hd_lt5 : ∀ d, 1 ≤ d → d < 5 → diffMult cC d = 0 := fun d h1 h2 =>
    diffMult_eq_zero_of_lt_minDiff h1 (by lia)
  have hd_gt6 : ∀ d, 6 < d → diffMult cC d = 0 := fun d hd =>
    diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdm5 : diffMult cC 5 = ell cC - 1 := by
    have he := ell_expand cC
    have := hd_lt5 1 (by lia) (by lia); have := hd_lt5 2 (by lia) (by lia)
    have := hd_lt5 3 (by lia) (by lia); have := hd_lt5 4 (by lia) (by lia)
    have := hd_gt6 7 (by lia); have := hd_gt6 8 (by lia); have := hd_gt6 9 (by lia)
    clear hCD hDC hd_lt5 hd_gt6; lia
  have hcD_val : cD 4 = ell cC + 1 ∧ cD 5 = ell cC - 2 ∧ cD 6 = 1 ∧ cD 7 = 0 ∧ cD 8 = 0 ∧
      cD 9 = n - 2 * ell cC := by
    have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
    have h6 := hCD.count_eq 6 (by decide); have h7 := hCD.count_eq 7 (by decide)
    have h8 := hCD.count_eq 8 (by decide); have h9 := hCD.count_eq 9 (by decide)
    rw [hM6, hLC5] at h4 h5 h6 h7 h8 h9
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h4 h5 h6 h7 h8 h9
    have := diffMult_zero cC
    have := hd_lt5 1 (by lia) (by lia); have := hd_lt5 2 (by lia) (by lia)
    have := hd_lt5 3 (by lia) (by lia); have := hd_lt5 4 (by lia) (by lia)
    have := hd_gt6 7 (by lia); have := hd_gt6 8 (by lia); have := hd_gt6 9 (by lia)
    clear hCD hDC hd_lt5 hd_gt6; lia
  have hBE4 : BE cD 4 = ell cD := by rw [BE_four]; clear hCD hDC hd_lt5 hd_gt6; lia
  have hBS4 : BS cD 4 = 0 := by rw [BS_four]; clear hCD hDC hd_lt5 hd_gt6; lia
  by_cases hqD0 : n = 2 * ell cD
  · by_cases hC3 : 3 ≤ ell cC
    · have hp54 : 0 < pairCount cD 5 4 := by
        unfold pairCount; rw [TE_five, TS_five, hBE4, hBS4]
        clear hCD hDC hd_lt5 hd_gt6; lia
      have hdmD1 : 0 < diffMult cD 1 := lt_of_lt_of_le hp54 (pairCount_le_diffMult (by lia) (by lia))
      have hminD1 : minDiff cD = 1 := minDiff_eq_of_pos_of_lt_zero (by lia) (by lia) hdmD1 (by lia)
      have hpresD := hDC.present_digits hD
      have hle0 := minDigit_le_of_pos hCD.validIn (by rw [hminD1] at hpresD; exact hpresD.2.2.1)
      have hge8 := le_maxDigit_of_pos hCD.validIn (by rw [hminD1] at hpresD; exact hpresD.2.2.2)
      have hmaxC := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
      lia
    · have hC2 : ell cC = 2 := by lia
      have hp94 : pairCount cD 9 4 = 2 := by
        unfold pairCount; rw [TE_nine, TS_nine, hBE4, hBS4]
        clear hCD hDC hd_lt5 hd_gt6; lia
      have hp64 : pairCount cD 6 4 = 1 := by
        unfold pairCount; rw [TE_six, TS_six, hBE4, hBS4]
        clear hCD hDC hd_lt5 hd_gt6; lia
      have hdmD5 : 2 ≤ diffMult cD 5 := by
        have : pairCount cD 9 4 ≤ diffMult cD 5 := pairCount_le_diffMult (c := cD) (u := 9) (v := 4) (by lia) (by lia)
        lia
      have hdmD2 : 1 ≤ diffMult cD 2 := by
        have : pairCount cD 6 4 ≤ diffMult cD 2 := pairCount_le_diffMult (c := cD) (u := 6) (v := 4) (by lia) (by lia)
        lia
      have heD := ell_expand cD
      have hdmD_eq : diffMult cD 1 = 0 ∧ diffMult cD 2 = 1 ∧ diffMult cD 3 = 0 ∧
          diffMult cD 4 = 0 ∧ diffMult cD 5 = 2 ∧ diffMult cD 6 = 0 ∧
          diffMult cD 7 = 0 ∧ diffMult cD 8 = 0 ∧ diffMult cD 9 = 0 := by
        clear hCD hDC hd_lt5 hd_gt6; lia
      have hminD2 : minDiff cD = 2 := by
        apply minDiff_eq_of_pos_of_lt_zero (by lia) (by lia) (by lia)
        intro r hr1 hr2; have hr1' : r = 1 := by lia
        rw [hr1']; exact hdmD_eq.1
      have hcC_val : cC 1 = 1 ∧ cC 4 = 1 ∧ cC 5 = 3 ∧ cC 7 = 1 ∧
          cC 0 = 0 ∧ cC 2 = 0 ∧ cC 3 = 0 ∧ cC 6 = 0 ∧ cC 8 = 0 ∧ cC 9 = 0 := by
        have h0 := hDC.count_eq 0 (by decide); have h1 := hDC.count_eq 1 (by decide)
        have h2 := hDC.count_eq 2 (by decide); have h3 := hDC.count_eq 3 (by decide)
        have h4 := hDC.count_eq 4 (by decide); have h5 := hDC.count_eq 5 (by decide)
        have h6 := hDC.count_eq 6 (by decide); have h7 := hDC.count_eq 7 (by decide)
        have h8 := hDC.count_eq 8 (by decide); have h9 := hDC.count_eq 9 (by decide)
        rw [hMD5, hminD2] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
        have := diffMult_zero cD
        rw [hqD0, Nat.sub_self, add_zero] at h9
        rcases hdmD_eq with ⟨_, _, _, _, _, _, _, _, _⟩
        clear hCD hDC hd_lt5 hd_gt6
        exact ⟨by lia, by lia, by lia, by lia, by lia, by lia, by lia, by lia, by lia, by lia⟩
      have hp54C : pairCount cC 5 4 = 1 := by
        unfold pairCount; rw [TE_five, TS_five, BS_four, BE_four]
        clear hCD hDC hd_lt5 hd_gt6; lia
      have hdmC1 : pairCount cC 5 4 ≤ diffMult cC 1 :=
        pairCount_le_diffMult (c := cC) (u := 5) (v := 4) (by lia) (by lia)
      have := hd_lt5 1 (by lia) (by lia)
      lia
  · by_cases hC2 : ell cC = 2
    · have hp94 : pairCount cD 9 4 = 3 := by
        unfold pairCount; rw [TE_nine, TS_nine, hBE4, hBS4]
        clear hCD hDC hd_lt5 hd_gt6; lia
      have hdmD5 : 3 ≤ diffMult cD 5 := by
        have : pairCount cD 9 4 ≤ diffMult cD 5 := pairCount_le_diffMult (c := cD) (u := 9) (v := 4) (by lia) (by lia)
        lia
      have heD := ell_expand cD
      have hminD5 : minDiff cD = 5 := by
        apply minDiff_eq_of_pos_of_lt_zero (by lia) (by lia) (by lia)
        intro r hr1 hr5; clear hCD hDC hd_lt5 hd_gt6; interval_cases r <;> lia
      lia
    · obtain ⟨t, b, hlt_tb, ht10, htb, hT1, hT2, hB1, hB2⟩ := exists_last_pair hDC.validIn hDC.ell_pos
      have hb4 : b = 4 := by
        by_contra hne4
        rcases lt_or_gt_of_ne hne4 with hlt4 | hgt4
        · have : BE cD b ≤ BS cD 4 := BS_mono (by lia : b + 1 ≤ 4); lia
        · have : BE cD 4 ≤ BS cD b := BS_mono (by lia : 5 ≤ b); lia
      have ht56 : t = 5 ∨ t = 6 := by
        have hct : 0 < cD t := by rw [TE_eq_TS_add ht10] at hT2; lia
        have : t ≤ 8 := by lia
        clear hCD hDC hd_lt5 hd_gt6; interval_cases t <;> lia
      have hminD_le2 : minDiff cD ≤ 2 := by lia
      have hpresD := hDC.present_digits hD
      have hsC_le1 : minDigit cC ≤ 1 := by
        have := minDigit_le_of_pos hCD.validIn hpresD.2.2.1; lia
      have hcC9 : 0 < cC 9 := by
        have h9 := hDC.count_eq 9 (by decide)
        rw [hMD5] at h9
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h9
        split_ifs at h9 <;> lia
      have hMC9 : maxDigit cC = 9 := by unfold maxDigit; simp [hcC9]
      have hmaxC := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
      lia

private lemma cycle_ell_not_lt_B {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (hC : 2 ≤ ell cC) (hstep : ell cC + 1 = ell cD)
    (hnD : n = 2 * ell cD) (hMD_gt5 : 5 < maxDiff cD) (hLD5 : minDiff cD = 5) : False := by
  have hbC := maxDiff_bounds hCD.ell_pos
  obtain ⟨t, b, hlt_tb, ht10, htb, hT1, hT2, hB1, hB2⟩ := exists_last_pair hDC.validIn hDC.ell_pos
  have hTE5_ge : ell cD ≤ TE cD 5 := hT2.trans (TE_anti (by lia : 5 ≤ t))
  have hBE4_ge : ell cD ≤ BE cD 4 := hB2.trans (BE_mono (by lia : b ≤ 4))
  have hsumD : TE cD 5 + BE cD 4 = n := TE_add_BS_eq hDC.validIn (by decide : 5 ≤ 10)
  have hBE4D : BE cD 4 = ell cD := by lia
  have hTE5D : TE cD 5 = ell cD := by lia
  have hB4CD := hCD.B4_eq
  have hLC5 : minDiff cC = 5 := by split_ifs at hB4CD <;> lia
  have hMC_gt5 : 5 < maxDiff cC := by split_ifs at hB4CD <;> lia
  have hd_lt5 : ∀ d, 1 ≤ d → d < 5 → diffMult cC d = 0 := fun d h1 h2 =>
    diffMult_eq_zero_of_lt_minDiff h1 (by lia)
  have hc45 : cD 4 ≥ cD 5 + 2 := by
    have h4 := hCD.count_eq 4 (by decide)
    have h5 := hCD.count_eq 5 (by decide)
    rw [hLC5] at h4 h5
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h4 h5
    have := hd_lt5 4 (by lia) (by lia)
    split_ifs at h4 <;> split_ifs at h5 <;> lia
  have hBS4D : BS cD 4 < ell cD := by rw [BE_eq_BS_add] at hBE4D; lia
  have hb4 : b = 4 := by
    by_contra hne4
    rcases lt_or_gt_of_ne hne4 with hlt4 | hgt4
    · have : BE cD b ≤ BS cD 4 := BS_mono (by lia : b + 1 ≤ 4); lia
    · have : BE cD 4 ≤ BS cD b := BS_mono (by lia : 5 ≤ b); lia
  have ht9 : t = 9 := by lia
  have hcD9_ge : ell cD ≤ cD 9 := by
    rw [ht9, TE_nine] at hT2
    exact hT2
  have hcD58 : cD 5 = 0 ∧ cD 6 = 0 ∧ cD 7 = 0 ∧ cD 8 = 0 ∧ cD 9 = ell cD := by
    rw [TE_five] at hTE5D; clear hCD hDC hd_lt5; lia
  have hdmC5 : diffMult cC 5 = 1 := by
    have h5 := hCD.count_eq 5 (by decide)
    rw [hLC5] at h5
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h5
    have := hd_lt5 4 (by lia) (by lia)
    split_ifs at h5 <;> lia
  have hdmC6 : diffMult cC 6 = 0 := by
    have h6 := hCD.count_eq 6 (by decide); rw [hLC5] at h6
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h6
    have := hd_lt5 3 (by lia) (by lia); split_ifs at h6 <;> lia
  have hdmC7 : diffMult cC 7 = 0 := by
    have h7 := hCD.count_eq 7 (by decide); rw [hLC5] at h7
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h7
    have := hd_lt5 2 (by lia) (by lia); split_ifs at h7 <;> lia
  have hdmC8 : diffMult cC 8 = 0 := by
    have h8 := hCD.count_eq 8 (by decide); rw [hLC5] at h8
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h8
    have := hd_lt5 1 (by lia) (by lia); split_ifs at h8 <;> lia
  have hdmC9 : diffMult cC 9 = ell cC - 1 := by
    have he := ell_expand cC
    have := hd_lt5 1 (by lia) (by lia); have := hd_lt5 2 (by lia) (by lia)
    have := hd_lt5 3 (by lia) (by lia); have := hd_lt5 4 (by lia) (by lia)
    clear hCD hDC hd_lt5; lia
  have hMC9 : maxDiff cC = 9 := by
    apply maxDiff_eq_of_pos_of_gt_zero (by lia) (by lia) (by lia)
    intro r hr1 hr9; lia
  have hcD0 : cD 0 = ell cC - 2 := by
    have h0 := hCD.count_eq 0 (by decide)
    rw [hMC9, hLC5] at h0
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0
    have := diffMult_zero cC
    clear hCD hDC hd_lt5; lia
  have hdmD9 : diffMult cD 9 = ell cC - 2 := by
    rw [diffMult_nine]; unfold pairCount
    rw [TE_nine, TS_nine, BS_zero, BE_zero]
    clear hCD hDC hd_lt5; lia
  have hcC9 : cC 9 = ell cC - 2 := by
    have h9 := hDC.count_eq 9 (by decide)
    rw [hLD5] at h9
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h9
    have := diffMult_zero cD
    split_ifs at h9 <;> lia
  have hle_cC9 : diffMult cC 9 ≤ cC 9 := by
    rw [diffMult_nine]; unfold pairCount; rw [TE_nine]; lia
  lia

private lemma cycle_ell_not_lt {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (hC : 2 ≤ ell cC) (hD : 2 ≤ ell cD) (hlt : ell cC < ell cD) : False := by
  have hmin5 := min_TE_BS_le_ell hCD.validIn (k := 5) (by lia)
  have hB4 := hDC.B4_eq
  have hT4 := hDC.T4_eq
  have h2lD := two_mul_ell_le hDC.validIn
  have h2lC := two_mul_ell_le hCD.validIn
  have hbC := maxDiff_bounds hCD.ell_pos
  have hbD := maxDiff_bounds hDC.ell_pos
  have hBS5 : BS cC 5 = BE cC 4 := rfl
  rw [hBS5] at hmin5
  have hstep : ell cC + 1 = ell cD := by split_ifs at hB4 hT4 <;> lia
  by_cases hCaseA : maxDiff cD = 5 ∧ minDiff cD < 5
  · have hqC : 2 ≤ n - 2 * ell cC := by lia
    have hcD9 : 2 ≤ cD 9 := by
      have h9 := hCD.count_eq 9 (by decide)
      simp only [Nat.reduceSub, ite_true] at h9
      by_cases hL9 : minDiff cC = 9
      · have hM9 : maxDiff cC = 9 := by lia
        have hdm9 : diffMult cC 9 = ell cC := by
          rw [← hM9]; exact diffMult_eq_ell_of_maxDiff_eq_minDiff hCD.ell_pos (by lia)
        rw [hM9, hL9] at h9
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h9
        lia
      · split_ifs at h9 <;> lia
    have hMD9 : maxDigit cD = 9 := by unfold maxDigit; simp [show 0 < cD 9 by lia]
    have hmaxD := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).1
    have hsD4 : minDigit cD = 4 := by lia
    have hsD_b := minDigit_bounds hDC.validIn (by lia)
    have hcD0 : cD 0 = 0 := hsD_b.2.2 0 (by lia)
    have hcD1 : cD 1 = 0 := hsD_b.2.2 1 (by lia)
    have hcD2 : cD 2 = 0 := hsD_b.2.2 2 (by lia)
    have hcD3 : cD 3 = 0 := hsD_b.2.2 3 (by lia)
    have hpresC := hCD.present_digits hC
    have hle1 : 4 ≤ 10 - maxDiff cC := by rw [← hsD4]; exact minDigit_le_of_pos hCD.validOut hpresC.2.1
    have hle2 : 4 ≤ minDiff cC - 1 := by rw [← hsD4]; exact minDigit_le_of_pos hCD.validOut hpresC.2.2.1
    have hle3 : 4 ≤ 9 - minDiff cC := by rw [← hsD4]; exact minDigit_le_of_pos hCD.validOut hpresC.2.2.2
    have hLC5 : minDiff cC = 5 := by lia
    have hMC56 : maxDiff cC = 5 ∨ maxDiff cC = 6 := by lia
    rcases hMC56 with hM5 | hM6
    · exact cycle_ell_not_lt_A1 hCD hDC hC hstep hCaseA.1 hCaseA.2 hM5 hLC5 hcD0 hcD1 hcD2 hcD3
    · have hcnt3 := hCD.count_eq 3 (by decide)
      have hdm3 : diffMult cC 3 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
      rw [hcD3, hM6, hLC5, hdm3] at hcnt3
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero, zero_add] at hcnt3
      have hdm6 : diffMult cC 6 = 1 := by
        have hpos := hbC.2.2.2.2; rw [hM6] at hpos; lia
      exact cycle_ell_not_lt_A2 hCD hDC hC hD hstep hCaseA.1 hCaseA.2 hM6 hLC5 hdm6 hcD0 hcD1 hcD2 hcD3
  · have hCaseB : n = 2 * ell cD ∧ 5 < maxDiff cD ∧ minDiff cD = 5 := by
      split_ifs at hB4 hT4 <;> lia
    exact cycle_ell_not_lt_B hCD hDC hC hstep hCaseB.1 hCaseB.2.1 hCaseB.2.2

theorem cycle_ell_eq {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (_hne : cC ≠ cD)
    (hC : 2 ≤ ell cC) (hD : 2 ≤ ell cD) :
    ell cC = ell cD := by
  by_contra hne_l
  rcases lt_or_gt_of_ne hne_l with hlt | hgt
  · exact cycle_ell_not_lt hCD hDC hC hD hlt
  · exact cycle_ell_not_lt hDC hCD hD hC hgt

theorem cycle_minDigit_dichotomy {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (hs : minDigit cD ≤ minDigit cC) :
    (minDigit cC = minDigit cD ∧
      cC (minDigit cD) = cD (minDigit cD) ∧
      minDiff cC = minDigit cD + 1 ∧ minDiff cD = minDigit cD + 1) ∨
    (minDigit cD < minDigit cC ∧
      cD (minDigit cD) = 1 ∧ cC (minDigit cD) = 0 ∧
      minDiff cC = minDigit cD + 1) := by
  have h2l := two_mul_ell_le hCD.validIn
  have hn : 0 < n := by lia
  have hbC := maxDiff_bounds hCD.ell_pos
  have hbD := maxDiff_bounds hDC.ell_pos
  set s := minDigit cD
  set sC := minDigit cC
  have hsD_b := minDigit_bounds hDC.validIn hn
  have hsC_b := minDigit_bounds hCD.validIn hn
  have hMC_b := maxDigit_bounds hCD.validIn hn
  have hMD_b := maxDigit_bounds hDC.validIn hn
  have hmaxC := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
  have hmaxD := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).1
  have hpresC := hCD.present_digits h2
  have hLC_ge : s + 1 ≤ minDiff cC := by
    have := minDigit_le_of_pos hCD.validOut hpresC.2.2.1; lia
  have hdmC_s : diffMult cC s = 0 := by
    by_cases hs0 : s = 0
    · rw [hs0]; exact diffMult_zero cC
    · exact diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hcnt_s := hCD.count_eq s (by lia)
  have hmaxC_le : maxDiff cC ≤ 9 - sC := by lia
  rw [hdmC_s, if_neg (by lia : s ≠ minDiff cC), if_neg (by lia : s ≠ 9),
      if_neg (by lia : s ≠ 10 - maxDiff cC)] at hcnt_s
  simp only [add_zero, zero_add] at hcnt_s
  rcases eq_or_lt_of_le hs with hseq | hslt
  · -- s = sC
    left
    have hpresD := hDC.present_digits (by lia : 2 ≤ ell cD)
    have hLD_ge : s + 1 ≤ minDiff cD := by
      have := minDigit_le_of_pos hDC.validOut hpresD.2.2.1; lia
    have hdmD_s : diffMult cD s = 0 := by
      by_cases hs0 : s = 0
      · rw [hs0]; exact diffMult_zero cD
      · exact diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hcntD_s := hDC.count_eq s (by lia)
    rw [hdmD_s, if_neg (by lia : s ≠ minDiff cD), if_neg (by lia : s ≠ 9),
        if_neg (by lia : s ≠ 10 - maxDiff cD)] at hcntD_s
    simp only [add_zero, zero_add] at hcntD_s
    have hdm_le : ∀ {c : ℕ → ℕ}, ValidCount n c → minDigit c = s → diffMult c (9 - s) ≤ c s := by
      intro c hvc hms
      unfold diffMult
      rw [if_neg (by lia)]
      rw [Finset.sum_eq_single s]
      · rw [show s + (9 - s) = 9 by lia]
        unfold pairCount
        have hBSs : BS c s = 0 := by rw [← hms]; exact BS_minDigit hvc hn
        have hBEs : BE c s = c s := by rw [BE_eq_BS_add, hBSs, zero_add]
        lia
      · intro v hv hne
        rw [Finset.mem_range] at hv
        have hvlt : v < s := by lia
        have hc0 : c v = 0 := (minDigit_bounds hvc hn).2.2 v (by lia)
        exact pairCount_eq_zero_of_right_zero hc0
      · intro hnot; exact absurd (Finset.mem_range.mpr (by lia)) hnot
    have hleC := hdm_le hCD.validIn hseq.symm
    have hleD := hdm_le hDC.validIn rfl
    have hdmC_imp : 0 < diffMult cC (9 - s) → maxDiff cC = 9 - s := by
      intro hpos
      have hge : 9 - s ≤ maxDiff cC := by
        by_contra hlt; have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 9 - s) (by lia); lia
      lia
    have hdmD_imp : 0 < diffMult cD (9 - s) → maxDiff cD = 9 - s := by
      intro hpos
      have hge : 9 - s ≤ maxDiff cD := by
        by_contra hlt; have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 9 - s) (by lia); lia
      lia
    have hcC_pos : 0 < cC s := by rw [hseq]; exact hsC_b.2.1
    have hcD_pos : 0 < cD s := hsD_b.2.1
    have hD_le_C : cD s ≤ cC s := by
      by_cases h0 : diffMult cC (9 - s) = 0
      · split_ifs at hcnt_s <;> lia
      · have := hdmC_imp (by lia); split_ifs at hcnt_s <;> lia
    have hC_le_D : cC s ≤ cD s := by
      by_cases h0 : diffMult cD (9 - s) = 0
      · split_ifs at hcntD_s <;> lia
      · have := hdmD_imp (by lia); split_ifs at hcntD_s <;> lia
    have hceq : cC s = cD s := by lia
    have hLC_eq : minDiff cC = s + 1 := by
      by_cases h0 : diffMult cC (9 - s) = 0
      · split_ifs at hcnt_s <;> lia
      · have := hdmC_imp (by lia); split_ifs at hcnt_s <;> lia
    have hLD_eq : minDiff cD = s + 1 := by
      by_cases h0 : diffMult cD (9 - s) = 0
      · split_ifs at hcntD_s <;> lia
      · have := hdmD_imp (by lia); split_ifs at hcntD_s <;> lia
    exact ⟨hseq.symm, hceq, hLC_eq, hLD_eq⟩
  · -- s < sC
    right
    have hdm_zero : diffMult cC (9 - s) = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
    have hcC_zero : cC s = 0 := hsC_b.2.2 s hslt
    have hcD_pos : 0 < cD s := hsD_b.2.1
    split_ifs at hcnt_s <;> lia

private lemma count_nine_sD0_pair_ge (c : ℕ → ℕ) (hc9 : c 9 = 0) (hc0 : c 0 = 1)
    (hc8 : c 8 = c 1 + 2) (hc7 : c 7 + 1 = c 2) (hc6 : c 6 = c 3) (_hc5 : c 5 = c 4) :
    c 3 + 1 ≤ diffMult c 3 + diffMult c 6 := by
  have hp82 : pairCount c 8 2 = 1 := by
    unfold pairCount; rw [TE_eight, TS_eight, BS_two, BE_two]; lia
  have hp63 : pairCount c 6 3 = c 3 := by
    unfold pairCount; rw [TE_six, TS_six, BS_three, BE_three]; lia
  have hle1 : pairCount c 8 2 ≤ diffMult c 6 := pairCount_le_diffMult (c := c) (u := 8) (v := 2) (by lia) (by lia)
  have hle2 : pairCount c 6 3 ≤ diffMult c 3 := pairCount_le_diffMult (c := c) (u := 6) (v := 3) (by lia) (by lia)
  lia

private lemma count_nine_sD0 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (h9C : cC 9 = 0) (h9D : cD 9 = 0) (hq : n = 2 * ell cC)
    (hsD0 : minDigit cD = 0) (hMD8 : maxDigit cD = 8) (hMC8 : maxDigit cC = 8)
    (hLC1 : minDiff cC = 1) (hd1D8 : maxDiff cD = 8) (hmaxC : maxDiff cC = maxDigit cC - minDigit cC)
    (hsC_le2 : minDigit cC ≤ 2) (h1 : minDigit cC + 1 ≤ minDiff cD)
    (hdich : (minDigit cC = 0 ∧ cC 0 = cD 0 ∧ minDiff cC = 1 ∧ minDiff cD = 1) ∨
      (0 < minDigit cC ∧ cD 0 = 1 ∧ cC 0 = 0 ∧ minDiff cC = 1)) : False := by
  have hn : 0 < n := by lia
  have hbD := maxDiff_bounds hDC.ell_pos
  have hsC_b := minDigit_bounds hCD.validIn hn
  have hB4D : BE cD 4 = ell cD := by have := hCD.B4_eq; rw [hLC1] at this; split_ifs at this <;> lia
  have hdmC9 : diffMult cC 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hcD0 : cD 0 = 1 := by
    have h0 := hCD.count_eq 0 (by decide)
    rw [hLC1] at h0
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0
    have := diffMult_zero cC
    split_ifs at h0 <;> lia
  have hqD : n - 2 * ell cD = 0 := by lia
  have hqC : n - 2 * ell cC = 0 := by lia
  interval_cases hsC_val : minDigit cC
  · -- Case (iv): sC = 0, MC = 8, d1C = 8, dLC = 1, d1D = 8, dLD = 1
    have hd1C8 : maxDiff cC = 8 := by lia
    have hLD1 : minDiff cD = 1 := by rcases hdich with h | h <;> lia
    have hrelD : cD 8 = cD 1 + 2 ∧ cD 7 + 1 = cD 2 ∧ cD 6 = cD 3 ∧ cD 5 = cD 4 := by
      have h1 := hCD.count_eq 1 (by decide); have h8 := hCD.count_eq 8 (by decide)
      have h2 := hCD.count_eq 2 (by decide); have h7 := hCD.count_eq 7 (by decide)
      have h3 := hCD.count_eq 3 (by decide); have h6 := hCD.count_eq 6 (by decide)
      have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
      rw [hd1C8, hLC1] at h1 h8 h2 h7 h3 h6 h4 h5
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h1 h8 h2 h7 h3 h6 h4 h5
      clear hCD hDC hdich hbD hsC_b hB4D; lia
    have hrelC : cC 0 = 1 ∧ cC 8 = cC 1 + 2 ∧ cC 7 + 1 = cC 2 ∧ cC 6 = cC 3 ∧ cC 5 = cC 4 := by
      have h0 := hDC.count_eq 0 (by decide)
      have h1 := hDC.count_eq 1 (by decide); have h8 := hDC.count_eq 8 (by decide)
      have h2 := hDC.count_eq 2 (by decide); have h7 := hDC.count_eq 7 (by decide)
      have h3 := hDC.count_eq 3 (by decide); have h6 := hDC.count_eq 6 (by decide)
      have h4 := hDC.count_eq 4 (by decide); have h5 := hDC.count_eq 5 (by decide)
      rw [hd1D8, hLD1] at h0 h1 h8 h2 h7 h3 h6 h4 h5
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0 h1 h8 h2 h7 h3 h6 h4 h5
      have := diffMult_zero cD; have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 9) (by lia)
      clear hCD hDC hdich hbD hsC_b hB4D; lia
    have hge1 := count_nine_sD0_pair_ge cD h9D hcD0 hrelD.1 hrelD.2.1 hrelD.2.2.1 hrelD.2.2.2
    have hge2 := count_nine_sD0_pair_ge cC h9C hrelC.1 hrelC.2.1 hrelC.2.2.1 hrelC.2.2.2.1 hrelC.2.2.2.2
    have hcC3 := hDC.count_eq 3 (by decide)
    have hcD3 := hCD.count_eq 3 (by decide)
    rw [hd1D8, hLD1] at hcC3; rw [hd1C8, hLC1] at hcD3
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at hcC3 hcD3
    clear hCD hDC hdich hbD hsC_b hB4D; lia
  · -- Case (v): sC = 1, MC = 8, d1C = 7, dLC = 1, d1D = 8, dLD ∈ {2..8}
    have hd1C7 : maxDiff cC = 7 := by lia
    have hrelD : cD 8 = cD 1 + 1 ∧ cD 7 = cD 2 + 1 ∧ cD 6 + 1 = cD 3 ∧ cD 5 = cD 4 := by
      have h1 := hCD.count_eq 1 (by decide); have h8 := hCD.count_eq 8 (by decide)
      have h2 := hCD.count_eq 2 (by decide); have h7 := hCD.count_eq 7 (by decide)
      have h3 := hCD.count_eq 3 (by decide); have h6 := hCD.count_eq 6 (by decide)
      have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
      rw [hd1C7, hLC1] at h1 h8 h2 h7 h3 h6 h4 h5
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h1 h8 h2 h7 h3 h6 h4 h5
      clear hCD hDC hdich hbD hsC_b hB4D; lia
    have hp73 : pairCount cD 7 3 = 1 := by
      unfold pairCount; rw [TE_seven, TS_seven, BS_three, BE_three]
      clear hCD hDC hdich hbD hsC_b hB4D; lia
    have hdmD4_pos : 0 < diffMult cD 4 :=
      lt_of_lt_of_le (show 0 < pairCount cD 7 3 by lia)
        (pairCount_le_diffMult (c := cD) (u := 7) (v := 3) (by lia) (by lia))
    have hLD_le4 : minDiff cD ≤ 4 := by
      by_contra hgt; have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 4) (by lia) (Nat.lt_of_not_ge hgt); lia
    have hdmD1_zero : diffMult cD 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hdmD2_zero : diffMult cD 2 = 0 := by
      rw [diffMult_two]
      have h1' : pairCount cD 2 0 = 0 := pairCount_eq_zero_of_le_bot (by rw [BE_zero, TS_two]; clear hCD hDC hdich hbD hsC_b hB4D; lia)
      have h2' : pairCount cD 3 1 = 0 := pairCount_eq_zero_of_le_bot (by rw [BE_one, TS_three]; clear hCD hDC hdich hbD hsC_b hB4D; lia)
      have h3' : pairCount cD 4 2 = 0 := pairCount_eq_zero_of_le_bot (by rw [BE_two, TS_four]; clear hCD hDC hdich hbD hsC_b hB4D; lia)
      have h4' : pairCount cD 5 3 = 0 := pairCount_eq_zero_of_le_bot (by rw [BE_three, TS_five]; clear hCD hDC hdich hbD hsC_b hB4D; lia)
      have h5' : pairCount cD 6 4 = 0 := pairCount_eq_zero_of_le_top (by rw [TE_six, BS_four]; clear hCD hDC hdich hbD hsC_b hB4D; lia)
      have h6' : pairCount cD 7 5 = 0 := pairCount_eq_zero_of_ell_le_BS hDC.validIn (by lia) (by lia) (by rw [show BS cD 5 = BE cD 4 from rfl]; lia)
      have h7' : pairCount cD 8 6 = 0 := pairCount_eq_zero_of_ell_le_BS hDC.validIn (by lia) (by lia) (by have := BS_mono (c := cD) (by decide : 5 ≤ 6); rw [show BS cD 5 = BE cD 4 from rfl] at this; lia)
      have h8' : pairCount cD 9 7 = 0 := pairCount_eq_zero_of_left_zero (by lia) h9D
      rw [h1', h2', h3', h4', h5', h6', h7', h8']
    have hLD_ne2 : minDiff cD ≠ 2 := by intro heq; have := hbD.2.2.2.1; rw [heq] at this; lia
    have hdmD8 : diffMult cD 8 = 1 := by
      have := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).2
      rw [hd1D8, hMD8, hsD0, hcD0] at this; lia
    have hcC1 := hDC.count_eq 1 (by decide)
    rw [hd1D8] at hcC1
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at hcC1
    have hcC1_pos : 0 < cC 1 := hsC_b.2.1
    split_ifs at hcC1 <;> lia
  · -- Case (vi): sC = 2, MC = 8, d1C = 6, dLC = 1, d1D = 8, dLD ∈ {3..7}
    have hd1C6 : maxDiff cC = 6 := by lia
    have hrelD : cD 8 = cD 1 + 1 ∧ cD 7 = cD 2 ∧ cD 6 = cD 3 + 1 ∧ cD 5 + 1 = cD 4 := by
      have h1 := hCD.count_eq 1 (by decide); have h8 := hCD.count_eq 8 (by decide)
      have h2 := hCD.count_eq 2 (by decide); have h7 := hCD.count_eq 7 (by decide)
      have h3 := hCD.count_eq 3 (by decide); have h6 := hCD.count_eq 6 (by decide)
      have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
      rw [hd1C6, hLC1] at h1 h8 h2 h7 h3 h6 h4 h5
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h1 h8 h2 h7 h3 h6 h4 h5
      clear hCD hDC hdich hbD hsC_b hB4D; lia
    have hp64 : 0 < pairCount cD 6 4 := by
      unfold pairCount; rw [TE_six, TS_six, BS_four, BE_four]
      clear hCD hDC hdich hbD hsC_b hB4D; lia
    have hdmD2 : 0 < diffMult cD 2 := lt_of_lt_of_le hp64 (pairCount_le_diffMult (by lia) (by lia))
    have h2_zero := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (by lia)
    lia

private lemma count_nine_sD1 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (hne : cC ≠ cD)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (h9C : cC 9 = 0) (h9D : cD 9 = 0) (hq : n = 2 * ell cC)
    (hsD1 : minDigit cD = 1) (hMD_le8 : maxDigit cD ≤ 8) (hMC_le8 : maxDigit cC ≤ 8)
    (hLC2 : minDiff cC = 2) (hmaxC : maxDiff cC = maxDigit cC - minDigit cC)
    (hmaxD : maxDiff cD = maxDigit cD - minDigit cD)
    (hs_le : 1 ≤ minDigit cC) (h1 : minDigit cC + 1 ≤ minDiff cD)
    (_h2_b : minDigit cC ≤ 10 - maxDiff cD) (_h3_b : minDigit cC ≤ 9 - minDiff cD)
    (h4_b : maxDiff cD ≤ maxDigit cC) (h9_b : 9 - minDiff cC ≤ maxDigit cD)
    (hM1C : 2 ≤ maxDiff cC) (_hM1D : 2 ≤ maxDiff cD)
    (hdich : (minDigit cC = 1 ∧ cC 1 = cD 1 ∧ minDiff cC = 2 ∧ minDiff cD = 2) ∨
      (1 < minDigit cC ∧ cD 1 = 1 ∧ cC 1 = 0 ∧ minDiff cC = 2)) : False := by
  have hn : 0 < n := by lia
  have hbC := maxDiff_bounds hCD.ell_pos
  have hbD := maxDiff_bounds hDC.ell_pos
  have hMC_b := maxDigit_bounds hCD.validIn hn
  have hMD_b := maxDigit_bounds hDC.validIn hn
  have hsD_b := minDigit_bounds hDC.validIn hn
  have hMD7 : maxDigit cD = 7 := by
    by_contra hne7
    have hMD8 : maxDigit cD = 8 := by lia
    have hd1D7 : maxDiff cD = 7 := by lia
    have hcD8 := hCD.count_eq 8 (by decide)
    rw [hLC2] at hcD8
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at hcD8
    have hdmC8 : diffMult cC 8 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
    have hdmC1 : diffMult cC 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hcD8_pos : 0 < cD 8 := by rw [← hMD8]; exact hMD_b.2.1
    rw [if_neg (by lia : 8 ≠ 9 - maxDiff cC), if_neg (by lia : 8 ≠ 10 - maxDiff cC)] at hcD8
    lia
  have hd1D6 : maxDiff cD = 6 := by lia
  have hcC8 : cC 8 = 0 := by
    have h8 := hDC.count_eq 8 (by decide)
    rw [hd1D6] at h8
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h8
    have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 8) (by lia)
    have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 1) (by lia) (by lia)
    rw [if_neg (by lia : 8 ≠ minDiff cD), if_neg (by lia : 8 ≠ minDiff cD - 1)] at h8
    lia
  have hMC_le7 : maxDigit cC ≤ 7 := by
    by_contra hgt; have h8 : maxDigit cC = 8 := by lia
    have hpos := hMC_b.2.1; rw [h8] at hpos; lia
  have hcD8 : cD 8 = 0 := hMD_b.2.2 8 (by lia) (by lia)
  have hMC_sub_ge3 : 3 ≤ maxDiff cC := by
    have h8 := hCD.count_eq 8 (by decide)
    rw [hLC2] at h8
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h8
    have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 8) (by lia)
    have := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 1) (by lia) (by lia)
    rw [if_neg (by lia : 8 ≠ 9 - maxDiff cC)] at h8
    by_cases h10 : 8 = 10 - maxDiff cC
    · rw [if_pos h10] at h8; lia
    · lia
  have hcD0 : cD 0 = 0 := hsD_b.2.2 0 (by lia)
  have hcD1 : cD 1 = 1 := by
    have h1' := hCD.count_eq 1 (by decide)
    rw [hLC2] at h1'
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h1'
    have := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 1) (by lia) (by lia)
    have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 8) (by lia)
    rw [if_neg (by lia : 1 ≠ 9 - maxDiff cC), if_neg (by lia : 1 ≠ 10 - maxDiff cC)] at h1'
    lia
  have hMC7_imp : maxDigit cC = 7 → minDigit cC = 1 ∧ minDiff cD = 2 := by
    intro hMC7
    have hcC7_pos : 0 < cC 7 := by rw [← hMC7]; exact hMC_b.2.1
    have hcC7 := hDC.count_eq 7 (by decide)
    rw [hd1D6] at hcC7
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at hcC7
    have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
    rw [if_neg (by lia : 7 ≠ minDiff cD), if_neg (by lia : 7 ≠ minDiff cD - 1)] at hcC7
    have hdmD2_pos : 0 < diffMult cD 2 := by lia
    have hLD_le2 : minDiff cD ≤ 2 := by
      by_contra hgt; have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (by lia); lia
    lia
  have hMC_ne5 : maxDiff cC ≠ 5 := by
    intro hM5
    have hsC1 : minDigit cC = 1 := by
      by_cases h7 : maxDigit cC = 7
      · exact (hMC7_imp h7).1
      · lia
    have hLD2 : minDiff cD = 2 := by rcases hdich with h | h <;> lia
    have hcC7 := hDC.count_eq 7 (by decide)
    rw [hd1D6, hLD2] at hcC7
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at hcC7
    have hdmD2_pos : 0 < diffMult cD 2 := by rw [← hLD2]; exact hbD.2.2.2.1
    have hcC7_0 : cC 7 = 0 := hMC_b.2.2 7 (by lia) (by lia)
    lia
  have hB4D : BE cD 4 = ell cD := by
    have := hCD.B4_eq; rw [hLC2] at this
    clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp
    split_ifs at this <;> lia
  by_cases hM3 : maxDiff cC = 3
  · -- Case (iii): MC = 6, sC = 3, d1C = 3, dLC = 2, d1D = 6, dLD ∈ {4, 5, 6}
    have hsC3 : minDigit cC = 3 := by lia
    have hrelD : cD 7 = cD 2 + 2 ∧ cD 6 + 1 = cD 3 ∧ cD 5 = cD 4 := by
      have h2' := hCD.count_eq 2 (by decide); have h7 := hCD.count_eq 7 (by decide)
      have h3 := hCD.count_eq 3 (by decide); have h6 := hCD.count_eq 6 (by decide)
      have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
      rw [hM3, hLC2] at h2' h7 h3 h6 h4 h5
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h2' h7 h3 h6 h4 h5
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hp73 : pairCount cD 7 3 = 1 := by
      unfold pairCount; rw [TE_seven, TS_seven, BS_three, BE_three]
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hdmD4_pos : 0 < diffMult cD 4 :=
      lt_of_lt_of_le (show 0 < pairCount cD 7 3 by lia)
        (pairCount_le_diffMult (c := cD) (u := 7) (v := 3) (by lia) (by lia))
    have hLD4 : minDiff cD = 4 := by
      by_contra hne4
      have hgt : 4 < minDiff cD := by lia
      have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 4) (by lia) hgt; lia
    have hdmD1_0 := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 1) (by lia) (by lia)
    have hdmD3_0 := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 3) (by lia) (by lia)
    have hp54 : pairCount cD 5 4 = 0 := pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdmD1_0
    have hp63 : pairCount cD 6 3 = 0 := pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdmD3_0
    have hcD4_0 : cD 4 = 0 := by
      unfold pairCount at hp54; rw [TE_five, TS_five, BS_four, BE_four] at hp54
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hcD3_1 : cD 3 = 1 := by
      unfold pairCount at hp63; rw [TE_six, TS_six, BS_three, BE_three] at hp63
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hdmD6 : diffMult cD 6 = 1 := by
      have := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).2
      rw [hd1D6, hMD7, hsD1, hcD1] at this; lia
    have hdmD4 : diffMult cD 4 = 1 := by
      rw [diffMult_four]
      have h1' : pairCount cD 4 0 = 0 := pairCount_eq_zero_of_right_zero hcD0
      have h2' : pairCount cD 5 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) (by lia)
      have h3' : pairCount cD 6 2 = 0 := pairCount_eq_zero_of_left_zero (by lia) (by lia)
      have h4' : pairCount cD 8 4 = 0 := pairCount_eq_zero_of_left_zero (by lia) hcD8
      have h5' : pairCount cD 9 5 = 0 := pairCount_eq_zero_of_left_zero (by lia) h9D
      rw [h1', h2', h3', h4', h5', hp73]
    have hdmD5 : diffMult cD 5 = cD 2 := by
      have he := ell_expand cD
      have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 8) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 9) (by lia)
      rw [BE_four] at hB4D
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp; lia
    have hcC_val : cC 0 = 0 ∧ cC 1 = 0 ∧ cC 2 = 0 ∧ cC 3 = 1 ∧ cC 4 = cD 2 + 1 ∧
        cC 5 = cD 2 + 1 ∧ cC 6 = 1 ∧ cC 7 = 0 ∧ cC 8 = 0 ∧ cC 9 = 0 := by
      have h0 := hDC.count_eq 0 (by decide); have h1' := hDC.count_eq 1 (by decide)
      have h2' := hDC.count_eq 2 (by decide); have h3 := hDC.count_eq 3 (by decide)
      have h4 := hDC.count_eq 4 (by decide); have h5 := hDC.count_eq 5 (by decide)
      have h6 := hDC.count_eq 6 (by decide); have h7 := hDC.count_eq 7 (by decide)
      rw [hd1D6, hLD4] at h0 h1' h2' h3 h4 h5 h6 h7
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0 h1' h2' h3 h4 h5 h6 h7
      have := diffMult_zero cD; have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 8) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 9) (by lia)
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hp54C : 0 < pairCount cC 5 4 := by
      unfold pairCount; rw [TE_five, TS_five, BS_four, BE_four]
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hdmC1_pos : 0 < diffMult cC 1 := lt_of_lt_of_le hp54C (pairCount_le_diffMult (by lia) (by lia))
    have hdmC1_0 := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 1) (by lia) (by lia)
    lia
  · -- Case (ii): (MC=6, sC=2, d1C=4) or (MC=7, sC=1, d1C=6)
    have hM46 : maxDiff cC = 4 ∨ maxDiff cC = 6 := by
      by_cases hMC7 : maxDigit cC = 7
      · have := hMC7_imp hMC7; lia
      · lia
    have hrelD : cD 7 = cD 2 + 1 ∧ cD 6 = cD 3 + 1 ∧ cD 5 + 1 = cD 4 := by
      rcases hM46 with hM4 | hM6
      · have h2' := hCD.count_eq 2 (by decide); have h7 := hCD.count_eq 7 (by decide)
        have h3 := hCD.count_eq 3 (by decide); have h6 := hCD.count_eq 6 (by decide)
        have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
        rw [hM4, hLC2] at h2' h7 h3 h6 h4 h5
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h2' h7 h3 h6 h4 h5
        clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
      · have h2' := hCD.count_eq 2 (by decide); have h7 := hCD.count_eq 7 (by decide)
        have h3 := hCD.count_eq 3 (by decide); have h6 := hCD.count_eq 6 (by decide)
        have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
        rw [hM6, hLC2] at h2' h7 h3 h6 h4 h5
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h2' h7 h3 h6 h4 h5
        clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hp64 : pairCount cD 6 4 = 1 := by
      unfold pairCount; rw [TE_six, TS_six, BS_four, BE_four]
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hdmD2_pos : 0 < diffMult cD 2 :=
      lt_of_lt_of_le (show 0 < pairCount cD 6 4 by lia)
        (pairCount_le_diffMult (c := cD) (u := 6) (v := 4) (by lia) (by lia))
    have hLD_le2 : minDiff cD ≤ 2 := by
      by_contra hgt; have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (Nat.lt_of_not_ge hgt); lia
    have hsC1 : minDigit cC = 1 := by lia
    have hLD2 : minDiff cD = 2 := by lia
    have hMC7 : maxDigit cC = 7 := by rcases hM46 with hM4 | hM6 <;> lia
    have hdmD1_0 := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 1) (by lia) (by lia)
    have hp54_0 : pairCount cD 5 4 = 0 := pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdmD1_0
    have hcD4_1 : cD 4 = 1 ∧ cD 5 = 0 := by
      unfold pairCount at hp54_0; rw [TE_five, TS_five, BS_four, BE_four] at hp54_0
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hdmD_all : diffMult cD 2 = 1 ∧ diffMult cD 3 = cD 3 ∧ diffMult cD 4 = 0 ∧
        diffMult cD 5 = cD 2 ∧ diffMult cD 6 = 1 := by
      have h2' : diffMult cD 2 = 1 := by
        rw [diffMult_two]
        have h0' := pairCount_eq_zero_of_right_zero (c := cD) (u := 2) hcD0
        have h1' := pairCount_eq_zero_of_le_bot (c := cD) (u := 3) (v := 1)
          (by rw [BE_one, TS_three]; clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia)
        have h2'' := pairCount_eq_zero_of_le_bot (c := cD) (u := 4) (v := 2)
          (by rw [BE_two, TS_four]; clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia)
        have h3' := pairCount_eq_zero_of_left_zero (c := cD) (u := 5) (v := 3) (by lia) hcD4_1.2
        have h5' := pairCount_eq_zero_of_right_zero (c := cD) (u := 7) hcD4_1.2
        have h6' := pairCount_eq_zero_of_left_zero (c := cD) (u := 8) (v := 6) (by lia) hcD8
        have h7' := pairCount_eq_zero_of_left_zero (c := cD) (u := 9) (v := 7) (by lia) h9D
        rw [h0', h1', h2'', h3', h5', h6', h7', hp64]
      have h6 : diffMult cD 6 = 1 := by
        have := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).2
        rw [hd1D6, hMD7, hsD1, hcD1] at this; lia
      have hp72 : pairCount cD 7 2 = cD 2 := by
        unfold pairCount; rw [TE_seven, TS_seven, BS_two, BE_two]
        clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
      have hp63 : pairCount cD 6 3 = cD 3 := by
        unfold pairCount; rw [TE_six, TS_six, BS_three, BE_three]
        clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
      have hle5 : pairCount cD 7 2 ≤ diffMult cD 5 := pairCount_le_diffMult (c := cD) (u := 7) (v := 2) (by lia) (by lia)
      have hle3 : pairCount cD 6 3 ≤ diffMult cD 3 := pairCount_le_diffMult (c := cD) (u := 6) (v := 3) (by lia) (by lia)
      have he := ell_expand cD
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 8) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 9) (by lia)
      rw [BE_four] at hB4D
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp; lia
    have hcC2 : cC 2 = 0 := by
      have h2' := hDC.count_eq 2 (by decide)
      rw [hd1D6, hLD2] at h2'
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h2'
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hcC45 : cC 4 = cD 2 + 1 ∧ cC 5 = cD 2 := by
      have h4 := hDC.count_eq 4 (by decide); have h5 := hDC.count_eq 5 (by decide)
      rw [hd1D6, hLD2] at h4 h5
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h4 h5
      clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
    have hcD2 : cD 2 = 0 := by
      by_contra hpos
      have hB4C : BE cC 4 = ell cC := by have := hDC.B4_eq; rw [hd1D6, hLD2] at this; simp at this; lia
      have hT5C : TE cC 5 = ell cC := by have := hDC.T4_eq; rw [hd1D6, hLD2] at this; simp at this; lia
      have hp54C : 0 < pairCount cC 5 4 := by
        unfold pairCount
        have : TS cC 5 = ell cC - cC 5 := by rw [TE_eq_TS_add (by lia)] at hT5C; lia
        have : BS cC 4 = ell cC - cC 4 := by rw [BE_eq_BS_add] at hB4C; lia
        clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D; lia
      have h1' : 0 < diffMult cC 1 :=
        lt_of_lt_of_le hp54C (pairCount_le_diffMult (c := cC) (u := 5) (v := 4) (by lia) (by lia))
      have h0' := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 1) (by lia) (by lia)
      lia
    apply hne
    rw [ValidCount.eq_iff hCD.validIn hCD.validOut]
    intro k hk
    have h0 := hDC.count_eq 0 (by decide); have h1' := hDC.count_eq 1 (by decide)
    have h3 := hDC.count_eq 3 (by decide); have h6 := hDC.count_eq 6 (by decide)
    have h7 := hDC.count_eq 7 (by decide)
    rw [hd1D6, hLD2] at h0 h1' h3 h6 h7
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0 h1' h3 h6 h7
    have := diffMult_zero cD
    have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
    have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 8) (by lia)
    have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 9) (by lia)
    clear hCD hDC hne hMC_b hMD_b hsD_b hdich hMC7_imp hB4D
    interval_cases k <;> lia

private lemma count_nine_sD2 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (_h9C : cC 9 = 0) (h9D : cD 9 = 0) (hq : n = 2 * ell cC)
    (hsD2 : minDigit cD = 2) (hMD_le8 : maxDigit cD ≤ 8) (hMC_le8 : maxDigit cC ≤ 8)
    (hLC3 : minDiff cC = 3) (hmaxC : maxDiff cC = maxDigit cC - minDigit cC)
    (hmaxD : maxDiff cD = maxDigit cD - minDigit cD)
    (hs_le : 2 ≤ minDigit cC) (h1 : minDigit cC + 1 ≤ minDiff cD)
    (h2_b : minDigit cC ≤ 10 - maxDiff cD) (h3_b : minDigit cC ≤ 9 - minDiff cD)
    (_h4_b : maxDiff cD ≤ maxDigit cC) (h9_b : 9 - minDiff cC ≤ maxDigit cD)
    (hdich : (minDigit cC = 2 ∧ cC 2 = cD 2 ∧ minDiff cC = 3 ∧ minDiff cD = 3) ∨
      (2 < minDigit cC ∧ cD 2 = 1 ∧ cC 2 = 0 ∧ minDiff cC = 3)) : False := by
  have hn : 0 < n := by lia
  have hbC := maxDiff_bounds hCD.ell_pos
  have hbD := maxDiff_bounds hDC.ell_pos
  have hMC_b := maxDigit_bounds hCD.validIn hn
  have hMD_b := maxDigit_bounds hDC.validIn hn
  have hsD_b := minDigit_bounds hDC.validIn hn
  have hMD_ne8 : maxDigit cD ≠ 8 := by
    intro hMD8
    have hcD8 := hCD.count_eq 8 (by decide)
    rw [hLC3] at hcD8
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at hcD8
    have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 8) (by lia)
    have := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 1) (by lia) (by lia)
    have hcD8_pos : 0 < cD 8 := by rw [← hMD8]; exact hMD_b.2.1
    split_ifs at hcD8 <;> lia
  have hMD_ne7 : maxDigit cD ≠ 7 := by
    intro hMD7
    have hd1D5 : maxDiff cD = 5 := by lia
    have hcD7 := hCD.count_eq 7 (by decide)
    rw [hLC3] at hcD7
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at hcD7
    have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 7) (by lia)
    have := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 2) (by lia) (by lia)
    have hcD7_pos : 0 < cD 7 := by rw [← hMD7]; exact hMD_b.2.1
    have hd1C3 : maxDiff cC = 3 := by split_ifs at hcD7 <;> lia
    have hcC7_0 : cC 7 = 0 := by
      have h7 := hDC.count_eq 7 (by decide)
      rw [hd1D5] at h7
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h7
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
      have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (by lia)
      split_ifs at h7 <;> lia
    have hcC6_0 : cC 6 = diffMult cD 3 := by
      have h6 := hDC.count_eq 6 (by decide)
      rw [hd1D5] at h6
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h6
      have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 6) (by lia)
      split_ifs at h6 <;> lia
    by_cases hsC2 : minDigit cC = 2
    · have hLD3 : minDiff cD = 3 := by rcases hdich with h | h <;> lia
      have hdmD3_pos : 0 < diffMult cD 3 := by rw [← hLD3]; exact hbD.2.2.2.1
      have hcC6_pos : 0 < cC 6 := by lia
      have := le_maxDigit_of_pos hCD.validIn hcC6_pos
      lia
    · have hMC_ne7 : maxDigit cC ≠ 7 := by
        intro h7; have hpos := hMC_b.2.1; rw [h7] at hpos; lia
      have hsC3 : minDigit cC = 3 := by lia
      have hMC6 : maxDigit cC = 6 := by lia
      have hdmD3_0 : diffMult cD 3 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
      have hcC6_pos : 0 < cC 6 := by rw [← hMC6]; exact hMC_b.2.1
      lia
  have hMD6 : maxDigit cD = 6 := by lia
  have hd1D4 : maxDiff cD = 4 := by lia
  have hcC8_0 : cC 8 = 0 := by
    have h8 := hDC.count_eq 8 (by decide)
    rw [hd1D4] at h8
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h8
    have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 8) (by lia)
    have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 1) (by lia) (by lia)
    split_ifs at h8 <;> lia
  have hcC7_0 : cC 7 = 0 := by
    have h7 := hDC.count_eq 7 (by decide)
    rw [hd1D4] at h7
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h7
    have := diffMult_eq_zero_of_gt_maxDiff (c := cD) (d := 7) (by lia)
    have := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (by lia)
    split_ifs at h7 <;> lia
  have hMC6 : maxDigit cC = 6 := by
    have h5_b : 10 - maxDiff cD ≤ maxDigit cC :=
      le_maxDigit_of_pos hCD.validIn (hDC.present_digits (by lia)).2.1
    have : maxDigit cC ≤ 6 := by
      by_contra hgt
      have hM78 : maxDigit cC = 7 ∨ maxDigit cC = 8 := by lia
      rcases hM78 with hM | hM <;> (have hpos := hMC_b.2.1; rw [hM] at hpos; lia)
    lia
  have hsC2 : minDigit cC = 2 := by
    by_contra hne2
    have hsC3 : minDigit cC = 3 := by lia
    have hd1C3 : maxDiff cC = 3 := by lia
    have hcD7 := hCD.count_eq 7 (by decide)
    rw [hd1C3, hLC3] at hcD7
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at hcD7
    have hcD7_0 : cD 7 = 0 := hMD_b.2.2 7 (by lia) (by lia)
    lia
  have hd1C4 : maxDiff cC = 4 := by lia
  have hLD3 : minDiff cD = 3 := by rcases hdich with h | h <;> lia
  have hcD0 : cD 0 = 0 := hsD_b.2.2 0 (by lia)
  have hcD1 : cD 1 = 0 := hsD_b.2.2 1 (by lia)
  have hcD7 : cD 7 = 0 := hMD_b.2.2 7 (by lia) (by lia)
  have hcD8 : cD 8 = 0 := hMD_b.2.2 8 (by lia) (by lia)
  have hrelD : cD 2 = 1 ∧ cD 6 = cD 3 + 2 ∧ cD 5 + 1 = cD 4 := by
    have h2' := hCD.count_eq 2 (by decide); have h7 := hCD.count_eq 7 (by decide)
    have h3 := hCD.count_eq 3 (by decide); have h6 := hCD.count_eq 6 (by decide)
    have h4 := hCD.count_eq 4 (by decide); have h5 := hCD.count_eq 5 (by decide)
    rw [hd1C4, hLC3] at h2' h7 h3 h6 h4 h5
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h2' h7 h3 h6 h4 h5
    have := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 2) (by lia) (by lia)
    have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 7) (by lia)
    clear hCD hDC hMC_b hMD_b hsD_b hdich; lia
  have hp64 : 0 < pairCount cD 6 4 := by
    unfold pairCount; rw [TE_six, TS_six, BS_four, BE_four]
    clear hCD hDC hMC_b hMD_b hsD_b hdich; lia
  have hdmD2_pos : 0 < diffMult cD 2 := lt_of_lt_of_le hp64 (pairCount_le_diffMult (by lia) (by lia))
  have hdmD2_0 := diffMult_eq_zero_of_lt_minDiff (c := cD) (d := 2) (by lia) (by lia)
  lia

private lemma cycle_count_nine_pos_aux {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (hne : cC ≠ cD)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (h9C : cC 9 = 0) (h9D : cD 9 = 0) (hq : n = 2 * ell cC)
    (hs_le : minDigit cD ≤ minDigit cC) : False := by
  have hn : 0 < n := by lia
  have hbC := maxDiff_bounds hCD.ell_pos
  have hbD := maxDiff_bounds hDC.ell_pos
  have h2D : 2 ≤ ell cD := by lia
  have hpresC := hCD.present_digits h2
  have hpresD := hDC.present_digits h2D
  have hmaxC := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
  have hmaxD := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).1
  have hMC_b := maxDigit_bounds hCD.validIn hn
  have hMD_b := maxDigit_bounds hDC.validIn hn
  have hMC_le8 : maxDigit cC ≤ 8 := by
    by_contra hgt; have h9 : maxDigit cC = 9 := by lia
    have hpos := hMC_b.2.1; rw [h9] at hpos; lia
  have hMD_le8 : maxDigit cD ≤ 8 := by
    by_contra hgt; have h9 : maxDigit cD = 9 := by lia
    have hpos := hMD_b.2.1; rw [h9] at hpos; lia
  have hM1C : 2 ≤ maxDiff cC := by
    by_contra hle
    have hM1 : maxDiff cC = 1 := by lia
    have hL1 : minDiff cC = 1 := by lia
    have h9 := hCD.count_eq 9 (by decide)
    rw [hM1, hL1] at h9
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h9
    lia
  have hM1D : 2 ≤ maxDiff cD := by
    by_contra hle
    have hM1 : maxDiff cD = 1 := by lia
    have hL1 : minDiff cD = 1 := by lia
    have h9 := hDC.count_eq 9 (by decide)
    rw [hM1, hL1] at h9
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h9
    lia
  have hdich := cycle_minDigit_dichotomy hCD hDC h2 hell hs_le
  have hLC : minDiff cC = minDigit cD + 1 := by
    rcases hdich with h | h
    · exact h.2.2.1
    · exact h.2.2.2
  have h1 : minDigit cC + 1 ≤ minDiff cD := by
    have := minDigit_le_of_pos hCD.validIn hpresD.2.2.1; lia
  have h2_b : minDigit cC ≤ 10 - maxDiff cD := minDigit_le_of_pos hCD.validIn hpresD.2.1
  have h3_b : minDigit cC ≤ 9 - minDiff cD := minDigit_le_of_pos hCD.validIn hpresD.2.2.2
  have h4_b : maxDiff cD ≤ maxDigit cC := le_maxDigit_of_pos hCD.validIn hpresD.1
  have h9_b : 9 - minDiff cC ≤ maxDigit cD := le_maxDigit_of_pos hCD.validOut hpresC.2.2.2
  have hLD_le : minDiff cD ≤ maxDiff cD := hbD.2.1
  have hsD_le3 : minDigit cD ≤ 3 := by
    clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD
    lia
  interval_cases hsD_val : minDigit cD
  · exact count_nine_sD0 hCD hDC h2 hell h9C h9D hq hsD_val
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      hmaxC
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      h1 (by simpa [hsD_val] using hdich)
  · exact count_nine_sD1 hCD hDC hne h2 hell h9C h9D hq hsD_val hMD_le8 hMC_le8
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      hmaxC (by rw [hsD_val]; exact hmaxD)
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      h1 h2_b h3_b h4_b h9_b hM1C hM1D (by simpa [hsD_val] using hdich)
  · exact count_nine_sD2 hCD hDC h2 hell h9C h9D hq hsD_val hMD_le8 hMC_le8
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      hmaxC (by rw [hsD_val]; exact hmaxD)
      (by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia)
      h1 h2_b h3_b h4_b h9_b (by simpa [hsD_val] using hdich)
  · -- sD = 3: dLC = 4, d1C ∈ {4, 5}, cD 7 = cD 8 = 0 → MD ≤ 6 → d1D ≤ 3 < sC + 1 ≤ dLD
    have hLC4 : minDiff cC = 4 := by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia
    have hM1C_le5 : maxDiff cC ≤ 5 := by clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD; lia
    have hM1C_ge4 : 4 ≤ maxDiff cC := by have := hbC.2.1; lia
    have hcD7 : cD 7 = 0 := by
      have h7 := hCD.count_eq 7 (by decide)
      rw [hLC4] at h7
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h7
      have := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 2) (by lia) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 7) (by lia)
      clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD
      split_ifs at h7 <;> lia
    have hcD8 : cD 8 = 0 := by
      have h8 := hCD.count_eq 8 (by decide)
      rw [hLC4] at h8
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_false, add_zero] at h8
      have := diffMult_eq_zero_of_lt_minDiff (c := cC) (d := 1) (by lia) (by lia)
      have := diffMult_eq_zero_of_gt_maxDiff (c := cC) (d := 8) (by lia)
      clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD
      split_ifs at h8 <;> lia
    have hMD_le6 : maxDigit cD ≤ 6 := by
      by_contra hgt
      have hM78 : maxDigit cD = 7 ∨ maxDigit cD = 8 := by lia
      rcases hM78 with hM | hM <;> (have hpos := hMD_b.2.1; rw [hM] at hpos; lia)
    clear hCD hDC hne hpresC hpresD hMC_b hMD_b hdich hbC hbD
    lia

theorem cycle_count_nine_pos {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (hne : cC ≠ cD)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD) :
    0 < cC 9 ∧ 0 < cD 9 := by
  by_contra hnot
  have hzero : cC 9 = 0 ∨ cD 9 = 0 := by lia
  have hboth : cC 9 = 0 ∧ cD 9 = 0 ∧ n = 2 * ell cC := by
    have hstep : ∀ {c1 c2 : ℕ → ℕ}, KapStep n c1 c2 → KapStep n c2 c1 →
        2 ≤ ell c1 → ell c1 = ell c2 → c1 9 = 0 → c2 9 = 0 ∧ n = 2 * ell c1 := by
      intro c1 c2 h12 h21 h2l heq h19
      have h2le := two_mul_ell_le h12.validIn
      have hb1 := maxDiff_bounds h12.ell_pos
      have hb2 := maxDiff_bounds h21.ell_pos
      have h9_1 := h21.count_eq 9 (by decide)
      simp only [Nat.reduceSub, ite_true] at h9_1
      have hLD_ne9 : minDiff c2 ≠ 9 := by
        intro h9
        have hM9 : maxDiff c2 = 9 := by lia
        have hdm9 : diffMult c2 9 = ell c2 := by
          rw [← hM9]; exact diffMult_eq_ell_of_maxDiff_eq_minDiff h21.ell_pos (by lia)
        rw [hM9, h9] at h9_1
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h9_1
        lia
      have hq0 : n = 2 * ell c1 := by split_ifs at h9_1 <;> lia
      have hdm29 : diffMult c2 9 = 0 := by split_ifs at h9_1 <;> lia
      have hdm19 : diffMult c1 9 = 0 := by
        rw [diffMult_nine]; exact pairCount_eq_zero_of_left_zero (by lia) h19
      have hM1_le8 : maxDiff c1 ≤ 8 := by
        by_contra hgt
        have hM9 : maxDiff c1 = 9 := by lia
        have := hb1.2.2.2.2; rw [hM9] at this; lia
      have h9_2 := h12.count_eq 9 (by decide)
      simp only [Nat.reduceSub, ite_true] at h9_2
      have hM1_ne1 : maxDiff c1 ≠ 1 := by
        intro hM1
        have hL1 : minDiff c1 = 1 := by lia
        have h0_2 := h12.count_eq 0 (by decide)
        rw [hM1, hL1] at h0_2 h9_2
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0_2 h9_2
        have := diffMult_zero c1
        have hc20 : 0 < c2 0 := by lia
        have hc29 : 0 < c2 9 := by lia
        have hp90 : 0 < pairCount c2 9 0 := by
          unfold pairCount; rw [TE_nine, TS_nine, BS_zero, BE_zero]; lia
        have hle := pairCount_le_diffMult (c := c2) (u := 9) (v := 0) (by lia) (by lia)
        simp only [Nat.sub_zero] at hle
        lia
      have := diffMult_zero c1
      exact ⟨by split_ifs at h9_2 <;> lia, hq0⟩
    rcases hzero with hC9 | hD9
    · obtain ⟨hD9, hq⟩ := hstep hCD hDC h2 hell hC9
      exact ⟨hC9, hD9, hq⟩
    · obtain ⟨hC9, hq⟩ := hstep hDC hCD (by lia) hell.symm hD9
      exact ⟨hC9, hD9, by lia⟩
  by_cases hs : minDigit cD ≤ minDigit cC
  · exact cycle_count_nine_pos_aux hCD hDC hne h2 hell hboth.1 hboth.2.1 hboth.2.2 hs
  · exact cycle_count_nine_pos_aux hDC hCD hne.symm (by lia) hell.symm hboth.2.1 hboth.1 (by lia) (by lia)

/-! ## Section 7: Stage 2 — Same Smallest Digit → Family 3 (Theorem 1.5) -/

/-- Helper for symmetric count vectors `c` (`c 9 = c 0 + q`, `c (9 - k) = c k` for `1 ≤ k ≤ 4`). -/
private lemma symm_diffMult_formulas {n q : ℕ} {c : ℕ → ℕ}
    (hvc : ValidCount n c) (hq : n = 2 * ell c + q)
    (h9 : c 9 = c 0 + q) (h8 : c 8 = c 1) (h7 : c 7 = c 2) (h6 : c 6 = c 3) (h5 : c 5 = c 4) :
    (c 0 + c 1 + c 2 + c 3 + c 4 = ell c) ∧
    (diffMult c 9 = pairCount c 9 0) ∧
    (diffMult c 8 = pairCount c 9 1) ∧
    (diffMult c 7 = pairCount c 8 1 + pairCount c 9 2) ∧
    (diffMult c 6 = pairCount c 8 2 + pairCount c 9 3) ∧
    (diffMult c 5 = pairCount c 7 2 + pairCount c 8 3 + pairCount c 9 4) ∧
    (diffMult c 4 = pairCount c 7 3 + pairCount c 8 4) ∧
    (diffMult c 3 = pairCount c 6 3 + pairCount c 7 4) ∧
    (diffMult c 2 = pairCount c 6 4) ∧
    (diffMult c 1 = pairCount c 5 4) := by
  have hsum := hvc.sum_expand
  have hell_eq : c 0 + c 1 + c 2 + c 3 + c 4 = ell c := by lia
  have hup : ∀ u v, u + v < 9 → pairCount c u v = 0 := by
    intro u v huv
    apply pairCount_eq_zero_of_upper huv
    have hle : u ≤ 8 := by lia
    have := BE_expand c; have := TS_expand c
    interval_cases u <;> simp only [Nat.reduceSub] <;> lia
  have hge5 : ∀ u v, v < u → u < 10 → 5 ≤ v → pairCount c u v = 0 := by
    intro u v hvu hu hv5
    apply pairCount_eq_zero_of_ell_le_BS hvc hvu hu
    have hBS5 : BS c 5 = ell c := by rw [BS_five]; lia
    exact hBS5 ▸ BS_mono hv5
  refine ⟨hell_eq, diffMult_nine c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diffMult_eight, hup 8 0 (by decide), zero_add]
  · rw [diffMult_seven, hup 7 0 (by decide), zero_add]
  · rw [diffMult_six, hup 6 0 (by decide), hup 7 1 (by decide)]; simp only [zero_add, add_zero]
  · rw [diffMult_five, hup 5 0 (by decide), hup 6 1 (by decide)]; simp only [zero_add, add_zero]
  · rw [diffMult_four, hup 4 0 (by decide), hup 5 1 (by decide), hup 6 2 (by decide),
        hge5 9 5 (by decide) (by decide) (by decide)]; simp only [zero_add, add_zero]
  · rw [diffMult_three, hup 3 0 (by decide), hup 4 1 (by decide), hup 5 2 (by decide),
        hge5 8 5 (by decide) (by decide) (by decide), hge5 9 6 (by decide) (by decide) (by decide)]
    simp only [zero_add, add_zero]
  · rw [diffMult_two, hup 2 0 (by decide), hup 3 1 (by decide), hup 4 2 (by decide), hup 5 3 (by decide),
        hge5 7 5 (by decide) (by decide) (by decide), hge5 8 6 (by decide) (by decide) (by decide),
        hge5 9 7 (by decide) (by decide) (by decide)]; simp only [zero_add, add_zero]
  · rw [diffMult_one, hup 1 0 (by decide), hup 2 1 (by decide), hup 3 2 (by decide), hup 4 3 (by decide),
        hge5 6 5 (by decide) (by decide) (by decide), hge5 7 6 (by decide) (by decide) (by decide),
        hge5 8 7 (by decide) (by decide) (by decide), hge5 9 8 (by decide) (by decide) (by decide)]
    simp only [zero_add, add_zero]

private lemma symm_b1_arith (a0 a1 a2 a3 a4 q : ℕ) :
    (min (a0 + q + a1 + a2 + a3 + a4) (a0 + a1 + a2 + a3 + a4) -
      max (a0 + q + a1 + a2 + a3) (a0 + a1 + a2 + a3)) +
    (min (a0 + q) (a0 + a1) - max 0 a0) = (a4 - q) + min q a1 := by lia

private lemma symm_b2_arith (a0 a1 a2 a3 a4 q : ℕ) :
    (min (a0 + q + a1 + a2 + a3) (a0 + a1 + a2 + a3 + a4) -
      max (a0 + q + a1 + a2) (a0 + a1 + a2 + a3)) +
    ((min (a0 + q + a1) (a0 + a1) - max (a0 + q) a0) +
      (min (a0 + q) (a0 + a1 + a2) - max 0 (a0 + a1))) =
    (min (a1 + a2 + a3 + q) (a1 + a2 + a3 + a4) - max (a1 + a2 + q) (a1 + a2 + a3)) +
      (min (q + a1) a1 - q) + (min q (a1 + a2) - a1) := by
  have h1 : min (a0 + q + a1 + a2 + a3) (a0 + a1 + a2 + a3 + a4) -
      max (a0 + q + a1 + a2) (a0 + a1 + a2 + a3) =
      min (a1 + a2 + a3 + q) (a1 + a2 + a3 + a4) - max (a1 + a2 + q) (a1 + a2 + a3) := by lia
  have h2 : min (a0 + q + a1) (a0 + a1) - max (a0 + q) a0 = min (q + a1) a1 - q := by lia
  have h3 : min (a0 + q) (a0 + a1 + a2) - max 0 (a0 + a1) = min q (a1 + a2) - a1 := by lia
  rw [h1, h2, h3, ← add_assoc]

private lemma symm_b4_arith (a0 a1 a2 a3 a4 q : ℕ) :
    (min (a0 + q + a1) (a0 + a1 + a2 + a3 + a4) - max 0 (a0 + a1 + a2 + a3)) +
    (min (a0 + q + a1 + a2) (a0 + a1 + a2 + a3) - max (a0 + q) (a0 + a1 + a2)) +
    (min (a0 + q + a1 + a2) (a0 + a1 + a2) - max (a0 + q + a1) (a0 + a1)) =
    (min (q + a1) (a1 + a2 + a3 + a4) - (a1 + a2 + a3)) +
      (min (q + a1 + a2) (a1 + a2 + a3) - max q (a1 + a2)) + (a2 - q) := by
  have h1 : min (a0 + q + a1) (a0 + a1 + a2 + a3 + a4) - max 0 (a0 + a1 + a2 + a3) =
      min (q + a1) (a1 + a2 + a3 + a4) - (a1 + a2 + a3) := by lia
  have h2 : min (a0 + q + a1 + a2) (a0 + a1 + a2 + a3) - max (a0 + q) (a0 + a1 + a2) =
      min (q + a1 + a2) (a1 + a2 + a3) - max q (a1 + a2) := by lia
  have h3 : min (a0 + q + a1 + a2) (a0 + a1 + a2) - max (a0 + q + a1) (a0 + a1) = a2 - q := by lia
  rw [h1, h2, h3]

/-- Compressed formulas for `b1, b2, b4` in a symmetric step (`c 0 = a0`, `c 9 = a0 + q`, etc.). -/
private lemma symm_step_b1_b4 {n q : ℕ} {cIn cOut : ℕ → ℕ}
    (hvc : ValidCount n cIn) (hq : n = 2 * ell cIn + q)
    (h9 : cIn 9 = cIn 0 + q) (h8 : cIn 8 = cIn 1) (h7 : cIn 7 = cIn 2)
    (h6 : cIn 6 = cIn 3) (h5 : cIn 5 = cIn 4)
    (hb1 : cOut 1 = diffMult cIn 1 + diffMult cIn 8)
    (hb2 : cOut 2 = diffMult cIn 2 + diffMult cIn 7)
    (hb4 : cOut 4 = diffMult cIn 4 + diffMult cIn 5) :
    cOut 1 = (cIn 4 - q) + min q (cIn 1) ∧
    cOut 2 = (min (cIn 1 + cIn 2 + cIn 3 + q) (cIn 1 + cIn 2 + cIn 3 + cIn 4) -
        max (cIn 1 + cIn 2 + q) (cIn 1 + cIn 2 + cIn 3)) +
      (min (q + cIn 1) (cIn 1) - q) + (min q (cIn 1 + cIn 2) - cIn 1) ∧
    cOut 4 = (min (q + cIn 1) (cIn 1 + cIn 2 + cIn 3 + cIn 4) - (cIn 1 + cIn 2 + cIn 3)) +
      (min (q + cIn 1 + cIn 2) (cIn 1 + cIn 2 + cIn 3) - max q (cIn 1 + cIn 2)) +
      (cIn 2 - q) := by
  obtain ⟨_, _, hd8, hd7, _, hd5, hd4, _, hd2, hd1⟩ :=
    symm_diffMult_formulas hvc hq h9 h8 h7 h6 h5
  set a0 := cIn 0; set a1 := cIn 1; set a2 := cIn 2; set a3 := cIn 3; set a4 := cIn 4
  have hTS5 : TS cIn 5 = a0 + q + a1 + a2 + a3 := by rw [TS_five, h9, h8, h7, h6]; ring
  have hTE5 : TE cIn 5 = a0 + q + a1 + a2 + a3 + a4 := by rw [TE_five, h9, h8, h7, h6, h5]; ring
  have hTS6 : TS cIn 6 = a0 + q + a1 + a2 := by rw [TS_six, h9, h8, h7]; ring
  have hTE6 : TE cIn 6 = a0 + q + a1 + a2 + a3 := by rw [TE_six, h9, h8, h7, h6]; ring
  have hTS7 : TS cIn 7 = a0 + q + a1 := by rw [TS_seven, h9, h8]; ring
  have hTE7 : TE cIn 7 = a0 + q + a1 + a2 := by rw [TE_seven, h9, h8, h7]; ring
  have hTS8 : TS cIn 8 = a0 + q := by rw [TS_eight, h9]
  have hTE8 : TE cIn 8 = a0 + q + a1 := by rw [TE_eight, h9, h8]; ring
  have hTS9 : TS cIn 9 = 0 := TS_nine cIn
  have hTE9 : TE cIn 9 = a0 + q := by rw [TE_nine, h9]
  have hBS1 : BS cIn 1 = a0 := BS_one cIn
  have hBE1 : BE cIn 1 = a0 + a1 := BE_one cIn
  have hBS2 : BS cIn 2 = a0 + a1 := BS_two cIn
  have hBE2 : BE cIn 2 = a0 + a1 + a2 := BE_two cIn
  have hBS3 : BS cIn 3 = a0 + a1 + a2 := BS_three cIn
  have hBE3 : BE cIn 3 = a0 + a1 + a2 + a3 := BE_three cIn
  have hBS4 : BS cIn 4 = a0 + a1 + a2 + a3 := BS_four cIn
  have hBE4 : BE cIn 4 = a0 + a1 + a2 + a3 + a4 := BE_four cIn
  refine ⟨?_, ?_, ?_⟩
  · rw [hb1, hd1, hd8]
    unfold pairCount
    rw [hTE5, hTS5, hBE4, hBS4, hTE9, hTS9, hBE1, hBS1]
    exact symm_b1_arith a0 a1 a2 a3 a4 q
  · rw [hb2, hd2, hd7]
    unfold pairCount
    rw [hTE6, hTS6, hBE4, hBS4, hTE8, hTS8, hBE1, hBS1, hTE9, hTS9, hBE2, hBS2]
    exact symm_b2_arith a0 a1 a2 a3 a4 q
  · rw [hb4, hd4, hd5]
    have hadd1 := pairCount_add_top cIn (u := 8) (v := 4) (by lia)
    have hadd2 := pairCount_add_top cIn (u := 7) (v := 3) (by lia)
    have hgroup : pairCount cIn 7 3 + pairCount cIn 8 4 +
        (pairCount cIn 7 2 + pairCount cIn 8 3 + pairCount cIn 9 4) =
        (pairCount cIn 9 4 + pairCount cIn 8 4) +
        (pairCount cIn 8 3 + pairCount cIn 7 3) + pairCount cIn 7 2 := by ring
    rw [hgroup, hadd1, hadd2]
    unfold pairCount
    rw [hTE8, hTS9, hBE4, hBS4, hTE7, hTS8, hBE3, hBS3, hTS7, hBE2, hBS2]
    exact symm_b4_arith a0 a1 a2 a3 a4 q

private lemma same_minDigit_s0_pos_eq {q a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (ha4 : q < a4) (hb4 : q < b4)
    (hsum : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hb1_eq : b1 = (a4 - q) + min q a1)
    (hb2_eq : b2 = (min (a1 + a2 + a3 + q) (a1 + a2 + a3 + a4) -
        max (a1 + a2 + q) (a1 + a2 + a3)) +
      (min (q + a1) a1 - q) + (min q (a1 + a2) - a1))
    (hb4_eq : b4 = (min (q + a1) (a1 + a2 + a3 + a4) - (a1 + a2 + a3)) +
      (min (q + a1 + a2) (a1 + a2 + a3) - max q (a1 + a2)) + (a2 - q))
    (ha1_eq : a1 = (b4 - q) + min q b1)
    (ha2_eq : a2 = (min (b1 + b2 + b3 + q) (b1 + b2 + b3 + b4) -
        max (b1 + b2 + q) (b1 + b2 + b3)) +
      (min (q + b1) b1 - q) + (min q (b1 + b2) - b1))
    (ha4_eq : a4 = (min (q + b1) (b1 + b2 + b3 + b4) - (b1 + b2 + b3)) +
      (min (q + b1 + b2) (b1 + b2 + b3) - max q (b1 + b2)) + (b2 - q)) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  have hq_lt_a2 : q < a2 := by clear ha1_eq ha2_eq ha4_eq hb1_eq hb2_eq hsum ha4; lia
  have hq_lt_b2 : q < b2 := by clear hb1_eq hb2_eq hb4_eq ha1_eq ha2_eq hsum hb4; lia
  have hC1 : a1 ≤ q → a1 < b1 := by clear ha1_eq ha2_eq ha4_eq hb2_eq hb4_eq hsum hb4 hq_lt_a2 hq_lt_b2; lia
  have hC2 : q < a1 → b1 = a4 := by clear ha1_eq ha2_eq ha4_eq hb2_eq hb4_eq hsum hb4 hq_lt_a2 hq_lt_b2; lia
  have hC3 : q < a1 → b2 ≤ a1 := by clear ha1_eq ha2_eq ha4_eq hb1_eq hb4_eq hsum hb4 hq_lt_b2; lia
  have hC4 : q < a1 → b4 ≤ a2 := by clear ha1_eq ha2_eq ha4_eq hb1_eq hb2_eq hsum hb4 hq_lt_b2; lia
  have hD1 : b1 ≤ q → b1 < a1 := by clear hb1_eq hb2_eq hb4_eq ha2_eq ha4_eq hsum ha4 hq_lt_a2 hq_lt_b2; lia
  have hD2 : q < b1 → a1 = b4 := by clear hb1_eq hb2_eq hb4_eq ha2_eq ha4_eq hsum ha4 hq_lt_a2 hq_lt_b2; lia
  have hD3 : q < b1 → a2 ≤ b1 := by clear hb1_eq hb2_eq hb4_eq ha1_eq ha4_eq hsum ha4 hq_lt_a2; lia
  have hD4 : q < b1 → a4 ≤ b2 := by clear hb1_eq hb2_eq hb4_eq ha1_eq ha2_eq hsum ha4 hq_lt_a2; lia
  clear hb1_eq hb2_eq hb4_eq ha1_eq ha2_eq ha4_eq
  lia

private lemma same_minDigit_s1_le_arith {q a1 a2 a3 b2 : ℕ}
    (h1pos : 1 ≤ a1) (h1le : a1 ≤ q) (h3pos : 1 ≤ a3) (h2le : a2 ≤ q)
    (hb2_f : b2 = (min (a1 + a2 + a3 + q) (a1 + a2 + a3 + q) -
        max (a1 + a2 + q) (a1 + a2 + a3)) +
      (min (q + a1) a1 - q) + (min q (a1 + a2) - a1))
    (hb4_f : q = (min (q + a1) (a1 + a2 + a3 + q) - (a1 + a2 + a3)) +
      (min (q + a1 + a2) (a1 + a2 + a3) - max q (a1 + a2)) + (a2 - q)) :
    q ≤ a1 + a2 ∧ (a3 < q → a2 = 0 ∧ a1 = q) ∧ (q ≤ a3 → b2 = 2 * q - a1) := by
  have h12 : q ≤ a1 + a2 := by clear hb2_f; lia
  have h20 : a3 < q → a2 = 0 ∧ a1 = q := by clear hb2_f; lia
  have hb2 : q ≤ a3 → b2 = 2 * q - a1 := by clear hb4_f; lia
  exact ⟨h12, h20, hb2⟩

private lemma same_minDigit_s1_gt_arith {q a1 a2 a3 b2 : ℕ}
    (h1le : a1 ≤ q) (h2gt : q < a2)
    (hb2_f : b2 = (min (a1 + a2 + a3 + q) (a1 + a2 + a3 + q) -
        max (a1 + a2 + q) (a1 + a2 + a3)) +
      (min (q + a1) a1 - q) + (min q (a1 + a2) - a1))
    (hb4_f : q = (min (q + a1) (a1 + a2 + a3 + q) - (a1 + a2 + a3)) +
      (min (q + a1 + a2) (a1 + a2 + a3) - max q (a1 + a2)) + (a2 - q)) :
    a2 + a3 = 2 * q ∧ b2 = q - a1 + a3 := by
  have h23 : a2 + a3 = 2 * q := by clear hb2_f; lia
  have hb2 : b2 = q - a1 + a3 := by clear hb4_f; lia
  exact ⟨h23, hb2⟩

private lemma same_minDigit_s1_force {n q L : ℕ} {c : ℕ → ℕ}
    (hvc : ValidCount n c) (h2 : 2 ≤ L) (hel : ell c = L) (hq_eq : n = 2 * L + q)
    (hq_pos : 1 ≤ q) (hL2 : minDiff c = 2)
    (hc0 : c 0 = 0) (hc9 : c 9 = q) (hc8 : c 8 = c 1) (hc7 : c 7 = c 2)
    (hc6 : c 6 = c 3) (hc5 : c 5 = c 4) :
    c 4 = q ∧ 1 ≤ c 3 := by
  have hdm1 : diffMult c 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by decide) (by lia)
  have hdm2 : 0 < diffMult c 2 := by rw [← hL2]; exact (maxDiff_bounds (by lia)).2.2.2.1
  obtain ⟨hsum, _, _, _, _, _, _, _, hd2, hd1⟩ :=
    symm_diffMult_formulas (q := q) hvc (by lia) (by lia) hc8 hc7 hc6 hc5
  have hc4_le : c 4 ≤ q := by
    rw [hd1] at hdm1; unfold pairCount at hdm1
    rw [TE_five, TS_five, BE_four, BS_four] at hdm1
    clear hvc; lia
  have hc4_pos : 1 ≤ c 4 := by
    by_contra h0
    have := pairCount_eq_zero_of_right_zero (c := c) (u := 6) (by lia : c 4 = 0)
    lia
  have hq_le_c4 : q ≤ c 4 := by
    obtain ⟨m, hm10, hTSm, hBSm⟩ := exists_midDigit hvc (by lia)
    have hm5 : m = 5 := by
      by_contra hne5
      rcases lt_or_gt_of_ne hne5 with hlt5 | hgt5
      · have h1 : TE c 5 ≤ TS c m := TE_anti (c := c) (by lia : m + 1 ≤ 5)
        have h2' : TE c 5 = ell c + q := by rw [TE_five]; clear hvc; lia
        lia
      · have h1 := BS_mono (c := c) (by lia : 6 ≤ m)
        have h2' : BE c 5 = ell c + c 4 := by rw [BE_five]; clear hvc; lia
        change BE c 5 ≤ BS c m at h1; lia
    subst hm5
    rw [TS_five] at hTSm; clear hvc; lia
  have hc4_eq : c 4 = q := by lia
  have hc3_pos : 1 ≤ c 3 := by
    rw [hd2] at hdm2; unfold pairCount at hdm2
    rw [TE_six, TS_six, BE_four, BS_four] at hdm2
    clear hvc; lia
  exact ⟨hc4_eq, hc3_pos⟩

private lemma same_minDigit_s1_branch {n q L : ℕ} {cIn cOut : ℕ → ℕ}
    (hvcIn : ValidCount n cIn) (helIn : ell cIn = L) (hq_eq : n = 2 * L + q)
    (h0 : cIn 0 = 0) (h9 : cIn 9 = q) (h8 : cIn 8 = cIn 1) (h7 : cIn 7 = cIn 2)
    (h6 : cIn 6 = cIn 3) (h5 : cIn 5 = q) (h4 : cIn 4 = q)
    (h1pos : 1 ≤ cIn 1) (h1le : cIn 1 ≤ q) (h3pos : 1 ≤ cIn 3) (h3out : 1 ≤ cOut 3)
    (hb4_q : cOut 4 = q)
    (hb2_f : cOut 2 = (min (cIn 1 + cIn 2 + cIn 3 + q) (cIn 1 + cIn 2 + cIn 3 + q) -
        max (cIn 1 + cIn 2 + q) (cIn 1 + cIn 2 + cIn 3)) +
      (min (q + cIn 1) (cIn 1) - q) + (min q (cIn 1 + cIn 2) - cIn 1))
    (hb4_f : cOut 4 = (min (q + cIn 1) (cIn 1 + cIn 2 + cIn 3 + q) - (cIn 1 + cIn 2 + cIn 3)) +
      (min (q + cIn 1 + cIn 2) (cIn 1 + cIn 2 + cIn 3) - max q (cIn 1 + cIn 2)) +
      (cIn 2 - q))
    (hb3_f : cOut 3 = diffMult cIn 3 + diffMult cIn 6) :
    (cIn 2 ≤ q ∧ q ≤ cIn 3 ∧ cOut 2 = 2 * q - cIn 1) ∨
    (q < cIn 2 ∧ cIn 2 + cIn 3 = 2 * q ∧ cOut 2 = q - cIn 1 + cIn 3) := by
  rw [hb4_q] at hb4_f
  by_cases h2le : cIn 2 ≤ q
  · left
    have har := same_minDigit_s1_le_arith h1pos h1le h3pos h2le hb2_f hb4_f
    have h3ge : q ≤ cIn 3 := by
      by_contra h3lt
      have h20 : cIn 2 = 0 ∧ cIn 1 = q := har.2.1 (by lia)
      obtain ⟨_, _, _, _, hd6, _, _, hd3, _, _⟩ :=
        symm_diffMult_formulas (q := q) hvcIn (by lia) (by lia) h8 h7 h6 (by lia)
      rw [hb3_f, hd3, hd6] at h3out
      have h1' : pairCount cIn 6 3 = 0 := pairCount_eq_zero_of_le_bot
        (by rw [BE_three, TS_six]; clear hvcIn hb2_f hb4_f; lia)
      have h2' : pairCount cIn 7 4 = 0 := pairCount_eq_zero_of_left_zero (by decide) (by lia)
      have h3' : pairCount cIn 8 2 = 0 := pairCount_eq_zero_of_right_zero (by lia)
      have h4' : pairCount cIn 9 3 = 0 := pairCount_eq_zero_of_le_top
        (by rw [TE_nine, BS_three]; clear hvcIn hb2_f hb4_f; lia)
      clear hvcIn hb2_f hb4_f; lia
    exact ⟨h2le, h3ge, har.2.2 h3ge⟩
  · right
    have h2gt : q < cIn 2 := by lia
    have har := same_minDigit_s1_gt_arith h1le h2gt hb2_f hb4_f
    exact ⟨h2gt, har.1, har.2⟩

private lemma same_minDigit_s1 {n q : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (hq_eq : n = 2 * ell cC + q) (hqD_eq : n = 2 * ell cD + q)
    (hsame : cC 1 = cD 1 ∧ minDiff cC = 2 ∧ minDiff cD = 2)
    (hcD_eq : ∀ k < 10, cD k = diffMult cC k + diffMult cC (9 - k) + (if k = 9 then q else 0))
    (hcC_eq : ∀ k < 10, cC k = diffMult cD k + diffMult cD (9 - k) + (if k = 9 then q else 0))
    (hsymC : cC 9 = cC 0 + q ∧ cC 8 = cC 1 ∧ cC 7 = cC 2 ∧ cC 6 = cC 3 ∧ cC 5 = cC 4)
    (hsymD : cD 9 = cD 0 + q ∧ cD 8 = cD 1 ∧ cD 7 = cD 2 ∧ cD 6 = cD 3 ∧ cD 5 = cD 4)
    (hsumC : cC 0 + cC 1 + cC 2 + cC 3 + cC 4 = ell cC)
    (hsumD : cD 0 + cD 1 + cD 2 + cD 3 + cD 4 = ell cC)
    (hne_lower : ¬ (cC 0 = cD 0 ∧ cC 1 = cD 1 ∧ cC 2 = cD 2 ∧ cC 3 = cD 3 ∧ cC 4 = cD 4))
    (h9C : 0 < cC 9) (hcC0 : cC 0 = 0) (hcD0 : cD 0 = 0) (ha1_pos : 0 < cC 1) :
    InClassifiedFamily n cC cD := by
  have hq_pos : 1 ≤ q := by have := hsymC.1; lia
  obtain ⟨ha4_eq, ha3_pos⟩ := same_minDigit_s1_force hCD.validIn h2 rfl hq_eq hq_pos hsame.2.1 hcC0 (by lia)
    hsymC.2.1 hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2
  obtain ⟨hb4_eq, hb3_pos⟩ := same_minDigit_s1_force hDC.validIn h2 hell.symm hq_eq hq_pos hsame.2.2 hcD0 (by lia)
    hsymD.2.1 hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2
  have hC_step := symm_step_b1_b4 hCD.validIn hq_eq hsymC.1 hsymC.2.1 hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2
    (by simpa using hcD_eq 1 (by decide)) (by simpa using hcD_eq 2 (by decide)) (by simpa using hcD_eq 4 (by decide))
  have hD_step := symm_step_b1_b4 hDC.validIn hqD_eq hsymD.1 hsymD.2.1 hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2
    (by simpa using hcC_eq 1 (by decide)) (by simpa using hcC_eq 2 (by decide)) (by simpa using hcC_eq 4 (by decide))
  have ha1_le_q : cC 1 ≤ q := by
    have h1' := hC_step.1; clear hCD hDC hcD_eq hcC_eq hC_step hD_step; lia
  have hbrC := same_minDigit_s1_branch hCD.validIn rfl hq_eq hcC0 (by lia) hsymC.2.1 hsymC.2.2.1 hsymC.2.2.2.1
    (by lia) ha4_eq ha1_pos ha1_le_q ha3_pos hb3_pos hb4_eq
    (by rw [ha4_eq] at hC_step; exact hC_step.2.1) (by rw [ha4_eq] at hC_step; exact hC_step.2.2)
    (by simpa using hcD_eq 3 (by decide))
  have hbrD := same_minDigit_s1_branch hDC.validIn hell.symm hq_eq hcD0 (by lia) hsymD.2.1 hsymD.2.2.1 hsymD.2.2.2.1
    (by lia) hb4_eq (by lia) (by lia) hb3_pos ha3_pos ha4_eq
    (by rw [hb4_eq] at hD_step; exact hD_step.2.1) (by rw [hb4_eq] at hD_step; exact hD_step.2.2)
    (by simpa using hcC_eq 3 (by decide))
  clear hC_step hD_step hcD_eq hcC_eq
  have eq_fam3 : ∀ {c : ℕ → ℕ} {a b : ℕ}, ValidCount n c →
      c 0 = 0 → c 1 = q - a - b → c 2 = q + b → c 3 = q - b → c 4 = q →
      c 5 = q → c 6 = q - b → c 7 = q + b → c 8 = q - a - b → c 9 = q →
      c = fam3CountVec q a b := by
    intro c a b hvc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    funext k
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
    | 8 => exact h8
    | 9 => exact h9
    | k + 10 => rw [hvc.zero_above (k + 10) (by lia), fam3CountVec_zero_above q a b (by lia)]
  have mk_fam3 : ∀ (u v : ℕ), u < v → u + v < q →
      ((cC 1 = q - u - v ∧ cC 2 = q + v ∧ cC 3 = q - v ∧
        cD 1 = q - u - v ∧ cD 2 = q + u ∧ cD 3 = q - u) ∨
       (cC 1 = q - u - v ∧ cC 2 = q + u ∧ cC 3 = q - u ∧
        cD 1 = q - u - v ∧ cD 2 = q + v ∧ cD 3 = q - v)) →
      InClassifiedFamily n cC cD := by
    intro u v huv huvq hspec
    right; right
    refine ⟨u, v, q, huv, huvq, ?_, ?_⟩
    · clear hCD hDC hbrC hbrD eq_fam3; lia
    · have hcomm : q - u - v = q - v - u := by lia
      have hvcC := hCD.validIn
      have hvcD := hCD.validOut
      clear hCD hDC hbrC hbrD hne_lower hsame hsumC hsumD hq_eq hqD_eq
      rcases hspec with ⟨h1, h2', h3, h4, h5, h6⟩ | ⟨h1, h2', h3, h4, h5, h6⟩
      · left
        refine ⟨eq_fam3 hvcC hcC0 h1 h2' h3 ha4_eq (by lia) (by lia) (by lia) (by lia) (by lia),
                eq_fam3 hvcD hcD0 (h4.trans hcomm) h5 h6 hb4_eq (by lia) (by lia) (by lia) (by lia) (by lia)⟩
      · right
        refine ⟨eq_fam3 hvcC hcC0 (h1.trans hcomm) h2' h3 ha4_eq (by lia) (by lia) (by lia) (by lia) (by lia),
                eq_fam3 hvcD hcD0 h4 h5 h6 hb4_eq (by lia) (by lia) (by lia) (by lia) (by lia)⟩
  clear hCD hDC eq_fam3 hsymC hsymD
  rcases hbrC with ⟨hC2le, hC3ge, hD2eq⟩ | ⟨hC2gt, hC23, hD2eq⟩
  · rcases hbrD with ⟨hD2le, hD3ge, hC2eq⟩ | ⟨hD2gt, hD23, hC2eq⟩
    · exfalso; apply hne_lower; lia
    · exact mk_fam3 0 (q - cC 1) (by lia) (by lia) (Or.inr ⟨by lia, by lia, by lia, by lia, by lia, by lia⟩)
  · rcases hbrD with ⟨hD2le, hD3ge, hC2eq⟩ | ⟨hD2gt, hD23, hC2eq⟩
    · exact mk_fam3 0 (q - cC 1) (by lia) (by lia) (Or.inl ⟨by lia, by lia, by lia, by lia, by lia, by lia⟩)
    · have hne2 : cC 2 ≠ cD 2 := by intro heq; apply hne_lower; lia
      rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · exact mk_fam3 (cC 2 - q) (cD 2 - q) (by lia) (by lia)
          (Or.inr ⟨by lia, by lia, by lia, by lia, by lia, by lia⟩)
      · exact mk_fam3 (cD 2 - q) (cC 2 - q) (by lia) (by lia)
          (Or.inl ⟨by lia, by lia, by lia, by lia, by lia, by lia⟩)

private lemma same_minDigit_s2_imp {n q L : ℕ} {c : ℕ → ℕ}
    (hvc : ValidCount n c) (_h2 : 2 ≤ L) (hel : ell c = L) (hq_eq : n = 2 * L + q)
    (hq_pos : 1 ≤ q) (hL3 : minDiff c = 3)
    (h0 : c 0 = 0) (h1 : c 1 = 0) (h9 : c 9 = q) (h8 : c 8 = 0)
    (h7 : c 7 = c 2) (h6 : c 6 = c 3) (h5 : c 5 = c 4) (h4pos : 1 ≤ c 4) :
    c 3 = 0 ∧ c 4 = q := by
  have hdm1 : diffMult c 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by decide) (by lia)
  have hdm2' : diffMult c 2 = 0 := diffMult_eq_zero_of_lt_minDiff (by decide) (by lia)
  obtain ⟨hsum, _, _, _, _, _, _, _, hd2, hd1⟩ :=
    symm_diffMult_formulas (q := q) hvc (by lia) (by lia) (by lia) h7 h6 h5
  have hc4_le : c 4 ≤ q := by
    rw [hd1] at hdm1; unfold pairCount at hdm1
    rw [TE_five, TS_five, BE_four, BS_four] at hdm1
    clear hvc; lia
  have hq_le : q ≤ c 4 := by
    obtain ⟨m, hm10, hTSm, hBSm⟩ := exists_midDigit hvc (by lia)
    have hm5 : m = 5 := by
      by_contra hne5
      rcases lt_or_gt_of_ne hne5 with hlt5 | hgt5
      · have h1' : TE c 5 ≤ TS c m := TE_anti (c := c) (by lia : m + 1 ≤ 5)
        have h2' : TE c 5 = ell c + q := by rw [TE_five]; clear hvc; lia
        lia
      · have h1' := BS_mono (c := c) (by lia : 6 ≤ m)
        have h2' : BE c 5 = ell c + c 4 := by rw [BE_five]; clear hvc; lia
        change BE c 5 ≤ BS c m at h1'; lia
    subst hm5
    rw [TS_five] at hTSm; clear hvc; lia
  have hc4_eq : c 4 = q := by lia
  have hc3_0 : c 3 = 0 := by
    rw [hd2] at hdm2'; unfold pairCount at hdm2'
    rw [TE_six, TS_six, BE_four, BS_four] at hdm2'
    clear hvc; lia
  exact ⟨hc3_0, hc4_eq⟩

private lemma same_minDigit_s2_asym {n q L : ℕ} {c1 c2 : ℕ → ℕ}
    (hvc1 : ValidCount n c1) (hvc2 : ValidCount n c2)
    (h2 : 2 ≤ L) (hq_eq : n = 2 * L + q) (hq_pos : 1 ≤ q)
    (hel1 : ell c1 = L) (hel2 : ell c2 = L) (hL1 : minDiff c1 = 3) (hL2 : minDiff c2 = 3)
    (h10 : c1 0 = 0) (h11 : c1 1 = 0) (h19 : c1 9 = q) (h18 : c1 8 = 0)
    (h17 : c1 7 = c1 2) (h16 : c1 6 = c1 3) (h15 : c1 5 = c1 4)
    (h20 : c2 0 = 0) (h21 : c2 1 = 0) (h29 : c2 9 = q) (h28 : c2 8 = 0)
    (h27 : c2 7 = c2 2) (h26 : c2 6 = c2 3) (h25 : c2 5 = c2 4)
    (h2eq : c1 2 = c2 2) (h14 : c1 4 = 0) (h24pos : 1 ≤ c2 4)
    (hb4 : c1 4 = diffMult c2 4 + diffMult c2 5) : False := by
  obtain ⟨h23, h24⟩ := same_minDigit_s2_imp hvc2 h2 hel2 hq_eq hq_pos hL2 h20 h21 h29 h28 h27 h26 h25 h24pos
  obtain ⟨hsum2, _, _, _, _, hd5, hd4, _, _, _⟩ :=
    symm_diffMult_formulas (q := q) hvc2 (by lia) (by lia) (by lia) h27 h26 h25
  have hp72 : pairCount c2 7 2 = c2 2 - q := by
    unfold pairCount; rw [TE_seven, TS_seven, BS_two, BE_two]
    clear hvc1 hvc2; lia
  have hp94 : pairCount c2 9 4 = q - c2 2 := by
    unfold pairCount; rw [TE_nine, TS_nine, BS_four, BE_four]
    clear hvc1 hvc2; lia
  have hp73 : pairCount c2 7 3 = 0 := pairCount_eq_zero_of_right_zero h23
  have hp84 : pairCount c2 8 4 = 0 := pairCount_eq_zero_of_left_zero (by decide) h28
  have hp83 : pairCount c2 8 3 = 0 := pairCount_eq_zero_of_left_zero (by decide) h28
  have hc22_eq : c2 2 = q := by
    rw [hd4, hd5, hp72, hp94, hp73, hp84, hp83] at hb4
    clear hvc1 hvc2; lia
  have hsum1 : c1 0 + c1 1 + c1 2 + c1 3 + c1 4 = ell c1 := by
    have := hvc1.sum_expand; clear hvc1 hvc2; lia
  have hc13_eq : c1 3 = q := by
    clear hvc1 hvc2; lia
  obtain ⟨_, _, _, _, _, _, _, hd13, _, _⟩ :=
    symm_diffMult_formulas (q := q) hvc1 (by lia) (by lia) (by lia) h17 h16 h15
  have hp63 : pairCount c1 6 3 = 0 := by
    unfold pairCount; rw [TS_six, BE_three]
    clear hvc1 hvc2; lia
  have hp74 : pairCount c1 7 4 = 0 := pairCount_eq_zero_of_right_zero h14
  have hdm3_pos : 0 < diffMult c1 3 := by rw [← hL1]; exact (maxDiff_bounds (by lia)).2.2.2.1
  rw [hd13, hp63, hp74] at hdm3_pos
  clear hvc1 hvc2; lia

theorem cycle_same_minDigit_is_fam3 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (hne : cC ≠ cD)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (h9C : 0 < cC 9) (h9D : 0 < cD 9)
    (hs : minDigit cC = minDigit cD) :
    InClassifiedFamily n cC cD := by
  have h2l := two_mul_ell_le hCD.validIn
  have hn : 0 < n := by lia
  set s := minDigit cD
  set q := n - 2 * ell cC
  have hq_eq : n = 2 * ell cC + q := by lia
  have hqD_eq : n = 2 * ell cD + q := by lia
  have hdich := cycle_minDigit_dichotomy hCD hDC h2 hell (le_of_eq hs.symm)
  have hsame : cC s = cD s ∧ minDiff cC = s + 1 ∧ minDiff cD = s + 1 := by
    rcases hdich with ⟨_, h1, h2', h3'⟩ | ⟨hlt, _, _, _⟩
    · exact ⟨h1, h2', h3'⟩
    · lia
  have hMC9 : maxDigit cC = 9 := by unfold maxDigit; simp [h9C]
  have hMD9 : maxDigit cD = 9 := by unfold maxDigit; simp [h9D]
  have hmaxC : maxDiff cC = 9 - s := by
    have := (maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos).1
    rw [hMC9, hs] at this; exact this
  have hmaxD : maxDiff cD = 9 - s := by
    have := (maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos).1
    rw [hMD9] at this; exact this
  have hbC := maxDiff_bounds hCD.ell_pos
  have hs_le4 : s ≤ 4 := by lia
  -- Exact cancellation of boundary terms (α = 0)
  have h1s : 9 - (9 - s) = s := by lia
  have h2s : 10 - (9 - s) = s + 1 := by lia
  have h3s : s + 1 - 1 = s := by lia
  have hcD_eq : ∀ k < 10, cD k = diffMult cC k + diffMult cC (9 - k) + (if k = 9 then q else 0) := by
    intro k hk
    have hck := hCD.count_eq k hk
    rw [hmaxC, hsame.2.1, h1s, h2s, h3s, show n - 2 * ell cC = q from rfl] at hck
    lia
  have hcC_eq : ∀ k < 10, cC k = diffMult cD k + diffMult cD (9 - k) + (if k = 9 then q else 0) := by
    intro k hk
    have hck := hDC.count_eq k hk
    rw [hmaxD, hsame.2.2, ← hell, h1s, h2s, h3s, show n - 2 * ell cC = q from rfl] at hck
    lia
  -- 9-complement symmetry for both cC and cD
  have hsymC : cC 9 = cC 0 + q ∧ cC 8 = cC 1 ∧ cC 7 = cC 2 ∧ cC 6 = cC 3 ∧ cC 5 = cC 4 := by
    have h0 := hcC_eq 0 (by decide); have h9 := hcC_eq 9 (by decide)
    have h1 := hcC_eq 1 (by decide); have h8 := hcC_eq 8 (by decide)
    have h2' := hcC_eq 2 (by decide); have h7 := hcC_eq 7 (by decide)
    have h3 := hcC_eq 3 (by decide); have h6 := hcC_eq 6 (by decide)
    have h4 := hcC_eq 4 (by decide); have h5 := hcC_eq 5 (by decide)
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0 h9 h1 h8 h2' h7 h3 h6 h4 h5
    clear hCD hDC hdich hcD_eq hcC_eq; lia
  have hsymD : cD 9 = cD 0 + q ∧ cD 8 = cD 1 ∧ cD 7 = cD 2 ∧ cD 6 = cD 3 ∧ cD 5 = cD 4 := by
    have h0 := hcD_eq 0 (by decide); have h9 := hcD_eq 9 (by decide)
    have h1 := hcD_eq 1 (by decide); have h8 := hcD_eq 8 (by decide)
    have h2' := hcD_eq 2 (by decide); have h7 := hcD_eq 7 (by decide)
    have h3 := hcD_eq 3 (by decide); have h6 := hcD_eq 6 (by decide)
    have h4 := hcD_eq 4 (by decide); have h5 := hcD_eq 5 (by decide)
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at h0 h9 h1 h8 h2' h7 h3 h6 h4 h5
    clear hCD hDC hdich hcD_eq hcC_eq; lia
  have hsumC : cC 0 + cC 1 + cC 2 + cC 3 + cC 4 = ell cC := by
    have := hCD.validIn.sum_expand; clear hCD hDC hdich hcD_eq hcC_eq; lia
  have hsumD : cD 0 + cD 1 + cD 2 + cD 3 + cD 4 = ell cC := by
    have := hCD.validOut.sum_expand; clear hCD hDC hdich hcD_eq hcC_eq; lia
  have hsC_b := minDigit_bounds hCD.validIn hn
  have hsD_b := minDigit_bounds hDC.validIn hn
  -- Helper to contradict cC = cD from lower counts agreeing
  have hne_lower : ¬ (cC 0 = cD 0 ∧ cC 1 = cD 1 ∧ cC 2 = cD 2 ∧ cC 3 = cD 3 ∧ cC 4 = cD 4) := by
    intro hlow
    apply hne
    rw [ValidCount.eq_iff hCD.validIn hCD.validOut]
    intro k hk; clear hCD hDC hdich hcD_eq hcC_eq hsC_b hsD_b; interval_cases k <;> lia
  -- Split on s ∈ {0, 1, 2, 3, 4}
  interval_cases hs_val : s
  · -- s = 0
    have hcC0 : cC 0 = cD 0 ∧ 0 < cC 0 := ⟨hsame.1, by have hpos := hsC_b.2.1; rwa [hs] at hpos⟩
    by_cases hq0 : q = 0
    · have hstep0 : ∀ {c1 c2 : ℕ → ℕ}, ValidCount n c1 → n = 2 * ell c1 →
          c1 9 = c1 0 → c1 8 = c1 1 → c1 7 = c1 2 → c1 6 = c1 3 → c1 5 = c1 4 →
          c2 1 = diffMult c1 1 + diffMult c1 8 →
          c2 2 = diffMult c1 2 + diffMult c1 7 →
          c2 4 = diffMult c1 4 + diffMult c1 5 →
          c2 1 = c1 4 ∧ c2 2 = c1 1 ∧ c2 4 = c1 2 := by
        intro c1 c2 hvc1 hn1 h9 h8 h7 h6 h5 hb1 hb2 hb4
        have hf := symm_step_b1_b4 hvc1 (q := 0) (by lia) (by lia) h8 h7 h6 h5 hb1 hb2 hb4
        clear hCD hDC hdich hcD_eq hcC_eq hsC_b hsD_b hvc1; lia
      have h1 := hstep0 hCD.validIn (by lia) (by lia) hsymC.2.1 hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2
        (by simpa using hcD_eq 1 (by decide)) (by simpa using hcD_eq 2 (by decide)) (by simpa using hcD_eq 4 (by decide))
      have h2' := hstep0 hDC.validIn (by lia) (by lia) hsymD.2.1 hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2
        (by simpa using hcC_eq 1 (by decide)) (by simpa using hcC_eq 2 (by decide)) (by simpa using hcC_eq 4 (by decide))
      exfalso; apply hne_lower; clear hCD hDC hdich hcD_eq hcC_eq hsC_b hsD_b hstep0; lia
    · have hC_step := symm_step_b1_b4 hCD.validIn hq_eq hsymC.1 hsymC.2.1 hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2
        (by simpa using hcD_eq 1 (by decide)) (by simpa using hcD_eq 2 (by decide)) (by simpa using hcD_eq 4 (by decide))
      have hD_step := symm_step_b1_b4 hDC.validIn hqD_eq hsymD.1 hsymD.2.1 hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2
        (by simpa using hcC_eq 1 (by decide)) (by simpa using hcC_eq 2 (by decide)) (by simpa using hcC_eq 4 (by decide))
      have hdmC1_pos : 0 < diffMult cC 1 := by rw [show 1 = minDiff cC by lia]; exact hbC.2.2.2.1
      have hdmD1_pos : 0 < diffMult cD 1 := by rw [show 1 = minDiff cD by lia]; exact (maxDiff_bounds hDC.ell_pos).2.2.2.1
      have hq_lt_a4 : q < cC 4 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hd1⟩ := symm_diffMult_formulas hCD.validIn hq_eq
          hsymC.1 hsymC.2.1 hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2
        rw [hd1] at hdmC1_pos; unfold pairCount at hdmC1_pos
        rw [TE_five, TS_five, BE_four, BS_four] at hdmC1_pos
        clear hCD hDC hdich hcD_eq hcC_eq hsC_b hsD_b hC_step hD_step; lia
      have hq_lt_b4 : q < cD 4 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hd1⟩ := symm_diffMult_formulas hDC.validIn hqD_eq
          hsymD.1 hsymD.2.1 hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2
        rw [hd1] at hdmD1_pos; unfold pairCount at hdmD1_pos
        rw [TE_five, TS_five, BE_four, BS_four] at hdmD1_pos
        clear hCD hDC hdich hcD_eq hcC_eq hsC_b hsD_b hC_step hD_step; lia
      have heq_low := same_minDigit_s0_pos_eq hq_lt_a4 hq_lt_b4 (by lia)
        hC_step.1 hC_step.2.1 hC_step.2.2 hD_step.1 hD_step.2.1 hD_step.2.2
      exact absurd ⟨hcC0.1, heq_low.1, heq_low.2.1, heq_low.2.2.1, heq_low.2.2.2⟩ hne_lower
  · -- s = 1 → FAMILY 3!
    have hcC0 : cC 0 = 0 := hsC_b.2.2 0 (by lia)
    have hcD0 : cD 0 = 0 := hsD_b.2.2 0 (by lia)
    have ha1_pos : 0 < cC 1 := by have hpos := hsC_b.2.1; rwa [hs] at hpos
    exact same_minDigit_s1 hCD hDC h2 hell hq_eq hqD_eq hsame hcD_eq hcC_eq hsymC hsymD hsumC hsumD
      hne_lower h9C hcC0 hcD0 ha1_pos
  · -- s = 2: contradiction
    have hcC0 : cC 0 = 0 := hsC_b.2.2 0 (by lia)
    have hcC1 : cC 1 = 0 := hsC_b.2.2 1 (by lia)
    have hcD0 : cD 0 = 0 := hsD_b.2.2 0 (by lia)
    have hcD1 : cD 1 = 0 := hsD_b.2.2 1 (by lia)
    have hq_pos : 1 ≤ q := by lia
    exfalso
    by_cases hC4 : cC 4 = 0
    · by_cases hD4 : cD 4 = 0
      · apply hne_lower; lia
      · exact same_minDigit_s2_asym hCD.validIn hDC.validIn h2 hq_eq hq_pos rfl hell.symm hsame.2.1 hsame.2.2
          hcC0 hcC1 (by lia) (by lia) hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2
          hcD0 hcD1 (by lia) (by lia) hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2
          hsame.1 hC4 (by lia) (by simpa using hcC_eq 4 (by decide))
    · by_cases hD4 : cD 4 = 0
      · exact same_minDigit_s2_asym hDC.validIn hCD.validIn h2 hq_eq hq_pos hell.symm rfl hsame.2.2 hsame.2.1
          hcD0 hcD1 (by lia) (by lia) hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2
          hcC0 hcC1 (by lia) (by lia) hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2
          hsame.1.symm hD4 (by lia) (by simpa using hcD_eq 4 (by decide))
      · obtain ⟨hC3, hC4q⟩ := same_minDigit_s2_imp hCD.validIn h2 rfl hq_eq hq_pos hsame.2.1 hcC0 hcC1 (by lia)
          (by lia) hsymC.2.2.1 hsymC.2.2.2.1 hsymC.2.2.2.2 (by lia)
        obtain ⟨hD3, hD4q⟩ := same_minDigit_s2_imp hDC.validIn h2 hell.symm hq_eq hq_pos hsame.2.2 hcD0 hcD1 (by lia)
          (by lia) hsymD.2.2.1 hsymD.2.2.2.1 hsymD.2.2.2.2 (by lia)
        apply hne_lower; lia
  · -- s = 3: a0=a1=a2=0, a3=b3 → a4=b4 → cC = cD
    exfalso; apply hne_lower
    have := hsC_b.2.2 0 (by lia); have := hsC_b.2.2 1 (by lia); have := hsC_b.2.2 2 (by lia)
    have := hsD_b.2.2 0 (by lia); have := hsD_b.2.2 1 (by lia); have := hsD_b.2.2 2 (by lia)
    clear hCD hDC hdich hcD_eq hcC_eq hsC_b hsD_b; lia
  · -- s = 4: a0=a1=a2=a3=0, a4=b4=ell → cC = cD
    exfalso; apply hne_lower
    have := hsC_b.2.2 0 (by lia); have := hsC_b.2.2 1 (by lia)
    have := hsC_b.2.2 2 (by lia); have := hsC_b.2.2 3 (by lia)
    have := hsD_b.2.2 0 (by lia); have := hsD_b.2.2 1 (by lia)
    have := hsD_b.2.2 2 (by lia); have := hsD_b.2.2 3 (by lia)
    clear hCD hDC hdich hcD_eq hcC_eq hsC_b hsD_b; lia


/-! ## Additional Prefix-Sum & Digit Helpers for Stage 3 -/

private lemma BS_succ_eq_BE {c : ℕ → ℕ} {v : ℕ} : BS c (v + 1) = BE c v := rfl
private lemma TS_8 (c : ℕ → ℕ) : TS c 8 = c 9 := (TS_expand c).2.1
private lemma TS_7 (c : ℕ → ℕ) : TS c 7 = c 8 + c 9 := (TS_expand c).2.2.1
private lemma TS_6 (c : ℕ → ℕ) : TS c 6 = c 7 + c 8 + c 9 := (TS_expand c).2.2.2.1
private lemma TS_5 (c : ℕ → ℕ) : TS c 5 = c 6 + c 7 + c 8 + c 9 := (TS_expand c).2.2.2.2.1
private lemma TS_4 (c : ℕ → ℕ) : TS c 4 = c 5 + c 6 + c 7 + c 8 + c 9 := (TS_expand c).2.2.2.2.2.1
private lemma TS_3 (c : ℕ → ℕ) : TS c 3 = c 4 + c 5 + c 6 + c 7 + c 8 + c 9 := (TS_expand c).2.2.2.2.2.2.1
private lemma BS_1 (c : ℕ → ℕ) : BS c 1 = c 0 := (BS_expand c).2.1
private lemma BS_2 (c : ℕ → ℕ) : BS c 2 = c 0 + c 1 := (BS_expand c).2.2.1
private lemma BS_3 (c : ℕ → ℕ) : BS c 3 = c 0 + c 1 + c 2 := (BS_expand c).2.2.2.1
private lemma BS_4 (c : ℕ → ℕ) : BS c 4 = c 0 + c 1 + c 2 + c 3 := (BS_expand c).2.2.2.2.1
private lemma BS_5 (c : ℕ → ℕ) : BS c 5 = c 0 + c 1 + c 2 + c 3 + c 4 := (BS_expand c).2.2.2.2.2.1
private lemma BS_6 (c : ℕ → ℕ) : BS c 6 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 := (BS_expand c).2.2.2.2.2.2.1
private lemma BS_7 (c : ℕ → ℕ) : BS c 7 = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 := (BS_expand c).2.2.2.2.2.2.2.1
private lemma TE_five_eq (c : ℕ → ℕ) : TE c 5 = TE c 6 + c 5 := TE_eq_TS_add (by lia)
private lemma TE_six_eq (c : ℕ → ℕ) : TE c 6 = TE c 7 + c 6 := TE_eq_TS_add (by lia)
private lemma TE_nine_eq (c : ℕ → ℕ) : TE c 9 = c 9 := by rw [TE_eq_TS_add (by lia), TS_nine, zero_add]
private lemma BE_four_eq (c : ℕ → ℕ) : BE c 4 = BE c 3 + c 4 := BE_eq_BS_add
private lemma TS_eight_eq (c : ℕ → ℕ) : TS c 8 = TE c 9 := rfl
private lemma BS_two_eq (c : ℕ → ℕ) : BS c 2 = BE c 1 := rfl
private lemma min_sub_max_one (q b : ℕ) (hq : 1 ≤ q) : min q (1 + b) - max 0 1 = min (q - 1) b := by lia

private lemma diffMult_expand (c : ℕ → ℕ) :
    diffMult c 9 = pairCount c 9 0 ∧
    diffMult c 8 = pairCount c 8 0 + pairCount c 9 1 ∧
    diffMult c 7 = pairCount c 7 0 + pairCount c 8 1 + pairCount c 9 2 ∧
    diffMult c 6 = pairCount c 6 0 + pairCount c 7 1 + pairCount c 8 2 + pairCount c 9 3 ∧
    diffMult c 5 = pairCount c 5 0 + pairCount c 6 1 + pairCount c 7 2 + pairCount c 8 3 + pairCount c 9 4 ∧
    diffMult c 4 = pairCount c 4 0 + pairCount c 5 1 + pairCount c 6 2 + pairCount c 7 3 + pairCount c 8 4 + pairCount c 9 5 ∧
    diffMult c 3 = pairCount c 3 0 + pairCount c 4 1 + pairCount c 5 2 + pairCount c 6 3 + pairCount c 7 4 + pairCount c 8 5 + pairCount c 9 6 ∧
    diffMult c 2 = pairCount c 2 0 + pairCount c 3 1 + pairCount c 4 2 + pairCount c 5 3 + pairCount c 6 4 + pairCount c 7 5 + pairCount c 8 6 + pairCount c 9 7 ∧
    diffMult c 1 = pairCount c 1 0 + pairCount c 2 1 + pairCount c 3 2 + pairCount c 4 3 + pairCount c 5 4 + pairCount c 6 5 + pairCount c 7 6 + pairCount c 8 7 + pairCount c 9 8 := by
  simp only [diffMult, show ¬ (9 = 0 ∨ 10 ≤ 9) by lia, show ¬ (8 = 0 ∨ 10 ≤ 8) by lia,
    show ¬ (7 = 0 ∨ 10 ≤ 7) by lia, show ¬ (6 = 0 ∨ 10 ≤ 6) by lia,
    show ¬ (5 = 0 ∨ 10 ≤ 5) by lia, show ¬ (4 = 0 ∨ 10 ≤ 4) by lia,
    show ¬ (3 = 0 ∨ 10 ≤ 3) by lia, show ¬ (2 = 0 ∨ 10 ≤ 2) by lia,
    show ¬ (1 = 0 ∨ 10 ≤ 1) by lia, if_false,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private lemma pairCount_add_bot (c : ℕ → ℕ) {u v : ℕ} :
    pairCount c u v + pairCount c u (v + 1) =
      min (TE c u) (BE c (v + 1)) - max (TS c u) (BS c v) := by
  unfold pairCount
  have h1 : BS c v ≤ BE c v := by rw [BE_eq_BS_add]; lia
  have h2 : BE c v ≤ BE c (v + 1) := BE_mono (by lia)
  have h3 : BS c (v + 1) = BE c v := rfl
  rw [h3]
  simpa only [min_comm, max_comm] using
    interval_inter_add (BS c v) (BE c v) (BE c (v + 1)) (TS c u) (TE c u) h1 h2

private lemma minDigit_spec {n : ℕ} {c : ℕ → ℕ} (h : ValidCount n c) (hn : 0 < n) :
    minDigit c < 10 ∧ 0 < c (minDigit c) ∧ (∀ k < minDigit c, c k = 0) := by
  have hsum := h.sum_expand
  unfold minDigit
  by_cases h0 : 0 < c 0; · simp [h0]
  by_cases h1 : 0 < c 1; · simp [h0, h1]; lia
  by_cases h2 : 0 < c 2; · simp [h0, h1, h2]; intro k hk; interval_cases k <;> lia
  by_cases h3 : 0 < c 3; · simp [h0, h1, h2, h3]; intro k hk; interval_cases k <;> lia
  by_cases h4 : 0 < c 4; · simp [h0, h1, h2, h3, h4]; intro k hk; interval_cases k <;> lia
  by_cases h5 : 0 < c 5; · simp [h0, h1, h2, h3, h4, h5]; intro k hk; interval_cases k <;> lia
  by_cases h6 : 0 < c 6; · simp [h0, h1, h2, h3, h4, h5, h6]; intro k hk; interval_cases k <;> lia
  by_cases h7 : 0 < c 7; · simp [h0, h1, h2, h3, h4, h5, h6, h7]; intro k hk; interval_cases k <;> lia
  by_cases h8 : 0 < c 8; · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]; intro k hk; interval_cases k <;> lia
  by_cases h9 : 0 < c 9; · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; intro k hk; interval_cases k <;> lia
  lia

private lemma maxDigit_eq_nine_of_pos {c : ℕ → ℕ} (h9 : 0 < c 9) : maxDigit c = 9 := by
  unfold maxDigit; rw [if_pos h9]

private lemma q_lt_ell_of_s_pos {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (hell : ell cC = ell cD)
    (_hs1 : 1 ≤ minDigit cD) (hs3 : minDigit cD ≤ 3)
    (hMD : maxDiff cD = 9 - minDigit cD)
    (hLC : minDiff cC = minDigit cD + 1)
    (hcC9 : cC 9 = n - 2 * ell cC) :
    n - 2 * ell cC < ell cC := by
  by_contra hge
  set L := ell cC
  have hB4 := hDC.B4_eq
  rw [← hell, hMD] at hB4
  have hBE4 : L ≤ BE cC 4 := by
    have : 9 - minDigit cD ≠ 5 := by lia
    rw [if_neg this] at hB4
    lia
  obtain ⟨t, b, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ := exists_last_pair hCD.validIn hCD.ell_pos
  have ht9 : t = 9 := by
    by_contra hne
    have h1 : TE cC 9 ≤ TS cC t := TS_anti (by lia)
    have h2 : TE cC 9 = cC 9 := by rw [TE_eq_TS_add (by lia), TS_nine, zero_add]
    lia
  have hb4 : b ≤ 4 := by
    by_contra hgt
    have h1 : BE cC 4 ≤ BS cC b := BS_mono (by lia)
    lia
  lia

private lemma stage3_s3 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (_hDC : KapStep n cD cC)
    (hell : ell cC = ell cD)
    (hMC : maxDiff cC = 5) (hLC : minDiff cC = 4)
    (hMD : maxDiff cD = 6) (hLD : minDiff cD = 5)
    (hD0 : cD 0 = 0) (hD1 : cD 1 = 0) (hD2 : cD 2 = 0) (hD3 : cD 3 = 1)
    (hD9 : cD 9 = n - 2 * ell cC) (hm6 : diffMult cD 6 = 1)
    (hqpos : 1 ≤ n - 2 * ell cC)
    (hqlt : n - 2 * ell cC < ell cC) :
    False := by
  have hC6 := hCD.count_eq 6 (by decide)
  have hC7 := hCD.count_eq 7 (by decide)
  have hC8 := hCD.count_eq 8 (by decide)
  have hdC6 : diffMult cC 6 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdC7 : diffMult cC 7 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdC8 : diffMult cC 8 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdC3 : diffMult cC 3 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hdC2 : diffMult cC 2 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hdC1 : diffMult cC 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  rw [hMC, hLC] at hC6 hC7 hC8
  norm_num at hC6 hC7 hC8
  have hD6 : cD 6 = 0 := by lia
  have hD7 : cD 7 = 0 := by lia
  have hD8 : cD 8 = 0 := by lia
  have hdD1 : diffMult cD 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hdD2 : diffMult cD 2 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hdD3 : diffMult cD 3 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hdD4 : diffMult cD 4 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hdD7 : diffMult cD 7 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdD8 : diffMult cD 8 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdD9 : diffMult cD 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have h5exp := (diffMult_expand cD).2.2.2.2.1
  have hp50 : pairCount cD 5 0 = 0 := pairCount_eq_zero_of_right_zero hD0
  have hp61 : pairCount cD 6 1 = 0 := pairCount_eq_zero_of_right_zero hD1
  have hp72 : pairCount cD 7 2 = 0 := pairCount_eq_zero_of_right_zero hD2
  have hp83 : pairCount cD 8 3 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD8
  have hp94 : pairCount cD 9 4 ≤ n - 2 * ell cC - 1 := by
    unfold pairCount
    have hTE9 : TE cD 9 = cD 9 := by rw [TE_eq_TS_add (by lia), TS_nine, zero_add]
    have hBS4 : BS cD 4 = 1 := by have := BS_expand cD; lia
    lia
  have heD := ell_expand cD
  lia

private lemma stage3_s2 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (hell : ell cC = ell cD)
    (hMC : maxDiff cC = 6) (hLC : minDiff cC = 3)
    (hLD : 4 ≤ minDiff cD)
    (hD9 : cD 9 = n - 2 * ell cC)
    (hqlt : n - 2 * ell cC < ell cC) :
    False := by
  have hC8 := hCD.count_eq 8 (by decide)
  have hC4 := hCD.count_eq 4 (by decide)
  have hC5 := hCD.count_eq 5 (by decide)
  have hdC8 : diffMult cC 8 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdC1 : diffMult cC 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  rw [hMC, hLC] at hC8 hC4 hC5
  norm_num at hC8 hC4 hC5
  have hD8 : cD 8 = 0 := by lia
  have hD4pos : 0 < cD 4 := by lia
  have hB4 := hCD.B4_eq
  rw [hMC, hLC] at hB4
  norm_num at hB4
  have hBE4 : BE cD 4 = ell cC := by lia
  obtain ⟨t, b, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ := exists_last_pair hDC.validIn hDC.ell_pos
  have hb4 : b = 4 := by
    have hBS4 : BS cD 4 = ell cC - cD 4 := by rw [BE_eq_BS_add] at hBE4; lia
    by_cases hlt : b < 4
    · have : BE cD b ≤ BS cD 4 := BS_mono (by lia)
      lia
    · by_cases hgt : 4 < b
      · have : BE cD 4 ≤ BS cD b := BS_mono (by lia)
        lia
      · lia
  have ht9 : t = 9 := by
    have htge : 8 ≤ t := by lia
    by_cases ht8 : t = 8
    · subst ht8
      have := TE_eq_TS_add (c := cD) (by decide : 8 < 10)
      lia
    · lia
  have hTE9 : TE cD 9 = cD 9 := TE_nine_eq cD
  rw [ht9] at hTEt
  lia

private lemma stage3_s1_21a {L q : ℕ} {cC cD : ℕ → ℕ}
    (hqpos : 1 ≤ q)
    (hD0 : cD 0 = 0) (hD1 : cD 1 = 1) (hD3 : cD 3 = 1) (hD4 : cD 4 = q)
    (hD5 : cD 5 = q) (hD6 : cD 6 = 0) (hD7 : cD 7 = cD 2 + 2) (hD8 : cD 8 = 0) (hD9 : cD 9 = q)
    (_hL_D : 1 + cD 2 + cD 3 + cD 4 = L)
    (hC0 : cC 0 = 0) (hC1 : cC 1 = 0) (hC4 : cC 4 = q) (_hC5 : cC 5 = q)
    (hC8 : cC 8 = 1) (hC9 : cC 9 = q)
    (hCD4 : cD 4 = diffMult cC 4 + diffMult cC 5)
    (hDC2 : cC 2 = diffMult cD 7 + 2)
    (hDC3 : cC 3 + 1 = diffMult cD 3 + diffMult cD 6)
    (hDC4 : cC 4 = diffMult cD 4 + diffMult cD 5)
    (hDC6 : cC 6 = diffMult cD 6 + diffMult cD 3)
    (hDC7 : cC 7 = diffMult cD 7) :
    False := by
  have hb2_eq : cD 2 = 2 * q - 2 := by
    clear _hL_D hC0 hC1 _hC5 hC8 hC9 hCD4 hDC2 hDC3 hDC6 hDC7
    have h4D := (diffMult_expand cD).2.2.2.2.2.1
    have h5D := (diffMult_expand cD).2.2.2.2.1
    have hp40 : pairCount cD 4 0 = 0 := pairCount_eq_zero_of_right_zero hD0
    have hp51 : pairCount cD 5 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_5, hD0, hD1, hD6, hD7, hD8, hD9]; lia
    have hp62 : pairCount cD 6 2 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD6
    have hp84 : pairCount cD 8 4 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD8
    have hp95 : pairCount cD 9 5 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_5, hD0, hD1, hD3, hD4, hD9]; lia
    have hp50 : pairCount cD 5 0 = 0 := pairCount_eq_zero_of_right_zero hD0
    have hp61 : pairCount cD 6 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD6
    have hp83 : pairCount cD 8 3 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD8
    have hp73 : pairCount cD 7 3 = (2 + cD 2) - max q (1 + cD 2) := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hD0, hD1, hD3, hD7, hD8, hD9]; lia
    have hp72 : pairCount cD 7 2 = (1 + cD 2) - q := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_2, hD0, hD1, hD7, hD8, hD9]; lia
    have hp94 : pairCount cD 9 4 = q - (2 + cD 2) := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_4, hD0, hD1, hD3, hD4, hD9]; lia
    rw [h4D, h5D, hp40, hp51, hp62, hp84, hp95, hp50, hp61, hp83, hp73, hp72, hp94] at hDC4
    clear h4D h5D hp40 hp51 hp62 hp84 hp95 hp50 hp61 hp83 hp73 hp72 hp94 hD0 hD1 hD3 hD4 hD5 hD6 hD7 hD8 hD9
    lia
  have hC_vals : cC 7 = q - 1 ∧ cC 2 = q + 1 ∧ cC 6 = q ∧ cC 3 = q - 1 := by
    clear _hL_D hC0 hC1 hC4 _hC5 hC8 hC9 hCD4 hDC4
    have h3D := (diffMult_expand cD).2.2.2.2.2.2.1
    have h6D := (diffMult_expand cD).2.2.2.1
    have h7D := (diffMult_expand cD).2.2.1
    have hp30 : pairCount cD 3 0 = 0 := pairCount_eq_zero_of_right_zero hD0
    have hp41 : pairCount cD 4 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_4, hD0, hD1, hD5, hD6, hD7, hD8, hD9]; lia
    have hp52 : pairCount cD 5 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_5, hD0, hD1, hD6, hD7, hD8, hD9]; lia
    have hp63 : pairCount cD 6 3 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD6
    have hp85 : pairCount cD 8 5 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD8
    have hp96 : pairCount cD 9 6 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_6, hD0, hD1, hD3, hD4, hD5, hD9]; lia
    have hp74 : pairCount cD 7 4 = q := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_4, hD0, hD1, hD3, hD4, hD7, hD8, hD9]; lia
    have hp60 : pairCount cD 6 0 = 0 := pairCount_eq_zero_of_right_zero hD0
    have hp71 : pairCount cD 7 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_7, hD0, hD1, hD8, hD9]; lia
    have hp82 : pairCount cD 8 2 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD8
    have hp93 : pairCount cD 9 3 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_3, hD0, hD1, hD9]; lia
    have hp70 : pairCount cD 7 0 = 0 := pairCount_eq_zero_of_right_zero hD0
    have hp81 : pairCount cD 8 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD8
    have hp92 : pairCount cD 9 2 = q - 1 := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_2, hD0, hD1, hD9]; lia
    rw [h3D, hp30, hp41, hp52, hp63, hp74, hp85, hp96] at hDC3 hDC6
    rw [h6D, hp60, hp71, hp82, hp93] at hDC3 hDC6
    rw [h7D, hp70, hp81, hp92] at hDC2 hDC7
    clear h3D h6D h7D hp30 hp41 hp52 hp63 hp74 hp85 hp96 hp60 hp71 hp82 hp93 hp70 hp81 hp92
      hD0 hD1 hD3 hD4 hD5 hD6 hD7 hD8 hD9 hb2_eq
    exact ⟨by lia, by lia, by lia, by lia⟩
  rcases hC_vals with ⟨hC7_eq, hC2_eq, hC6_eq, hC3_eq⟩
  clear hD0 hD1 hD3 hD5 hD6 hD7 hD8 hD9 _hL_D hDC2 hDC3 hDC4 hDC6 hDC7 hb2_eq
  have h4C := (diffMult_expand cC).2.2.2.2.2.1
  have h5C := (diffMult_expand cC).2.2.2.2.1
  have hc40 : pairCount cC 4 0 = 0 := pairCount_eq_zero_of_right_zero hC0
  have hc51 : pairCount cC 5 1 = 0 := pairCount_eq_zero_of_right_zero hC1
  have hc62 : pairCount cC 6 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_6, hC0, hC1, hC2_eq, hC7_eq, hC8, hC9]; lia
  have hc73 : pairCount cC 7 3 = q - 1 := by
    rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hC0, hC1, hC2_eq, hC3_eq, hC7_eq, hC8, hC9]; lia
  have hc84 : pairCount cC 8 4 = 0 := by
    apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_8, BS_4, hC0, hC1, hC2_eq, hC3_eq, hC8, hC9]; lia
  have hc95 : pairCount cC 9 5 = 0 := by
    apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_5, hC0, hC1, hC2_eq, hC3_eq, hC4, hC9]; lia
  have hc50 : pairCount cC 5 0 = 0 := pairCount_eq_zero_of_right_zero hC0
  have hc61 : pairCount cC 6 1 = 0 := pairCount_eq_zero_of_right_zero hC1
  have hc72 : pairCount cC 7 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_7, hC0, hC1, hC2_eq, hC8, hC9]; lia
  have hc83 : pairCount cC 8 3 = 0 := by
    apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_8, BS_3, hC0, hC1, hC2_eq, hC8, hC9]; lia
  have hc94 : pairCount cC 9 4 = 0 := by
    apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_4, hC0, hC1, hC2_eq, hC3_eq, hC9]; lia
  rw [h4C, h5C, hc40, hc51, hc62, hc73, hc84, hc95, hc50, hc61, hc72, hc83, hc94, hD4] at hCD4
  lia

private lemma stage3_s1_21b {L q : ℕ} {cC cD : ℕ → ℕ}
    (hqpos : 1 ≤ q)
    (hD0 : cD 0 = 0) (hD1 : cD 1 = 1) (hb3_ge : q + 2 ≤ cD 3)
    (hb4_0 : cD 4 = 0) (_hD5 : cD 5 = 0) (hD6 : cD 3 = cD 6 + 1)
    (hD7 : cD 7 = cD 2 + 2) (hD8 : cD 8 = 0) (hD9 : cD 9 = q)
    (hL_D : 1 + cD 2 + cD 3 + cD 4 = L)
    (hC0 : cC 0 = 0) (hC1 : cC 1 = 0) (hC2 : cC 2 = q + 1)
    (hC4 : cC 4 = q) (hC5 : cC 5 = q) (hC6 : cC 6 = cC 3 + 1)
    (hC7 : cC 7 = q - 1) (hC8 : cC 8 = 1) (hC9 : cC 9 = q)
    (hBC4 : BE cC 4 = L)
    (hCD3 : cD 3 = diffMult cC 3 + diffMult cC 6 + 1)
    (hCD7 : cD 7 = diffMult cC 7 + diffMult cC 2)
    (hDC4 : cC 4 = diffMult cD 4 + diffMult cD 5)
    (hpC73 : pairCount cC 7 3 = 0) :
    False := by
  by_cases hq2 : 2 ≤ q
  · clear hD0 hD1 hb4_0 _hD5 hD6 hD7 hD8 hD9 hL_D hCD7 hDC4
    have ha3_0 : cC 3 = 0 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hC0, hC1, hC2, hC7, hC8, hC9] at hpC73
      lia
    have hL_C : L = 2 * q + 1 := by
      have := (BE_expand cC).2.2.2.2.1; lia
    have h3C := (diffMult_expand cC).2.2.2.2.2.2.1
    have h6C := (diffMult_expand cC).2.2.2.1
    have hc30 : pairCount cC 3 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc41 : pairCount cC 4 1 = 0 := pairCount_eq_zero_of_right_zero hC1
    have hc52 : pairCount cC 5 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_5, hC0, hC1, hC2, hC6, hC7, hC8, hC9, ha3_0]; lia
    have hc63 : pairCount cC 6 3 = 0 := pairCount_eq_zero_of_right_zero ha3_0
    have hc74 : pairCount cC 7 4 = q - 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_4, hC0, hC1, hC2, ha3_0, hC4, hC7, hC8, hC9]; lia
    have hc85 : pairCount cC 8 5 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_8, BS_5, hC0, hC1, hC2, ha3_0, hC4, hC8, hC9]; lia
    have hc96 : pairCount cC 9 6 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_6, hC0, hC1, hC2, ha3_0, hC4, hC5, hC9]; lia
    have hc60 : pairCount cC 6 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc71 : pairCount cC 7 1 = 0 := pairCount_eq_zero_of_right_zero hC1
    have hc82 : pairCount cC 8 2 = 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_2, hC0, hC1, hC2, hC8, hC9]; lia
    have hc93 : pairCount cC 9 3 = 0 := pairCount_eq_zero_of_right_zero ha3_0
    rw [h3C, h6C, hc30, hc41, hc52, hc63, hc74, hc85, hc96, hc60, hc71, hc82, hc93] at hCD3
    lia
  · have hq1 : q = 1 := by lia
    have hL_C : L = 3 + cC 3 := by
      have := (BE_expand cC).2.2.2.2.1; lia
    have hb2_0 : cD 2 = 0 := by
      clear hD0 hD1 hb3_ge hb4_0 _hD5 hD6 hD8 hD9 hL_D hCD3 hDC4 hpC73 hBC4 hL_C
      have h7C := (diffMult_expand cC).2.2.1
      have h2C := (diffMult_expand cC).2.2.2.2.2.2.2.1
      have hc70 : pairCount cC 7 0 = 0 := pairCount_eq_zero_of_right_zero hC0
      have hc81 : pairCount cC 8 1 = 0 := pairCount_eq_zero_of_right_zero hC1
      have hc92 : pairCount cC 9 2 = 1 := by
        rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_2, hC0, hC1, hC2, hC9, hq1]; lia
      have hc20 : pairCount cC 2 0 = 0 := pairCount_eq_zero_of_right_zero hC0
      have hc31 : pairCount cC 3 1 = 0 := pairCount_eq_zero_of_right_zero hC1
      have hc42 : pairCount cC 4 2 = 0 := by
        apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_4, hC0, hC1, hC2, hC5, hC6, hC7, hC8, hC9, hq1]; lia
      have hc53 : pairCount cC 5 3 = 0 := by
        apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_3, TS_5, hC0, hC1, hC2, hC6, hC7, hC8, hC9, hq1]; lia
      have hc64 : pairCount cC 6 4 = 1 := by
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_6, BS_4, hC0, hC1, hC2, hC4, hC6, hC7, hC8, hC9, hq1]; lia
      have hc75 : pairCount cC 7 5 = 0 := pairCount_eq_zero_of_left_zero (by lia) (by lia)
      have hc86 : pairCount cC 8 6 = 0 := by
        apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_8, BS_6, hC0, hC1, hC2, hC4, hC5, hC8, hC9, hq1]; lia
      have hc97 : pairCount cC 9 7 = 0 := by
        apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_7, hC0, hC1, hC2, hC4, hC5, hC6, hC9, hq1]; lia
      rw [h7C, h2C, hc70, hc81, hc92, hc20, hc31, hc42, hc53, hc64, hc75, hc86, hc97] at hCD7
      lia
    have hpD73 : pairCount cD 7 3 = 2 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hD0, hD1, hb2_0, hD7, hD8, hD9, hq1]; lia
    have hle : pairCount cD 7 3 ≤ diffMult cD 4 := pairCount_le_diffMult (by lia) (by lia)
    lia

private lemma stage3_s1 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (hMC : maxDiff cC = 7) (hLC : minDiff cC = 2)
    (hMD : maxDiff cD = 8) (hLDlo : 3 ≤ minDiff cD) (hLDhi : minDiff cD ≤ 7)
    (hD0 : cD 0 = 0) (hD1 : cD 1 = 1) (hC0 : cC 0 = 0) (hC1 : cC 1 = 0)
    (hD9 : cD 9 = n - 2 * ell cC) (hC9 : cC 9 = n - 2 * ell cC)
    (hm8D : diffMult cD 8 = 1) (hqpos : 1 ≤ n - 2 * ell cC)
    (hqlt : n - 2 * ell cC < ell cC) :
    False := by
  set L := ell cC
  set q := n - 2 * L
  have h2L : 2 * L ≤ n := two_mul_ell_le hCD.validIn
  have hn_eq : n = 2 * L + q := by lia
  -- Extract cD counts from hCD.count_eq
  have hdC8 : diffMult cC 8 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdC1 : diffMult cC 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hCD2 := hCD.count_eq 2 (by decide)
  have hCD3 := hCD.count_eq 3 (by decide)
  have hCD4 := hCD.count_eq 4 (by decide)
  have hCD5 := hCD.count_eq 5 (by decide)
  have hCD6 := hCD.count_eq 6 (by decide)
  have hCD7 := hCD.count_eq 7 (by decide)
  have hCD8 := hCD.count_eq 8 (by decide)
  rw [hMC, hLC] at hCD2 hCD3 hCD4 hCD5 hCD6 hCD7 hCD8
  norm_num at hCD2 hCD3 hCD4 hCD5 hCD6 hCD7 hCD8
  have hD8 : cD 8 = 0 := by lia
  have hD7 : cD 7 = cD 2 + 2 := by lia
  have hD3 : cD 3 = cD 6 + 1 := by lia
  have hD5 : cD 5 = cD 4 := by lia
  clear hCD2 hCD5 hCD6 hCD8
  have hBD4 : BE cD 4 = L := by have := hCD.B4_eq; rw [hMC, hLC] at this; norm_num at this; lia
  have hTD5 : TE cD 5 = L + q := by have := hCD.T4_eq; rw [hMC, hLC] at this; norm_num at this; lia
  have hL_D : 1 + cD 2 + cD 3 + cD 4 = L := by
    have := (BE_expand cD).2.2.2.2.1; lia
  -- Step 1: Kill minDiff cD ∈ {5, 6, 7}
  have hLD4 : minDiff cD ≤ 4 := by
    by_contra hgt
    obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
      exists_last_pair hDC.validIn hDC.ell_pos
    have hbD : bD = 3 ∨ bD = 4 := by
      by_cases h4pos : 0 < cD 4
      · right
        have hBS4 : BS cD 4 = L - cD 4 := by rw [BE_eq_BS_add] at hBD4; lia
        by_cases hlt : bD < 4
        · have : BE cD bD ≤ BS cD 4 := BS_mono (by lia); lia
        · by_cases hgt' : 4 < bD
          · have : BE cD 4 ≤ BS cD bD := BS_mono (by lia); lia
          · lia
      · left
        have hBE3 : BE cD 3 = L := by rw [BE_eq_BS_add, BS_succ_eq_BE] at hBD4; lia
        have hBS3 : BS cD 3 = L - cD 3 := by rw [BE_eq_BS_add] at hBE3; lia
        by_cases hlt : bD < 3
        · have : BE cD bD ≤ BS cD 3 := BS_mono (by lia); lia
        · by_cases hgt' : 3 < bD
          · have : BE cD 3 ≤ BS cD bD := BS_mono (by lia); lia
          · lia
    have ht9 : tD = 9 := by
      have htge : 8 ≤ tD := by lia
      by_cases ht8 : tD = 8
      · subst ht8; have := TE_eq_TS_add (c := cD) (by decide : 8 < 10); lia
      · lia
    have hTE9 : TE cD 9 = q := by rw [TE_nine_eq, hD9]
    rw [ht9] at hTEt
    lia
  -- Now minDiff cD = 3 or 4
  have hBC4 : BE cC 4 = L := by
    have := hDC.B4_eq; rw [← hell, hMD, if_neg (by lia), if_neg (by lia)] at this; lia
  have hTC5 : TE cC 5 = L + q := by
    have := hDC.T4_eq; rw [← hell, hMD, if_neg (by lia), if_neg (by lia)] at this; lia
  have hdD9 : diffMult cD 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdD1 : diffMult cD 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hdD2 : diffMult cD 2 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hC8 : cC 8 = 1 := by
    have hDC8 := hDC.count_eq 8 (by decide)
    rw [hMD] at hDC8; norm_num at hDC8
    rw [if_neg (by lia : 8 ≠ minDiff cD), if_neg (by lia : 8 ≠ minDiff cD - 1)] at hDC8
    lia
  -- Edge-case note 1: prove cC 4 ≥ 1 and cC 5 = q
  have hC5_bounds : cC 4 ≤ cC 5 ∧ cC 5 ≤ cC 4 + 1 := by
    have hDC4 := hDC.count_eq 4 (by decide)
    have hDC5 := hDC.count_eq 5 (by decide)
    rw [hMD] at hDC4 hDC5; norm_num at hDC4 hDC5
    rw [if_neg (by lia : 5 ≠ minDiff cD), if_neg (by lia : 5 ≠ minDiff cD - 1)] at hDC5
    rw [if_neg (by lia : 4 ≠ minDiff cD - 1)] at hDC4
    have hite4 : (if 4 = minDiff cD then 1 else 0) ≤ 1 := by split_ifs <;> lia
    exact ⟨by lia, by lia⟩
  have hC4pos : 0 < cC 4 := by
    by_contra h0
    obtain ⟨tC, bC, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
      exists_last_pair hCD.validIn hCD.ell_pos
    have hBE3 : BE cC 3 = L := by rw [BE_eq_BS_add, BS_succ_eq_BE] at hBC4; lia
    have hb3 : bC ≤ 3 := by
      by_contra hgt; have : BE cC 3 ≤ BS cC bC := BS_mono (by lia); lia
    have hTE6 : L ≤ TE cC 6 := by
      have := TE_five_eq cC; lia
    have ht6 : 6 ≤ tC := by
      by_contra hlt; have : TE cC 6 ≤ TS cC tC := TS_anti (by lia); lia
    lia
  have hC5_eq_q : cC 5 = q := by
    obtain ⟨tC, bC, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
      exists_last_pair hCD.validIn hCD.ell_pos
    have hb4 : bC = 4 := by
      have hBS4 : BS cC 4 = L - cC 4 := by rw [BE_eq_BS_add] at hBC4; lia
      by_cases hlt : bC < 4
      · have : BE cC bC ≤ BS cC 4 := BS_mono (by lia); lia
      · by_cases hgt : 4 < bC
        · have : BE cC 4 ≤ BS cC bC := BS_mono (by lia); lia
        · lia
    have ht6 : tC = 6 := by lia
    rw [ht6] at hTEt
    have hC5_le_q : cC 5 ≤ q := by
      have := TE_five_eq cC; lia
    obtain ⟨mC, hm10, hTSm, hBSm⟩ := exists_midDigit hCD.validIn (by lia)
    have hm5 : mC = 5 := by
      have hBS6 : BS cC 6 = L + cC 5 := by
        rw [BS_succ_eq_BE, BE_eq_BS_add, BS_succ_eq_BE]; lia
      have hTS4 : TS cC 4 = L + q := hTC5
      have hm_le5 : mC ≤ 5 := by
        by_contra hgt; have : BS cC 6 ≤ BS cC mC := BS_mono (by lia)
        have hC5pos : 0 < cC 5 := by lia
        lia
      have hm_ge5 : 5 ≤ mC := by
        by_contra hlt; have : TS cC 4 ≤ TS cC mC := TS_anti (by lia); lia
      lia
    rw [hm5] at hTSm
    have := TE_eq_TS_add (c := cC) (by decide : 5 < 10)
    lia
  -- Split on b4 > 0 vs b4 = 0
  by_cases hb4pos : 0 < cD 4
  · -- Subcase 2.1a: b4 ≥ 1 forces b4 = q, b3 = 1, minDiff cD = 3
    obtain ⟨mD, hm10, hTSm, hBSm⟩ := exists_midDigit hDC.validIn (by lia)
    have hmD5 : mD = 5 := by
      have hBS6 : BS cD 6 = L + cD 4 := by
        rw [BS_succ_eq_BE, BE_eq_BS_add, BS_succ_eq_BE]; lia
      have hTS4 : TS cD 4 = L + q := hTD5
      have hm_le5 : mD ≤ 5 := by
        by_contra hgt; have : BS cD 6 ≤ BS cD mD := BS_mono (by lia); lia
      have hm_ge5 : 5 ≤ mD := by
        by_contra hlt; have : TS cD 4 ≤ TS cD mD := TS_anti (by lia); lia
      lia
    rw [hmD5] at hTSm
    have hq_le_b4 : q ≤ cD 4 := by
      have := TE_eq_TS_add (c := cD) (by decide : 5 < 10); lia
    obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
      exists_last_pair hDC.validIn hDC.ell_pos
    have hbD4 : bD = 4 := by
      have hBS4 : BS cD 4 = L - cD 4 := by rw [BE_eq_BS_add] at hBD4; lia
      by_cases hlt : bD < 4
      · have : BE cD bD ≤ BS cD 4 := BS_mono (by lia); lia
      · by_cases hgt : 4 < bD
        · have : BE cD 4 ≤ BS cD bD := BS_mono (by lia); lia
        · lia
    have htDge7 : 7 ≤ tD := by lia
    have hTE7 : TE cD 7 = L + q - cD 4 - cD 6 := by
      have h5 := TE_five_eq cD
      have h6 := TE_six_eq cD
      lia
    have hTEt_le : TE cD tD ≤ TE cD 7 := TE_anti htDge7
    have hb4_eq : cD 4 = q := by lia
    have hD6_0 : cD 6 = 0 := by lia
    have hD3_1 : cD 3 = 1 := by lia
    have hTS7 : TS cD 7 = q := by rw [TS_7]; lia
    have htD7 : tD = 7 := by
      by_contra hne
      have : TE cD tD ≤ TS cD 7 := TE_anti (by lia)
      lia
    have hLD3 : minDiff cD = 3 := by lia
    have hDC2 := hDC.count_eq 2 (by decide)
    have hDC3 := hDC.count_eq 3 (by decide)
    have hDC4 := hDC.count_eq 4 (by decide)
    have hDC5 := hDC.count_eq 5 (by decide)
    have hDC6 := hDC.count_eq 6 (by decide)
    have hDC7 := hDC.count_eq 7 (by decide)
    rw [hMD, hLD3] at hDC2 hDC3 hDC4 hDC5 hDC6 hDC7
    norm_num at hDC2 hDC3 hDC4 hDC5 hDC6 hDC7
    have hC4_q : cC 4 = q := by lia
    exact stage3_s1_21a hqpos hD0 hD1 hD3_1 hb4_eq (by lia) hD6_0 hD7 hD8 hD9 hL_D
      hC0 hC1 hC4_q hC5_eq_q hC8 hC9 (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
  · -- Subcases 2.1b & 2.1c: b4 = 0
    have hb4_0 : cD 4 = 0 := by lia
    have hdC4 : diffMult cC 4 = 0 := by lia
    have hdC5 : diffMult cC 5 = 0 := by lia
    have hpC83 : pairCount cC 8 3 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC5
    have hpC84 : pairCount cC 8 4 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC4
    have hpC72 : pairCount cC 7 2 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC5
    have hpC73 : pairCount cC 7 3 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC4
    -- Force cC 2 = q + 1
    have hTS8C : TS cC 8 = q := by rw [TS_8, hC9]
    have hTE8C : TE cC 8 = q + 1 := by rw [TE_eq_TS_add (by lia), hTS8C, hC8]
    have hBS3C : BS cC 3 = cC 2 := by rw [BS_3, hC0, hC1]; lia
    have hBE3C : BE cC 3 = cC 2 + cC 3 := by rw [BE_eq_BS_add, hBS3C]
    have hBS4C : BS cC 4 = cC 2 + cC 3 := hBE3C
    have hTS7C : TS cC 7 = q + 1 := by rw [TS_7, hC8, hC9]; lia
    have hTE7C : TE cC 7 = q + 1 + cC 7 := by rw [TE_eq_TS_add (by lia), hTS7C]
    have hBS2C : BS cC 2 = 0 := by rw [BS_2, hC0, hC1]
    have hBE2C : BE cC 2 = cC 2 := by rw [BE_eq_BS_add, hBS2C, zero_add]
    have ha2_ge : q + 1 ≤ cC 2 := by
      rw [pairCount, hTE8C, hBE3C, hTS8C, hBS3C] at hpC83
      rw [pairCount, hTE8C, hBC4, hTS8C, hBS4C] at hpC84
      clear hCD hDC h2 hell hMC hLC hMD hLDlo hLDhi hD0 hD1 hC0 hC1 hD9 hC9 hm8D h2L hn_eq
        hdC8 hdC1 hCD3 hCD4 hCD7 hD8 hD7 hD3 hD5 hBD4 hTD5 hL_D hLD4 hBC4 hTC5 hdD9 hdD1 hdD2
        hC8 hC5_bounds hC4pos hC5_eq_q hb4pos hb4_0 hdC4 hdC5 hpC72 hpC73
        hTS8C hTE8C hBS3C hBE3C hBS4C hTS7C hTE7C hBS2C hBE2C
      lia
    have hC7_ge : cC 2 - 2 ≤ cC 7 := by
      have hDC2 := hDC.count_eq 2 (by decide)
      have hDC7 := hDC.count_eq 7 (by decide)
      rw [hMD] at hDC2 hDC7; norm_num at hDC2 hDC7
      rw [if_neg (by lia : 7 ≠ minDiff cD), if_neg (by lia : 7 ≠ minDiff cD - 1)] at hDC7
      rw [if_neg (by lia : 2 ≠ minDiff cD)] at hDC2
      have hite2 : (if 2 = minDiff cD - 1 then 1 else 0) ≤ 1 := by split_ifs <;> lia
      lia
    have ha2_eq : cC 2 = q + 1 := by
      rw [pairCount, hTE7C, hBE2C, hTS7C, hBS2C] at hpC72
      clear hCD hDC h2 hell hMC hLC hMD hLDlo hLDhi hD0 hD1 hC0 hC1 hD9 hC9 hm8D h2L hn_eq
        hdC8 hdC1 hCD3 hCD4 hCD7 hD8 hD7 hD3 hD5 hBD4 hTD5 hL_D hLD4 hBC4 hTC5 hdD9 hdD1 hdD2
        hC8 hC5_bounds hC4pos hC5_eq_q hb4pos hb4_0 hdC4 hdC5 hpC83 hpC84 hpC73
        hTS8C hTE8C hBS3C hBE3C hBS4C hTS7C hTE7C hBS2C hBE2C
      lia
    -- Check minDiff cD = 4 (2.1c) vs minDiff cD = 3 (2.1b)
    by_cases hLD4' : minDiff cD = 4
    · -- Subcase 2.1c: minDiff cD = 4
      have hDC2 := hDC.count_eq 2 (by decide)
      have hDC3 := hDC.count_eq 3 (by decide)
      have hDC4 := hDC.count_eq 4 (by decide)
      have hDC5 := hDC.count_eq 5 (by decide)
      have hDC6 := hDC.count_eq 6 (by decide)
      have hDC7 := hDC.count_eq 7 (by decide)
      rw [hMD, hLD4'] at hDC2 hDC3 hDC4 hDC5 hDC6 hDC7
      norm_num at hDC2 hDC3 hDC4 hDC5 hDC6 hDC7
      have hC7_q : cC 7 = q := by lia
      have hq_ge2 : 2 ≤ q := by lia
      -- Need cC 3 ≥ 2 from cC 6 ≥ 1
      obtain ⟨tC, bC, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
        exists_last_pair hCD.validIn hCD.ell_pos
      clear hCD hDC h2 hell hMC hMD hLDlo hLDhi hD0 hD1 hD9 hm8D h2L hn_eq hdC8 hdC1
        hCD3 hCD4 hCD7 hD8 hD7 hD3 hD5 hBD4 hTD5 hL_D hLD4 hdD9 hdD1 hdD2
        hC5_bounds hb4pos hb4_0 hdC4 hdC5 hpC83 hpC84 hpC72 hTS8C hTE8C hBS4C hBS2C hBE2C
        ha2_ge hC7_ge hDC2 hDC4 hDC5 hDC7
      have hbC4 : bC = 4 := by
        have hBS4 : BS cC 4 = L - cC 4 := by rw [BE_eq_BS_add] at hBC4; lia
        by_cases hlt : bC < 4
        · have : BE cC bC ≤ BS cC 4 := BS_mono (by lia); lia
        · by_cases hgt : 4 < bC
          · have : BE cC 4 ≤ BS cC bC := BS_mono (by lia); lia
          · lia
      have hC6pos : 0 < cC 6 := by
        have ht6 : tC = 6 := by lia
        rw [ht6] at hTSt hTEt
        have := TE_eq_TS_add (c := cC) (by decide : 6 < 10)
        lia
      have ha3_ge2 : 2 ≤ cC 3 := by lia
      rw [pairCount, hTE7C, hBE3C, hTS7C, hBS3C] at hpC73
      lia
    · -- Subcase 2.1b: minDiff cD = 3
      have hLD3 : minDiff cD = 3 := by lia
      clear hCD h2 hMC hLC hLDlo hLDhi hm8D h2L hn_eq hdC8 hdC1 hCD4 hTC5 hC5_bounds hC4pos
        hb4pos hdC4 hdC5 hpC83 hpC84 hpC72 hTS8C hTE8C hBS3C hBE3C hBS4C hTS7C hTE7C hBS2C hBE2C
        ha2_ge hC7_ge hLD4 hLD4'
      have hDC2 := hDC.count_eq 2 (by decide)
      have hDC3 := hDC.count_eq 3 (by decide)
      have hDC4 := hDC.count_eq 4 (by decide)
      have hDC5 := hDC.count_eq 5 (by decide)
      have hDC6 := hDC.count_eq 6 (by decide)
      have hDC7 := hDC.count_eq 7 (by decide)
      rw [hMD, hLD3] at hDC2 hDC3 hDC4 hDC5 hDC6 hDC7
      simp only [Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, add_zero] at hDC2 hDC3 hDC4 hDC5 hDC6 hDC7
      have hC7_eq : cC 7 = q - 1 := by lia
      have hC4_eq : cC 4 = q := by lia
      have hC6_eq : cC 6 = cC 3 + 1 := by lia
      clear hDC2 hDC3 hDC5 hDC6 hDC7
      -- Force b3 ≥ q + 2 from last pair of D
      obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
        exists_last_pair hDC.validIn hDC.ell_pos
      have hb3_ge : q + 2 ≤ cD 3 := by
        clear hDC hMD hC0 hC1 hC9 hCD3 hCD7 hL_D hBC4 hdD9 hdD1 hdD2 hC8 hC5_eq_q hpC73 ha2_eq
          hDC4 hC7_eq hC4_eq hC6_eq
        have hbD3 : bD = 3 := by
          have hBE3 : BE cD 3 = L := by rw [BE_four_eq] at hBD4; lia
          have hBS3 : BS cD 3 = L - cD 3 := by rw [BE_eq_BS_add] at hBE3; lia
          by_cases hlt : bD < 3
          · have : BE cD bD ≤ BS cD 3 := BS_mono (by lia); lia
          · by_cases hgt : 3 < bD
            · have : BE cD 3 ≤ BS cD bD := BS_mono (by lia); lia
            · lia
        have htD6 : tD = 6 := by lia
        rw [htD6] at hTSt
        have h5 := TE_five_eq cD
        have h6 := TE_eq_TS_add (c := cD) (by decide : 6 < 10)
        lia
      exact stage3_s1_21b hqpos hD0 hD1 hb3_ge hb4_0 (by lia) hD3 hD7 hD8 hD9 hL_D
        hC0 hC1 ha2_eq hC4_eq hC5_eq_q hC6_eq hC7_eq hC8 hC9 hBC4
        (by lia) (by lia) (by lia) hpC73

private lemma stage3_s0_le4 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (_hMC : maxDiff cC = 8) (hLC : minDiff cC = 1)
    (hMD : maxDiff cD = 9) (hLDlo : 2 ≤ minDiff cD) (_hLDhi : minDiff cD ≤ 8)
    (hD0 : cD 0 = 1) (hC0 : cC 0 = 0)
    (hD9 : cD 9 = n - 2 * ell cC) (hC9 : cC 9 = n - 2 * ell cC + 1)
    (_hm9D : diffMult cD 9 = 1) (hqpos : 1 ≤ n - 2 * ell cC)
    (hD8 : cD 8 = cD 1 + 2) (hD2pos : 1 ≤ cD 2)
    (hD7 : cD 7 = cD 2 - 1) (hD6 : cD 6 = cD 3) (hD5 : cD 5 = cD 4)
    (hBD4 : BE cD 4 = ell cC) (_hTD5 : TE cD 5 = ell cC + (n - 2 * ell cC))
    (hL_D : 1 + cD 1 + cD 2 + cD 3 + cD 4 = ell cC)
    (hCD3 : cD 3 = diffMult cC 3 + diffMult cC 6)
    (hCD4 : cD 4 = diffMult cC 4 + diffMult cC 5) :
    minDiff cD ≤ 4 := by
  set L := ell cC
  set q := n - 2 * L
  have h2L : 2 * L ≤ n := two_mul_ell_le hCD.validIn
  -- Step 1: Kill minDiff cD ∈ {6, 7, 8} uniformly!
  have hLD5 : minDiff cD ≤ 5 := by
    by_contra hgt
    have hdD4 : diffMult cD 4 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hdD5 : diffMult cD 5 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hC4_0 : cC 4 = 0 := by
      have hDC4 := hDC.count_eq 4 (by decide)
      rw [hMD] at hDC4; norm_num at hDC4
      rw [if_neg (by lia : 4 ≠ minDiff cD), if_neg (by lia : 4 ≠ minDiff cD - 1)] at hDC4
      lia
    have hC5_le1 : cC 5 ≤ 1 := by
      have hDC5 := hDC.count_eq 5 (by decide)
      rw [hMD] at hDC5; norm_num at hDC5
      rw [if_neg (by lia : 5 ≠ minDiff cD)] at hDC5
      have hite5 : (if 5 = minDiff cD - 1 then 1 else 0) ≤ 1 := by split_ifs <;> lia
      lia
    have hBC4 : BE cC 4 = L := by
      have := hDC.B4_eq; rw [← hell, hMD, if_neg (by lia), if_neg (by lia)] at this; lia
    have hTC5 : TE cC 5 = L + q := by
      have := hDC.T4_eq; rw [← hell, hMD, if_neg (by lia), if_neg (by lia)] at this; lia
    obtain ⟨tC, bC, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
      exists_last_pair hCD.validIn hCD.ell_pos
    have hBE3 : BE cC 3 = L := by rw [BE_eq_BS_add, BS_succ_eq_BE] at hBC4; lia
    have hb3 : bC ≤ 3 := by
      by_contra hgt'; have : BE cC 3 ≤ BS cC bC := BS_mono (by lia); lia
    have hTE6 : L ≤ TE cC 6 := by
      have := TE_five_eq cC; lia
    have ht6 : 6 ≤ tC := by
      by_contra hlt'; have : TE cC 6 ≤ TS cC tC := TS_anti (by lia); lia
    lia
  -- Step 2: Kill minDiff cD = 5 (Subcase 2.2f)
  by_contra hgt
  have hLD5eq : minDiff cD = 5 := by lia
  have hBC4 : BE cC 4 = L + 1 := by
    have := hDC.B4_eq; rw [← hell, hMD, hLD5eq] at this; norm_num at this; lia
  have hTC5 : TE cC 5 = L + q - 1 := by
    have := hDC.T4_eq; rw [← hell, hMD, hLD5eq] at this; norm_num at this; lia
  have hq1 : q = 1 := by
    obtain ⟨mC, hm10, hTSm, hBSm⟩ := exists_midDigit hCD.validIn (by lia)
    have hm_le4 : mC ≤ 4 := by
      by_contra hgt'
      have : BE cC 4 ≤ BS cC mC := BS_mono (by lia)
      lia
    have hTS4 : TS cC 4 = L + q - 1 := hTC5
    have : TS cC 4 ≤ TS cC mC := TS_anti hm_le4
    lia
  obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
    exists_last_pair hDC.validIn hDC.ell_pos
  have hbD_le4 : bD ≤ 4 := by
    by_contra hgt'; have : BE cD 4 ≤ BS cD bD := BS_mono (by lia); lia
  have hbD_ne4 : bD ≠ 4 := by
    intro h4
    have ht9 : tD = 9 := by lia
    have hTE9 : TE cD 9 = 1 := by rw [TE_nine_eq, hD9]; lia
    rw [ht9] at hTEt
    lia
  have hb4_0 : cD 4 = 0 := by
    by_contra hpos
    have hBS4 : BS cD 4 = L - cD 4 := by rw [BE_eq_BS_add] at hBD4; lia
    have : BE cD bD ≤ BS cD 4 := BS_mono (by lia)
    lia
  by_cases hb3pos : 0 < cD 3
  · have hBE3 : BE cD 3 = L := by rw [BE_four_eq] at hBD4; lia
    have hBS3 : BS cD 3 = L - cD 3 := by rw [BE_eq_BS_add] at hBE3; lia
    have hbD3 : bD = 3 := by
      by_contra hne
      have : BE cD bD ≤ BS cD 3 := BS_mono (by lia)
      lia
    have htD8 : tD = 8 := by lia
    rw [htD8] at hTEt
    have hTE8 : TE cD 8 = cD 1 + 3 := by rw [TE_eq_TS_add (by lia), TS_8]; lia
    have hb2_1 : cD 2 = 1 := by lia
    have hb3_1 : cD 3 = 1 := by lia
    have hdD5_1 : diffMult cD 5 = 1 := by
      have h5D := (diffMult_expand cD).2.2.2.2.1
      have hp50 : pairCount cD 5 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) (by lia)
      have hp61 : pairCount cD 6 1 = 0 := by
        apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_6, hD0, hD7, hD8, hD9, hb2_1, hq1]; lia
      have hp72 : pairCount cD 7 2 = 0 := pairCount_eq_zero_of_left_zero (by lia) (by lia)
      have hp83 : pairCount cD 8 3 = 1 := by
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_3, hD0, hb2_1, hb3_1, hD8, hD9, hq1]; lia
      have hp94 : pairCount cD 9 4 = 0 := pairCount_eq_zero_of_right_zero hb4_0
      rw [h5D, hp50, hp61, hp72, hp83, hp94]
    have hdD4 : diffMult cD 4 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hDC5 := hDC.count_eq 5 (by decide)
    rw [hMD, hLD5eq] at hDC5
    norm_num at hDC5
    have hC5_0 : cC 5 = 0 := by lia
    have hTE6 : TE cC 6 = L := by
      have := TE_five_eq cC; lia
    obtain ⟨tC, bC, hbtC, htC10, htbC, hTStC, hTEtC, hBSbC, hBEbC⟩ :=
      exists_last_pair hCD.validIn hCD.ell_pos
    have hbC4 : bC ≤ 4 := by
      by_contra hgt'; have : BE cC 4 ≤ BS cC bC := BS_mono (by lia); lia
    have htC6 : 6 ≤ tC := by
      by_contra hlt'; have : TE cC 6 ≤ TS cC tC := TS_anti (by lia); lia
    lia
  · have hb3_0 : cD 3 = 0 := by lia
    have hdC4 : diffMult cC 4 = 0 := by lia
    have hdC5 : diffMult cC 5 = 0 := by lia
    have hdC3 : diffMult cC 3 = 0 := by lia
    have hdC6 : diffMult cC 6 = 0 := by lia
    have hBE2 : BE cD 2 = L := by have := (BE_expand cD).2.2.1; lia
    have hbD2 : bD = 2 := by
      have hBS2 : BS cD 2 = L - cD 2 := by rw [BE_eq_BS_add] at hBE2; lia
      by_cases hlt : bD < 2
      · have : BE cD bD ≤ BS cD 2 := BS_mono (by lia); lia
      · by_cases hgt : 2 < bD
        · have : BE cD 2 ≤ BS cD bD := BS_mono (by lia); lia
        · lia
    have htD7 : tD = 7 := by lia
    have hb2_ge3 : 3 ≤ cD 2 := by rw [htD7, TS_7] at hTSt; lia
    have hdD6_2 : diffMult cD 6 = 2 := by
      have h6D := (diffMult_expand cD).2.2.2.1
      have hp60 : pairCount cD 6 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) (by lia)
      have hp71 : pairCount cD 7 1 = 0 := by
        apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_7, hD0, hD8, hD9, hq1]; lia
      have hp82 : pairCount cD 8 2 = 2 := by
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_2, hD0, hD8, hD9, hq1]; lia
      have hp93 : pairCount cD 9 3 = 0 := pairCount_eq_zero_of_right_zero hb3_0
      rw [h6D, hp60, hp71, hp82, hp93]
    have hdD7_b1 : diffMult cD 7 = cD 1 := by
      have h7D := (diffMult_expand cD).2.2.1
      have hp70 : pairCount cD 7 0 = 0 := by
        apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_zero, TS_7, hD0, hD8, hD9, hq1]; lia
      have hp81 : pairCount cD 8 1 = cD 1 := by
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_1, hD0, hD8, hD9, hq1]; lia
      have hp92 : pairCount cD 9 2 = 0 := by
        apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_2, hD0, hD9, hq1]; lia
      rw [h7D, hp70, hp81, hp92]; lia
    have hdD8_0 : diffMult cD 8 = 0 := by
      have h8D := (diffMult_expand cD).2.1
      have hp80 : pairCount cD 8 0 = 0 := by
        apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_zero, TS_8, hD0, hD9, hq1]
      have hp91 : pairCount cD 9 1 = 0 := by
        apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_1, hD0, hD9, hq1]
      rw [h8D, hp80, hp91]
    have hdD1 : diffMult cD 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hdD2 : diffMult cD 2 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hdD3 : diffMult cD 3 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hdD4 : diffMult cD 4 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
    have hDC1 := hDC.count_eq 1 (by decide)
    have hDC2 := hDC.count_eq 2 (by decide)
    have hDC3 := hDC.count_eq 3 (by decide)
    have hDC7 := hDC.count_eq 7 (by decide)
    have hDC8 := hDC.count_eq 8 (by decide)
    rw [hMD, hLD5eq] at hDC1 hDC2 hDC3 hDC7 hDC8
    norm_num at hDC1 hDC2 hDC3 hDC7 hDC8
    have hC1_1 : cC 1 = 1 := by lia
    have hC8_0 : cC 8 = 0 := by lia
    have hC2_eq : cC 2 = cD 1 := by lia
    have hC7_eq : cC 7 = cD 1 := by lia
    have hC3_2 : cC 3 = 2 := by lia
    by_cases hb1_0 : cD 1 = 0
    · have hp93C : pairCount cC 9 3 = 0 :=
        pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC6
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_3, hC0, hC1_1, hC2_eq, hC3_2, hC9, hb1_0, hq1] at hp93C
      lia
    · have hp73C : pairCount cC 7 3 = 0 :=
        pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC4
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hC0, hC1_1, hC2_eq, hC3_2, hC7_eq, hC8_0, hC9, hq1] at hp73C
      lia

private lemma stage3_s0_22a {L q : ℕ} {cC cD : ℕ → ℕ}
    (hqpos : 1 ≤ q)
    (hD0 : cD 0 = 1) (hD2pos : 1 ≤ cD 2) (hb3pos : 0 < cD 3)
    (hD4 : cD 4 = q) (hD5 : cD 5 = q) (hD6 : cD 6 = cD 3)
    (hD7 : cD 7 = cD 2 - 1) (hD8 : cD 8 = cD 1 + 2) (hD9 : cD 9 = q)
    (_hL_D : 1 + cD 1 + cD 2 + cD 3 + cD 4 = L)
    (hb1_ge_q : q ≤ cD 1) (hb2_le : cD 2 ≤ q + 1)
    (hC4 : cC 4 = cD 1 + 1) (hDC4 : cC 4 = diffMult cD 4 + diffMult cD 5) :
    False := by
  have h4D := (diffMult_expand cD).2.2.2.2.2.1
  have h5D := (diffMult_expand cD).2.2.2.2.1
  have hp40 : pairCount cD 4 0 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_zero, TS_4]; lia
  have hp51 : pairCount cD 5 1 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_5]; lia
  have hp62 : pairCount cD 6 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_6]; lia
  have hp95 : pairCount cD 9 5 = 0 := by
    apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_5]; lia
  have hp50 : pairCount cD 5 0 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_zero, TS_5]; lia
  have hp61 : pairCount cD 6 1 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_6]; lia
  have hp72 : pairCount cD 7 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_7]; lia
  have hp94 : pairCount cD 9 4 = 0 := by
    apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_4]; lia
  have h8384 : pairCount cD 8 3 + pairCount cD 8 4 ≤ q + 1 - cD 2 := by
    rw [pairCount_add_bot, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_3, BS_4]
    lia
  have h73 : pairCount cD 7 3 ≤ cD 2 - 1 := by
    rw [pairCount, TE_eq_TS_add (by lia), TS_7]; lia
  lia

private lemma stage3_s0_22bd_le {L q : ℕ} {cC cD : ℕ → ℕ}
    (hqpos : 1 ≤ q)
    (hD0 : cD 0 = 1) (hD2pos : 1 ≤ cD 2) (hb3_0 : cD 3 = 0)
    (hD4 : cD 4 = q) (hD5 : cD 5 = q) (hD6 : cD 6 = 0)
    (hD7 : cD 7 = cD 2 - 1) (hD8 : cD 8 = cD 1 + 2) (hD9 : cD 9 = q)
    (_hL_D : 1 + cD 1 + cD 2 + cD 3 + cD 4 = L)
    (hb2_le : cD 2 ≤ q + 1)
    (hC5_ge : q + 1 ≤ cC 5) (hDC5 : cC 5 = diffMult cD 5 + diffMult cD 4) :
    False := by
  have h4D := (diffMult_expand cD).2.2.2.2.2.1
  have h5D := (diffMult_expand cD).2.2.2.2.1
  have hp40 : pairCount cD 4 0 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_zero, TS_4]; lia
  have hp51 : pairCount cD 5 1 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_5]; lia
  have hp62 : pairCount cD 6 2 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD6
  have hp73 : pairCount cD 7 3 = 0 := pairCount_eq_zero_of_right_zero hb3_0
  have hp95 : pairCount cD 9 5 = 0 := by
    apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_5]; lia
  have hp50 : pairCount cD 5 0 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_zero, TS_5]; lia
  have hp61 : pairCount cD 6 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD6
  have hp72 : pairCount cD 7 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_7]; lia
  have hp83 : pairCount cD 8 3 = 0 := pairCount_eq_zero_of_right_zero hb3_0
  have h9484 : pairCount cD 9 4 + pairCount cD 8 4 ≤ q := by
    rw [pairCount_add_top (u := 8) (v := 4) cD (by lia),
      TE_eq_TS_add (by lia), BE_eq_BS_add, TS_nine, TS_8, BS_4]
    lia
  lia

private lemma stage3_s0_22e {L q : ℕ} {cC cD : ℕ → ℕ}
    (hqpos : 1 ≤ q)
    (hD0 : cD 0 = 1) (hb2_ge2 : 2 ≤ cD 2) (hb3_eq : cD 3 = q)
    (hb4_0 : cD 4 = 0) (hD5 : cD 5 = 0) (hD6 : cD 6 = q)
    (hD7 : cD 7 = cD 2 - 1) (hD8 : cD 8 = cD 1 + 2) (hD9 : cD 9 = q)
    (hL_D : 1 + cD 1 + cD 2 + cD 3 + cD 4 = L)
    (hC0 : cC 0 = 0) (hC1_eq : cC 1 = min (q - 1) (cD 1) + 1)
    (hC3_pos : 1 ≤ cC 3) (hC4_ge_q : q ≤ cC 4) (hC5_eq : cC 5 = cC 4 + 1)
    (hC6_eq : cC 6 = cC 3 - 1) (hC7_eq : cC 7 = cC 2)
    (hC8_eq : cC 8 = min (q - 1) (cD 1)) (hC9 : cC 9 = q + 1)
    (hL_C : cC 1 + cC 2 + cC 3 + cC 4 = L)
    (hCD2 : cD 2 = diffMult cC 2 + diffMult cC 7 + 1)
    (hDC4 : cC 4 + 1 = diffMult cD 4 + diffMult cD 5)
    (hpC83 : pairCount cC 8 3 = 0) (hpC84 : pairCount cC 8 4 = 0)
    (_hpC72 : pairCount cC 7 2 = 0) (hpC73 : pairCount cC 7 3 = 0)
    (hpC94 : pairCount cC 9 4 = 0) :
    False := by
  have hC8_0 : cC 8 = 0 := by
    by_contra hpos
    have hC1_8 : cC 1 = cC 8 + 1 := by lia
    clear hC1_eq hC8_eq hD0 hb2_ge2 hb3_eq hb4_0 hD5 hD6 hD7 hD8 hD9 hL_D hCD2 hDC4 _hpC72 hpC94
    have ha2_ge_q : q ≤ cC 2 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_3, hC0, hC1_8, hC9] at hpC83
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_4, hC0, hC1_8, hC9] at hpC84
      lia
    rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hC0, hC1_8, hC7_eq, hC9] at hpC73
    lia
  have hC1_1 : cC 1 = 1 := by lia
  have hq_or_b1 : q = 1 ∨ cD 1 = 0 := by lia
  clear hC1_eq hC8_eq
  have ha23_ge : q ≤ cC 2 + cC 3 := by
    rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_4, hC0, hC1_1, hC9] at hpC94
    lia
  have hb2_eq_q : cD 2 = q := by
    clear hD0 hb2_ge2 hb3_eq hb4_0 hD5 hD6 hD7 hD8 hD9 hL_D hDC4 hpC83 hpC84 _hpC72 hpC94 hq_or_b1 hL_C
    have h2C := (diffMult_expand cC).2.2.2.2.2.2.2.1
    have h7C := (diffMult_expand cC).2.2.1
    have hc70 : pairCount cC 7 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc81 : pairCount cC 8 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc20 : pairCount cC 2 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc31 : pairCount cC 3 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_3, hC0, hC1_1, hC5_eq, hC6_eq, hC7_eq, hC8_0, hC9]; lia
    have hc42 : pairCount cC 4 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_4, hC0, hC1_1, hC5_eq, hC6_eq, hC7_eq, hC8_0, hC9]; lia
    have hc53 : pairCount cC 5 3 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_3, TS_5, hC0, hC1_1, hC6_eq, hC7_eq, hC8_0, hC9]; lia
    have hc75 : pairCount cC 7 5 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_7, BS_5, hC0, hC1_1, hC7_eq, hC8_0, hC9]; lia
    have hc86 : pairCount cC 8 6 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc97 : pairCount cC 9 7 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_7, hC0, hC1_1, hC5_eq, hC6_eq, hC9]; lia
    by_cases ha2pos : 0 < cC 2
    · have ha23_le : cC 2 + cC 3 ≤ q := by
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hC0, hC1_1, hC7_eq, hC8_0, hC9] at hpC73
        lia
      have hc92 : pairCount cC 9 2 = cC 2 := by
        rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_2, hC0, hC1_1, hC9]; lia
      have hc64 : pairCount cC 6 4 = cC 3 - 1 := by
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_6, BS_4, hC0, hC1_1, hC6_eq, hC7_eq, hC8_0, hC9]; lia
      rw [h2C, h7C, hc20, hc31, hc42, hc53, hc64, hc75, hc86, hc97, hc70, hc81, hc92] at hCD2
      lia
    · have ha2_0 : cC 2 = 0 := by lia
      have hc92 : pairCount cC 9 2 = 0 := pairCount_eq_zero_of_right_zero ha2_0
      have hc64 : pairCount cC 6 4 = q - 1 := by
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_6, BS_4, hC0, hC1_1, ha2_0, hC6_eq, hC7_eq, hC8_0, hC9]; lia
      rw [h2C, h7C, hc20, hc31, hc42, hc53, hc64, hc75, hc86, hc97, hc70, hc81, hc92] at hCD2
      lia
  have hb1_0 : cD 1 = 0 := by rcases hq_or_b1 with rfl | h <;> lia
  clear hC0 hC1_1 hC3_pos hC5_eq hC6_eq hC7_eq hC8_0 hC9 hL_C hCD2 hpC83 hpC84 _hpC72 hpC73 hpC94 ha23_ge hq_or_b1 hL_D
  have h4D := (diffMult_expand cD).2.2.2.2.2.1
  have h5D := (diffMult_expand cD).2.2.2.2.1
  have hp40 : pairCount cD 4 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) hb4_0
  have hp51 : pairCount cD 5 1 = 0 := pairCount_eq_zero_of_right_zero hb1_0
  have hp62 : pairCount cD 6 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_6, hD0, hb1_0, hb2_eq_q, hD7, hD8, hD9]; lia
  have hp73 : pairCount cD 7 3 = q - 1 := by
    rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hD0, hb1_0, hb2_eq_q, hb3_eq, hD7, hD8, hD9]; lia
  have hp84 : pairCount cD 8 4 = 0 := pairCount_eq_zero_of_right_zero hb4_0
  have hp95 : pairCount cD 9 5 = 0 := pairCount_eq_zero_of_right_zero hD5
  have hp50 : pairCount cD 5 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD5
  have hp61 : pairCount cD 6 1 = 0 := pairCount_eq_zero_of_right_zero hb1_0
  have hp72 : pairCount cD 7 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_7, hD0, hb1_0, hb2_eq_q, hD8, hD9]; lia
  have hp83 : pairCount cD 8 3 = 1 := by
    rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_3, hD0, hb1_0, hb2_eq_q, hb3_eq, hD8, hD9]; lia
  have hp94 : pairCount cD 9 4 = 0 := pairCount_eq_zero_of_right_zero hb4_0
  rw [h4D, h5D, hp40, hp51, hp62, hp73, hp84, hp95, hp50, hp61, hp72, hp83, hp94] at hDC4
  lia

private lemma stage3_s0_22c_c8pos {L q : ℕ} {cC cD : ℕ → ℕ}
    (hqpos : 1 ≤ q)
    (hD0 : cD 0 = 1) (_hD2pos : 1 ≤ cD 2) (hb3_ge : q + 1 ≤ cD 3)
    (hb4_0 : cD 4 = 0) (hD5 : cD 5 = 0) (_hD6 : cD 6 = cD 3)
    (hD7 : cD 7 = cD 2 - 1) (hD8 : cD 8 = cD 1 + 2) (hD9 : cD 9 = q)
    (hL_D : 1 + cD 1 + cD 2 + cD 3 + cD 4 = L)
    (hC0 : cC 0 = 0) (hC1_eq : cC 1 = cC 8 + 1)
    (hC2_pos : 1 ≤ cC 2) (hC4_eq : cC 4 = cC 5) (hC5_ge : q + 1 ≤ cC 5)
    (hC6_eq : cC 6 = cC 3 + 1) (hC7_eq : cC 7 = cC 2 - 1)
    (hC8_eq : cC 8 = min (q - 1) (cD 1)) (hC9 : cC 9 = q + 1)
    (hL_C : cC 1 + cC 2 + cC 3 + cC 4 = L)
    (hCD2 : cD 2 = diffMult cC 2 + diffMult cC 7 + 1)
    (hCD3 : cD 3 = diffMult cC 3 + diffMult cC 6)
    (hDC4 : cC 4 = diffMult cD 4 + diffMult cD 5)
    (hpC83 : pairCount cC 8 3 = 0) (hpC84 : pairCount cC 8 4 = 0)
    (hpC72 : pairCount cC 7 2 = 0) (hpC73 : pairCount cC 7 3 = 0)
    (hpos : 0 < cC 8) :
    False := by
  have hC8_le_q1 : cC 8 ≤ q - 1 := by lia
  have hC8_le_b1 : cC 8 ≤ cD 1 := by lia
  clear hC8_eq
  have ha2_ge_q : q ≤ cC 2 := by
    rw [pairCount, TE_eq_TS_add (by decide), BE_eq_BS_add, TS_8, BS_3, hC0, hC1_eq, hC9] at hpC83
    rw [pairCount, TE_eq_TS_add (by decide), BE_eq_BS_add, TS_8, BS_4, hC0, hC1_eq, hC9] at hpC84
    lia
  have ha23_le_q : cC 2 + cC 3 ≤ q := by
    rw [pairCount, TE_eq_TS_add (by decide), BE_eq_BS_add, TS_7, BS_2, hC0, hC1_eq, hC7_eq, hC9] at hpC72
    rw [pairCount, TE_eq_TS_add (by decide), BE_eq_BS_add, TS_7, BS_3, hC0, hC1_eq, hC7_eq, hC9] at hpC73
    lia
  have ha2_q : cC 2 = q := by lia
  have ha3_0 : cC 3 = 0 := by lia
  clear hpC83 hpC84 hpC72 hpC73 ha2_ge_q ha23_le_q
  have hb2_and_b3 : cD 2 = q - cC 8 + 2 ∧ cD 3 = q - 1 + cC 8 := by
    clear hD0 _hD2pos hb3_ge hb4_0 hD5 _hD6 hD7 hD8 hD9 hL_D hDC4 hL_C hC8_le_b1
    have h2C := (diffMult_expand cC).2.2.2.2.2.2.2.1
    have h3C := (diffMult_expand cC).2.2.2.2.2.2.1
    have h6C := (diffMult_expand cC).2.2.2.1
    have h7C := (diffMult_expand cC).2.2.1
    have hc20 : pairCount cC 2 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc31 : pairCount cC 3 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) ha3_0
    have hc42 : pairCount cC 4 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_4, hC0, hC1_eq, ha2_q, hC6_eq, ha3_0, hC7_eq, hC9]; lia
    have hc53 : pairCount cC 5 3 = 0 := pairCount_eq_zero_of_right_zero ha3_0
    have hc64 : pairCount cC 6 4 = 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_6, BS_4, hC0, hC1_eq, ha2_q, ha3_0, hC4_eq, hC6_eq, hC7_eq, hC9]; lia
    have hc75 : pairCount cC 7 5 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_7, BS_5, hC0, hC1_eq, ha2_q, ha3_0, hC4_eq, hC7_eq, hC9]; lia
    have hc86 : pairCount cC 8 6 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_8, BS_6, hC0, hC1_eq, ha2_q, ha3_0, hC4_eq, hC9]; lia
    have hc97 : pairCount cC 9 7 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_7, hC0, hC1_eq, ha2_q, ha3_0, hC4_eq, hC6_eq, hC9]; lia
    have hc70 : pairCount cC 7 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc81 : pairCount cC 8 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_8, hC0, hC1_eq, hC9]; lia
    have hc92 : pairCount cC 9 2 = q - cC 8 := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_2, hC0, hC1_eq, ha2_q, hC9]; lia
    have hc30 : pairCount cC 3 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc41 : pairCount cC 4 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_4, hC0, hC1_eq, hC6_eq, ha3_0, hC7_eq, ha2_q, hC9]; lia
    have hc52 : pairCount cC 5 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_5, hC0, hC1_eq, ha2_q, hC6_eq, ha3_0, hC7_eq, hC9]; lia
    have hc63 : pairCount cC 6 3 = 0 := pairCount_eq_zero_of_right_zero ha3_0
    have hc74 : pairCount cC 7 4 = q - 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_4, hC0, hC1_eq, ha2_q, ha3_0, hC4_eq, hC7_eq, hC9]; lia
    have hc85 : pairCount cC 8 5 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_8, BS_5, hC0, hC1_eq, ha2_q, ha3_0, hC4_eq, hC9]; lia
    have hc96 : pairCount cC 9 6 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_6, hC0, hC1_eq, ha2_q, ha3_0, hC4_eq, hC9]; lia
    have hc60 : pairCount cC 6 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc71 : pairCount cC 7 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_7, hC0, hC1_eq, hC9]; lia
    have hc82 : pairCount cC 8 2 = cC 8 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_2, hC0, hC1_eq, ha2_q, hC9]; lia
    have hc93 : pairCount cC 9 3 = 0 := pairCount_eq_zero_of_right_zero ha3_0
    rw [h2C, h7C, hc20, hc31, hc42, hc53, hc64, hc75, hc86, hc97, hc70, hc81, hc92] at hCD2
    rw [h3C, h6C, hc30, hc41, hc52, hc63, hc74, hc85, hc96, hc60, hc71, hc82, hc93] at hCD3
    exact ⟨by lia, by lia⟩
  have hb2_eq : cD 2 = q - cC 8 + 2 := hb2_and_b3.1
  have hb3_eq : cD 3 = q - 1 + cC 8 := hb2_and_b3.2
  have hC8_ge2 : 2 ≤ cC 8 := by lia
  clear hC0 hC2_pos hC6_eq hC7_eq hC9 hCD2 hCD3 hb2_and_b3
  have h4D := (diffMult_expand cD).2.2.2.2.2.1
  have h5D := (diffMult_expand cD).2.2.2.2.1
  have hp40 : pairCount cD 4 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) hb4_0
  have hp51 : pairCount cD 5 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD5
  have hp62 : pairCount cD 6 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_6, hD0, hD7, hD8, hD9]; lia
  have hp84 : pairCount cD 8 4 = 0 := pairCount_eq_zero_of_right_zero hb4_0
  have hp95 : pairCount cD 9 5 = 0 := pairCount_eq_zero_of_right_zero hD5
  have hp50 : pairCount cD 5 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD5
  have hp61 : pairCount cD 6 1 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_6, hD0, hD7, hD8, hD9]; lia
  have hp72 : pairCount cD 7 2 = 0 := by
    apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_7, hD0, hD8, hD9]; lia
  have hp94 : pairCount cD 9 4 = 0 := pairCount_eq_zero_of_right_zero hb4_0
  have h8373 : pairCount cD 8 3 + pairCount cD 7 3 ≤ q := by
    rw [pairCount_add_top (u := 7) (v := 3) cD (by lia),
      TE_eq_TS_add (by lia), TS_8, TS_7, BS_3, hD0, hD8, hD9]
    lia
  rw [h4D, h5D, hp40, hp51, hp62, hp84, hp95, hp50, hp61, hp72, hp94] at hDC4
  lia

private lemma stage3_s0_22c {n L q : ℕ} {cC cD : ℕ → ℕ}
    (hValidC : ValidCount n cC) (hValidD : ValidCount n cD)
    (hn_eq : n = 2 * L + q) (hqpos : 1 ≤ q)
    (hD0 : cD 0 = 1) (hD2pos : 1 ≤ cD 2) (hb3_ge : q + 1 ≤ cD 3)
    (hb4_0 : cD 4 = 0) (hD5 : cD 5 = 0) (hD6 : cD 6 = cD 3)
    (hD7 : cD 7 = cD 2 - 1) (hD8 : cD 8 = cD 1 + 2) (hD9 : cD 9 = q)
    (hL_D : 1 + cD 1 + cD 2 + cD 3 + cD 4 = L)
    (hC0 : cC 0 = 0) (hC1_eq : cC 1 = min (q - 1) (cD 1) + 1)
    (hC2_pos : 1 ≤ cC 2) (hC4_eq : cC 4 = cC 5) (hC5_ge : q + 1 ≤ cC 5)
    (hC6_eq : cC 6 = cC 3 + 1) (hC7_eq : cC 7 = cC 2 - 1)
    (hC8_eq : cC 8 = min (q - 1) (cD 1)) (hC9 : cC 9 = q + 1)
    (hL_C : cC 1 + cC 2 + cC 3 + cC 4 = L)
    (hCD2 : cD 2 = diffMult cC 2 + diffMult cC 7 + 1)
    (hCD3 : cD 3 = diffMult cC 3 + diffMult cC 6)
    (hDC4 : cC 4 = diffMult cD 4 + diffMult cD 5)
    (hDC7 : cC 7 = diffMult cD 7)
    (hpC83 : pairCount cC 8 3 = 0) (hpC84 : pairCount cC 8 4 = 0)
    (hpC72 : pairCount cC 7 2 = 0) (hpC73 : pairCount cC 7 3 = 0)
    (hpC94 : pairCount cC 9 4 = 0) :
    InClassifiedFamily n cC cD := by
  have hC8_0 : cC 8 = 0 := by
    by_contra hpos
    exact stage3_s0_22c_c8pos hqpos hD0 hD2pos hb3_ge hb4_0 hD5 hD6 hD7 hD8 hD9 hL_D
      hC0 (by lia) hC2_pos hC4_eq hC5_ge hC6_eq hC7_eq hC8_eq hC9 hL_C
      hCD2 hCD3 hDC4 hpC83 hpC84 hpC72 hpC73 (by lia)
  have hC1_1 : cC 1 = 1 := by lia
  have hq_or_b1 : q = 1 ∨ cD 1 = 0 := by lia
  clear hC1_eq hC8_eq hpC83 hpC84
  have ha2_1 : cC 2 = 1 := by
    by_contra hne
    have ha2_ge2 : 2 ≤ cC 2 := by lia
    clear hValidC hValidD hn_eq hD0 hD2pos hb4_0 hD5 hD6 hD7 hD8 hD9 hL_D hL_C hCD2 hDC4 hDC7 hq_or_b1
    have ha23_le : cC 2 + cC 3 ≤ q := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_2, hC0, hC1_1, hC7_eq, hC8_0, hC9] at hpC72
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hC0, hC1_1, hC7_eq, hC8_0, hC9] at hpC73
      lia
    have ha23_ge : q ≤ cC 2 + cC 3 := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_4, hC0, hC1_1, hC9] at hpC94
      lia
    have h3C := (diffMult_expand cC).2.2.2.2.2.2.1
    have h6C := (diffMult_expand cC).2.2.2.1
    have hc30 : pairCount cC 3 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc41 : pairCount cC 4 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_4, hC0, hC1_1, hC6_eq, hC7_eq, hC8_0, hC9]; lia
    have hc52 : pairCount cC 5 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_5, hC0, hC1_1, hC6_eq, hC7_eq, hC8_0, hC9]; lia
    have hc63 : pairCount cC 6 3 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_3, TS_6, hC0, hC1_1, hC7_eq, hC8_0, hC9]; lia
    have hc74 : pairCount cC 7 4 = cC 2 - 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_4, hC0, hC1_1, hC4_eq, hC7_eq, hC8_0, hC9]; lia
    have hc85 : pairCount cC 8 5 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc96 : pairCount cC 9 6 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_6, hC0, hC1_1, hC4_eq, hC9]; lia
    have hc60 : pairCount cC 6 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc71 : pairCount cC 7 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_7, hC0, hC1_1, hC8_0, hC9]; lia
    have hc82 : pairCount cC 8 2 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc93 : pairCount cC 9 3 = cC 3 := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_3, hC0, hC1_1, hC9]; lia
    rw [h3C, h6C, hc30, hc41, hc52, hc63, hc74, hc85, hc96, hc60, hc71, hc82, hc93] at hCD3
    lia
  have hC7_0 : cC 7 = 0 := by lia
  have ha3_ge : q - 1 ≤ cC 3 := by
    rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_4, hC0, hC1_1, ha2_1, hC9] at hpC94
    lia
  clear hpC72 hpC73 hpC94
  have hb23 : cD 2 = q + 2 ∧ cD 3 = cC 3 := by
    clear hValidC hValidD hn_eq hD0 hD2pos hb3_ge hb4_0 hD5 hD6 hD7 hD8 hD9 hL_D hL_C hDC4 hDC7 hq_or_b1
    have h2C := (diffMult_expand cC).2.2.2.2.2.2.2.1
    have h3C := (diffMult_expand cC).2.2.2.2.2.2.1
    have h6C := (diffMult_expand cC).2.2.2.1
    have h7C := (diffMult_expand cC).2.2.1
    have hc70 : pairCount cC 7 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc81 : pairCount cC 8 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc92 : pairCount cC 9 2 = 1 := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_2, hC0, hC1_1, ha2_1, hC9]; lia
    have hc20 : pairCount cC 2 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc31 : pairCount cC 3 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_3, hC0, hC1_1, hC6_eq, hC7_0, hC8_0, hC9]; lia
    have hc42 : pairCount cC 4 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_4, hC0, hC1_1, ha2_1, hC6_eq, hC7_0, hC8_0, hC9]; lia
    have hc53 : pairCount cC 5 3 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_3, TS_5, hC0, hC1_1, ha2_1, hC6_eq, hC7_0, hC8_0, hC9]; lia
    have hc64 : pairCount cC 6 4 = q := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_6, BS_4, hC0, hC1_1, ha2_1, hC4_eq, hC6_eq, hC7_0, hC8_0, hC9]; lia
    have hc75 : pairCount cC 7 5 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC7_0
    have hc86 : pairCount cC 8 6 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc97 : pairCount cC 9 7 = 0 := pairCount_eq_zero_of_right_zero hC7_0
    have hc30 : pairCount cC 3 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc41 : pairCount cC 4 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_1, TS_4, hC0, hC1_1, hC6_eq, hC7_0, hC8_0, hC9]; lia
    have hc52 : pairCount cC 5 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_5, hC0, hC1_1, ha2_1, hC6_eq, hC7_0, hC8_0, hC9]; lia
    have hc63 : pairCount cC 6 3 = cC 3 + 1 - q := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_6, BS_3, hC0, hC1_1, ha2_1, hC6_eq, hC7_0, hC8_0, hC9]; lia
    have hc74 : pairCount cC 7 4 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC7_0
    have hc85 : pairCount cC 8 5 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc96 : pairCount cC 9 6 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_nine_eq, BS_6, hC0, hC1_1, ha2_1, hC4_eq, hC9]; lia
    have hc60 : pairCount cC 6 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hc71 : pairCount cC 7 1 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC7_0
    have hc82 : pairCount cC 8 2 = 0 := pairCount_eq_zero_of_left_zero (by lia) hC8_0
    have hc93 : pairCount cC 9 3 = q - 1 := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_3, hC0, hC1_1, ha2_1, hC9]; lia
    rw [h2C, h7C, hc20, hc31, hc42, hc53, hc64, hc75, hc86, hc97, hc70, hc81, hc92] at hCD2
    rw [h3C, h6C, hc30, hc41, hc52, hc63, hc74, hc85, hc96, hc60, hc71, hc82, hc93] at hCD3
    exact ⟨by lia, by lia⟩
  have hb2_eq : cD 2 = q + 2 := hb23.1
  have hb3_eq : cD 3 = cC 3 := hb23.2
  clear hCD2 hCD3 hb23
  have hq1 : q = 1 := by
    by_contra hne
    have hb1_0 : cD 1 = 0 := by rcases hq_or_b1 with rfl | h <;> lia
    have hp92D : pairCount cD 9 2 = q - 1 := by
      rw [pairCount, TE_nine_eq, BE_eq_BS_add, TS_nine, BS_2, hD0, hb1_0, hb2_eq, hD9]; lia
    have hle : pairCount cD 9 2 ≤ diffMult cD 7 := pairCount_le_diffMult (by lia) (by lia)
    lia
  have hb1_0 : cD 1 = 0 := by
    have hp81D : pairCount cD 8 1 = cD 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_1, hD0, hD8, hD9, hq1]; lia
    have hle : pairCount cD 8 1 ≤ diffMult cD 7 := pairCount_le_diffMult (by lia) (by lia)
    lia
  clear hq_or_b1 hDC7
  have hC4_2 : cC 4 = 2 := by
    have h4D := (diffMult_expand cD).2.2.2.2.2.1
    have h5D := (diffMult_expand cD).2.2.2.2.1
    have hp40 : pairCount cD 4 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) hb4_0
    have hp51 : pairCount cD 5 1 = 0 := pairCount_eq_zero_of_right_zero hb1_0
    have hp62 : pairCount cD 6 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_2, TS_6, hD0, hb1_0, hb2_eq, hD7, hD8, hD9, hq1]; lia
    have hp73 : pairCount cD 7 3 = 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_3, hD0, hb1_0, hb2_eq, hD7, hD8, hD9, hq1]; lia
    have hp84 : pairCount cD 8 4 = 0 := pairCount_eq_zero_of_right_zero hb4_0
    have hp95 : pairCount cD 9 5 = 0 := pairCount_eq_zero_of_right_zero hD5
    have hp50 : pairCount cD 5 0 = 0 := pairCount_eq_zero_of_left_zero (by lia) hD5
    have hp61 : pairCount cD 6 1 = 0 := pairCount_eq_zero_of_right_zero hb1_0
    have hp72 : pairCount cD 7 2 = 1 := by
      rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_2, hD0, hb1_0, hb2_eq, hD7, hD8, hD9, hq1]; lia
    have hp83 : pairCount cD 8 3 = 0 := by
      apply pairCount_eq_zero_of_le_top; rw [TE_eq_TS_add (by lia), TS_8, BS_3, hD0, hb1_0, hb2_eq, hD8, hD9, hq1]; lia
    have hp94 : pairCount cD 9 4 = 0 := pairCount_eq_zero_of_right_zero hb4_0
    rw [h4D, h5D, hp40, hp51, hp62, hp73, hp84, hp95, hp50, hp61, hp72, hp83, hp94] at hDC4
    lia
  clear hDC4
  set k := cC 3 - 2
  have hValidA : ValidCount n (fam2CountVecA k) := by
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, fam2CountVecA]; lia
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => lia
      | _ + 10 => rfl
  have hValidB : ValidCount n (fam2CountVecB k) := by
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, fam2CountVecB]; lia
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => lia
      | _ + 10 => rfl
  have hEqC : cC = fam2CountVecA k := by
    rw [hValidC.eq_iff hValidA]
    intro j hj
    match j with
    | 0 => exact hC0
    | 1 => exact hC1_1
    | 2 => exact ha2_1
    | 3 => change cC 3 = k + 2; lia
    | 4 => exact hC4_2
    | 5 => change cC 5 = 2; lia
    | 6 => change cC 6 = k + 3; lia
    | 7 => exact hC7_0
    | 8 => exact hC8_0
    | 9 => change cC 9 = 2; lia
    | _ + 10 => lia
  have hEqD : cD = fam2CountVecB k := by
    rw [hValidD.eq_iff hValidB]
    intro j hj
    match j with
    | 0 => exact hD0
    | 1 => exact hb1_0
    | 2 => change cD 2 = 3; lia
    | 3 => change cD 3 = k + 2; lia
    | 4 => exact hb4_0
    | 5 => exact hD5
    | 6 => change cD 6 = k + 2; lia
    | 7 => change cD 7 = 2; lia
    | 8 => change cD 8 = 2; lia
    | 9 => change cD 9 = 1; lia
    | _ + 10 => lia
  exact Or.inr (Or.inl ⟨k, by lia, Or.inl ⟨hEqC, hEqD⟩⟩)

private lemma stage3_s0 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (hMC : maxDiff cC = 8) (hLC : minDiff cC = 1)
    (hMD : maxDiff cD = 9) (hLDlo : 2 ≤ minDiff cD) (hLDhi : minDiff cD ≤ 8)
    (hD0 : cD 0 = 1) (hC0 : cC 0 = 0)
    (hD9 : cD 9 = n - 2 * ell cC) (hC9 : cC 9 = n - 2 * ell cC + 1)
    (hm9D : diffMult cD 9 = 1) (hqpos : 1 ≤ n - 2 * ell cC) :
    InClassifiedFamily n cC cD := by
  set L := ell cC
  set q := n - 2 * L
  have h2L : 2 * L ≤ n := two_mul_ell_le hCD.validIn
  have hn_eq : n = 2 * L + q := by lia
  -- Extract cD counts from hCD.count_eq (maxDiff cC = 8, minDiff cC = 1)
  have hdC9 : diffMult cC 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hCD1 := hCD.count_eq 1 (by decide)
  have hCD2 := hCD.count_eq 2 (by decide)
  have hCD3 := hCD.count_eq 3 (by decide)
  have hCD4 := hCD.count_eq 4 (by decide)
  have hCD5 := hCD.count_eq 5 (by decide)
  have hCD6 := hCD.count_eq 6 (by decide)
  have hCD7 := hCD.count_eq 7 (by decide)
  have hCD8 := hCD.count_eq 8 (by decide)
  rw [hMC, hLC] at hCD1 hCD2 hCD3 hCD4 hCD5 hCD6 hCD7 hCD8
  norm_num at hCD1 hCD2 hCD3 hCD4 hCD5 hCD6 hCD7 hCD8
  have hD8 : cD 8 = cD 1 + 2 := by lia
  have hD2pos : 1 ≤ cD 2 := by lia
  have hD7 : cD 7 = cD 2 - 1 := by lia
  have hD6 : cD 6 = cD 3 := by lia
  have hD5 : cD 5 = cD 4 := by lia
  clear hCD5 hCD6 hCD7 hCD8
  have hBD4 : BE cD 4 = L := by have := hCD.B4_eq; rw [hMC, hLC] at this; norm_num at this; lia
  have hTD5 : TE cD 5 = L + q := by have := hCD.T4_eq; rw [hMC, hLC] at this; norm_num at this; lia
  have hL_D : 1 + cD 1 + cD 2 + cD 3 + cD 4 = L := by
    have := (BE_expand cD).2.2.2.2.1; lia
  have hLD4 : minDiff cD ≤ 4 :=
    stage3_s0_le4 hCD hDC h2 hell hMC hLC hMD hLDlo hLDhi hD0 hC0 hD9 hC9 hm9D hqpos
      hD8 hD2pos hD7 hD6 hD5 hBD4 hTD5 hL_D (by lia) (by lia)
  -- Step 3: Now minDiff cD ∈ {2, 3, 4} -> derive Master Identity (10)
  have hBC4 : BE cC 4 = L := by
    have := hDC.B4_eq; rw [← hell, hMD, if_neg (by lia), if_neg (by lia)] at this; lia
  have hTC5 : TE cC 5 = L + q := by
    have := hDC.T4_eq; rw [← hell, hMD, if_neg (by lia), if_neg (by lia)] at this; lia
  have hdD1 : diffMult cD 1 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
  have hDC5 : cC 5 = diffMult cD 5 + diffMult cD 4 := by
    have h := hDC.count_eq 5 (by decide)
    rw [hMD] at h; norm_num at h
    rw [if_neg (by lia : 5 ≠ minDiff cD), if_neg (by lia : 5 ≠ minDiff cD - 1)] at h
    lia
  have hC5_ge_C4 : cC 4 ≤ cC 5 ∧ cC 5 ≤ cC 4 + 1 := by
    have hDC4 := hDC.count_eq 4 (by decide)
    rw [hMD] at hDC4; norm_num at hDC4
    rw [if_neg (by lia : 4 ≠ minDiff cD - 1)] at hDC4
    have hite4 : (if 4 = minDiff cD then 1 else 0) ≤ 1 := by split_ifs <;> lia
    lia
  -- From last pair of C: tC = 5, bC = 4, cC 5 ≥ q + 1, diffMult cC 1 = cC 5 - q
  have hC5_ge_q1 : q + 1 ≤ cC 5 := by
    obtain ⟨tC, bC, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
      exists_last_pair hCD.validIn hCD.ell_pos
    have hbC4 : bC ≤ 4 := by
      by_contra hgt; have : BE cC 4 ≤ BS cC bC := BS_mono (by lia); lia
    have htC5 : 5 ≤ tC := by
      by_contra hlt; have : TE cC 5 ≤ TS cC tC := TS_anti (by lia); lia
    have ht5 : tC = 5 := by lia
    rw [ht5] at hTSt
    have := TE_eq_TS_add (c := cC) (by decide : 5 < 10)
    lia
  have hm1C : diffMult cC 1 = cC 5 - q := by
    have h1C := (diffMult_expand cC).2.2.2.2.2.2.2.2
    have hTS5_add : TS cC 5 + cC 5 = L + q := by
      have := TE_eq_TS_add (c := cC) (by decide : 5 < 10); lia
    have hBS4_add : BS cC 4 + cC 4 = L := by rw [BE_eq_BS_add] at hBC4; lia
    have hTS5 : TS cC 5 = L + q - cC 5 := by lia
    have hBS4 : BS cC 4 = L - cC 4 := by lia
    have hz1 : pairCount cC 1 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hz2 : pairCount cC 2 1 = 0 := by
      apply pairCount_eq_zero_of_le_bot
      have h1 : BE cC 1 ≤ BE cC 4 := BE_mono (by lia)
      have h2' : TE cC 5 ≤ TS cC 2 := TS_anti (by lia)
      lia
    have hz3 : pairCount cC 3 2 = 0 := by
      apply pairCount_eq_zero_of_le_bot
      have h1 : BE cC 2 ≤ BE cC 4 := BE_mono (by lia)
      have h2' : TE cC 5 ≤ TS cC 3 := TS_anti (by lia)
      lia
    have hz4 : pairCount cC 4 3 = 0 := by
      apply pairCount_eq_zero_of_le_bot
      have h1 : BE cC 3 ≤ BE cC 4 := BE_mono (by lia)
      have h2' : TE cC 5 ≤ TS cC 4 := TS_anti (by lia)
      lia
    have hz6 : pairCount cC 6 5 = 0 := by
      apply pairCount_eq_zero_of_le_top
      have h1 : TE cC 6 = TS cC 5 := rfl
      have h2' : BS cC 5 = BE cC 4 := rfl
      lia
    have hz7 : pairCount cC 7 6 = 0 := by
      apply pairCount_eq_zero_of_le_top
      have h1 : TE cC 7 ≤ TS cC 5 := TE_anti (by lia)
      have h2' : BE cC 4 ≤ BS cC 6 := BS_mono (by lia)
      lia
    have hz8 : pairCount cC 8 7 = 0 := by
      apply pairCount_eq_zero_of_le_top
      have h1 : TE cC 8 ≤ TS cC 5 := TE_anti (by lia)
      have h2' : BE cC 4 ≤ BS cC 7 := BS_mono (by lia)
      lia
    have hz9 : pairCount cC 9 8 = 0 := by
      apply pairCount_eq_zero_of_le_top
      have h1 : TE cC 9 ≤ TS cC 5 := TE_anti (by lia)
      have h2' : BE cC 4 ≤ BS cC 8 := BS_mono (by lia)
      lia
    have hp54 : pairCount cC 5 4 = cC 5 - q := by
      rw [pairCount, hTC5, hBC4, hTS5, hBS4]; lia
    lia
  -- diffMult cD 8 = min (q - 1) (cD 1)
  have hm8D : diffMult cD 8 = min (q - 1) (cD 1) := by
    have h8D := (diffMult_expand cD).2.1
    have hp80 : pairCount cD 8 0 = 0 := by
      apply pairCount_eq_zero_of_le_bot; rw [BE_eq_BS_add, BS_zero, TS_8]; lia
    have hp91 : pairCount cD 9 1 = min (q - 1) (cD 1) := by
      have hTE9 : TE cD 9 = q := by rw [TE_nine_eq, hD9]
      have hBS1 : BS cD 1 = 1 := by rw [BS_1, hD0]
      have hBE1 : BE cD 1 = 1 + cD 1 := by rw [BE_eq_BS_add, hBS1]
      rw [pairCount, hTE9, hBE1, TS_nine, hBS1]
      exact min_sub_max_one q (cD 1) hqpos
    lia
  set d2 := if minDiff cD = 2 then 1 else 0 with hd2_def
  have hd2_le : d2 ≤ 1 := by rw [hd2_def]; split_ifs <;> lia
  have hC8_dm : cC 8 = diffMult cD 8 := by
    have hDC8 := hDC.count_eq 8 (by decide)
    rw [hMD] at hDC8; norm_num at hDC8
    rw [if_neg (by lia : 8 ≠ minDiff cD), if_neg (by lia : 8 ≠ minDiff cD - 1)] at hDC8
    lia
  have hC1_dm : cC 1 = diffMult cD 8 + 1 + d2 := by
    have hDC1 := hDC.count_eq 1 (by decide)
    rw [hMD] at hDC1; norm_num at hDC1
    rw [if_neg (by lia : 1 ≠ minDiff cD)] at hDC1
    have hite1 : (if 1 = minDiff cD - 1 then 1 else 0) = d2 := by
      rw [hd2_def]; split_ifs <;> lia
    lia
  have hm8C : diffMult cC 8 = cC 1 := by
    have h8C := (diffMult_expand cC).2.1
    have hp80 : pairCount cC 8 0 = 0 := pairCount_eq_zero_of_right_zero hC0
    have hp91 : pairCount cC 9 1 = cC 1 := by
      have hTE9 : TE cC 9 = q + 1 := by rw [TE_nine_eq, hC9]
      have hBS1 : BS cC 1 = 0 := by rw [BS_1, hC0]
      have hBE1 : BE cC 1 = cC 1 := by rw [BE_eq_BS_add, hBS1, zero_add]
      rw [pairCount, hTE9, hBE1, TS_nine, hBS1]
      have hC1_le : cC 1 ≤ q + 1 := by lia
      lia
    lia
  -- Master Identity (10)
  have hMaster : cD 1 + q + 1 = diffMult cD 8 + cC 5 + d2 := by lia
  clear hCD1
  -- Step 4 (Edge-Case Note 2): Partition b4 into b4 = q vs b4 = 0 ∧ b3 ≥ 1
  have hb4_le_q : cD 4 ≤ q := by
    by_contra hgt
    have hp54 : 0 < pairCount cD 5 4 := by
      rw [pairCount_pos_iff]
      have hTS5 : TS cD 5 = L + q - cD 4 := by
        have := TE_eq_TS_add (c := cD) (by decide : 5 < 10); lia
      have hBS4 : BS cD 4 = L - cD 4 := by rw [BE_eq_BS_add] at hBD4; lia
      exact ⟨by lia, by lia, by lia, by lia⟩
    have hle : pairCount cD 5 4 ≤ diffMult cD 1 := pairCount_le_diffMult (by lia) (by lia)
    lia
  have hb4_dich : cD 4 = q ∨ (cD 4 = 0 ∧ 1 ≤ cD 3) := by
    by_cases h4pos : 0 < cD 4
    · left
      obtain ⟨mD, hm10, hTSm, hBSm⟩ := exists_midDigit hDC.validIn (by lia)
      have hm5 : mD = 5 := by
        have hBS6 : BS cD 6 = L + cD 4 := by
          rw [BS_succ_eq_BE, BE_eq_BS_add, BS_succ_eq_BE]; lia
        have hTS4 : TS cD 4 = L + q := hTD5
        have hm_le5 : mD ≤ 5 := by
          by_contra hgt; have : BS cD 6 ≤ BS cD mD := BS_mono (by lia); lia
        have hm_ge5 : 5 ≤ mD := by
          by_contra hlt; have : TS cD 4 ≤ TS cD mD := TS_anti (by lia); lia
        lia
      rw [hm5] at hTSm
      have := TE_eq_TS_add (c := cD) (by decide : 5 < 10)
      lia
    · right
      refine ⟨by lia, ?_⟩
      by_contra hb3_0
      obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
        exists_last_pair hDC.validIn hDC.ell_pos
      have hBE2 : BE cD 2 = L := by
        have := BE_expand cD; lia
      have hbD2 : bD ≤ 2 := by
        by_contra hgt; have : BE cD 2 ≤ BS cD bD := BS_mono (by lia); lia
      have hTE7 : TE cD 7 = L + q := by
        have h5 := TE_five_eq cD
        have h6 := TE_six_eq cD
        lia
      have htD7 : 7 ≤ tD := by
        by_contra hlt; have : TE cD 7 ≤ TS cD tD := TS_anti (by lia); lia
      lia
  rcases hb4_dich with hb4_eq | ⟨hb4_0, hb3_pos⟩
  · -- Case I: b4 = q (Subcases 2.2a, 2.2b, 2.2d)
    exfalso
    by_cases hb3pos : 0 < cD 3
    · -- Subcase 2.2a: b4 = q, b3 ≥ 1 -> minDiff cD = 2
      have hLD2 : minDiff cD = 2 := by
        obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
          exists_last_pair hDC.validIn hDC.ell_pos
        have hbD4 : bD = 4 := by
          have hBS4 : BS cD 4 = L - q := by rw [BE_eq_BS_add] at hBD4; lia
          by_cases hlt : bD < 4
          · have : BE cD bD ≤ BS cD 4 := BS_mono (by lia); lia
          · by_cases hgt : 4 < bD
            · have : BE cD 4 ≤ BS cD bD := BS_mono (by lia); lia
            · lia
        have hTE6 : TE cD 6 = L := by
          have := TE_five_eq cD; lia
        have hTS6 : TS cD 6 = L - cD 3 := by
          have := TE_eq_TS_add (c := cD) (by decide : 6 < 10); lia
        have htD6 : tD = 6 := by
          by_cases hlt : tD < 6
          · have : TE cD 6 ≤ TS cD tD := TS_anti (by lia); lia
          · by_cases hgt : 6 < tD
            · have : TE cD tD ≤ TS cD 6 := TE_anti (by lia); lia
            · lia
        lia
      have hd2_1 : d2 = 1 := by rw [hd2_def, if_pos hLD2]
      have hDC4 := hDC.count_eq 4 (by decide)
      rw [hMD, hLD2] at hDC4; norm_num at hDC4
      have hb1_ge_q : q ≤ cD 1 := by lia
      have hC4_eq : cC 4 = cD 1 + 1 := by lia
      have hC5_eq : cC 5 = cD 1 + 1 := by lia
      have hC1_q1 : cC 1 = q + 1 := by lia
      -- Bound b2 ≤ q + 1 from C
      have hb2_le : cD 2 ≤ q + 1 := by
        clear hCD hDC h2 hell hMC hLC hMD hLDlo hLDhi hD0 hD9 hD8 hD2pos hD7 hD6 hD5 hBD4 hTD5 hL_D hLD4
          hdD1 hDC5 hC5_ge_C4 hC5_ge_q1 hm1C hm8D hd2_le hC8_dm hC1_dm hm8C hMaster hb4_le_q hb4_eq
          hb3pos hLD2 hd2_1 hDC4 hCD3 hCD4
        have h7C := (diffMult_expand cC).2.2.1
        have h2C := (diffMult_expand cC).2.2.2.2.2.2.2.1
        have hTE9C : TE cC 9 = q + 1 := by rw [TE_nine_eq, hC9]
        have hBE1C : BE cC 1 = q + 1 := by
          have := (BE_expand cC).2.1; lia
        have hc70 : pairCount cC 7 0 = 0 := pairCount_eq_zero_of_right_zero hC0
        have hc81 : pairCount cC 8 1 = 0 := by
          apply pairCount_eq_zero_of_le_bot; rw [TS_eight_eq]; lia
        have hc92 : pairCount cC 9 2 = 0 := by
          apply pairCount_eq_zero_of_le_top; rw [BS_two_eq]; lia
        have hTE6C : TE cC 6 = L + q - cC 5 := by
          have := TE_five_eq cC; lia
        have hBS4C : BS cC 4 = L - cC 4 := by rw [BE_eq_BS_add] at hBC4; lia
        have hc20 : pairCount cC 2 0 = 0 := pairCount_eq_zero_of_right_zero hC0
        have hc31 : pairCount cC 3 1 = 0 := by
          apply pairCount_eq_zero_of_le_bot
          have : TE cC 9 ≤ TS cC 3 := TS_anti (by lia); lia
        have hc42 : pairCount cC 4 2 = 0 := by
          apply pairCount_eq_zero_of_le_bot
          have h1 : BE cC 2 ≤ BS cC 4 := BS_mono (by lia)
          have h2' : TE cC 5 ≤ TS cC 4 := TS_anti (by lia)
          lia
        have hc53 : pairCount cC 5 3 = 0 := by
          apply pairCount_eq_zero_of_le_bot
          have h1 : BE cC 3 = BS cC 4 := rfl
          have h2' : TS cC 5 = TE cC 6 := rfl
          lia
        have hc64 : pairCount cC 6 4 ≤ q := by unfold pairCount; lia
        have hc75 : pairCount cC 7 5 = 0 := by
          apply pairCount_eq_zero_of_le_top
          have h1 : TE cC 7 ≤ TE cC 6 := TE_anti (by lia)
          have h2' : BS cC 5 = BE cC 4 := rfl
          lia
        have hc86 : pairCount cC 8 6 = 0 := by
          apply pairCount_eq_zero_of_le_top
          have h1 : TE cC 8 ≤ TE cC 6 := TE_anti (by lia)
          have h2' : BE cC 4 ≤ BS cC 6 := BS_mono (by lia)
          lia
        have hc97 : pairCount cC 9 7 = 0 := by
          apply pairCount_eq_zero_of_le_top
          have h1 : TE cC 9 ≤ TE cC 6 := TE_anti (by lia)
          have h2' : BE cC 4 ≤ BS cC 7 := BS_mono (by lia)
          lia
        rw [h7C, h2C, hc70, hc81, hc92, hc20, hc31, hc42, hc53, hc75, hc86, hc97] at hCD2
        lia
      exact stage3_s0_22a hqpos hD0 hD2pos hb3pos hb4_eq (by lia) hD6 hD7 hD8 hD9 hL_D
        hb1_ge_q hb2_le hC4_eq (by lia)
    · -- Subcases 2.2b & 2.2d: b4 = q, b3 = 0 -> minDiff cD ∈ {3, 4}
      clear hm8D
      have hb3_0 : cD 3 = 0 := by lia
      have hdC3 : diffMult cC 3 = 0 := by lia
      have hdC6 : diffMult cC 6 = 0 := by lia
      by_cases hb2_le : cD 2 ≤ q + 1
      · exact stage3_s0_22bd_le hqpos hD0 hD2pos hb3_0 hb4_eq (by lia) (by lia) hD7 hD8 hD9
          hL_D hb2_le hC5_ge_q1 hDC5
      · -- b2 ≥ q + 2: forces minDiff cD = 3, cC 3 ≥ q + 1, pairCount cC 6 3 > 0
        have hLD3 : minDiff cD = 3 := by
          obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
            exists_last_pair hDC.validIn hDC.ell_pos
          clear hCD hDC h2 hMC hLC hMD hLDlo hLDhi hC0 hC9 hm9D hdC9 hCD2 hCD3 hCD4 hBC4 hTC5
            hdD1 hDC5 hC5_ge_C4 hC5_ge_q1 hm1C hd2_le hC8_dm hC1_dm hm8C hMaster hb4_le_q hdC3 hdC6
          have hbD4 : bD = 4 := by
            have hBS4 : BS cD 4 = L - q := by rw [BE_eq_BS_add] at hBD4; lia
            by_cases hlt : bD < 4
            · have : BE cD bD ≤ BS cD 4 := BS_mono (by lia); lia
            · by_cases hgt : 4 < bD
              · have : BE cD 4 ≤ BS cD bD := BS_mono (by lia); lia
              · lia
          have hTE7 : TE cD 7 = L := by rw [TE_eq_TS_add (by lia), TS_7, hD7, hD8, hD9]; lia
          have hTS7 : TS cD 7 = q + cD 1 + 2 := by rw [TS_7, hD8, hD9]; lia
          have htD7 : tD = 7 := by
            by_cases hlt : tD < 7
            · have : TE cD 7 ≤ TS cD tD := TS_anti (by lia); lia
            · by_cases hgt : 7 < tD
              · have : TE cD tD ≤ TS cD 7 := TE_anti (by lia); lia
              · lia
          lia
        have hd2_0 : d2 = 0 := by rw [hd2_def, if_neg (by lia)]
        have hDC2 := hDC.count_eq 2 (by decide)
        have hDC3 := hDC.count_eq 3 (by decide)
        have hDC6 := hDC.count_eq 6 (by decide)
        have hDC7 := hDC.count_eq 7 (by decide)
        rw [hMD, hLD3] at hDC2 hDC3 hDC6 hDC7
        norm_num at hDC2 hDC3 hDC6 hDC7
        have hp74 : pairCount cD 7 4 = q := by
          rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_7, BS_4, hD0, hb3_0, hb4_eq, hD7, hD8, hD9]; lia
        have hp82 : 2 ≤ pairCount cD 8 2 := by
          rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_8, BS_2, hD0, hD8, hD9]; lia
        have hle3 : pairCount cD 7 4 ≤ diffMult cD 3 := pairCount_le_diffMult (by lia) (by lia)
        have hle6 : pairCount cD 8 2 ≤ diffMult cD 6 := pairCount_le_diffMult (by lia) (by lia)
        have ha3_ge : q + 1 ≤ cC 3 := by lia
        have hC6_eq : cC 6 = cC 3 + 1 := by lia
        have hC7_eq : cC 7 + 1 = cC 2 := by lia
        have hpC63 : pairCount cC 6 3 = 0 :=
          pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC3
        rw [pairCount, TE_eq_TS_add (by lia), BE_eq_BS_add, TS_6, BS_3, hC0, hC6_eq, hC9] at hpC63
        clear hCD hDC h2 hell hMC hLC hMD hLDlo hLDhi hD0 hD9 hm9D hdC9 hCD2 hCD3 hCD4 hD8 hD2pos
          hD7 hD6 hD5 hBD4 hTD5 hL_D hLD4 hBC4 hTC5 hdD1 hDC5 hC5_ge_C4 hm1C hd2_le hm8C hMaster
          hb4_le_q hb4_eq hb3pos hb3_0 hdC3 hdC6 hb2_le hLD3 hDC2 hDC3 hDC6 hDC7 hp74 hp82 hle3 hle6
        lia
  · -- Case II: b4 = 0, b3 ≥ 1 (Subcases 2.2e and 2.2c -> Family 2!)
    have hdC4 : diffMult cC 4 = 0 := by lia
    have hdC5 : diffMult cC 5 = 0 := by lia
    have hpC83 : pairCount cC 8 3 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC5
    have hpC84 : pairCount cC 8 4 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC4
    have hpC72 : pairCount cC 7 2 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC5
    have hpC73 : pairCount cC 7 3 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC4
    have hpC94 : pairCount cC 9 4 = 0 :=
      pairCount_eq_zero_of_diffMult_eq_zero (by lia) (by lia) hdC5
    -- Force b3 ≥ q from exists_midDigit on D
    have hb3_ge_q : q ≤ cD 3 := by
      obtain ⟨mD, hm10, hTSm, hBSm⟩ := exists_midDigit hDC.validIn (by lia)
      clear hCD hDC h2 hMC hLC hMD hLDlo hLDhi hC0 hC9 hm9D hdC9 hCD2 hCD3 hCD4 hBC4 hTC5
        hdD1 hDC5 hC5_ge_C4 hC5_ge_q1 hm1C hm8D hd2_le hC8_dm hC1_dm hm8C hMaster hb4_le_q
        hdC4 hdC5 hpC83 hpC84 hpC72 hpC73 hpC94
      have hm6 : mD = 6 := by
        have hBS7 : BS cD 7 = L + cD 3 := by
          rw [BS_7]; lia
        have hTS5 : TS cD 5 = L + q := by
          have := TE_eq_TS_add (c := cD) (by decide : 5 < 10); lia
        have hm_le6 : mD ≤ 6 := by
          by_contra hgt; have : BS cD 7 ≤ BS cD mD := BS_mono (by lia); lia
        have hm_ge6 : 6 ≤ mD := by
          by_contra hlt; have : TS cD 5 ≤ TS cD mD := TS_anti (by lia); lia
        lia
      rw [hm6] at hTSm
      have h5 := TE_five_eq cD
      have h6 := TE_eq_TS_add (c := cD) (by decide : 6 < 10)
      lia
    -- Last pair of D has bD = 3, tD = 3 + minDiff cD ∈ {6, 7}, so minDiff cD ∈ {3, 4}
    obtain ⟨tD, bD, hbt, ht10, htb, hTSt, hTEt, hBSb, hBEb⟩ :=
      exists_last_pair hDC.validIn hDC.ell_pos
    have hbD3 : bD = 3 := by
      clear hCD hDC h2 hMC hLC hMD hLDlo hLDhi hC0 hC9 hm9D hdC9 hCD2 hCD3 hCD4 hBC4 hTC5
        hdD1 hDC5 hC5_ge_C4 hC5_ge_q1 hm1C hm8D hd2_le hC8_dm hC1_dm hm8C hMaster hb4_le_q
        hdC4 hdC5 hpC83 hpC84 hpC72 hpC73 hpC94
      have hBE3 : BE cD 3 = L := by rw [BE_four_eq] at hBD4; lia
      have hBS3 : BS cD 3 = L - cD 3 := by rw [BE_eq_BS_add] at hBE3; lia
      by_cases hlt : bD < 3
      · have : BE cD bD ≤ BS cD 3 := BS_mono (by lia); lia
      · by_cases hgt : 3 < bD
        · have : BE cD 3 ≤ BS cD bD := BS_mono (by lia); lia
        · lia
    have hLD_ge3 : 3 ≤ minDiff cD := by
      clear hCD hDC h2 hMC hLC hMD hLDhi hC0 hC9 hm9D hdC9 hCD2 hCD3 hCD4 hBC4 hTC5
        hdD1 hDC5 hC5_ge_C4 hC5_ge_q1 hm1C hm8D hd2_le hC8_dm hC1_dm hm8C hMaster hb4_le_q
        hdC4 hdC5 hpC83 hpC84 hpC72 hpC73 hpC94
      by_contra hlt
      have ht5 : tD = 5 := by lia
      rw [ht5] at hTSt hTEt
      have := TE_eq_TS_add (c := cD) (by decide : 5 < 10)
      lia
    have hd2_0 : d2 = 0 := by rw [hd2_def, if_neg (by lia)]
    have hL_C : cC 1 + cC 2 + cC 3 + cC 4 = L := by
      have := (BE_expand cC).2.2.2.2.1; clear hm8D; lia
    by_cases hLD4' : minDiff cD = 4
    · -- Subcase 2.2e: minDiff cD = 4 -> b3 = q, b2 ≥ 2 -> contradiction
      exfalso
      have hDC2 := hDC.count_eq 2 (by decide)
      have hDC3 := hDC.count_eq 3 (by decide)
      have hDC4 := hDC.count_eq 4 (by decide)
      have hDC6 := hDC.count_eq 6 (by decide)
      have hDC7 := hDC.count_eq 7 (by decide)
      rw [hMD, hLD4'] at hDC2 hDC3 hDC4 hDC6 hDC7
      norm_num at hDC2 hDC3 hDC4 hDC6 hDC7
      have hb3_and_b2 : cD 3 = q ∧ 2 ≤ cD 2 := by
        clear hCD hDC h2 hMC hLC hMD hLDlo hLDhi hC0 hC9 hm9D hdC9 hCD2 hCD3 hCD4 hBC4 hTC5
          hdD1 hDC5 hC5_ge_C4 hC5_ge_q1 hm1C hm8D hd2_le hC8_dm hC1_dm hm8C hMaster hb4_le_q
          hdC4 hdC5 hpC83 hpC84 hpC72 hpC73 hpC94 hL_C hDC2 hDC3 hDC4 hDC6 hDC7
        have htD7 : tD = 7 := by lia
        rw [htD7] at hTSt hTEt
        have hTE7D : TE cD 7 = L + q - cD 3 := by
          have h5 := TE_five_eq cD
          have h6 := TE_six_eq cD
          lia
        have hb3_eq : cD 3 = q := by lia
        have hb2_ge2 : 2 ≤ cD 2 := by
          have := TE_eq_TS_add (c := cD) (by decide : 7 < 10); lia
        exact ⟨hb3_eq, hb2_ge2⟩
      have hb3_eq : cD 3 = q := hb3_and_b2.1
      have hb2_ge2 : 2 ≤ cD 2 := hb3_and_b2.2
      clear hb3_and_b2
      have hC7_eq : cC 7 = cC 2 := by clear hm8D; lia
      have hC3_pos : 1 ≤ cC 3 := by clear hm8D; lia
      have hC6_eq : cC 6 = cC 3 - 1 := by clear hm8D; lia
      have hC5_eq : cC 5 = cC 4 + 1 := by clear hm8D; lia
      have hC4_ge_q : q ≤ cC 4 := by clear hm8D; lia
      exact stage3_s0_22e hqpos hD0 hb2_ge2 hb3_eq hb4_0 (by clear hm8D; lia) (by clear hm8D; lia) hD7 hD8 hD9 hL_D
        hC0 (by rw [hC1_dm, hd2_0, add_zero]; exact congrArg (· + 1) hm8D) hC3_pos hC4_ge_q hC5_eq hC6_eq hC7_eq (hC8_dm.trans hm8D) hC9 hL_C
        (by clear hm8D; lia) (by clear hm8D; lia) hpC83 hpC84 hpC72 hpC73 hpC94
    · -- Subcase 2.2c: minDiff cD = 3 -> b3 ≥ q + 1 -> FAMILY 2!
      have hLD3 : minDiff cD = 3 := by lia
      have hDC2 := hDC.count_eq 2 (by decide)
      have hDC3 := hDC.count_eq 3 (by decide)
      have hDC4 := hDC.count_eq 4 (by decide)
      have hDC6 := hDC.count_eq 6 (by decide)
      have hDC7 := hDC.count_eq 7 (by decide)
      rw [hMD, hLD3] at hDC2 hDC3 hDC4 hDC6 hDC7
      norm_num at hDC2 hDC3 hDC4 hDC6 hDC7
      have hb3_ge : q + 1 ≤ cD 3 := by
        clear hCD hDC h2 hMC hLC hMD hLDlo hLDhi hC0 hC9 hm9D hdC9 hCD2 hCD3 hCD4 hBC4 hTC5
          hdD1 hDC5 hC5_ge_C4 hC5_ge_q1 hm1C hm8D hd2_le hC8_dm hC1_dm hm8C hMaster hb4_le_q
          hdC4 hdC5 hpC83 hpC84 hpC72 hpC73 hpC94 hL_C hDC2 hDC3 hDC4 hDC6 hDC7
        have htD6 : tD = 6 := by lia
        rw [htD6] at hTSt
        have h5 := TE_five_eq cD
        have h6 := TE_eq_TS_add (c := cD) (by decide : 6 < 10)
        lia
      have hC2_pos : 1 ≤ cC 2 := by clear hm8D; lia
      have hC7_eq : cC 7 = cC 2 - 1 := by clear hm8D; lia
      have hC6_eq : cC 6 = cC 3 + 1 := by clear hm8D; lia
      have hC4_eq : cC 4 = cC 5 := by clear hm8D; lia
      have hdD2 : diffMult cD 2 = 0 := diffMult_eq_zero_of_lt_minDiff (by lia) (by lia)
      exact stage3_s0_22c hCD.validIn hDC.validIn hn_eq hqpos hD0 hD2pos hb3_ge hb4_0 (by lia)
        hD6 hD7 hD8 hD9 hL_D hC0 (by rw [hC1_dm, hd2_0, add_zero]; exact congrArg (· + 1) hm8D) hC2_pos hC4_eq hC5_ge_q1 hC6_eq hC7_eq (hC8_dm.trans hm8D) hC9 hL_C
        (by clear hm8D; lia) (by clear hm8D; lia) (by clear hm8D; lia) (by clear hm8D; lia) hpC83 hpC84 hpC72 hpC73 hpC94

/-- Stage 3 (Stan Dolan): Different smallest digits (WLOG `minDigit cD < minDigit cC`)
    forces Family 2. -/
theorem cycle_diff_minDigit_is_fam2 {n : ℕ} {cC cD : ℕ → ℕ}
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (_hne : cC ≠ cD)
    (h2 : 2 ≤ ell cC) (hell : ell cC = ell cD)
    (h9C : 0 < cC 9) (h9D : 0 < cD 9)
    (hs : minDigit cD < minDigit cC)
    (hD1 : cD (minDigit cD) = 1) (hC0 : cC (minDigit cD) = 0)
    (hLC : minDiff cC = minDigit cD + 1) :
    InClassifiedFamily n cC cD := by
  set s := minDigit cD
  have h2L : 2 * ell cC ≤ n := two_mul_ell_le hCD.validIn
  have hn_pos : 0 < n := by lia
  have hminC := minDigit_spec hCD.validIn hn_pos
  have hminD := minDigit_spec hDC.validIn hn_pos
  have hmaxC : maxDigit cC = 9 := maxDigit_eq_nine_of_pos h9C
  have hmaxD : maxDigit cD = 9 := maxDigit_eq_nine_of_pos h9D
  have hMDspec := maxDiff_eq_maxDigit_sub_minDigit hDC.validIn hDC.ell_pos
  have hMCspec := maxDiff_eq_maxDigit_sub_minDigit hCD.validIn hCD.ell_pos
  rw [hmaxD] at hMDspec
  rw [hmaxC] at hMCspec
  have hMD : maxDiff cD = 9 - s := hMDspec.1
  have hmMD : diffMult cD (9 - s) = 1 := by
    rw [← hMD, hMDspec.2, hD1]; lia
  -- From hDC.present_digits: 0 < cC (10 - (9 - s)) = cC (s + 1), forcing minDigit cC = s + 1
  have hpresD := hDC.present_digits (by lia)
  have hCsp1_pos : 0 < cC (s + 1) := by
    have h10 : 10 - maxDiff cD = s + 1 := by lia
    rw [← h10]; exact hpresD.2.1
  have hminC_eq : minDigit cC = s + 1 := by
    have hle := minDigit_le_of_pos hCD.validIn hCsp1_pos
    lia
  have hMC : maxDiff cC = 8 - s := by lia
  have hmbC := maxDiff_bounds hCD.ell_pos
  have hmbD := maxDiff_bounds hDC.ell_pos
  have hs_le3 : s ≤ 3 := by lia
  -- cD 9 = n - 2 * ell cC, so 1 ≤ n - 2 * ell cC
  have hCD9 := hCD.count_eq 9 (by decide)
  have hdC9 : diffMult cC 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
  have hdC0 : diffMult cC 0 = 0 := diffMult_zero cC
  rw [hMC, hLC, if_neg (by lia : 9 ≠ 9 - (8 - s)), if_neg (by lia : 9 ≠ s + 1),
    if_pos rfl, if_neg (by lia : 9 ≠ 10 - (8 - s)), if_neg (by lia : 9 ≠ s + 1 - 1)] at hCD9
  norm_num [hdC0] at hCD9
  have hD9 : cD 9 = n - 2 * ell cC := by lia
  have hqpos : 1 ≤ n - 2 * ell cC := by lia
  -- Bounds on minDiff cD: s + 2 ≤ minDiff cD ≤ 8 - s
  have hLDlo : s + 2 ≤ minDiff cD := by
    have hpos := hpresD.2.2.1
    by_contra hlt
    have := hminC.2.2 (minDiff cD - 1) (by lia)
    lia
  have hLDhi : minDiff cD ≤ 8 - s := by
    by_contra hgt
    have heq : minDiff cD = 9 - s := by lia
    have hsum : ell cD = diffMult cD (9 - s) := by
      rw [ell, Finset.sum_eq_single (9 - s)]
      · intro d hd hne
        rw [Finset.mem_Ico] at hd
        by_cases hlt' : d < minDiff cD
        · exact diffMult_eq_zero_of_lt_minDiff hd.1 hlt'
        · exact diffMult_eq_zero_of_gt_maxDiff (by lia)
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_Ico]; lia
    lia
  -- cC 9 from hDC.count_eq 9
  have hDC9 := hDC.count_eq 9 (by decide)
  have hdD0 : diffMult cD 0 = 0 := diffMult_zero cD
  rw [hMD, ← hell, if_neg (by lia : 9 ≠ 9 - (9 - s)), if_neg (by lia : 9 ≠ minDiff cD),
    if_pos rfl, if_neg (by lia : 9 ≠ 10 - (9 - s)), if_neg (by lia : 9 ≠ minDiff cD - 1)] at hDC9
  norm_num [hdD0] at hDC9
  have hC9_eq : cC 9 = diffMult cD 9 + (n - 2 * ell cC) := by lia
  -- Split on s ∈ {0, 1, 2, 3}
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by lia
  rcases hs_cases with hs0 | hs1 | hs2 | hs3
  · -- s = 0 -> Family 2!
    rw [hs0] at hMC hLC hMD hLDlo hLDhi hD1 hC0 hmMD
    norm_num at hMC hLC hMD hLDlo hLDhi hmMD
    exact stage3_s0 hCD hDC h2 hell hMC hLC hMD hLDlo hLDhi hD1 hC0 hD9 (by lia) hmMD hqpos
  · -- s = 1 -> False
    exfalso
    have hdD9 : diffMult cD 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
    have hqlt := q_lt_ell_of_s_pos hCD hDC hell (by lia) (by lia) hMD hLC (by lia)
    have hD0 : cD 0 = 0 := hminD.2.2 0 (by lia)
    have hC0' : cC 0 = 0 := hminC.2.2 0 (by lia)
    rw [hs1] at hMC hLC hMD hLDlo hLDhi hD1 hC0 hmMD
    norm_num at hMC hLC hMD hLDlo hLDhi hmMD
    exact stage3_s1 hCD hDC h2 hell hMC hLC hMD hLDlo hLDhi hD0 hD1 hC0' hC0 hD9 (by lia) hmMD hqpos hqlt
  · -- s = 2 -> False
    exfalso
    have hdD9 : diffMult cD 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
    have hqlt := q_lt_ell_of_s_pos hCD hDC hell (by lia) (by lia) hMD hLC (by lia)
    rw [hs2] at hMC hLC hLDlo
    norm_num at hMC hLC hLDlo
    exact stage3_s2 hCD hDC hell hMC hLC hLDlo hD9 hqlt
  · -- s = 3 -> False
    exfalso
    have hdD9 : diffMult cD 9 = 0 := diffMult_eq_zero_of_gt_maxDiff (by lia)
    have hqlt := q_lt_ell_of_s_pos hCD hDC hell (by lia) (by lia) hMD hLC (by lia)
    have hD0 : cD 0 = 0 := hminD.2.2 0 (by lia)
    have hD1' : cD 1 = 0 := hminD.2.2 1 (by lia)
    have hD2 : cD 2 = 0 := hminD.2.2 2 (by lia)
    rw [hs3] at hMC hLC hMD hLDlo hLDhi hD1 hmMD
    norm_num at hMC hLC hMD hLDlo hLDhi hmMD
    exact stage3_s3 hCD hDC hell hMC hLC hMD (by lia) hD0 hD1' hD2 hD1 hD9 hmMD hqpos hqlt


section
open PowerSeries

/-!
## 5. Kimura Generating Function Coefficient Identity (from verified GfCoeffB)
-/

def count3Set (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun t => 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n)

def count3 (n : ℕ) : ℕ :=
  (count3Set n).card

lemma mem_count3Set {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ count3Set n ↔ 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n := by
  rcases t with ⟨a, b, c⟩
  simp only [count3Set, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, h⟩ <;> lia

lemma inv_one_sub_X_pow_eq (k : ℕ) (hk : 0 < k) :
    (1 - (X : ℚ⟦X⟧) ^ k)⁻¹ = PowerSeries.mk (fun n => if k ∣ n then 1 else 0) := by
  have hc : constantCoeff (1 - (X : ℚ⟦X⟧) ^ k) ≠ 0 := by
    simp [map_sub, PowerSeries.constantCoeff_X, zero_pow hk.ne']
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : k ≤ n
  · rw [if_pos hn, if_neg (by lia : n ≠ 0)]
    have hdiv : k ∣ n - k ↔ k ∣ n := by
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by rw [Nat.mul_succ]; lia⟩
      · rintro ⟨m, hm⟩
        rcases m with _ | m
        · simp at hm; lia
        · exact ⟨m, by rw [Nat.mul_succ] at hm; lia⟩
    by_cases hd : k ∣ n
    · rw [if_pos hd, if_pos (hdiv.mpr hd), sub_self]
    · rw [if_neg hd, if_neg (mt hdiv.mp hd), sub_self]
  · rw [if_neg hn, sub_zero]
    by_cases h0 : n = 0
    · subst h0
      simp
    · have hnd : ¬ k ∣ n := by
        rintro ⟨m, hm⟩
        rcases m with _ | m
        · simp at hm; lia
        · rw [Nat.mul_succ] at hm; lia
      rw [if_neg hnd, if_neg h0]

lemma coeff_inv_one_sub_X_pow_mul (k : ℕ) (hk : 0 < k) (ψ : ℚ⟦X⟧) (f : ℕ → ℕ)
    (m N : ℕ) (hmN : m ≤ N) (hψ : ∀ j ≤ m, PowerSeries.coeff j ψ = (f j : ℚ)) :
    PowerSeries.coeff m ((1 - (X : ℚ⟦X⟧) ^ k)⁻¹ * ψ) =
    ((∑ a ∈ Finset.range (N + 1), if k * a ≤ m then f (m - k * a) else 0 : ℕ) : ℚ) := by
  rw [inv_one_sub_X_pow_eq k hk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.mk fun n => if k ∣ n then (1 : ℚ) else 0) *
      PowerSeries.coeff j ψ)]
  simp only [Nat.succ_eq_add_one]
  have h1 :
      (∑ i ∈ Finset.range (m + 1),
        PowerSeries.coeff i (PowerSeries.mk fun n => if k ∣ n then (1 : ℚ) else 0) *
          PowerSeries.coeff (m - i) ψ) =
      ((∑ i ∈ Finset.range (m + 1), if k ∣ i then f (m - i) else 0 : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_mk, hψ (m - i) (Nat.sub_le m i)]
    by_cases hd : k ∣ i
    · simp [hd]
    · simp [hd]
  rw [h1]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => k * a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨by lia, dvd_mul_right k a⟩
  · intro a₁ _ a₂ _ h
    exact mul_left_cancel₀ hk.ne' h
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi.2 with ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have ha_le : a ≤ k * a := by nlinarith
    exact ⟨by lia, by lia⟩
  · intro a _
    rfl

lemma coeff_term2 (n : ℕ) :
    PowerSeries.coeff n ((X : ℚ⟦X⟧) ^ 13 * (1 - X ^ 2)⁻¹) =
    ((if 13 ≤ n ∧ Odd n then 1 else 0 : ℕ) : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul', inv_one_sub_X_pow_eq 2 (by lia), PowerSeries.coeff_mk]
  by_cases h1 : 13 ≤ n
  · rw [if_pos h1]
    have hiff : 2 ∣ n - 13 ↔ Odd n := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 6, by lia⟩
      · rintro ⟨k, hk⟩
        exact ⟨k - 6, by lia⟩
    by_cases h2 : Odd n
    · simp [h1, h2, hiff.mpr h2]
    · simp [h1, h2, mt hiff.mp h2]
  · simp [h1]

lemma coeff_term3 (n : ℕ) :
    PowerSeries.coeff n ((X : ℚ⟦X⟧) ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹) =
    (count3 n : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hn : 16 ≤ n
  · rw [if_pos hn]
    have hinv : ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ =
        (1 - X ^ 7)⁻¹ * ((1 - X ^ 9)⁻¹ * (1 - X ^ 14)⁻¹) := by
      rw [PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev]
      ring
    rw [hinv]
    have h14 : ∀ j ≤ n, PowerSeries.coeff j (1 - (X : ℚ⟦X⟧) ^ 14)⁻¹ =
        ((∑ c ∈ Finset.range (n + 1), if 14 * c = j then 1 else 0 : ℕ) : ℚ) := by
      intro j hj
      have hmul := coeff_inv_one_sub_X_pow_mul 14 (by lia) 1
        (fun r => if r = 0 then 1 else 0) j n hj
        (fun r _ => by rw [PowerSeries.coeff_one]; split_ifs <;> simp)
      rw [mul_one] at hmul
      rw [hmul]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> lia
    have h914 : ∀ j ≤ n, PowerSeries.coeff j ((1 - (X : ℚ⟦X⟧) ^ 9)⁻¹ * (1 - X ^ 14)⁻¹) =
        ((∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          if 9 * b + 14 * c = j then 1 else 0 : ℕ) : ℚ) := by
      intro j hj
      rw [coeff_inv_one_sub_X_pow_mul 9 (by lia) (1 - (X : ℚ⟦X⟧) ^ 14)⁻¹
        (fun r => ∑ c ∈ Finset.range (n + 1), if 14 * c = r then 1 else 0) j n hj
        (fun r hr => h14 r (by lia))]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h9 : 9 * b ≤ j
      · rw [if_pos h9]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> lia
      · rw [if_neg h9]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs <;> lia
    rw [coeff_inv_one_sub_X_pow_mul 7 (by lia)
      ((1 - (X : ℚ⟦X⟧) ^ 9)⁻¹ * (1 - X ^ 14)⁻¹)
      (fun r => ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        if 9 * b + 14 * c = r then 1 else 0)
      (n - 16) n (by lia)
      (fun r hr => h914 r (by lia))]
    congr 1
    have hcount : count3 n =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          if 16 + 7 * a + 9 * b + 14 * c = n then 1 else 0 := by
      have hboole :
          (∑ t ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
            if 16 + 7 * t.1 + 9 * t.2.1 + 14 * t.2.2 = n then (1 : ℕ) else 0) = count3 n := by
        simp [count3, count3Set]
      rw [← hboole, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_product]
    rw [hcount]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h7 : 7 * a ≤ n - 16
    · rw [if_pos h7]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> lia
    · rw [if_neg h7]
      symm
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      split_ifs <;> lia
  · rw [if_neg hn]
    have hempty : count3Set n = ∅ := by
      rw [count3Set, Finset.filter_eq_empty_iff]
      intro t _
      rcases t with ⟨a, b, c⟩
      lia
    simp [count3, hempty]

lemma kimura_coeff_eq (n : ℕ) :
    PowerSeries.coeff n ((X : ℚ⟦X⟧) ^ 5 + X ^ 13 * (1 - X ^ 2)⁻¹ +
      X ^ 16 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹) =
    (((if n = 5 then 1 else 0) + (if 13 ≤ n ∧ Odd n then 1 else 0) + count3 n : ℕ) : ℚ) := by
  rw [map_add, map_add, PowerSeries.coeff_X_pow, coeff_term2, coeff_term3]
  split_ifs <;> push_cast <;> ring

/-!
## 6. Stage 4: Closing `OMA.R_oeis_a164734_R1.H2` from Classification
-/

def tagFinset (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (if n = 5 then {(0, 0, 0, 0)} else ∅) ∪
  (if 13 ≤ n ∧ Odd n then {(1, 0, 0, 0)} else ∅) ∪
  (count3Set n).image (fun t => (2, t.1, t.2.1, t.2.2))

def tagOf (n x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if n = 5 then (0, 0, 0, 0)
  else if digitCount x 0 = 1 ∨ digitCount (kap x) 0 = 1 then (1, 0, 0, 0)
  else
    let z := digitCount x 9
    let v1 := digitCount x 2 - z
    let v2 := digitCount (kap x) 2 - z
    let u := min v1 v2
    let v := max v1 v2
    (2, v - u - 1, z - u - v - 1, u)

lemma card_tagFinset (n : ℕ) :
    (tagFinset n).card =
      (if n = 5 then 1 else 0) + (if 13 ≤ n ∧ Odd n then 1 else 0) + count3 n := by
  set S0 : Finset (ℕ × ℕ × ℕ × ℕ) := if n = 5 then {(0, 0, 0, 0)} else ∅
  set S1 : Finset (ℕ × ℕ × ℕ × ℕ) := if 13 ≤ n ∧ Odd n then {(1, 0, 0, 0)} else ∅
  set S2 : Finset (ℕ × ℕ × ℕ × ℕ) := (count3Set n).image (fun t => (2, t.1, t.2.1, t.2.2))
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    simp only [S0, S1] at hp0 hp1
    split_ifs at hp0 <;> split_ifs at hp1 <;> simp at hp0 hp1
    rw [hp0] at hp1; norm_num at hp1
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro p hp01 hp2
    simp only [Finset.mem_union, S0, S1, S2, Finset.mem_image] at hp01 hp2
    rcases hp2 with ⟨t, _, rfl⟩
    rcases hp01 with hp0 | hp1
    · split_ifs at hp0 <;> simp at hp0
    · split_ifs at hp1 <;> simp at hp1
  have hc0 : S0.card = if n = 5 then 1 else 0 := by
    simp only [S0]; split_ifs <;> simp
  have hc1 : S1.card = if 13 ≤ n ∧ Odd n then 1 else 0 := by
    simp only [S1]; split_ifs <;> simp
  have hc2 : S2.card = count3 n := by
    simp only [S2, count3]
    apply Finset.card_image_of_injective
    intro t1 t2 h
    rcases t1 with ⟨a1, b1, c1⟩
    rcases t2 with ⟨a2, b2, c2⟩
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)
  change (S0 ∪ S1 ∪ S2).card = _
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]

private lemma tagOf_spec {n x : ℕ}
    (hFam : InClassifiedFamily n (digitCount x) (digitCount (kap x))) :
    tagOf n x ∈ tagFinset n ∧
    ((tagOf n x = (0, 0, 0, 0) ∧
        ((digitCount x = fam1CountVecA ∧ digitCount (kap x) = fam1CountVecB) ∨
         (digitCount x = fam1CountVecB ∧ digitCount (kap x) = fam1CountVecA))) ∨
     (tagOf n x = (1, 0, 0, 0) ∧
        ∃ k, n = 2 * k + 13 ∧
        ((digitCount x = fam2CountVecA k ∧ digitCount (kap x) = fam2CountVecB k) ∨
         (digitCount x = fam2CountVecB k ∧ digitCount (kap x) = fam2CountVecA k))) ∨
     (∃ u v z, u < v ∧ u + v < z ∧ 9 * z = n + 2 * u + 2 * v ∧
        tagOf n x = (2, v - u - 1, z - u - v - 1, u) ∧
        ((digitCount x = fam3CountVec z u v ∧ digitCount (kap x) = fam3CountVec z v u) ∨
         (digitCount x = fam3CountVec z v u ∧ digitCount (kap x) = fam3CountVec z u v)))) := by
  rcases hFam with ⟨hn5, hpair⟩ | ⟨k, hnk, hpair⟩ | ⟨u, v, z, huv, huvz, h9z, hpair⟩
  · have htag : tagOf n x = (0, 0, 0, 0) := by simp [tagOf, hn5]
    refine ⟨?_, Or.inl ⟨htag, hpair⟩⟩
    rw [htag]; simp [tagFinset, hn5]
  · have hn5 : n ≠ 5 := by lia
    have hodd : 13 ≤ n ∧ Odd n := ⟨by lia, ⟨k + 6, by lia⟩⟩
    have h0 : digitCount x 0 = 1 ∨ digitCount (kap x) 0 = 1 := by
      rcases hpair with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · right; rw [hB]; rfl
      · left; rw [hB]; rfl
    have htag : tagOf n x = (1, 0, 0, 0) := by simp [tagOf, hn5, h0]
    refine ⟨?_, Or.inr (Or.inl ⟨htag, k, hnk, hpair⟩)⟩
    rw [htag]; simp [tagFinset, hodd]
  · have hn16 : 16 ≤ n := by lia
    have hn5 : n ≠ 5 := by lia
    have h0 : ¬ (digitCount x 0 = 1 ∨ digitCount (kap x) 0 = 1) := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [fam3CountVec]
      · rw [h1, h2]; simp [fam3CountVec]
    have htag : tagOf n x = (2, v - u - 1, z - u - v - 1, u) := by
      unfold tagOf
      rw [if_neg hn5, if_neg h0]
      dsimp only
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        simp only [fam3CountVec]
        have hmin : min (z + v - z) (z + u - z) = u := by lia
        have hmax : max (z + v - z) (z + u - z) = v := by lia
        rw [hmin, hmax]
      · rw [h1, h2]
        simp only [fam3CountVec]
        have hmin : min (z + u - z) (z + v - z) = u := by lia
        have hmax : max (z + u - z) (z + v - z) = v := by lia
        rw [hmin, hmax]
    refine ⟨?_, Or.inr (Or.inr ⟨u, v, z, huv, huvz, h9z, htag, hpair⟩)⟩
    rw [htag]
    simp only [tagFinset, Finset.mem_union, Finset.mem_image]
    right
    refine ⟨(v - u - 1, z - u - v - 1, u), ?_, rfl⟩
    rw [mem_count3Set]
    dsimp only
    lia

/-- Stage 4: Closing `OMA.R_oeis_a164734_R1.H2` from the classification + `kap` bridge. -/
theorem h2_of_classification
    (hDet : ∀ x y, (∀ d < 10, digitCount x d = digitCount y d) → kap x = kap y)
    (hStep : ∀ n x, x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) →
      kap x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) →
      KapStep n (digitCount x) (digitCount (kap x)))
    (hClass : ∀ n cC cD, KapStep n cC cD → KapStep n cD cC → cC ≠ cD →
      InClassifiedFamily n cC cD) :
    OMA.R_oeis_a164734_R1.H2 := by
  intro n
  rw [kimura_coeff_eq n, ← card_tagFinset n]
  exact_mod_cast (show a n ≤ (tagFinset n).card by
    unfold a
    set S := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
      (fun x => kap x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧ x < kap x ∧ kap (kap x) = x)
    have hFamOf : ∀ x ∈ S, InClassifiedFamily n (digitCount x) (digitCount (kap x)) := by
      intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxIco, hyIco, hlt, hkap2⟩
      have hCD := hStep n x hxIco hyIco
      have hDC := hStep n (kap x) hyIco (by rw [hkap2]; exact hxIco)
      rw [hkap2] at hDC
      have hne : digitCount x ≠ digitCount (kap x) := by
        intro heq
        have hkeq := hDet x (kap x) (fun d _ => congrFun heq d)
        lia
      exact hClass n (digitCount x) (digitCount (kap x)) hCD hDC hne
    refine Finset.card_le_card_of_injOn (tagOf n) ?_ ?_
    · intro x hx
      exact (tagOf_spec (hFamOf x hx)).1
    · intro x1 hx1 x2 hx2 htag
      have h1 := (tagOf_spec (hFamOf x1 hx1)).2
      have h2 := (tagOf_spec (hFamOf x2 hx2)).2
      have hpair_eq :
          (digitCount x1 = digitCount x2 ∧ digitCount (kap x1) = digitCount (kap x2)) ∨
          (digitCount x1 = digitCount (kap x2) ∧ digitCount (kap x1) = digitCount x2) := by
        rcases h1 with ⟨ht1, hp1⟩ | ⟨ht1, k1, hk1, hp1⟩ | ⟨u1, v1, z1, huv1, huvz1, h9z1, ht1, hp1⟩
        · rcases h2 with ⟨ht2, hp2⟩ | ⟨ht2, _⟩ | ⟨_, _, _, _, _, _, ht2, _⟩
          · rcases hp1 with ⟨hA1, hB1⟩ | ⟨hB1, hA1⟩ <;> rcases hp2 with ⟨hA2, hB2⟩ | ⟨hB2, hA2⟩
            · exact Or.inl ⟨hA1.trans hA2.symm, hB1.trans hB2.symm⟩
            · exact Or.inr ⟨hA1.trans hA2.symm, hB1.trans hB2.symm⟩
            · exact Or.inr ⟨hB1.trans hB2.symm, hA1.trans hA2.symm⟩
            · exact Or.inl ⟨hB1.trans hB2.symm, hA1.trans hA2.symm⟩
          · rw [ht1, ht2] at htag; simp only [Prod.mk.injEq] at htag; exact absurd htag.1 (by decide)
          · rw [ht1, ht2] at htag; simp only [Prod.mk.injEq] at htag; exact absurd htag.1 (by decide)
        · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, k2, hk2, hp2⟩ | ⟨_, _, _, _, _, _, ht2, _⟩
          · rw [ht1, ht2] at htag; simp only [Prod.mk.injEq] at htag; exact absurd htag.1 (by decide)
          · have hk : k1 = k2 := by lia
            subst hk
            rcases hp1 with ⟨hA1, hB1⟩ | ⟨hB1, hA1⟩ <;> rcases hp2 with ⟨hA2, hB2⟩ | ⟨hB2, hA2⟩
            · exact Or.inl ⟨hA1.trans hA2.symm, hB1.trans hB2.symm⟩
            · exact Or.inr ⟨hA1.trans hA2.symm, hB1.trans hB2.symm⟩
            · exact Or.inr ⟨hB1.trans hB2.symm, hA1.trans hA2.symm⟩
            · exact Or.inl ⟨hB1.trans hB2.symm, hA1.trans hA2.symm⟩
          · rw [ht1, ht2] at htag; simp only [Prod.mk.injEq] at htag; exact absurd htag.1 (by decide)
        · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨u2, v2, z2, huv2, huvz2, h9z2, ht2, hp2⟩
          · rw [ht1, ht2] at htag; simp only [Prod.mk.injEq] at htag; exact absurd htag.1 (by decide)
          · rw [ht1, ht2] at htag; simp only [Prod.mk.injEq] at htag; exact absurd htag.1 (by decide)
          · rw [ht1, ht2] at htag
            simp only [Prod.mk.injEq] at htag
            have hu : u1 = u2 := htag.2.2.2
            have hv : v1 = v2 := by clear hDet hStep hClass hFamOf hx1 hx2 ht1 ht2 hp1 hp2; omega
            have hz : z1 = z2 := by clear hDet hStep hClass hFamOf hx1 hx2 ht1 ht2 hp1 hp2; omega
            subst hu; subst hv; subst hz
            rcases hp1 with ⟨hA1, hB1⟩ | ⟨hB1, hA1⟩ <;> rcases hp2 with ⟨hA2, hB2⟩ | ⟨hB2, hA2⟩
            · exact Or.inl ⟨hA1.trans hA2.symm, hB1.trans hB2.symm⟩
            · exact Or.inr ⟨hA1.trans hA2.symm, hB1.trans hB2.symm⟩
            · exact Or.inr ⟨hB1.trans hB2.symm, hA1.trans hA2.symm⟩
            · exact Or.inl ⟨hB1.trans hB2.symm, hA1.trans hA2.symm⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
      rcases hpair_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hkeq := hDet (kap x1) (kap x2) (fun d _ => congrFun hB d)
        rw [hx1.2.2.2, hx2.2.2.2] at hkeq
        exact hkeq
      · have hkeq1 := hDet x1 (kap x2) (fun d _ => congrFun hA d)
        have hkeq2 := hDet (kap x1) x2 (fun d _ => congrFun hB d)
        rw [hx2.2.2.2] at hkeq1
        rw [hx1.2.2.2] at hkeq2
        lia)


end

/-! ## Master Classification & Final Solution -/

/-- Master classification theorem: every Kaprekar 2-cycle belongs to Family 1, 2, or 3. -/
theorem all_cycles_classified (n : ℕ) (cC cD : ℕ → ℕ)
    (hCD : KapStep n cC cD) (hDC : KapStep n cD cC) (hne : cC ≠ cD) :
    InClassifiedFamily n cC cD := by
  by_cases h1 : ell cC = 1 ∨ ell cD = 1
  · exact cycle_ell_one_is_fam1 hCD hDC hne h1
  · have hC2 : 2 ≤ ell cC := by have := hCD.ell_pos; lia
    have hD2 : 2 ≤ ell cD := by have := hDC.ell_pos; lia
    have hell : ell cC = ell cD := cycle_ell_eq hCD hDC hne hC2 hD2
    obtain ⟨h9C, h9D⟩ := cycle_count_nine_pos hCD hDC hne hC2 hell
    by_cases hs : minDigit cD ≤ minDigit cC
    · rcases cycle_minDigit_dichotomy hCD hDC hC2 hell hs with hsame | hdiff
      · exact cycle_same_minDigit_is_fam3 hCD hDC hne hC2 hell h9C h9D hsame.1
      · exact cycle_diff_minDigit_is_fam2 hCD hDC hne hC2 hell h9C h9D
          hdiff.1 hdiff.2.1 hdiff.2.2.1 hdiff.2.2.2
    · have hs' : minDigit cC ≤ minDigit cD := by lia
      rcases cycle_minDigit_dichotomy hDC hCD hD2 hell.symm hs' with hsame | hdiff
      · exact (cycle_same_minDigit_is_fam3 hDC hCD hne.symm hD2 hell.symm h9D h9C hsame.1).symm
      · exact (cycle_diff_minDigit_is_fam2 hDC hCD hne.symm hD2 hell.symm h9D h9C
          hdiff.1 hdiff.2.1 hdiff.2.2.1 hdiff.2.2.2).symm

end H2Core

theorem OMA.solution : OMA.R_oeis_a164734_R1.H2 :=
  H2Core.h2_of_classification
    (fun _ _ h => H2Core.kap_eq_of_digitCount_eq h)
    (fun _ _ hx hy => H2Core.kapStep_of_kap hx hy)
    H2Core.all_cycles_classified
