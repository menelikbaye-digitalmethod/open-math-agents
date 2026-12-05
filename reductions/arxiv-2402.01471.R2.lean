import OMAStatements.S_arxiv_2402_01471

/-!
# Reduction arxiv-2402.01471.R2

Credit: @gityosnax

The Freiman-Lev conjecture: if `A = {0 = a_0 < a_1 < ... < a_{k-1} = l}` has `k > 7` elements and `gcd(A) = 1`, then
the restricted sumset `2^A` (sums of two distinct elements) has at least `l + k - 2` elements when `l ≤ 2k - 5` and
at least `3k - 7` elements when `l ≥ 2k - 4`.

The published proof is split over four results, and this reduction follows that split (the same split as
reduction arxiv-2608.04760.R1 of the twin entry). Proved here: the general
bound `|2^A| ≥ 2k - 3` (sums with the least and with the largest element), which settles the full interval
`l = k - 1`, and the case analysis that assembles the four regimes. The steps:

* H1: `l ≤ 2k - 5` gives `|2^A| ≥ l + k - 2` (Lev, Restricted set addition in groups I, J. London Math. Soc. 62
  (2000), Theorem C in arXiv 2608.04760);
* H2: `2k - 4 ≤ l ≤ 2k - 3` gives `|2^A| ≥ 3k - 7` (Wang and Tang, On Freiman-Lev conjecture, Contrib. Discrete Math.
  20 (2025), Theorem E there);
* H3: `l ≥ 2k - 2` and `a_{k-2} < 2k - 4` give `|2^A| ≥ 3k - 7` (Wang and Tang, Sci. Sin. Math. 55 (2025),
  arXiv 2402.01471, Theorem G there);
* H4: `l ≥ 2k - 2` and `a_{k-2} ≥ 2k - 4` give `|2^A| ≥ 3k - 7` (Wang and Tang, arXiv 2608.04760, Theorem 1.1).

In H3 and H4 the second largest element `a_{k-2}` is expressed through the elements `a ≠ l` of `A`.
-/

namespace OMA.R_arxiv_2402_01471_R2

/-- Small diameter: `l ≤ 2k - 5`. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card

/-- The two boundary diameters `2k - 4 ≤ l ≤ 2k - 3`. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card

/-- Large diameter `l ≥ 2k - 2` with second largest element `a_{k-2} < 2k - 4`. -/
def H3 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card

/-- Large diameter `l ≥ 2k - 2` with second largest element `a_{k-2} ≥ 2k - 4`. -/
def H4 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card

/-- Two distinct elements give an element of the restricted sumset. -/
theorem add_mem_restrictedSumset {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    x + y ∈ OMA.S_arxiv_2402_01471.restrictedSumset A := by
  unfold OMA.S_arxiv_2402_01471.restrictedSumset
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩

/-- `|2^A| ≥ 2k - 3`: the sums of the least element with the others, and of the largest element with the others
except the least, are `2k - 3` distinct restricted sums. -/
theorem two_mul_card_sub_three_le (A : Finset ℕ) (hA : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  set m := A.min' hne with hm
  set M := A.max' hne with hM
  have hmA : m ∈ A := A.min'_mem hne
  have hMA : M ∈ A := A.max'_mem hne
  have hmM : m < M := A.min'_lt_max'_of_card (by omega)
  set S1 := (A.erase m).image (fun a => m + a) with hS1
  set S2 := ((A.erase m).erase M).image (fun a => a + M) with hS2
  have h1 : S1 ⊆ OMA.S_arxiv_2402_01471.restrictedSumset A := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact add_mem_restrictedSumset hmA (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm
  have h2 : S2 ⊆ OMA.S_arxiv_2402_01471.restrictedSumset A := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    have ha' := Finset.mem_of_mem_erase ha
    exact add_mem_restrictedSumset (Finset.mem_of_mem_erase ha') hMA (Finset.ne_of_mem_erase ha)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hs2
    have haM : a ≤ M := A.le_max' a (Finset.mem_of_mem_erase ha)
    have hbA : b ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
    have hbm : b ≠ m := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
    have hmb : m ≤ b := A.min'_le b hbA
    omega
  have hc1 : S1.card = A.card - 1 := by
    rw [Finset.card_image_of_injective _ (add_right_injective m), Finset.card_erase_of_mem hmA]
  have hc2 : S2.card = A.card - 2 := by
    rw [Finset.card_image_of_injective _ (add_left_injective M),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmM.ne', hMA⟩), Finset.card_erase_of_mem hmA]
    omega
  have hle := Finset.card_le_card (Finset.union_subset h1 h2)
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2402_01471.main := by
  intro h1 h2 h3 h4 A l hk h0 hl hle hg
  -- `A` lies in `[0, l]`, so `k ≤ l + 1`
  have hsub : A ⊆ Finset.range (l + 1) := fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle a ha))
  have hkl : A.card ≤ l + 1 := by simpa using Finset.card_le_card hsub
  have hlow := two_mul_card_sub_three_le A (by omega)
  refine ⟨fun hs => ?_, fun hb => ?_⟩
  · by_cases hfull : l + 1 = A.card
    · omega
    · exact h1 A l hk (by omega) h0 hl hle hg hs
  · by_cases hb' : l + 3 ≤ 2 * A.card
    · exact h2 A l hk h0 hl hle hg hb hb'
    · by_cases hx : ∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4
      · exact h4 A l hk h0 hl hle hg (by omega) hx
      · refine h3 A l hk h0 hl hle hg (by omega) ?_
        intro a ha hal
        by_contra hc
        exact hx ⟨a, ha, hal, by omega⟩

end OMA.R_arxiv_2402_01471_R2
