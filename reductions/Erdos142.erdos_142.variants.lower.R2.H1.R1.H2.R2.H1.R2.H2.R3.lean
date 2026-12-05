import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2
-- Credit: @scott-cmd11

/-!
# Density-regime split for the large-sumset coloring target

Within the large-sumset regime `N * |A| < |A + A|^2` of `R2.H2`, we unconditionally
close both the sparse regime `|A|^3 ≤ N` (via a singleton 3-AP-free chart) and the
bounded-triple regime `T(A) ≤ 4 * N` (via the trivial 1-coloring on `A`), and record
the general 3-AP-free subset bridge (`three_free_chart`).

The remaining open range (`N < |A|^3`, `4 * N < T(A)`, `N * |A| < |A + A|^2`) is
split at the `N^(2/3)` density threshold into:
- `H1`: the high-density regime `N^2 ≤ 4 * |A|^3`,
- `H2`: the intermediate-density regime `4 * |A|^3 < N^2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3

open Finset Erdos142

/-- High-density large-sumset regime (`N^2 ≤ 4 * |A|^3`) with `4 * N < T(A)`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3

/-- Intermediate-density large-sumset regime (`N < |A|^3` and `4 * |A|^3 < N^2`) with `4 * N < T(A)`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    4 * A.card ^ 3 < N ^ 2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3

/-- Any nonempty 3-AP-free subset `B ⊆ A` with `|A|^3 ≤ K * N * |B|^2` yields a 1-color chart
with empty error set. -/
lemma three_free_chart {N K : ℕ} {A B : Finset ℕ}
    (hBA : B ⊆ A) (hB : B.Nonempty)
    (hfree3 : ∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B → False)
    (hsize : A.card ^ 3 ≤ K * N * B.card ^ 2) :
    ∃ B' ⊆ A, B'.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B' → a + t ∈ B' → a + 2 * t ∈ B' →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B'.card + E.card) ≤ K * N * B'.card ^ 3 := by
  refine ⟨B, hBA, hB, 1, fun _ => 0, ∅, ?_, ?_⟩
  · intro a t ht ha hm he _ _
    exact (hfree3 a t ht ha hm he).elim
  · simp only [one_pow, mul_one, card_empty, add_zero]
    calc A.card ^ 3 * B.card
        ≤ (K * N * B.card ^ 2) * B.card := Nat.mul_le_mul_right B.card hsize
      _ = K * N * B.card ^ 3 := by ring

/-- Sparse sets with `|A|^3 ≤ K * N` are closed unconditionally by any singleton subset. -/
lemma singleton_chart {N K : ℕ} {A : Finset ℕ}
    (hAne : A.Nonempty) (hsparse : A.card ^ 3 ≤ K * N) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3 := by
  obtain ⟨x, hx⟩ := hAne
  refine three_free_chart (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x) ?_ ?_
  · intro a t ht ha hm _
    rw [Finset.mem_singleton] at ha hm
    omega
  · simpa using hsparse

/-- Sets with at most `M * N` positive-step 3-APs are closed unconditionally by the whole-set
1-color chart with constant `M + 1`. -/
lemma whole_set_chart {N M : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty)
    (hT : ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ M * N) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ (M + 1) * N * B.card ^ 3 := by
  let E := (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  refine ⟨A, Subset.rfl, hAne, 1, fun _ => 0, E, ?_, ?_⟩
  · intro a t ht ha hm he _ _
    have hle : a + 2 * t ≤ N := (Finset.mem_Icc.mp (hA he)).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_Icc.mpr ⟨ht, by omega⟩⟩, hm, he⟩
  · have hAc : A.card ≤ N := by
      have := Finset.card_le_card hA
      simpa using this
    have hsum : A.card + E.card ≤ (M + 1) * N := by
      have : A.card + E.card ≤ N + M * N := Nat.add_le_add hAc hT
      linarith
    calc A.card ^ 3 * 1 ^ 2 * (A.card + E.card)
        = A.card ^ 3 * (A.card + E.card) := by ring
      _ ≤ A.card ^ 3 * ((M + 1) * N) := Nat.mul_le_mul_left _ hsum
      _ = (M + 1) * N * A.card ^ 3 := by ring

/-- Positive triple count forces `A` to be nonempty. -/
lemma nonempty_of_triple_pos {N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hT : N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card) :
    A.Nonempty := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_trans hN hT)
  exact ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩

/-- Monotonicity of the chart constant `K`. -/
lemma chart_mono {N K K' : ℕ} {A : Finset ℕ} (hK : K ≤ K')
    (h : ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K' * N * B.card ^ 3 := by
  obtain ⟨B, hBA, hB, q, c, E, hcov, hcost⟩ := h
  refine ⟨B, hBA, hB, q, c, E, hcov, hcost.trans ?_⟩
  exact Nat.mul_le_mul_right (B.card ^ 3) (Nat.mul_le_mul_right N hK)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H2 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨max (max K₁ K₂) 5, ?_⟩
  intro N A hN hA hfree hflat hT hsum
  have hAne : A.Nonempty := nonempty_of_triple_pos hN hT
  have hK1 : K₁ ≤ max (max K₁ K₂) 5 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : K₂ ≤ max (max K₁ K₂) 5 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK5 : 5 ≤ max (max K₁ K₂) 5 := le_max_right _ _
  by_cases hsp : A.card ^ 3 ≤ N
  · exact chart_mono (le_trans (by decide : 1 ≤ 5) hK5)
      (singleton_chart hAne (by simpa using hsp))
  · have hsp' : N < A.card ^ 3 := lt_of_not_ge hsp
    by_cases htr :
        ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ 4 * N
    · exact chart_mono hK5 (whole_set_chart hA hAne htr)
    · have htr' :
          4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card :=
        lt_of_not_ge htr
      by_cases hdens : N ^ 2 ≤ 4 * A.card ^ 3
      · exact chart_mono hK1 (h₁ N A hN hA hfree hflat hsp' htr' hsum hdens)
      · exact chart_mono hK2 (h₂ N A hN hA hfree hflat hsp' htr' hsum (lt_of_not_ge hdens))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3
