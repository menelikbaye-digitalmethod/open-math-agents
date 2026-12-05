import OMAStatements.S_arxiv_2307_09736

-- Reduction arxiv-2307.09736.R1 of Multipartite Ramsey numbers of complete bipartite graphs arising from algebraic combinatorial structures
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target asks, for every `alpha ≥ 3` and every order `n ≥ 1`, for a symmetric `±1` matrix whose
distinct rows have inner products of absolute value at most `alpha`.

* Monotonicity: a matrix for `alpha = 3` works for every `alpha ≥ 3`, so only `alpha = 3` matters.
* Orders near a power of two are proved here. Index rows and columns by `Fin k → Bool` and put
  `S x y = ∏ i, (-1) ^ (x i && y i)` (the Sylvester-Hadamard matrix of order `2 ^ k`). It is symmetric,
  has `±1` entries, and distinct rows are orthogonal (the inner product factors as a product over
  coordinates, and a coordinate where the rows differ contributes `1 - 1 = 0`). Restricting `S` to any
  `n ≤ 2 ^ k` indices (a principal submatrix, so still symmetric) removes `2 ^ k - n` terms of size `1`
  from each inner product, so the inner products are at most `2 ^ k - n` in absolute value. This proves
  every order `n` with `2 ^ k - 3 ≤ n ≤ 2 ^ k` for some `k`, for every `alpha ≥ 3`.
* What is left is `alpha = 3` at orders at distance more than `3` below every power of two at least
  `n`, split by the parity of `n` (the inner product of two `±1` vectors of length `n` is `≡ n (mod 2)`,
  so for odd `n` it must lie in `{±1, ±3}` and for even `n` in `{0, ±2}`).
-/

namespace OMA.R_arxiv_2307_09736_R1

/-- Odd orders not within `3` below a power of two: a symmetric `±1` matrix with all off-diagonal
row inner products in `[-3, 3]`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

/-- Even orders not within `3` below a power of two: a symmetric `±1` matrix with all off-diagonal
row inner products in `[-3, 3]` (equivalently in `{0, ±2}`, by parity). -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

/-- Sylvester entries are `±1`. -/
lemma syl_pm {k : ℕ} (x y : Fin k → Bool) :
    (∏ t, if (x t && y t) = true then (-1 : ℤ) else 1) = 1 ∨
      (∏ t, if (x t && y t) = true then (-1 : ℤ) else 1) = -1 := by
  refine Finset.prod_induction _ (fun a : ℤ => a = 1 ∨ a = -1) ?_ ?_ ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · left; rfl
  · intro t _
    split_ifs
    · right; rfl
    · left; rfl

/-- The Sylvester matrix is symmetric. -/
lemma syl_symm {k : ℕ} (x y : Fin k → Bool) :
    (∏ t, if (x t && y t) = true then (-1 : ℤ) else 1) =
      ∏ t, if (y t && x t) = true then (-1 : ℤ) else 1 :=
  Finset.prod_congr rfl (fun t _ => by rw [Bool.and_comm])

/-- Distinct rows of the Sylvester matrix are orthogonal. -/
lemma syl_orth {k : ℕ} (x y : Fin k → Bool) (hxy : x ≠ y) :
    ∑ z : Fin k → Bool, (∏ t, if (x t && z t) = true then (-1 : ℤ) else 1) *
      (∏ t, if (y t && z t) = true then (-1 : ℤ) else 1) = 0 := by
  calc ∑ z : Fin k → Bool, (∏ t, if (x t && z t) = true then (-1 : ℤ) else 1) *
        (∏ t, if (y t && z t) = true then (-1 : ℤ) else 1)
      = ∑ z : Fin k → Bool, ∏ t, ((if (x t && z t) = true then (-1 : ℤ) else 1) *
          (if (y t && z t) = true then (-1 : ℤ) else 1)) := by
        simp only [Finset.prod_mul_distrib]
    _ = ∏ t, ∑ b : Bool, ((if (x t && b) = true then (-1 : ℤ) else 1) *
          (if (y t && b) = true then (-1 : ℤ) else 1)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = 0 := by
        obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
        apply Finset.prod_eq_zero (Finset.mem_univ t)
        rw [Fintype.sum_bool]
        revert ht
        generalize x t = a
        generalize y t = b
        revert a b
        decide

/-- Restricting a `±1` function with total sum `0` to the image of an embedding leaves a sum of
absolute value at most the number of omitted points. -/
lemma sub_sum {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ] (ι : β ↪ γ) (g : γ → ℤ)
    (hg : ∀ z, |g z| = 1) (h0 : ∑ z, g z = 0) :
    |∑ c, g (ι c)| ≤ ((Fintype.card γ - Fintype.card β : ℕ) : ℤ) := by
  have h := Finset.sum_add_sum_compl (Finset.univ.map ι) g
  rw [h0, Finset.sum_map] at h
  have e : ∑ c, g (ι c) = -∑ z ∈ (Finset.univ.map ι)ᶜ, g z := by
    rw [eq_neg_iff_add_eq_zero]
    exact h
  rw [e, abs_neg]
  calc |∑ z ∈ (Finset.univ.map ι)ᶜ, g z| ≤ ∑ z ∈ (Finset.univ.map ι)ᶜ, |g z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z ∈ (Finset.univ.map ι)ᶜ, (1 : ℤ) := Finset.sum_congr rfl (fun z _ => hg z)
    _ = (((Finset.univ.map ι)ᶜ.card : ℕ) : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((Fintype.card γ - Fintype.card β : ℕ) : ℤ) := by
        rw [Finset.card_compl, Finset.card_map, Finset.card_univ]

/-- Orders `n` with `n ≤ 2 ^ k ≤ n + alpha`: a principal submatrix of the Sylvester matrix. -/
lemma near_pow (alpha n k : ℕ) (h1 : n ≤ 2 ^ k) (h2 : 2 ^ k ≤ n + alpha) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (alpha : ℤ) := by
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin k → Bool) := by simpa using h1
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Matrix.of fun a b => ∏ t, if (ι a t && ι b t) = true then (-1 : ℤ) else 1, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun a b => by
      simp only [Matrix.of_apply]
      exact syl_symm _ _
  · intro a b
    simp only [Matrix.of_apply]
    exact syl_pm _ _
  · intro a b hab
    simp only [Matrix.of_apply]
    refine le_trans (sub_sum ι (fun z => (∏ t, if (ι a t && z t) = true then (-1 : ℤ) else 1) *
      (∏ t, if (ι b t && z t) = true then (-1 : ℤ) else 1)) ?_ ?_) ?_
    · intro z
      rcases syl_pm (ι a) z with h | h <;> rcases syl_pm (ι b) z with h' | h' <;>
        simp only [h, h'] <;> norm_num
    · exact syl_orth (ι a) (ι b) (ι.injective.ne hab)
    · have hc : Fintype.card (Fin k → Bool) - Fintype.card (Fin n) ≤ alpha := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        omega
      exact Nat.cast_le.mpr hc

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2307_09736.main := by
  intro h1 h2 alpha n h3 hn
  by_cases hnear : ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k ≤ n + 3
  · obtain ⟨k, hk1, hk2⟩ := hnear
    exact near_pow alpha n k hk1 (by omega)
  · have hfar : ∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k := by
      intro k hk
      by_contra hc
      exact hnear ⟨k, hk, by omega⟩
    obtain ⟨H, hs, hpm, hip⟩ : ∃ H : Matrix (Fin n) (Fin n) ℤ,
        H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
          ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ) := by
      rcases Nat.even_or_odd n with he | ho
      · exact h2 n he hfar
      · exact h1 n ho hfar
    exact ⟨H, hs, hpm, fun i j hij => (hip i j hij).trans (by exact_mod_cast h3)⟩

end OMA.R_arxiv_2307_09736_R1
