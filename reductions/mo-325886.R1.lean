import OMAStatements.S_mo_325886

/-!
# An explicit sum for Hucht's Gram determinant

The half-integer gamma factors give rational row and column weights. Expanding
the finite Gram determinant by Cauchy–Binet and applying the Cauchy double
alternant to each minor gives the finite identity H2. Squaring removes the
choice of sign in the two Vandermonde products. H3 is a scalar series over
pairs of finite index sets. The proof of the reduction exhausts these pairs
by the two leading index ranges.
-/

namespace OMA.R_mo_325886_R1

open Filter Matrix OMA.S_mo_325886

/-- Half-integer gamma normalization of the original matrix. Here w is the
central binomial coefficient divided by the corresponding power of four. -/
def H1 : Prop :=
  let w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))
  let u (i : ℕ) : ℚ := i + 1/4
  let v (j : ℕ) : ℚ := j + 3/4
  let row (i : ℕ) := w i * u i
  let col (j : ℕ) := (2*j+1 : ℚ) * w j
  let A (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ := fun i j =>
    ((row i.val * col j.val / (u i.val ^ 2 - v j.val ^ 2) : ℚ) : ℝ) * q^(i.val+j.val+1)
  ∀ M q, X M q = A M q

/-- The finite Gram expansion including every squared Cauchy minor. -/
def H2 : Prop :=
  let w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))
  let u (i : ℕ) : ℚ := i + 1/4
  let v (j : ℕ) : ℚ := j + 3/4
  let row (i : ℕ) := w i * u i
  let col (j : ℕ) := (2*j+1 : ℚ) * w j
  let A (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ := fun i j =>
    ((row i.val * col j.val / (u i.val ^ 2 - v j.val ^ 2) : ℚ) : ℝ) * q^(i.val+j.val+1)
  let vand (f : ℕ → ℚ) (s : Finset ℕ) := ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (f j - f i)
  let weight (r c : Finset ℕ) : ℚ := if r.card = c.card then
    ((∏ i ∈ r, row i) * (∏ j ∈ c, col j) *
      vand (fun i => u i ^ 2) r * vand (fun j => v j ^ 2) c /
      (∏ i ∈ r, ∏ j ∈ c, (u i ^ 2 - v j ^ 2))) ^ 2 else 0
  let term (q : ℝ) (s : Finset ℕ × Finset ℕ) : ℝ :=
    (weight s.1 s.2 : ℝ) * q^(2*(s.1.card + s.1.sum id + s.2.sum id))
  ∀ (M : ℕ) (q : ℝ), (1 + (A M q)ᵀ * A M q).det =
    ∑ s ∈ (Finset.range M).powerset ×ˢ (Finset.range M).powerset, term q s

/-- The scalar Euler product evaluation. The summands involve only rational
numbers and nonnegative integer powers of the nome. -/
def H3 : Prop :=
  let w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))
  let u (i : ℕ) : ℚ := i + 1/4
  let v (j : ℕ) : ℚ := j + 3/4
  let row (i : ℕ) := w i * u i
  let col (j : ℕ) := (2*j+1 : ℚ) * w j
  let vand (f : ℕ → ℚ) (s : Finset ℕ) := ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (f j - f i)
  let weight (r c : Finset ℕ) : ℚ := if r.card = c.card then
    ((∏ i ∈ r, row i) * (∏ j ∈ c, col j) *
      vand (fun i => u i ^ 2) r * vand (fun j => v j ^ 2) c /
      (∏ i ∈ r, ∏ j ∈ c, (u i ^ 2 - v j ^ 2))) ^ 2 else 0
  let term (q : ℝ) (s : Finset ℕ × Finset ℕ) : ℝ :=
    (weight s.1 s.2 : ℝ) * q^(2*(s.1.card + s.1.sum id + s.2.sum id))
  ∀ q : ℝ, 0 < q → q < 1 →
    HasSum (term q) ((∏' k : ℕ, (1 - q^(2*(k+1)))) ^ (-(1/4 : ℝ)))

theorem box_exhausts : Tendsto (fun M : ℕ => (Finset.range M).powerset ×ˢ (Finset.range M).powerset) atTop atTop := by
  apply tendsto_atTop.2
  intro U
  let I := U.biUnion fun s => s.1 ∪ s.2
  filter_upwards [eventually_ge_atTop (I.sup id + 1)] with M hM
  intro p hp
  have bound (x : ℕ) (hx : x ∈ p.1 ∪ p.2) : x < M := by
    have hi : x ∈ I := Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    have hl : x ≤ I.sup id := Finset.le_sup (f := id) hi
    omega
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (fun x hx =>
    Finset.mem_range.mpr (bound x (Finset.mem_union_left _ hx))),
    Finset.mem_powerset.mpr (fun x hx =>
    Finset.mem_range.mpr (bound x (Finset.mem_union_right _ hx)))⟩

theorem hasSum_of_box_limit {f : Finset ℕ × Finset ℕ → ℝ} {L : ℝ}
    (hf : ∀ s, 0 ≤ f s)
    (h : Tendsto (fun M : ℕ => ∑ s ∈ (Finset.range M).powerset ×ˢ (Finset.range M).powerset, f s)
      atTop (nhds L)) : HasSum f L := by
  have bound (U : Finset (Finset ℕ × Finset ℕ)) : ∑ s ∈ U, f s ≤ L := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    filter_upwards [(tendsto_atTop.1 box_exhausts) U] with M hM
    exact Finset.sum_le_sum_of_subset_of_nonneg hM (fun i _ _ => hf i)
  obtain ⟨A, hA⟩ := summable_of_sum_le (c := L) hf bound
  exact tendsto_nhds_unique (hA.comp box_exhausts) h ▸ hA

theorem scalar_iff (h1 : H1) (h2 : H2) : (type_of% @OMA.S_mo_325886.main) ↔ H3 := by
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  constructor
  · intro h q hq hq1
    apply hasSum_of_box_limit
    · intro s
      dsimp only
      split_ifs <;> positivity
    · have ht := h q hq hq1
      simp_rw [h1, h2] at ht
      exact ht
  · intro h q hq hq1
    simp_rw [h1, h2]
    exact (h q hq hq1).comp box_exhausts

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_325886.main :=
  fun h1 h2 => (scalar_iff h1 h2).mpr

end OMA.R_mo_325886_R1
