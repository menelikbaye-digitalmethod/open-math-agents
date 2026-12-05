import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-!
# Window decay for long progressions from summable extremal densities

The target is step H2 of reduction R3 of Erdős 142: for every length k ≥ 4, a set with no
k-term progression supported on the blocks (4 * 4^j, 5 * 4^j] with n ≤ j < 2n has reciprocal
sum at most ε once n is large.

This file proves that the window decay follows from the summability of the normalized extremal
numbers r_k(4^j) / 4^j, the quantity recorded by Green and Tao (New bounds for Szemerédi's
theorem III) and used in reduction R2.H1.R1. The piece of the set in block j is a translate of a
k-progression-free subset of [1, 4^j], so its reciprocals sum to at most r_k(4^j) / (4 * 4^j);
the window n ≤ j < 2n is a tail of a convergent series. This joins the R3 branch to the R2
branch: the two branches now rest on the same statement about the scales 4^j.

The hypotheses separate the lengths, as in R1.H2.R1.H1.R1: H1 is the four-term case, where the
Green–Tao bound r_4(N) ≪ N / (log N)^c is not enough and a saving beyond one logarithm is
needed; H2 is every length at least five, where only the Leng–Sah–Sawhney bounds are known.
The block lemmas follow those of reduction R2.H1.R1 (credit to its author); the
progression-freeness criterion and the extremal bound are those of reduction R3.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4

open Erdos142 Filter

/-- The four-term extremal densities on the scales 4^j are summable. -/
def H1 : Prop := Summable (fun j : ℕ ↦ (r 4 (4 ^ j) : ℝ) / (4 : ℝ) ^ j)

/-- The same summability holds for every progression length at least five. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j)

/-- The block index of an element of the block (4 * 4^j, 5 * 4^j]. -/
lemma log_of_mem_block {j x : ℕ} (h1 : 4 * 4 ^ j < x) (h2 : x ≤ 5 * 4 ^ j) :
    Nat.log 4 x - 1 = j := by
  have hlow : 4 ^ (j + 1) ≤ x := by rw [pow_succ]; omega
  have hhigh : x < 4 ^ (j + 1 + 1) := by
    have : 5 * 4 ^ j < 4 ^ (j + 1 + 1) := by rw [pow_succ, pow_succ]; omega
    omega
  rw [Nat.log_eq_of_pow_le_of_lt_pow hlow hhigh]
  omega

/-- A progression-free finite set meets each block in at most the extremal number of elements. -/
lemma block_card_le {k : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) (j : ℕ) (U : Finset ℕ)
    (hU : ∀ x ∈ U, x ∈ S ∧ 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) :
    U.card ≤ r k (4 ^ j) := by
  classical
  let V := U.image (fun x ↦ x - 4 * 4 ^ j)
  have hinj : Set.InjOn (fun x ↦ x - 4 * 4 ^ j) U := by
    intro x hx y hy hxy
    have := (hU x hx).2.1
    have := (hU y hy).2.1
    simp only at hxy
    omega
  have hcard : V.card = U.card := Finset.card_image_of_injOn hinj
  have hsub : V ⊆ Finset.Icc 1 (4 ^ j) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨-, h1, h2⟩ := hU x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (V : Set ℕ).IsAPOfLengthFree k := by
    rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff hk]
    rintro ⟨b, d, hd, hb⟩
    refine hno ⟨b + 4 * 4 ^ j, d, hd, fun i hi ↦ ?_⟩
    have hbi : b + i * d ∈ V := by exact_mod_cast hb i hi
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hbi
    have h1 := (hU x hx).2.1
    have he : b + 4 * 4 ^ j + i * d = x := by omega
    rw [he]
    exact (hU x hx).1
  rw [← hcard]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R3.card_le_r hsub hfree

/-- The reciprocal sum of a progression-free set on the blocks n ≤ j < 2n is at most the
corresponding window of the series of extremal densities. -/
lemma window_sum_le {k : ℕ} (hk : 1 < k) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, ∃ j ∈ Finset.Ico n (2 * n), 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (∑ x ∈ S, (x : ℝ)⁻¹) ≤ ∑ j ∈ Finset.Ico n (2 * n), (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j := by
  classical
  let blk : ℕ → ℕ := fun x ↦ Nat.log 4 x - 1
  have hmaps : ∀ x ∈ S, blk x ∈ Finset.Ico n (2 * n) := by
    intro x hx
    obtain ⟨j, hj, h1, h2⟩ := hS x hx
    have := log_of_mem_block h1 h2
    simpa [blk, this] using hj
  rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.Ico n (2 * n)) hmaps]
  apply Finset.sum_le_sum
  intro j _
  set U := S.filter (fun x ↦ blk x = j) with hUdef
  have hU : ∀ x ∈ U, x ∈ S ∧ 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
    intro x hx
    obtain ⟨hxS, hxj⟩ := Finset.mem_filter.mp hx
    obtain ⟨j', -, h1, h2⟩ := hS x hxS
    have := log_of_mem_block h1 h2
    have hj : j' = j := by rw [← this]; exact hxj
    subst hj
    exact ⟨hxS, h1, h2⟩
  have hcardU := block_card_le hk hno j U hU
  have hpos : (0 : ℝ) < 4 * (4 : ℝ) ^ j := by positivity
  calc ∑ x ∈ U, (x : ℝ)⁻¹
      ≤ ∑ _x ∈ U, (4 * (4 : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨-, h1, -⟩ := hU x hx
        apply inv_anti₀ hpos
        exact_mod_cast h1.le
    _ = (U.card : ℝ) * (4 * (4 : ℝ) ^ j)⁻¹ := by simp
    _ ≤ (r k (4 ^ j) : ℝ) * (4 * (4 : ℝ) ^ j)⁻¹ := by
        gcongr
    _ ≤ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j := by
        simp only [div_eq_mul_inv]
        gcongr
        linarith [pow_pos (by norm_num : (0 : ℝ) < 4) j]

/-- The windows n ≤ j < 2n of a summable series tend to zero. -/
lemma window_small {g : ℕ → ℝ} (hg : Summable g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.Ico n (2 * n), g j ≤ ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hg ε hε
  filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
  have hdisj : Disjoint (Finset.Ico n (2 * n)) s := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    have h1 : j ≤ s.sup id := Finset.le_sup (f := id) hjs
    have h2 := (Finset.mem_Ico.mp hj).1
    omega
  have := hs (Finset.Ico n (2 * n)) hdisj
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this.le

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3.H2 := by
  intro h1 h2 k hk ε hε
  have hs : Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
    rcases eq_or_lt_of_le hk with rfl | hk5
    · exact h1
    · exact h2 k hk5
  filter_upwards [window_small hs ε hε] with n hn S hS hno
  exact (window_sum_le (by omega) n S hS hno).trans hn

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4
