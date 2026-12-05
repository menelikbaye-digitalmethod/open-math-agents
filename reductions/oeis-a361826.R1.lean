import OMAStatements.S_oeis_a361826

-- Reduction oeis-a361826.R1 of A361826: a(n) is equal to the number of roots of the equation n*cos(x) = sqrt(x).
-- Credit: @LeoPeo1310
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Counting the roots of n cos x = √x arc by arc

Every root has `cos x ≥ 0`, so it lies on an arc `[2πk - π/2, 2πk + π/2]`. Proved here:
the arcs are disjoint, `2πk ≠ n²` for `k ≥ 1` (π is irrational), and the count assembles to
`1 + 2⌊n²/(2π)⌋` from three local facts:
* `H1` (analysis): an arc with `2πk < n²`, `k ≥ 1`, carries exactly two roots;
* `H2` (the arithmetic core): an arc with `n² < 2πk` carries no root;
* `H3` (analysis): `[0, π/2]` carries exactly one root.
`H2` is where the conjecture lives: near an arc with `n²` just below `2πk` the hump of
`n cos x` can still reach `√x` (roughly when `2πk - n² < 1/(4n²)`), giving two extra roots.
So `H2` asks how well the rationals `n²/(2k)` approximate π; numerically
`2πk - n² > 5/(4n²)` for all `n ≤ 200000`.
-/

namespace OMA.R_oeis_a361826_R1

open Real

/-- Analysis: an arc whose centre `2πk` (`k ≥ 1`) lies below `n²` carries exactly two roots. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → 0 < k → 2 * π * k < (n : ℝ) ^ 2 → ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2)).ncard = 2

/-- Diophantine core: an arc whose centre `2πk` lies above `n²` carries no root. This fails
exactly when `n²` lies just below `2πk` (by about `1/(4n²)`), so it is a statement about how
well `n²/(2k)` approximates `π`. -/
def H2 : Prop := ∀ n k : ℕ, 0 < n → (n : ℝ) ^ 2 < 2 * π * k → {x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2) = ∅

/-- Analysis: `[0, π/2]` (the nonnegative part of the first arc) carries exactly one root. -/
def H3 : Prop := ∀ n : ℕ, 0 < n →
    ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc 0 (π / 2)).ncard = 1

lemma two_pi_mul_ne (n k : ℕ) (hk : 0 < k) : 2 * π * k ≠ (n : ℝ) ^ 2 := by
  intro h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply irrational_pi.ne_rat ((n : ℚ) ^ 2 / (2 * k))
  push_cast
  field_simp
  linarith

lemma cos_nonneg_of_mem_S {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ {x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x}) : 0 ≤ Real.cos x := by
  obtain ⟨_, hxe⟩ := hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ (n : ℝ) * Real.cos x := hxe ▸ Real.sqrt_nonneg x
  by_contra h
  push Not at h
  have := mul_neg_of_pos_of_neg hn' h
  linarith

lemma mem_arc_of_mem_S {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ {x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x}) :
    x ∈ Set.Icc (2 * π * ((⌊(x + π) / (2 * π)⌋₊ : ℕ) : ℝ) - π / 2) (2 * π * ((⌊(x + π) / (2 * π)⌋₊ : ℕ) : ℝ) + π / 2) := by
  have hcos := cos_nonneg_of_mem_S hn hx
  have hx0 : 0 ≤ x := hx.1
  have hpi := Real.pi_pos
  set k := ⌊(x + π) / (2 * π)⌋₊ with hkdef
  have h1 : (k : ℝ) ≤ (x + π) / (2 * π) := Nat.floor_le (by positivity)
  have h2 : (x + π) / (2 * π) < k + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have hcy : Real.cos (x - k * (2 * π)) = Real.cos x := Real.cos_sub_nat_mul_two_pi x k
  constructor
  · by_contra hc
    push Not at hc
    have hneg : Real.cos (-(x - k * (2 * π))) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    rw [Real.cos_neg, hcy] at hneg
    linarith
  · by_contra hc
    push Not at hc
    have hneg : Real.cos (x - k * (2 * π)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    rw [hcy] at hneg
    linarith

lemma arc_disjoint {j k : ℕ} (h : j ≠ k) : Disjoint (Set.Icc (2 * π * ((j : ℕ) : ℝ) - π / 2) (2 * π * ((j : ℕ) : ℝ) + π / 2)) (Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2)) := by
  rw [Set.disjoint_left]
  rintro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    nlinarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    nlinarith

lemma ncard_biUnion_range (P : ℕ → Set ℝ) (hfin : ∀ k, (P k).Finite)
    (hdisj : ∀ j k, j ≠ k → Disjoint (P j) (P k)) (m : ℕ) :
    (⋃ k ∈ Finset.range m, P k).ncard = ∑ k ∈ Finset.range m, (P k).ncard := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : Disjoint (P m) (⋃ k ∈ Finset.range m, P k) := by
      rw [Set.disjoint_iUnion₂_right]
      intro k hk
      exact hdisj m k (by have := Finset.mem_range.1 hk; omega)
    have hf : (⋃ k ∈ Finset.range m, P k).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => hfin k
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self,
      Set.ncard_union_eq hd (hfin m) hf, ih]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a361826.main := by
  intro h1 h2 h3 n hn
  have hpi := Real.pi_pos
  set K := ⌊(n : ℝ) ^ 2 / (2 * π)⌋₊ with hK
  have h3' : ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((0 : ℕ) : ℝ) - π / 2) (2 * π * ((0 : ℕ) : ℝ) + π / 2)).ncard = 1 := by
    have hp0 : ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((0 : ℕ) : ℝ) - π / 2) (2 * π * ((0 : ℕ) : ℝ) + π / 2)) = {x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc 0 (π / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Nat.cast_zero, mul_zero,
        zero_sub, zero_add]
      constructor
      · rintro ⟨⟨h0, he⟩, _, h2⟩
        exact ⟨⟨h0, he⟩, h0, h2⟩
      · rintro ⟨⟨h0, he⟩, _, h2⟩
        exact ⟨⟨h0, he⟩, by linarith, h2⟩
    rw [hp0]
    exact h3 n hn
  have hKlt : (n : ℝ) ^ 2 / (2 * π) < K + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at hKlt
  have small : ∀ k : ℕ, 0 < k → k ≤ K → 2 * π * k < (n : ℝ) ^ 2 := by
    intro k hk hkK
    have hle : (k : ℝ) ≤ (n : ℝ) ^ 2 / (2 * π) := (Nat.le_floor_iff (by positivity)).1 hkK
    rw [le_div_iff₀ (by positivity)] at hle
    exact lt_of_le_of_ne (by linarith) (two_pi_mul_ne n k hk)
  have cover : {x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} = ⋃ k ∈ Finset.range (K + 1), ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2)) := by
    ext x
    constructor
    · intro hx
      have hk := mem_arc_of_mem_S hn hx
      set k := ⌊(x + π) / (2 * π)⌋₊
      have hkK : k < K + 1 := by
        by_contra hc
        push Not at hc
        have hc' : ((K + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hc
        push_cast at hc'
        have hbig : (n : ℝ) ^ 2 < 2 * π * k := by nlinarith
        have := h2 n k hn hbig
        have hmem : x ∈ {x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2) := ⟨hx, hk⟩
        rw [this] at hmem
        exact hmem
      simp only [Set.mem_iUnion]
      exact ⟨k, Finset.mem_range.2 hkK, hx, hk⟩
    · intro hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨k, _, hx, _⟩ := hx
      exact hx
  have hfin : ∀ k, ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2)).Finite := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Set.finite_of_ncard_ne_zero (by rw [h3']; norm_num)
    · rcases lt_or_gt_of_ne (two_pi_mul_ne n k hk) with hlt | hlt
      · exact Set.finite_of_ncard_ne_zero (by rw [h1 n k hn hk hlt]; norm_num)
      · rw [h2 n k hn hlt]; exact Set.finite_empty
  have hdisj : ∀ j k, j ≠ k → Disjoint ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((j : ℕ) : ℝ) - π / 2) (2 * π * ((j : ℕ) : ℝ) + π / 2)) ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((k : ℕ) : ℝ) - π / 2) (2 * π * ((k : ℕ) : ℝ) + π / 2)) := fun j k h =>
    (arc_disjoint h).mono Set.inter_subset_right Set.inter_subset_right
  rw [cover, ncard_biUnion_range _ hfin hdisj, Finset.sum_range_succ', h3']
  have : ∀ k ∈ Finset.range K, ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc (2 * π * ((k + 1 : ℕ) : ℝ) - π / 2) (2 * π * ((k + 1 : ℕ) : ℝ) + π / 2)).ncard = 2 := by
    intro k hk
    exact h1 n (k + 1) hn (Nat.succ_pos k) (small (k + 1) (Nat.succ_pos k)
      (by have := Finset.mem_range.1 hk; omega))
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_const, Finset.card_range]
  ring

end OMA.R_oeis_a361826_R1
