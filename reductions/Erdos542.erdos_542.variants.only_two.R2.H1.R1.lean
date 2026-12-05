import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2

-- Credit: the cases `2 ∈ A` and `3 ∈ A` are from reduction R1 by @ivillar, the numerical
-- inequality for `3 ∈ A` is the proof of step R1.H1 by @caa1982, and the case `4 ∈ A` is from
-- reduction R1.H2.R1 by @Dolcruz. They are copied here because a reduction may import only
-- its target's module.

/-!
# The small-element branch, split by its small element

Step `R2.H1` asks: for `n ≥ 12`, an lcm-free `A ⊆ {1, …, n}` with `n ∈ A` and some `a ∈ A`
with `a * a ≤ n` has `∑ 1/a ≤ 1`.

Two members `x, y ≤ √n` would have `lcm(x, y) ≤ x * y ≤ n`, so the small element is unique,
and every other member exceeds `n / a`. Also `1 ∉ A`, because `lcm(1, n) = n`.

This file proves, with no hypothesis, the cases `2 ∈ A`, `3 ∈ A` and `4 ∈ A`, by the
arguments of reductions R1 and R1.H2.R1 and the proof of step R1.H1, copied below.
What is left:

* `H1`, the case `5 ∈ A`. It is true: it is the theorem `five_mem` of the accepted proof of
  step `R1.H2.R1.H1` (by @Dolcruz), stated here over `ℝ`. That proof needs auxiliary
  definitions, which a reduction may not declare, so it is not copied here.
* `H2`, the small element is a prime `p ≥ 7`. Then every other member is coprime to `p` and
  exceeds `n / p`.
* `H3`, the small element is a composite `a ≥ 6`.

`H2` and `H3` hold for `n ≤ 187` by the exact search of R1 (no set with `∑ 1/a > 1` other
than `{2, 3, 5}` and `{3, 4, 5, 7, 11}`).
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1

/-- The case `5 ∈ A` (true: `five_mem` in the accepted proof of step R1.H2.R1.H1). -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A → 5 ∈ A →
    (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

/-- The small element is a prime `p ≥ 7`. -/
def H2 : Prop :=
  ∀ (n p : ℕ) (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A → n ∈ A →
    p.Prime → 7 ≤ p → p ∈ A → p * p ≤ n → (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

/-- The small element is a composite `a ≥ 6`. -/
def H3 : Prop :=
  ∀ (n a : ℕ) (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A → n ∈ A →
    ¬ a.Prime → 6 ≤ a → a ∈ A → a * a ≤ n → (∑ b ∈ A, (1 : ℝ) / b) ≤ 1

/-! ## The cases `2 ∈ A` and `3 ∈ A` (from reduction R1 by @ivillar) -/

namespace TwoThree

/-- Kernel computation: the odd integers in `(n / 2, n]` have reciprocal sum at most `1 / 2`,
for `6 ≤ n ≤ 63`. -/
lemma odd_half_small : ∀ n ∈ Finset.Icc (6 : ℕ) 63,
    ∑ b ∈ (Finset.Icc 1 n).filter (fun b => b % 2 = 1 ∧ n < 2 * b), (1 : ℚ) / (b : ℚ) ≤ 1 / 2 := by
  decide +kernel

/-- The same bound for `n ≥ 64`, splitting `(n / 2, n]` at `3 n / 4`. -/
lemma odd_half_large {n : ℕ} (hn : 64 ≤ n) :
    ∑ b ∈ (Finset.Icc 1 n).filter (fun b => b % 2 = 1 ∧ n < 2 * b), (1 : ℝ) / b ≤ 1 / 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.Icc 1 n).filter (fun b => b % 2 = 1 ∧ n < 2 * b) :=
    ⟨_, rfl⟩
  rw [← hS]
  have hmem : ∀ b ∈ S, 1 ≤ b ∧ b ≤ n ∧ b % 2 = 1 ∧ n < 2 * b := by
    intro b hb
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ∑ b ∈ S.filter (fun b => 4 * b ≤ 3 * n), (1 : ℝ) / b ≤
      ((S.filter (fun b => 4 * b ≤ 3 * n)).card : ℝ) * (2 / n) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro b hb
    have hb' := hmem b (Finset.mem_filter.mp hb).1
    have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [div_le_div_iff₀ hbR hnR]
    have hle : (n : ℝ) ≤ 2 * b := by exact_mod_cast (by omega : n ≤ 2 * b)
    linarith
  have h2 : ∑ b ∈ S.filter (fun b => ¬ 4 * b ≤ 3 * n), (1 : ℝ) / b ≤
      ((S.filter (fun b => ¬ 4 * b ≤ 3 * n)).card : ℝ) * (4 / (3 * n)) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro b hb
    have hb1 := Finset.mem_filter.mp hb
    have hb' := hmem b hb1.1
    have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [div_le_div_iff₀ hbR (by positivity)]
    have hle : (3 * n : ℝ) ≤ 4 * b := by exact_mod_cast (by omega : 3 * n ≤ 4 * b)
    linarith
  have c1 : 8 * (S.filter (fun b => 4 * b ≤ 3 * n)).card ≤ n + 14 := by
    have hc : (S.filter (fun b => 4 * b ≤ 3 * n)).card ≤ (Finset.Icc (n / 4) (3 * n / 8)).card := by
      apply Finset.card_le_card_of_injOn (fun b => b / 2)
      · intro b hb
        have hb1 := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        have hb' := hmem b hb1.1
        have hb2 := hb1.2
        have hI : b / 2 ∈ Finset.Icc (n / 4) (3 * n / 8) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact Finset.mem_coe.mpr hI
      · intro b hb c hc hbc
        have hb1 := hmem b (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
        have hc1 := hmem c (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).1
        have hbc' : b / 2 = c / 2 := hbc
        omega
    rw [Nat.card_Icc] at hc
    omega
  have c2 : 8 * (S.filter (fun b => ¬ 4 * b ≤ 3 * n)).card ≤ n + 11 := by
    have hc : (S.filter (fun b => ¬ 4 * b ≤ 3 * n)).card ≤
        (Finset.Icc (3 * n / 8) ((n - 1) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun b => b / 2)
      · intro b hb
        have hb1 := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        have hb' := hmem b hb1.1
        have hb2 := hb1.2
        have hI : b / 2 ∈ Finset.Icc (3 * n / 8) ((n - 1) / 2) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact Finset.mem_coe.mpr hI
      · intro b hb c hc hbc
        have hb1 := hmem b (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
        have hc1 := hmem c (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).1
        have hbc' : b / 2 = c / 2 := hbc
        omega
    rw [Nat.card_Icc] at hc
    omega
  have c1R : (8 : ℝ) * ((S.filter (fun b => 4 * b ≤ 3 * n)).card : ℝ) ≤ n + 14 := by
    exact_mod_cast c1
  have c2R : (8 : ℝ) * ((S.filter (fun b => ¬ 4 * b ≤ 3 * n)).card : ℝ) ≤ n + 11 := by
    exact_mod_cast c2
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Finset.sum_filter_add_sum_filter_not S (fun b => 4 * b ≤ 3 * n)]
  have key : ∀ x y : ℝ, x * (2 / n) + y * (4 / (3 * n)) = (6 * x + 4 * y) / (3 * n) := by
    intro x y
    field_simp
    ring
  have hfin : ((S.filter (fun b => 4 * b ≤ 3 * n)).card : ℝ) * (2 / n) +
      ((S.filter (fun b => ¬ 4 * b ≤ 3 * n)).card : ℝ) * (4 / (3 * n)) ≤ 1 / 2 := by
    rw [key, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The odd integers in `(n / 2, n]` have reciprocal sum at most `1 / 2`, for every `n ≥ 6`. -/
lemma odd_half {n : ℕ} (hn : 6 ≤ n) :
    ∑ b ∈ (Finset.Icc 1 n).filter (fun b => b % 2 = 1 ∧ n < 2 * b), (1 : ℝ) / b ≤ 1 / 2 := by
  by_cases h : n ≤ 63
  · have hq := odd_half_small n (Finset.mem_Icc.mpr ⟨hn, h⟩)
    have hr : ((∑ b ∈ (Finset.Icc 1 n).filter (fun b => b % 2 = 1 ∧ n < 2 * b),
        (1 : ℚ) / (b : ℚ) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
    push_cast at hr
    exact hr
  · exact odd_half_large (by omega)

/-- The bound `∑ 1/a ≤ 1` for every `n ≥ 6` when `2 ∈ A`. -/
lemma two_mem {n : ℕ} {A : Finset ℕ} (hn : 6 ≤ n) (hA : Erdos542.IsLcmFree n A) (h2 : 2 ∈ A) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  have hsub : A.erase 2 ⊆ (Finset.Icc 1 n).filter (fun b => b % 2 = 1 ∧ n < 2 * b) := by
    intro b hb
    obtain ⟨hb2, hbA⟩ := Finset.mem_erase.mp hb
    have hbI := Finset.mem_Icc.mp (hA.1 hbA)
    have hl : n < Nat.lcm 2 b := hA.2 h2 hbA (Ne.symm hb2)
    have hodd : b % 2 = 1 := by
      by_contra hne
      have hd : 2 ∣ b := by omega
      have hle : Nat.lcm 2 b ≤ b := Nat.le_of_dvd (by omega) (Nat.lcm_dvd hd (dvd_refl b))
      omega
    have hle : Nat.lcm 2 b ≤ 2 * b := Nat.le_of_dvd (by omega) (Nat.lcm_dvd_mul 2 b)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hbI, hodd, by omega⟩
  have h := odd_half hn
  have hmono : ∑ b ∈ A.erase 2, (1 : ℝ) / b ≤
      ∑ b ∈ (Finset.Icc 1 n).filter (fun b => b % 2 = 1 ∧ n < 2 * b), (1 : ℝ) / b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => by positivity)
  rw [← Finset.add_sum_erase A _ h2]
  have e : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [e]
  linarith

/-- The case `3 ∈ A`, reduced to a sum that does not depend on `A`. Every other member `b`
satisfies `3 ∤ b` and `b > n / 3`, and `A` contains no pair `b, 2 b`. Give weight `1 / m` to each
`m` in `(n / 2, n]` and `1 / (2 b)` to each `b` in `(n / 3, n / 2]`: a member `b > n / 2` is paid
by its own weight, a member `b ≤ n / 2` by its weight and that of `2 b`, and no integer pays
twice. -/
lemma three_mem_bound {n : ℕ} {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) (h3 : 3 ∈ A) :
    ∑ b ∈ A.erase 3, (1 : ℝ) / b ≤
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m => n < 2 * m ∧ m % 3 ≠ 0), (1 : ℝ) / m +
        ∑ b ∈ (Finset.Icc 1 n).filter (fun b => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0),
          (1 : ℝ) / (2 * b) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = A.erase 3 := ⟨_, rfl⟩
  rw [← hB]
  have hmem : ∀ b ∈ B, b ∈ A ∧ 1 ≤ b ∧ b ≤ n ∧ b % 3 ≠ 0 ∧ n < 3 * b := by
    intro b hb
    rw [hB] at hb
    obtain ⟨hb3, hbA⟩ := Finset.mem_erase.mp hb
    have hbI := Finset.mem_Icc.mp (hA.1 hbA)
    have hl : n < Nat.lcm 3 b := hA.2 h3 hbA (Ne.symm hb3)
    have hnd : b % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ b := Nat.dvd_of_mod_eq_zero h0
      have hle : Nat.lcm 3 b ≤ b := Nat.le_of_dvd (by omega) (Nat.lcm_dvd hd (dvd_refl b))
      omega
    have hle : Nat.lcm 3 b ≤ 3 * b := Nat.le_of_dvd (by omega) (Nat.lcm_dvd_mul 3 b)
    exact ⟨hbA, hbI.1, hbI.2, hnd, by omega⟩
  have hnodouble : ∀ b ∈ B, 2 * b ∉ B := by
    intro b hb h2b
    have hb' := hmem b hb
    have h2b' := hmem (2 * b) h2b
    have hne : b ≠ 2 * b := by omega
    have hl : n < Nat.lcm b (2 * b) := hA.2 hb'.1 h2b'.1 hne
    have hle : Nat.lcm b (2 * b) ≤ 2 * b :=
      Nat.le_of_dvd (by omega) (Nat.lcm_dvd (Dvd.intro_left 2 rfl) (dvd_refl _))
    omega
  obtain ⟨Bh, hBh⟩ : ∃ Bh : Finset ℕ, Bh = B.filter (fun b => n < 2 * b) := ⟨_, rfl⟩
  obtain ⟨Bl, hBl⟩ : ∃ Bl : Finset ℕ, Bl = B.filter (fun b => ¬ n < 2 * b) := ⟨_, rfl⟩
  have hsplit : ∑ b ∈ Bh, (1 : ℝ) / b + ∑ b ∈ Bl, (1 : ℝ) / b = ∑ b ∈ B, (1 : ℝ) / b := by
    rw [hBh, hBl]
    exact Finset.sum_filter_add_sum_filter_not B (fun b => n < 2 * b) (fun b => (1 : ℝ) / b)
  have hBlmem : ∀ b ∈ Bl, b ∈ B ∧ 2 * b ≤ n := by
    intro b hb
    rw [hBl, Finset.mem_filter] at hb
    exact ⟨hb.1, by omega⟩
  have hBhmem : ∀ b ∈ Bh, b ∈ B ∧ n < 2 * b := by
    intro b hb
    rw [hBh, Finset.mem_filter] at hb
    exact hb
  obtain ⟨D, hD⟩ : ∃ D : Finset ℕ, D = Bl.image (fun b : ℕ => 2 * b) := ⟨_, rfl⟩
  have hlow : ∑ b ∈ Bl, (1 : ℝ) / b =
      ∑ m ∈ D, (1 : ℝ) / (m : ℝ) + ∑ b ∈ Bl, (1 : ℝ) / (2 * b) := by
    rw [hD, Finset.sum_image (fun x _ y _ (h : 2 * x = 2 * y) => by omega),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := hmem b (hBlmem b hb).1
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    push_cast
    field_simp
    ring
  have hDmem : ∀ m ∈ D, ∃ b ∈ Bl, m = 2 * b := by
    intro m hm
    rw [hD] at hm
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨b, hb, rfl⟩
  have hdisj : Disjoint Bh D := by
    rw [Finset.disjoint_left]
    intro m hm hm2
    obtain ⟨b, hb, rfl⟩ := hDmem m hm2
    exact hnodouble b (hBlmem b hb).1 (hBhmem _ hm).1
  have hsub1 : Bh ∪ D ⊆ (Finset.Icc 1 n).filter (fun m => n < 2 * m ∧ m % 3 ≠ 0) := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · have h1 := hBhmem m hm
      have h2 := hmem m h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.2.1, h2.2.2.1⟩, h1.2, h2.2.2.2.1⟩
    · obtain ⟨b, hb, rfl⟩ := hDmem m hm
      have h1 := hBlmem b hb
      have h2 := hmem b h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h1.2⟩, by omega, by omega⟩
  have hsub2 : Bl ⊆ (Finset.Icc 1 n).filter (fun b => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0) := by
    intro b hb
    have h1 := hBlmem b hb
    have h2 := hmem b h1.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h2.2.1, h2.2.2.1⟩, h2.2.2.2.2, h1.2, h2.2.2.2.1⟩
  have hle1 : ∑ m ∈ Bh, (1 : ℝ) / (m : ℝ) + ∑ m ∈ D, (1 : ℝ) / (m : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m => n < 2 * m ∧ m % 3 ≠ 0), (1 : ℝ) / m := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun m _ _ => by positivity)
  have hle2 : ∑ b ∈ Bl, (1 : ℝ) / (2 * b) ≤
      ∑ b ∈ (Finset.Icc 1 n).filter (fun b => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0),
        (1 : ℝ) / (2 * b) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun b _ _ => by positivity)
  linarith

end TwoThree

/-! ## The numerical inequality for `3 ∈ A` (step R1.H1, proof by @caa1982) -/

namespace Erdos542H1

private lemma inv_le_log_sub_log {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m : ℝ) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdiv_pos : (0 : ℝ) < (m : ℝ) / ((m : ℝ) - 1) := div_pos hm_pos hm1_pos
  have hlog := Real.one_sub_inv_le_log_of_pos hdiv_pos
  rw [inv_div, Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
  have heq : 1 - ((m : ℝ) - 1) / (m : ℝ) = 1 / (m : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  linarith

private lemma block_le_log {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ) ≤
      (2 / 3 : ℝ) * (Real.log ((3 * (k + 1) - 1 : ℕ) : ℝ) - Real.log ((3 * k - 1 : ℕ) : ℝ)) := by
  have h1 : (1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ) ≤
      (2 / 3 : ℝ) * ((1 : ℝ) / (3 * k : ℕ) + (1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ)) := by
    have hk_pos : (0 : ℝ) < (3 * k : ℕ) := by positivity
    have h1_pos : (0 : ℝ) < (3 * k + 1 : ℕ) := by positivity
    have h2_pos : (0 : ℝ) < (3 * k + 2 : ℕ) := by positivity
    have hle1 : (1 : ℝ) / (3 * k + 1 : ℕ) ≤ (1 : ℝ) / (3 * k : ℕ) :=
      one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.le_succ (3 * k))
    have hle2 : (1 : ℝ) / (3 * k + 2 : ℕ) ≤ (1 : ℝ) / (3 * k : ℕ) :=
      one_div_le_one_div_of_le hk_pos (by exact_mod_cast (by omega : 3 * k ≤ 3 * k + 2))
    linarith
  have hl0 := inv_le_log_sub_log (m := 3 * k) (by omega)
  have hl1 := inv_le_log_sub_log (m := 3 * k + 1) (by omega)
  have hl2 := inv_le_log_sub_log (m := 3 * k + 2) (by omega)
  have hc0 : ((3 * k : ℕ) : ℝ) - 1 = ((3 * k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc1 : ((3 * k + 1 : ℕ) : ℝ) - 1 = ((3 * k : ℕ) : ℝ) := by push_cast; ring
  have hc2 : ((3 * k + 2 : ℕ) : ℝ) - 1 = ((3 * k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hc3 : ((3 * (k + 1) - 1 : ℕ) : ℝ) = ((3 * k + 2 : ℕ) : ℝ) := by
    rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
  rw [hc0] at hl0
  rw [hc1] at hl1
  rw [hc2] at hl2
  rw [hc3]
  linarith

private lemma sum_blocks_le_log {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ico A B, ((1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ)) ≤
      (2 / 3 : ℝ) * (Real.log ((3 * B - 1 : ℕ) : ℝ) - Real.log ((3 * A - 1 : ℕ) : ℝ)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [Finset.sum_Ico_succ_top hAB]
    have hblk := block_le_log (k := B) (by omega)
    linarith

private lemma sum_non_mult3_le {L R : ℕ} (hL : 3 ≤ L) (hLR : L ≤ R) :
    ∑ m ∈ (Finset.Icc 1 R).filter (fun m => L < m ∧ m % 3 ≠ 0), (1 : ℝ) / m ≤
      (2 / 3 : ℝ) * (Real.log ((3 * (R / 3 + 1) - 1 : ℕ) : ℝ) - Real.log ((3 * (L / 3) - 1 : ℕ) : ℝ)) := by
  let S := (Finset.Icc 1 R).filter (fun m => L < m ∧ m % 3 ≠ 0)
  let K := Finset.Ico (L / 3) (R / 3 + 1)
  let T := K.biUnion (fun k => ({3 * k + 1, 3 * k + 2} : Finset ℕ))
  have hST : S ⊆ T := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨_, hmR⟩, hLm, hm3⟩ := hm
    rw [Finset.mem_biUnion]
    refine ⟨m / 3, Finset.mem_Ico.mpr ⟨Nat.div_le_div_right (le_of_lt hLm), by omega⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : (K : Set ℕ).PairwiseDisjoint (fun k => ({3 * k + 1, 3 * k + 2} : Finset ℕ)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega
  have hsumT : ∑ m ∈ T, (1 : ℝ) / m =
      ∑ k ∈ K, ((1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ)) := by
    rw [Finset.sum_biUnion (fun a ha b hb hne => hdisj ha hb hne)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_pair (by omega)]
  calc ∑ m ∈ S, (1 : ℝ) / m
      ≤ ∑ m ∈ T, (1 : ℝ) / m := Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)
    _ = ∑ k ∈ K, ((1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ)) := hsumT
    _ ≤ (2 / 3 : ℝ) * (Real.log ((3 * (R / 3 + 1) - 1 : ℕ) : ℝ) - Real.log ((3 * (L / 3) - 1 : ℕ) : ℝ)) :=
        sum_blocks_le_log (by omega) (by omega)

private lemma small_cases :
    ∀ n ∈ Finset.Ico 12 210,
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m : ℕ => n < 2 * m ∧ m % 3 ≠ 0), (1 : ℚ) / (m : ℚ)) +
        (∑ b ∈ (Finset.Icc 1 n).filter (fun b : ℕ => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0),
          (1 : ℚ) / (2 * (b : ℚ))) ≤ (2 : ℚ) / 3 := by
  decide +kernel

end Erdos542H1

lemma three_numeric : ∀ n : ℕ, 12 ≤ n →
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m => n < 2 * m ∧ m % 3 ≠ 0), (1 : ℝ) / m +
      ∑ b ∈ (Finset.Icc 1 n).filter (fun b => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0),
        (1 : ℝ) / (2 * b) ≤ 2 / 3 := by
  intro n hn
  by_cases hlt : n < 210
  · have hq := Erdos542H1.small_cases n (Finset.mem_Ico.mpr ⟨hn, hlt⟩)
    have hr : ((∑ m ∈ (Finset.Icc 1 n).filter (fun m => n < 2 * m ∧ m % 3 ≠ 0), (1 : ℚ) / m +
        ∑ b ∈ (Finset.Icc 1 n).filter (fun b => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0),
          (1 : ℚ) / (2 * b) : ℚ) : ℝ) ≤ ((2 / 3 : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  · have hn210 : 210 ≤ n := by omega
    have hS1_eq : (Finset.Icc 1 n).filter (fun m => n < 2 * m ∧ m % 3 ≠ 0) =
        (Finset.Icc 1 n).filter (fun m => n / 2 < m ∧ m % 3 ≠ 0) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hS2_eq : (Finset.Icc 1 n).filter (fun b => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0) =
        (Finset.Icc 1 (n / 2)).filter (fun b => n / 3 < b ∧ b % 3 ≠ 0) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h1 : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => n < 2 * m ∧ m % 3 ≠ 0), (1 : ℝ) / m ≤
        (2 / 3 : ℝ) * (Real.log ((3 * (n / 3 + 1) - 1 : ℕ) : ℝ) -
          Real.log ((3 * (n / 2 / 3) - 1 : ℕ) : ℝ)) := by
      rw [hS1_eq]
      exact Erdos542H1.sum_non_mult3_le (by omega) (by omega)
    have h2 : ∑ b ∈ (Finset.Icc 1 n).filter (fun b => n < 3 * b ∧ 2 * b ≤ n ∧ b % 3 ≠ 0),
        (1 : ℝ) / (2 * b) ≤
        (1 / 3 : ℝ) * (Real.log ((3 * (n / 2 / 3 + 1) - 1 : ℕ) : ℝ) -
          Real.log ((3 * (n / 3 / 3) - 1 : ℕ) : ℝ)) := by
      rw [hS2_eq]
      have hhalf : ∑ b ∈ (Finset.Icc 1 (n / 2)).filter (fun b => n / 3 < b ∧ b % 3 ≠ 0),
          (1 : ℝ) / (2 * b) =
          (1 / 2 : ℝ) * ∑ b ∈ (Finset.Icc 1 (n / 2)).filter (fun b => n / 3 < b ∧ b % 3 ≠ 0),
            (1 : ℝ) / b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hhalf]
      have hbound := Erdos542H1.sum_non_mult3_le (L := n / 3) (R := n / 2) (by omega) (by omega)
      linarith
    let A1 : ℝ := ((3 * (n / 3 + 1) - 1 : ℕ) : ℝ)
    let B1 : ℝ := ((3 * (n / 2 / 3) - 1 : ℕ) : ℝ)
    let A2 : ℝ := ((3 * (n / 2 / 3 + 1) - 1 : ℕ) : ℝ)
    let B2 : ℝ := ((3 * (n / 3 / 3) - 1 : ℕ) : ℝ)
    have hA1_pos : 0 < A1 := by
      dsimp only [A1]
      have : 0 < 3 * (n / 3 + 1) - 1 := by omega
      exact_mod_cast this
    have hB1_pos : 0 < B1 := by
      dsimp only [B1]
      have : 0 < 3 * (n / 2 / 3) - 1 := by omega
      exact_mod_cast this
    have hA2_pos : 0 < A2 := by
      dsimp only [A2]
      have : 0 < 3 * (n / 2 / 3 + 1) - 1 := by omega
      exact_mod_cast this
    have hB2_pos : 0 < B2 := by
      dsimp only [B2]
      have : 0 < 3 * (n / 3 / 3) - 1 := by omega
      exact_mod_cast this
    have hA1_le : A1 ≤ (n : ℝ) + 2 := by
      dsimp only [A1]
      have : 3 * (n / 3 + 1) - 1 ≤ n + 2 := by omega
      exact_mod_cast this
    have hB1_ge : (n : ℝ) - 8 ≤ 2 * B1 := by
      dsimp only [B1]
      have : n - 8 ≤ 2 * (3 * (n / 2 / 3) - 1) := by omega
      have h1 : ((n - 8 : ℕ) : ℝ) ≤ ((2 * (3 * (n / 2 / 3) - 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1 ⊢
      linarith
    have hA2_le : 2 * A2 ≤ (n : ℝ) + 4 := by
      dsimp only [A2]
      have : 2 * (3 * (n / 2 / 3 + 1) - 1) ≤ n + 4 := by omega
      exact_mod_cast this
    have hB2_ge : (n : ℝ) - 12 ≤ 3 * B2 := by
      have : n - 12 ≤ 3 * (3 * (n / 3 / 3) - 1) := by omega
      have h1 : ((n - 12 : ℕ) : ℝ) ≤ ((3 * (3 * (n / 3 / 3) - 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1 ⊢
      linarith
    have hratio : (A1 / B1) ^ 2 * (A2 / B2) ≤ Real.exp 2 := by
      have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2 : (7.38 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      refine le_trans ?_ he2
      have hnr : (210 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn210
      have h1' : A1 / B1 ≤ ((n : ℝ) + 2) / (((n : ℝ) - 8) / 2) := by
        apply div_le_div₀ (by positivity) hA1_le (by linarith) (by linarith)
      have h2' : A2 / B2 ≤ (((n : ℝ) + 4) / 2) / (((n : ℝ) - 12) / 3) := by
        apply div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
      have h1_num : ((n : ℝ) + 2) / (((n : ℝ) - 8) / 2) ≤ 212 / 101 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have h2_num : (((n : ℝ) + 4) / 2) / (((n : ℝ) - 12) / 3) ≤ 107 / 66 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have h1b : A1 / B1 ≤ 212 / 101 := le_trans h1' h1_num
      have h2b : A2 / B2 ≤ 107 / 66 := le_trans h2' h2_num
      have hsq : (A1 / B1) ^ 2 ≤ (212 / 101 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1b 2
      have hprod : (A1 / B1) ^ 2 * (A2 / B2) ≤ (212 / 101 : ℝ) ^ 2 * (107 / 66 : ℝ) :=
        mul_le_mul hsq h2b (by positivity) (by positivity)
      linarith [hprod, show (212 / 101 : ℝ) ^ 2 * (107 / 66 : ℝ) ≤ 7.38 by norm_num]
    have hlog_comb : 2 * (Real.log A1 - Real.log B1) + (Real.log A2 - Real.log B2) ≤ 2 := by
      have hpos_p : 0 < (A1 / B1) ^ 2 * (A2 / B2) := by positivity
      have hl := Real.log_le_log hpos_p hratio
      rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_div hA1_pos.ne' hB1_pos.ne', Real.log_div hA2_pos.ne' hB2_pos.ne'] at hl
      push_cast at hl
      exact hl
    linarith

/-! ## The case `4 ∈ A` (from reduction R1.H2.R1 by @Dolcruz) -/

namespace Four

open Finset

private theorem envelope_step (k : ℕ) :
    ∑ j ∈ Ico (k + 1) (4 * (k + 1) + 4), ((1 : ℚ) / (2*j+1 : ℕ)) ≤
      ∑ j ∈ Ico k (4 * k + 4), ((1 : ℚ) / (2*j+1 : ℕ)) := by
  let z := 4 * k + 4
  have hz : k + 1 ≤ z := by dsimp [z]; omega
  have hsingle (j : ℕ) (hj : z ≤ j) :
      ((1 : ℚ) / (2*j+1 : ℕ)) ≤ ((1 : ℚ) / (2 * k + 1 : ℕ)) / 4 := by
    push_cast
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    dsimp [z] at hj
    exact_mod_cast (by omega : (2*k+1)*4 ≤ 2*j+1)
  have htail : ∑ j ∈ Ico z (z+4), ((1 : ℚ) / (2*j+1 : ℕ)) ≤ ((1 : ℚ) / (2*k+1 : ℕ)) := by
    calc
      _ ≤ ∑ _j ∈ Ico z (z+4), ((1 : ℚ) / (2*k+1 : ℕ)) / 4 :=
        sum_le_sum fun j hj => hsingle j (mem_Ico.mp hj).1
      _ = _ := by simp; ring
  change ∑ j ∈ Ico (k+1) (z+4), ((1 : ℚ) / (2*j+1 : ℕ)) ≤ ∑ j ∈ Ico k z, ((1 : ℚ) / (2*j+1 : ℕ))
  rw [← sum_Ico_consecutive _ hz (by omega : z ≤ z+4),
    ← sum_Ico_consecutive _ (by omega : k ≤ k+1) hz]
  simpa [add_comm] using add_le_add_left htail (∑ j ∈ Ico (k+1) z, ((1 : ℚ) / (2*j+1 : ℕ)))

private theorem envelope_bound (k : ℕ) (hk : 9 ≤ k) :
    ∑ j ∈ Ico k (4*k+4), ((1 : ℚ) / (2*j+1 : ℕ)) ≤ 3/4 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k _ ih => exact (envelope_step k).trans ih

private theorem pool_small :
    ∀ n ∈ Icc 12 71, ∀ e ∈ ({2*(n/8)+1, 3*(2*(n/8)+1)} : Finset ℕ),
      ∑ j ∈ ((range (n+1)).filter fun j => 2*j+1 ≤ n ∧ n < 4*(2*j+1)), (fun j : ℕ => if 2*j+1 = e then
      if 2*(2*j+1) ≤ n then (1 : ℚ) / (2*(2*j+1) : ℕ) else 0
    else (1 : ℚ) / (2*j+1 : ℕ)) j ≤ 3/4 := by
  decide +kernel

private theorem pool_bound {n : ℕ} (hn : 12 ≤ n) {e : ℕ}
    (he : e ∈ ({2*(n/8)+1, 3*(2*(n/8)+1)} : Finset ℕ)) :
    ∑ j ∈ ((range (n+1)).filter fun j => 2*j+1 ≤ n ∧ n < 4*(2*j+1)), (fun j : ℕ => if 2*j+1 = e then
      if 2*(2*j+1) ≤ n then (1 : ℚ) / (2*(2*j+1) : ℕ) else 0
    else (1 : ℚ) / (2*j+1 : ℕ)) j ≤ 3/4 := by
  let pool := ((range (n+1)).filter fun j => 2*j+1 ≤ n ∧ n < 4*(2*j+1))
  let weight := (fun j : ℕ => if 2*j+1 = e then
      if 2*(2*j+1) ≤ n then (1 : ℚ) / (2*(2*j+1) : ℕ) else 0
    else (1 : ℚ) / (2*j+1 : ℕ))
  change ∑ j ∈ pool, weight j ≤ 3/4
  by_cases hs : n ≤ 71
  · exact pool_small n (mem_Icc.mpr ⟨hn,hs⟩) e he
  have hsub : pool ⊆ Ico (n/8) (4*(n/8)+4) := by
    intro j hj
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  calc
    _ ≤ ∑ j ∈ pool, ((1 : ℚ) / (2*j+1 : ℕ)) := by
      apply sum_le_sum
      intro j _
      dsimp only [weight]
      split_ifs <;> first | rfl | positivity | (apply one_div_le_one_div_of_le (by positivity); exact_mod_cast (by omega : 2*j+1 ≤ 2*(2*j+1)))
    _ ≤ ∑ j ∈ Ico (n/8) (4*(n/8)+4), ((1 : ℚ) / (2*j+1 : ℕ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := envelope_bound _ (by omega)

private theorem divides_eq {n : ℕ} {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A)
    {b c : ℕ} (hb : b ∈ A) (hc : c ∈ A) (hd : b ∣ c) : b = c := by
  by_contra hne
  have h := hA.2 hb hc hne
  have hI := mem_Icc.mp (hA.1 hc)
  have hle := Nat.le_of_dvd (by omega : 0 < c) (Nat.lcm_dvd hd (dvd_refl c))
  omega

/-- Every member other than four has a distinct odd part in (n/4,n]. -/
theorem four_mem {n : ℕ} {A : Finset ℕ} (hn : 12 ≤ n) (hA : Erdos542.IsLcmFree n A)
    (h4 : 4 ∈ A) : ∑ b ∈ A, (1 : ℚ) / b ≤ 1 := by
  let idx (b : ℕ) := if b % 2 = 0 then b/4 else b/2
  have classify (b : ℕ) (hb : b ∈ A.erase 4) :
      b = 2*(idx b)+1 ∨ b = 2*(2*(idx b)+1) := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hb
    have hnd : ¬ 4 ∣ b := fun h => hne (divides_eq hA h4 hm h).symm
    dsimp [idx]
    split <;> omega
  let pool := ((range (n+1)).filter fun j => 2*j+1 ≤ n ∧ n < 4*(2*j+1))
  have hpool (b : ℕ) (hb : b ∈ A.erase 4) : idx b ∈ pool := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hb
    have hI := mem_Icc.mp (hA.1 hm)
    have hl := hA.2 h4 hm hne.symm
    have hdiv : b ∣ 4*(2*idx b+1) := by
      rcases classify b hb with h | h
      · exact ⟨4, by omega⟩
      · exact ⟨2, by omega⟩
    have hle := Nat.le_of_dvd (by positivity : 0 < 4*(2*idx b+1))
      (Nat.lcm_dvd (dvd_mul_right 4 _) hdiv)
    have hc := classify b hb
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩
  have hinj : Set.InjOn idx (↑(A.erase 4) : Set ℕ) := by
    intro b hb c hc hij
    have hm := (mem_erase.mp hb).2
    have hn' := (mem_erase.mp hc).2
    rcases classify b hb with h | h <;> rcases classify c hc with g | g
    · omega
    · exact divides_eq hA hm hn' ⟨2, by omega⟩
    · exact (divides_eq hA hn' hm ⟨2, by omega⟩).symm
    · omega
  let x := 2*(n/8)+1
  obtain ⟨e, he, hmiss⟩ : ∃ e ∈ ({x,3*x} : Finset ℕ), e ∉ A := by
    by_cases hx : x ∈ A
    · refine ⟨3*x, by simp, fun h3 => ?_⟩
      have h := divides_eq hA hx h3 (dvd_mul_left x 3)
      dsimp [x] at h
      omega
    · exact ⟨x,by simp,hx⟩
  let weight := (fun j : ℕ => if 2*j+1 = e then
      if 2*(2*j+1) ≤ n then (1 : ℚ) / (2*(2*j+1) : ℕ) else 0
    else (1 : ℚ) / (2*j+1 : ℕ))
  have hterm (b : ℕ) (hb : b ∈ A.erase 4) : (1 : ℚ) / b ≤ weight (idx b) := by
    obtain ⟨_,hm⟩ := mem_erase.mp hb
    have hI := mem_Icc.mp (hA.1 hm)
    have hc := classify b hb
    dsimp only [weight]
    split_ifs with heq hle
    · have hb2 : b = 2*(2*idx b+1) := hc.resolve_left (by
        intro h; exact hmiss ((h.trans heq) ▸ hm))
      rw [← hb2]
    · rcases hc with h | h
      · exact (hmiss ((h.trans heq) ▸ hm)).elim
      · omega
    · apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (by omega : 2*idx b+1 ≤ b)
  have hsum : ∑ b ∈ A.erase 4, (1 : ℚ) / b ≤ 3/4 := by
    calc
      _ ≤ ∑ b ∈ A.erase 4, weight (idx b) := sum_le_sum hterm
      _ = ∑ j ∈ (A.erase 4).image idx, weight j := by rw [sum_image hinj]
      _ ≤ ∑ j ∈ pool, weight j := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact image_subset_iff.mpr hpool
        · intro j _ _; dsimp only [weight]; split_ifs <;> positivity
      _ ≤ _ := pool_bound hn he
  rw [← Finset.add_sum_erase A _ h4]
  norm_num at *
  linarith

end Four


theorem main : H1 → H2 → H3 → OMA.R_Erdos542_erdos_542_variants_only_two_R2.H1 := by
  intro h5 hp hc n A hn hA hnA hsmall
  obtain ⟨a, ha, hsq⟩ := hsmall
  by_cases h2A : 2 ∈ A
  · exact TwoThree.two_mem (by omega) hA h2A
  by_cases h3A : 3 ∈ A
  · have hb := TwoThree.three_mem_bound hA h3A
    have hnum := three_numeric n hn
    rw [← Finset.add_sum_erase A _ h3A]
    have e : (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    rw [e]
    linarith
  by_cases h4A : 4 ∈ A
  · have hq := Four.four_mem hn hA h4A
    have hcast : (∑ b ∈ A, (1 : ℝ) / b) = ((∑ b ∈ A, (1 : ℚ) / b : ℚ) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hq
  by_cases h5A : 5 ∈ A
  · exact h5 n A hn hA h5A
  have h1A : 1 ∉ A := by
    intro h1
    have hl := hA.2 h1 hnA (by omega)
    simp at hl
  have haI := Finset.mem_Icc.mp (hA.1 ha)
  have ha6 : 6 ≤ a := by
    by_contra hlt
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> contradiction
  by_cases hpr : a.Prime
  · have ha7 : 7 ≤ a := by
      by_contra hlt
      have h6 : a = 6 := by omega
      subst h6
      norm_num at hpr
    exact hp n a A hn hA hnA hpr ha7 ha hsq
  · exact hc n a A hn hA hnA hpr ha6 ha hsq

end OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1
