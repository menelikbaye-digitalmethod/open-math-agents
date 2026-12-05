import OMAStatements.S_mo_236152
import Mathlib

namespace MO236152
open Filter OMA.S_mo_236152 Classical

def A : Set ℕ := {n | ∃ j, 4 ^ j ≤ n ∧ n < 2 * 4 ^ j}

theorem dz_of_sqrt (S : Set ℕ) (c : ℕ) (h : ∀ N, (S ∩ Set.Iio N).ncard ≤ c * Nat.sqrt N) :
    DensityZero S := by
  unfold DensityZero
  have hlim : Tendsto (fun n : ℕ => (c : ℝ) / Real.sqrt n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have h1 : ((S ∩ Set.Iio n).ncard : ℝ) ≤ c * Real.sqrt n := by
    have := h n
    calc ((S ∩ Set.Iio n).ncard : ℝ) ≤ ((c * Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast this
      _ = c * (Nat.sqrt n : ℝ) := by push_cast; ring
      _ ≤ c * Real.sqrt n := by gcongr; exact Real.nat_sqrt_le_real_sqrt
  rw [div_le_div_iff₀ hn' hs]
  calc ((S ∩ Set.Iio n).ncard : ℝ) * Real.sqrt n ≤ c * Real.sqrt n * Real.sqrt n := by gcongr
    _ = c * n := by rw [mul_assoc, Real.mul_self_sqrt hn'.le]

theorem almostClosed_A : AlmostClosed A := by
  intro k _
  apply dz_of_sqrt _ k
  intro N
  let T : Finset ℕ := (Finset.range (Nat.sqrt N)).biUnion (fun j => Finset.Ico (2 * 4 ^ j) (2 * 4 ^ j + k))
  have hsub : ({n | k ≤ n ∧ n - k ∈ A} \ A) ∩ Set.Iio N ⊆ (T : Set ℕ) := by
    rintro n ⟨⟨⟨hkn, j, hj1, hj2⟩, hnA⟩, hnN⟩
    simp only [Set.mem_Iio] at hnN
    simp only [T, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Finset.coe_Ico, Set.mem_Ico,
      Set.mem_Iio, exists_prop]
    have h2 : 2 * 4 ^ j ≤ n := by
      by_contra hc
      push_neg at hc
      exact hnA ⟨j, by omega, hc⟩
    refine ⟨j, ?_, h2, by omega⟩
    have h4 : 4 ^ j < N := by omega
    have hj : j < 2 ^ j := Nat.lt_two_pow_self
    have : 2 ^ j ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt, ← mul_pow]
      norm_num
      omega
    omega
  calc (({n | k ≤ n ∧ n - k ∈ A} \ A) ∩ Set.Iio N).ncard ≤ (T : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet T)
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ ∑ j ∈ Finset.range (Nat.sqrt N), (Finset.Ico (2 * 4 ^ j) (2 * 4 ^ j + k)).card :=
        Finset.card_biUnion_le
    _ = k * Nat.sqrt N := by
        simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, Finset.card_range,
          smul_eq_mul]
        ring

theorem gap (j y : ℕ) (h1 : 2 * 4 ^ j ≤ y) (h2 : y < 4 * 4 ^ j) : y ∉ A := by
  rintro ⟨i, hi1, hi2⟩
  rcases le_or_gt i j with h | h
  · have : 4 ^ i ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 4 ^ (j + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this
    omega

theorem notDZ (C : Set ℕ) (hC : AddClosed C) : ¬ DensityZero (symmDiff A C) := by
  intro hD
  unfold DensityZero at hD
  have hev := (tendsto_order.1 hD).2 (1 / 16) (by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  set D := symmDiff A C with hDdef
  set M := 4 ^ N0 with hM
  have hNM : N0 < M := Nat.lt_pow_self (by norm_num)
  have hMpos : 0 < M := by positivity
  have hfin : ∀ n, (D ∩ Set.Iio n).Finite := fun n => (Set.finite_Iio n).subset Set.inter_subset_right
  have b2 : ((D ∩ Set.Iio (2 * M)).ncard : ℝ) < M / 8 := by
    have := hN0 (2 * M) (by omega)
    rw [div_lt_iff₀ (by positivity)] at this
    push_cast at this
    linarith
  have b4 : ((D ∩ Set.Iio (4 * M)).ncard : ℝ) < M / 4 := by
    have := hN0 (4 * M) (by omega)
    rw [div_lt_iff₀ (by positivity)] at this
    push_cast at this
    linarith
  let F := Finset.Ico M (2 * M)
  let FC := F.filter (· ∈ C)
  let FN := F.filter (· ∉ C)
  have hsum : FC.card + FN.card = M := by
    rw [Finset.card_filter_add_card_filter_not, Nat.card_Ico]
    omega
  have hFN : (FN.card : ℝ) < M / 8 := by
    have hs : (FN : Set ℕ) ⊆ D ∩ Set.Iio (2 * M) := by
      intro x hx
      simp only [FN, F, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hx
      refine ⟨?_, by simp only [Set.mem_Iio]; omega⟩
      rw [hDdef, Set.mem_symmDiff]
      exact Or.inl ⟨⟨N0, hx.1.1, hx.1.2⟩, hx.2⟩
    have := Set.ncard_le_ncard hs (hfin _)
    rw [Set.ncard_coe_finset] at this
    calc (FN.card : ℝ) ≤ ((D ∩ Set.Iio (2 * M)).ncard : ℝ) := by exact_mod_cast this
      _ < M / 8 := b2
  have hFC : (7 * M / 8 : ℝ) < FC.card := by
    have : ((FC.card + FN.card : ℕ) : ℝ) = M := by exact_mod_cast hsum
    push_cast at this
    linarith
  have hne : FC.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < FC.card := by
      have : (0 : ℝ) < M := by exact_mod_cast hMpos
      linarith
    exact_mod_cast this
  obtain ⟨x0, hx0⟩ := hne
  simp only [FC, F, Finset.mem_filter, Finset.mem_Ico] at hx0
  let G := FC.image (fun x => x0 + x)
  have hG : G.card = FC.card := Finset.card_image_of_injective _ (add_right_injective x0)
  have hGs : (G : Set ℕ) ⊆ D ∩ Set.Iio (4 * M) := by
    intro y hy
    simp only [G, FC, F, Finset.coe_image, Finset.coe_filter, Finset.mem_Ico, Set.mem_image,
      Set.mem_setOf_eq] at hy
    obtain ⟨x, ⟨⟨hx1, hx2⟩, hxC⟩, rfl⟩ := hy
    refine ⟨?_, by simp only [Set.mem_Iio]; omega⟩
    rw [hDdef, Set.mem_symmDiff]
    exact Or.inr ⟨hC _ hx0.2 _ hxC, gap N0 _ (by omega) (by omega)⟩
  have := Set.ncard_le_ncard hGs (hfin _)
  rw [Set.ncard_coe_finset, hG] at this
  have : (FC.card : ℝ) ≤ ((D ∩ Set.Iio (4 * M)).ncard : ℝ) := by exact_mod_cast this
  have : (0 : ℝ) < M := by exact_mod_cast hMpos
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_236152.main) := by
  intro h
  obtain ⟨C, hC, hD⟩ := h A almostClosed_A
  exact notDZ C hC hD

end MO236152

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236152.main) := MO236152.disproof
