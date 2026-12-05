import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ZagierMZV.zagier_conjecture.R1.H3.R1.H2.R1.H1`

We prove Zagier's conjecture at weight `n = 3`:
1. The only admissible indices of weight `3` are `[3]` and `[2, 1]`.
2. Euler's identity `multiZeta [2, 1] = multiZeta [3]`: via the partial-fraction identity
   `1 / (x * (x + y)^2) + 1 / (y * (x + y)^2) = (1 / x^2) * (1 / y - 1 / (x + y))`,
   telescoping of `∑_{b < N} (1/(b+1) - 1/(b+a+2))` to `H_{a+1} = H_a + 1/(a+1)`,
   and Tonelli's theorem in `ℝ≥0∞`, we obtain `S + S = S + Z` where `S = ofReal (multiZeta [2, 1])`
   and `Z = ofReal (multiZeta [3])`.
3. Summability of the `multiZeta [2, 1]` series via `H_n ≤ 2 * √(n + 1)` gives `S ≠ ⊤`,
   yielding `multiZeta [2, 1] = multiZeta [3]`, and `1 ≤ multiZeta [3]` gives `finrank = 1 = d_3`.
-/

open Filter Topology
open scoped ENNReal

private lemma admissible_weight_three_iff (s : List ℕ) :
    (ZagierMZV.AdmissibleIndex s ∧ ZagierMZV.weight s = 3) ↔ (s = [3] ∨ s = [2, 1]) := by
  constructor
  · rintro ⟨hadm, hw⟩
    cases s with
    | nil =>
      simp [ZagierMZV.weight] at hw
    | cons s₁ rest =>
      simp only [ZagierMZV.AdmissibleIndex] at hadm
      simp only [ZagierMZV.weight, List.sum_cons] at hw
      cases rest with
      | nil =>
        simp only [List.sum_nil, add_zero] at hw
        left
        rw [hw]
      | cons s₂ rest' =>
        simp only [List.sum_cons] at hw
        have hs₂ : 0 < s₂ := hadm.2 s₂ List.mem_cons_self
        cases rest' with
        | nil =>
          simp only [List.sum_nil, add_zero] at hw
          right
          have h1 : s₁ = 2 := by omega
          have h2 : s₂ = 1 := by omega
          rw [h1, h2]
        | cons s₃ rest'' =>
          simp only [List.sum_cons] at hw
          have hs₃ : 0 < s₃ := hadm.2 s₃ (List.mem_cons_of_mem s₂ List.mem_cons_self)
          omega
  · rintro (rfl | rfl)
    · exact ⟨⟨by omega, by simp⟩, by decide⟩
    · exact ⟨⟨by omega, by simp⟩, by decide⟩

private lemma partial_fraction_euler {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / (x * (x + y) ^ 2) + 1 / (y * (x + y) ^ 2) =
      (1 / x ^ 2) * (1 / y - 1 / (x + y)) := by
  have hxy : x + y ≠ 0 := by linarith
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  field_simp
  ring

private lemma sum_range_shift_sub (h : ℕ → ℝ) (k N : ℕ) :
    ∑ b ∈ Finset.range N, (h b - h (b + k)) =
      (∑ i ∈ Finset.range k, h i) - (∑ i ∈ Finset.range k, h (i + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hshift : (∑ i ∈ Finset.range k, h (i + N)) + h (N + k) =
        h N + ∑ i ∈ Finset.range k, h (i + (N + 1)) := by
      have h1 : ∑ i ∈ Finset.range (k + 1), h (i + N) =
          (∑ i ∈ Finset.range k, h (i + N)) + h (k + N) := Finset.sum_range_succ _ k
      have h2 : ∑ i ∈ Finset.range (k + 1), h (i + N) =
          (∑ i ∈ Finset.range k, h (i + 1 + N)) + h (0 + N) := Finset.sum_range_succ' _ k
      have h3 : ∑ i ∈ Finset.range k, h (i + 1 + N) = ∑ i ∈ Finset.range k, h (i + (N + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show i + 1 + N = i + (N + 1) by omega]
      rw [h3, zero_add] at h2
      rw [Nat.add_comm k N] at h1
      linarith
    linarith

private lemma hasSum_harmonic_diff (a : ℕ) :
    HasSum (fun b : ℕ => 1 / (b + 1 : ℝ) - 1 / (a + b + 2 : ℝ))
      (∑ i ∈ Finset.range (a + 1), 1 / (i + 1 : ℝ)) := by
  have hnn : ∀ b : ℕ, 0 ≤ 1 / (b + 1 : ℝ) - 1 / (a + b + 2 : ℝ) := by
    intro b
    have h1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have h2 : (b : ℝ) + 1 ≤ (a : ℝ) + (b : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hle : 1 / ((a : ℝ) + (b : ℝ) + 2) ≤ 1 / ((b : ℝ) + 1) := one_div_le_one_div_of_le h1 h2
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hrew : (fun N : ℕ => ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) - 1 / (a + b + 2 : ℝ))) =
      (fun N : ℕ => (∑ i ∈ Finset.range (a + 1), 1 / (i + 1 : ℝ)) -
        (∑ i ∈ Finset.range (a + 1), 1 / ((i + N : ℕ) + 1 : ℝ))) := by
    ext N
    have h := sum_range_shift_sub (fun n : ℕ => 1 / (n + 1 : ℝ)) (a + 1) N
    have hlhs : ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) - 1 / (a + b + 2 : ℝ)) =
        ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) - 1 / ((b + (a + 1) : ℕ) + 1 : ℝ)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
    rw [hlhs, h]
  rw [hrew]
  have htail : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (a + 1), 1 / ((i + N : ℕ) + 1 : ℝ))
      atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.range (a + 1)) fun i _ =>
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop ((i : ℝ) + 1) tendsto_natCast_atTop_atTop)
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun N => Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hsub := tendsto_const_nhds (x := ∑ i ∈ Finset.range (a + 1), 1 / (i + 1 : ℝ)).sub htail
  simpa only [sub_zero] using hsub

private lemma sum_range_sqrt_diff (n : ℕ) :
    ∑ m ∈ Finset.range n, (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) =
      Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma harmonic_le_two_sqrt (n : ℕ) :
    ∑ m ∈ Finset.range n, (1 / (m + 1 : ℝ)) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have hterm : ∀ m : ℕ, 1 / (m + 1 : ℝ) ≤
      2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
    intro m
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hprod : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      nlinarith
    have hmono : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hle_self : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      have : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt (((m : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt (by push_cast; nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hsum_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
      linarith
    have h1 : 1 ≤ 2 * ((m : ℝ) + 1) * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hdiff_nn : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := by linarith
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ∑ m ∈ Finset.range n, (1 / (m + 1 : ℝ))
      ≤ ∑ m ∈ Finset.range n, (2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ))) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = 2 * ∑ m ∈ Finset.range n, (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 2 * Real.sqrt (n : ℝ) := by rw [sum_range_sqrt_diff]
    _ ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        linarith

private lemma summable_mzv_two_one :
    Summable (fun n : ℕ => (1 / (n + 1 : ℝ) ^ 2) * ∑ m ∈ Finset.range n, 1 / (m + 1 : ℝ)) := by
  have hp : Summable (fun n : ℕ => 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
    have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    exact (h0.comp_injective (add_left_injective 1)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => by positivity)) (fun n => ?_) hp
  have h1 := harmonic_le_two_sqrt n
  have hx : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hrpow : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) =
      (n + 1 : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx,
      show (3 / 2 : ℝ) + (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]
    push_cast
    rfl
  calc (1 / (n + 1 : ℝ) ^ 2) * ∑ m ∈ Finset.range n, 1 / (m + 1 : ℝ)
      ≤ (1 / (n + 1 : ℝ) ^ 2) * (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [← hrpow]
        have ha : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        have hb : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp

private lemma summable_mzv_three :
    Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 3) := by
  have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h1 := h0.comp_injective (add_left_injective 1)
  refine h1.congr fun n => ?_
  dsimp only [Function.comp_apply]
  congr 2
  push_cast
  ring

private lemma multiZeta_two_one_eq_three :
    ZagierMZV.multiZeta [2, 1] = ZagierMZV.multiZeta [3] := by
  have h21 : ZagierMZV.multiZeta [2, 1] =
      ∑' n : ℕ, (1 / (n + 1 : ℝ) ^ 2) * ∑ m ∈ Finset.range n, 1 / (m + 1 : ℝ) := by
    unfold ZagierMZV.multiZeta
    refine tsum_congr fun n => ?_
    congr 1
    simp [ZagierMZV.multiZeta.aux]
  have h3 : ZagierMZV.multiZeta [3] = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3 := by
    unfold ZagierMZV.multiZeta
    simp [ZagierMZV.multiZeta.aux]
  let S : ℝ≥0∞ := ENNReal.ofReal (ZagierMZV.multiZeta [2, 1])
  let Z : ℝ≥0∞ := ENNReal.ofReal (ZagierMZV.multiZeta [3])
  let A : ℕ → ℕ → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (1 / ((a + 1 : ℝ) * (a + b + 2 : ℝ) ^ 2))
  let B : ℕ → ℕ → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (1 / ((b + 1 : ℝ) * (a + b + 2 : ℝ) ^ 2))
  let D : ℕ → ℕ → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal ((1 / (a + 1 : ℝ) ^ 2) * (1 / (b + 1 : ℝ) - 1 / (a + b + 2 : ℝ)))
  have hS_eq : S = ∑' n : ℕ,
      ENNReal.ofReal ((1 / (n + 1 : ℝ) ^ 2) * ∑ m ∈ Finset.range n, 1 / (m + 1 : ℝ)) := by
    rw [show S = ENNReal.ofReal (ZagierMZV.multiZeta [2, 1]) from rfl, h21]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => by positivity))
      summable_mzv_two_one
  have hZ_eq : Z = ∑' n : ℕ, ENNReal.ofReal (1 / (n + 1 : ℝ) ^ 3) := by
    rw [show Z = ENNReal.ofReal (ZagierMZV.multiZeta [3]) from rfl, h3]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_mzv_three
  have hB_eq_S : (∑' a : ℕ, ∑' b : ℕ, B a b) = S := by
    let g : ℕ → ℕ → ℝ≥0∞ := fun n m =>
      if m < n then ENNReal.ofReal (1 / ((m + 1 : ℝ) * (n + 1 : ℝ) ^ 2)) else 0
    have hrow : ∀ n : ℕ, (∑' m : ℕ, g n m) =
        ENNReal.ofReal ((1 / (n + 1 : ℝ) ^ 2) * ∑ m ∈ Finset.range n, 1 / (m + 1 : ℝ)) := by
      intro n
      have hsplit : (∑' m : ℕ, g n m) =
          (∑ m ∈ Finset.range n, g n m) + (∑' a : ℕ, g n (a + n)) :=
        (HasSum.sum_range_add (f := g n) (k := n)
          (ENNReal.summable (f := fun a => g n (a + n))).hasSum).tsum_eq
      have htail0 : (∑' a : ℕ, g n (a + n)) = 0 := by
        have hzero : ∀ a : ℕ, g n (a + n) = 0 := fun a => if_neg (by omega)
        simp [hzero]
      rw [hsplit, htail0, add_zero]
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m < n := Finset.mem_range.mp hm
      simp only [g, if_pos hmn]
      congr 1
      rw [one_div_mul_one_div, mul_comm]
    have hcol : ∀ m : ℕ, (∑' n : ℕ, g n m) = ∑' a : ℕ, B a m := by
      intro m
      have hsplit : (∑' n : ℕ, g n m) =
          (∑ i ∈ Finset.range (m + 1), g i m) + (∑' a : ℕ, g (a + (m + 1)) m) :=
        (HasSum.sum_range_add (f := fun i => g i m) (k := m + 1)
          (ENNReal.summable (f := fun a => g (a + (m + 1)) m)).hasSum).tsum_eq
      have hpre0 : (∑ i ∈ Finset.range (m + 1), g i m) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have him : ¬ m < i := by have := Finset.mem_range.mp hi; omega
        simp [g, him]
      rw [hsplit, hpre0, zero_add]
      refine tsum_congr fun a => ?_
      have hlt : m < a + (m + 1) := by omega
      simp only [g, B, if_pos hlt]
      congr 1
      push_cast
      ring
    calc ∑' a : ℕ, ∑' b : ℕ, B a b
        = ∑' b : ℕ, ∑' a : ℕ, B a b := ENNReal.tsum_comm
      _ = ∑' m : ℕ, ∑' n : ℕ, g n m := tsum_congr fun m => (hcol m).symm
      _ = ∑' n : ℕ, ∑' m : ℕ, g n m := ENNReal.tsum_comm
      _ = S := by rw [hS_eq]; exact tsum_congr hrow
  have hA_eq_B : (∑' a : ℕ, ∑' b : ℕ, A a b) = ∑' a : ℕ, ∑' b : ℕ, B a b := by
    calc ∑' a : ℕ, ∑' b : ℕ, A a b
        = ∑' b : ℕ, ∑' a : ℕ, A a b := ENNReal.tsum_comm
      _ = ∑' b : ℕ, ∑' a : ℕ, B b a := by
          refine tsum_congr fun b => tsum_congr fun a => ?_
          simp only [A, B]
          congr 1
          ring
  have hpt : ∀ a b : ℕ, A a b + B a b = D a b := by
    intro a b
    simp only [A, B, D]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hpf := partial_fraction_euler (x := (a + 1 : ℝ)) (y := (b + 1 : ℝ))
      (by positivity) (by positivity)
    have hsum : (a + 1 : ℝ) + (b + 1 : ℝ) = (a + b + 2 : ℝ) := by ring
    rwa [hsum] at hpf
  have hD_inner : ∀ a : ℕ, (∑' b : ℕ, D a b) =
      ENNReal.ofReal ((1 / (a + 1 : ℝ) ^ 2) * ∑ i ∈ Finset.range a, 1 / (i + 1 : ℝ)) +
        ENNReal.ofReal (1 / (a + 1 : ℝ) ^ 3) := by
    intro a
    have hhs := (hasSum_harmonic_diff a).mul_left (1 / (a + 1 : ℝ) ^ 2)
    have hnn : ∀ b : ℕ, 0 ≤ (1 / (a + 1 : ℝ) ^ 2) * (1 / (b + 1 : ℝ) - 1 / (a + b + 2 : ℝ)) := by
      intro b
      refine mul_nonneg (by positivity) ?_
      have hle : 1 / ((a : ℝ) + (b : ℝ) + 2) ≤ 1 / ((b : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) a])
      linarith
    have hts : (∑' b : ℕ, D a b) =
        ENNReal.ofReal ((1 / (a + 1 : ℝ) ^ 2) * ∑ i ∈ Finset.range (a + 1), 1 / (i + 1 : ℝ)) := by
      rw [← hhs.tsum_eq]
      exact (ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable).symm
    rw [hts, Finset.sum_range_succ, mul_add,
      ENNReal.ofReal_add (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        (by positivity)]
    congr 2
    rw [one_div_mul_one_div, ← pow_succ]
  have heq_enn : S + S = S + Z := by
    calc S + S
        = (∑' a : ℕ, ∑' b : ℕ, A a b) + (∑' a : ℕ, ∑' b : ℕ, B a b) := by
            rw [hA_eq_B, hB_eq_S]
      _ = ∑' a : ℕ, ((∑' b : ℕ, A a b) + (∑' b : ℕ, B a b)) := ENNReal.tsum_add.symm
      _ = ∑' a : ℕ, ∑' b : ℕ, (A a b + B a b) := tsum_congr fun a => ENNReal.tsum_add.symm
      _ = ∑' a : ℕ, ∑' b : ℕ, D a b := tsum_congr fun a => tsum_congr fun b => hpt a b
      _ = ∑' a : ℕ, (ENNReal.ofReal ((1 / (a + 1 : ℝ) ^ 2) *
            ∑ i ∈ Finset.range a, 1 / (i + 1 : ℝ)) +
            ENNReal.ofReal (1 / (a + 1 : ℝ) ^ 3)) := tsum_congr hD_inner
      _ = S + Z := by rw [ENNReal.tsum_add, ← hS_eq, ← hZ_eq]
  have hSZ : S = Z := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp heq_enn
  have h21_nn : 0 ≤ ZagierMZV.multiZeta [2, 1] := by
    rw [h21]
    exact tsum_nonneg fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have h3_nn : 0 ≤ ZagierMZV.multiZeta [3] := by
    rw [h3]
    exact tsum_nonneg fun _ => by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff h21_nn h3_nn).mp hSZ

private lemma multiZeta_three_ne_zero : ZagierMZV.multiZeta [3] ≠ 0 := by
  have h3 : ZagierMZV.multiZeta [3] = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 3 := by
    unfold ZagierMZV.multiZeta
    simp [ZagierMZV.multiZeta.aux]
  have h3_nn : 0 ≤ ZagierMZV.multiZeta [3] := by
    rw [h3]
    exact tsum_nonneg fun _ => by positivity
  have hge1 : (1 : ℝ) ≤ ZagierMZV.multiZeta [3] := by
    rw [← ENNReal.ofReal_le_ofReal_iff h3_nn, h3,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_mzv_three]
    have h0 : ENNReal.ofReal (1 / ((0 : ℕ) + 1 : ℝ) ^ 3) ≤
        ∑' n : ℕ, ENNReal.ofReal (1 / (n + 1 : ℝ) ^ 3) :=
      ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ) ^ 3)) 0
    simpa using h0
  linarith

theorem OMA.solution : OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1.H1 := by
  have hset : ZagierMZV.mzvSetOfWeight 3 = {ZagierMZV.multiZeta [3]} := by
    ext x
    simp only [ZagierMZV.mzvSetOfWeight, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases (admissible_weight_three_iff s).mp hs with rfl | rfl
      · rfl
      · exact multiZeta_two_one_eq_three
    · rintro rfl
      exact ⟨[3], (admissible_weight_three_iff [3]).mpr (Or.inl rfl), rfl⟩
  dsimp only [OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1.H1]
  unfold ZagierMZV.mzvSpanOfWeight
  rw [hset]
  have hdim : ZagierMZV.zagierDim 3 = 1 := by decide
  rw [hdim]
  exact finrank_span_singleton multiZeta_three_ne_zero
