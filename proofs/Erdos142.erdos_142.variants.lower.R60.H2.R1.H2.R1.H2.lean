import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R1
import Mathlib

/-!
# Harmonic scale bound for progression-free subsets of [1, N]

Proves hypothesis H2 of reduction `Erdos142.erdos_142.variants.lower.R60.H2.R1.H2.R1`.
-/

namespace OMAHarmScale

open Erdos142 Finset

theorem block_card_bound (k L N : ℕ) (hL : 0 < L) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
    L * A.card ≤ (N + L) * r k L := by
  have hcard : A.card ≤ (N / L + 1) * r k L := by
    have hfib : A.card = ∑ j ∈ range (N / L + 1), (A.filter fun x => (x - 1) / L = j).card :=
      card_eq_sum_card_fiberwise fun x hx => mem_range.mpr <| by
        have hx' := mem_Icc.mp (hA hx)
        have hlt : N < L * (N / L + 1) := by
          rw [mul_add, mul_one, mul_comm L]
          exact Nat.lt_div_mul_add hL
        exact Nat.div_lt_of_lt_mul (by omega)
    rw [hfib, show (N / L + 1) * r k L = ∑ _ ∈ range (N / L + 1), r k L by simp]
    refine sum_le_sum fun j _ => ?_
    let U := (Icc 1 L).filter fun y => j * L + y ∈ A
    have hAU : (A.filter fun x => (x - 1) / L = j).card ≤ U.card := by
      refine card_le_card_of_injOn (fun x => x - j * L) (fun x hx => ?_) (fun a ha b hb hab => ?_)
      · dsimp only
        obtain ⟨hxA, hxj⟩ := mem_filter.mp hx
        have hx1 := (mem_Icc.mp (hA hxA)).1
        have hd := Nat.div_add_mod (x - 1) L
        have hm := Nat.mod_lt (x - 1) hL
        rw [hxj, mul_comm L j] at hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
          by rwa [show j * L + (x - j * L) = x by omega]⟩
      · obtain ⟨haA, haj⟩ := mem_filter.mp ha
        obtain ⟨hbA, hbj⟩ := mem_filter.mp hb
        have ha1 := (mem_Icc.mp (hA haA)).1
        have hb1 := (mem_Icc.mp (hA hbA)).1
        have da := Nat.div_add_mod (a - 1) L
        have db := Nat.div_add_mod (b - 1) L
        rw [haj, mul_comm L j] at da
        rw [hbj, mul_comm L j] at db
        dsimp only at hab
        omega
    unfold r Set.IsAPOfLengthFree.maxCard
    refine hAU.trans (le_csSup ⟨L, by rintro _ ⟨T, hT, -, rfl⟩; simpa using card_le_card hT⟩
      ⟨U, filter_subset _ _, fun t ht ⟨a, d, hc, heq⟩ => ?_, rfl⟩)
    refine hf ((j * L + ·) '' t) (by rintro _ ⟨y, hy, rfl⟩; exact (mem_filter.mp (ht hy)).2)
      ⟨j * L + a, d, ?_, by rw [heq]; ext z; simp [Nat.add_assoc]⟩
    rw [← hc]
    exact ENat.card_congr (Equiv.Set.image _ t (add_right_injective _)).symm
  calc L * A.card ≤ L * ((N / L + 1) * r k L) := Nat.mul_le_mul_left _ hcard
    _ = (L * (N / L) + L) * r k L := by ring
    _ ≤ (N + L) * r k L := Nat.mul_le_mul_right _ (by have := Nat.mul_div_le N L; omega)

theorem harm_lb (M : ℕ) : ∀ Q : ℕ, M ≤ Q →
    Real.log ((Q : ℝ) + 1) - Real.log ((M : ℝ) + 1)
      ≤ ∑ x ∈ Finset.Ioc M Q, ((x : ℝ))⁻¹ := by
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base => simp
  | succ Q hQ ih =>
    rw [Finset.sum_Ioc_succ_top hQ]
    have h1 : Real.log (((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1))
        ≤ ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = ((Q : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    push_cast
    linarith

end OMAHarmScale

open Erdos142 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R1.H2 := by
  intro k _
  have hx : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (Filter.eventually_ge_atTop (6 * Real.log 6)),
    Filter.eventually_ge_atTop 36] with N hlog6 hN36
  intro A hA hf
  let M := Nat.sqrt N
  let Q := N / 3
  have hM1 : M * M ≤ N := Nat.sqrt_le N
  have hM2 : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
  have hM6 : 6 ≤ M := by
    by_contra h
    have : M ≤ 5 := by omega
    have : (M + 1) * (M + 1) ≤ 36 := by nlinarith
    omega
  have hMQ : M ≤ Q := by
    dsimp [Q]
    have : 3 * M ≤ M * M := by nlinarith
    omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hupp : Real.log ((M : ℝ) + 1) ≤ Real.log 2 + Real.log (N : ℝ) / 2 := by
    have h : ((M : ℝ) + 1) ^ 2 ≤ 4 * N := by
      have a : (M : ℝ) * M ≤ N := by exact_mod_cast hM1
      have b : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      nlinarith
    have h3 := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (by norm_num) hNR.ne'] at h3
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    push_cast at h3
    linarith
  have hQlow : Real.log (N : ℝ) - Real.log 3 ≤ Real.log ((Q : ℝ) + 1) := by
    have h1 : N < 3 * (Q + 1) := by
      dsimp [Q]
      have := Nat.lt_div_mul_add (a := N) (b := 3) (by norm_num)
      omega
    have h2 : (N : ℝ) / 3 ≤ (Q : ℝ) + 1 := by
      have h1R : (N : ℝ) ≤ 3 * ((Q : ℝ) + 1) := by exact_mod_cast h1.le
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_div hNR.ne' (by norm_num)] at h3
    exact h3
  have hlog23 : Real.log 2 + Real.log 3 = Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hharm := OMAHarmScale.harm_lb M Q hMQ
  have hsum_lb : Real.log (N : ℝ) ≤ 3 * ∑ L ∈ Finset.Ioc M Q, ((L : ℝ))⁻¹ := by
    linarith
  have hIoc_eq : Finset.Ioc M Q = Finset.Icc (M + 1) Q := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hIoc_eq] at hsum_lb
  have hsub : Finset.Icc (M + 1) Q ⊆ Finset.Icc (M + 1) N :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self N 3)
  have hterm : ∀ L ∈ Finset.Icc (M + 1) Q,
      (A.card : ℝ) * (3 * ((L : ℝ))⁻¹) ≤ 4 * (N : ℝ) * ((r k L : ℝ) / (L : ℝ) ^ 2) := by
    intro L hL
    obtain ⟨hL1, hLQ⟩ := Finset.mem_Icc.mp hL
    have hLpos : 0 < L := by omega
    have h3L : 3 * L ≤ N := by
      dsimp [Q] at hLQ
      have := Nat.mul_div_le N 3
      omega
    have hblk := OMAHarmScale.block_card_bound k L N hLpos A hA hf
    have hblk3 : 3 * (L * A.card) ≤ 4 * N * r k L := by
      calc 3 * (L * A.card) ≤ 3 * ((N + L) * r k L) := Nat.mul_le_mul_left 3 hblk
        _ = (3 * N + 3 * L) * r k L := by ring
        _ ≤ (4 * N) * r k L := Nat.mul_le_mul_right _ (by omega)
    have hblkR : (3 : ℝ) * (L : ℝ) * (A.card : ℝ) ≤ 4 * (N : ℝ) * (r k L : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using hblk3)
    have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hblkR hL2.le
    have hleft : (3 : ℝ) * (L : ℝ) * (A.card : ℝ) / (L : ℝ) ^ 2 =
        (A.card : ℝ) * (3 * ((L : ℝ))⁻¹) := by
      field_simp
    have hright : 4 * (N : ℝ) * (r k L : ℝ) / (L : ℝ) ^ 2 =
        4 * (N : ℝ) * ((r k L : ℝ) / (L : ℝ) ^ 2) := by ring
    linarith
  have hnonneg : ∀ L ∈ Finset.Icc (M + 1) N, L ∉ Finset.Icc (M + 1) Q →
      0 ≤ (r k L : ℝ) / (L : ℝ) ^ 2 := by
    intro L _ _
    positivity
  calc (A.card : ℝ) * Real.log (N : ℝ)
      ≤ (A.card : ℝ) * (3 * ∑ L ∈ Finset.Icc (M + 1) Q, ((L : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_lb (by positivity)
    _ = ∑ L ∈ Finset.Icc (M + 1) Q, (A.card : ℝ) * (3 * ((L : ℝ))⁻¹) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ L ∈ Finset.Icc (M + 1) Q, 4 * (N : ℝ) * ((r k L : ℝ) / (L : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = 4 * (N : ℝ) * ∑ L ∈ Finset.Icc (M + 1) Q, (r k L : ℝ) / (L : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (N : ℝ) * ∑ L ∈ Finset.Icc (M + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg)
          (by positivity)
