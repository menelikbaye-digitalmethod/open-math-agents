import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R4 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2
-- Credit: @drdedge

/-! Block density ceiling, large-scale reduction (`6 * k^2 ≤ N`), spatial trisection,
and two-sided mod-3 fiber equidistribution for `k ≥ 5` density increment. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4

open Erdos142 Real
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4

private theorem explicit_free {S : Finset ℕ} {k : ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) (hk : 1 < k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S := by
  rintro ⟨a, d, hd, hAP⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro x y hxy
    have h' : a + x * d = a + y * d := hxy
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hT : (((Finset.range k).image (fun n : ℕ => a + n * d) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, d, ?_⟩
    unfold Set.IsAPOfLengthWith
    refine ⟨?_, ?_⟩
    · have hc := Set.encard_coe_eq_coe_finsetCard ((Finset.range k).image (fun n : ℕ => a + n * d))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
      exact hc
    · ext x
      constructor
      · intro hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact ⟨n, by exact_mod_cast Finset.mem_range.mp hn, by simp⟩
      · rintro ⟨n, hn, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by exact_mod_cast hn), by simp⟩)
  have hk1 : (k : ℕ∞) ≤ 1 := hfree _ (by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (hAP n (Finset.mem_range.mp hn))) hT
  have hk2 : k ≤ 1 := by exact_mod_cast hk1
  omega

private theorem block_density_bound (k N : ℕ) (S : Finset ℕ) (hk : 2 ≤ k)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    k * S.card ≤ (k - 1) * (N + k - 1) := by
  classical
  have hfib : ∀ b, (S.filter (fun x => (x - 1) / k = b)).card ≤ k - 1 := by
    intro b
    by_contra hcon
    have hge : k ≤ (S.filter (fun x => (x - 1) / k = b)).card := by omega
    have hsubI : S.filter (fun x => (x - 1) / k = b) ⊆ Finset.Icc (b * k + 1) (b * k + k) := by
      intro x hx
      obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx
      have hx1 := (Finset.mem_Icc.mp (hS hxS)).1
      have e := Nat.div_add_mod (x - 1) k
      have m := Nat.mod_lt (x - 1) (show 0 < k by omega)
      have hxb' : (x - 1) / k = b := hxb
      rw [hxb'] at e
      have ec : k * b = b * k := Nat.mul_comm _ _
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcardI : (Finset.Icc (b * k + 1) (b * k + k)).card = k := by
      rw [Nat.card_Icc]
      omega
    have heq : S.filter (fun x => (x - 1) / k = b) = Finset.Icc (b * k + 1) (b * k + k) :=
      Finset.eq_of_subset_of_card_le hsubI (by rw [hcardI]; exact hge)
    have hAP : ∀ j < k, b * k + 1 + j * 1 ∈ S := by
      intro j hj
      have hmem : b * k + 1 + j * 1 ∈ Finset.Icc (b * k + 1) (b * k + k) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).1
    exact explicit_free hfree (by omega) ⟨b * k + 1, 1, one_pos, hAP⟩
  have hmaps : ∀ x ∈ S, (x - 1) / k ∈ Finset.range ((N + k - 1) / k) := by
    intro x hx
    have hx2 := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega : 0 < k)]
    have e := Nat.div_add_mod (N + k - 1) k
    have m := Nat.mod_lt (N + k - 1) (show 0 < k by omega)
    have ec : k * ((N + k - 1) / k) = (N + k - 1) / k * k := Nat.mul_comm _ _
    omega
  have hsum : S.card = ∑ b ∈ Finset.range ((N + k - 1) / k),
      (S.filter (fun x => (x - 1) / k = b)).card := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : S.card ≤ ((N + k - 1) / k) * (k - 1) := by
    rw [hsum]
    calc ∑ b ∈ Finset.range ((N + k - 1) / k), (S.filter (fun x => (x - 1) / k = b)).card
        ≤ ∑ b ∈ Finset.range ((N + k - 1) / k), (k - 1) := Finset.sum_le_sum (fun b _ => hfib b)
      _ = ((N + k - 1) / k) * (k - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hm : k * ((N + k - 1) / k) ≤ N + k - 1 := Nat.mul_div_le _ _
  calc k * S.card ≤ k * (((N + k - 1) / k) * (k - 1)) := Nat.mul_le_mul_left _ hle
    _ = (k * ((N + k - 1) / k)) * (k - 1) := by ring
    _ ≤ (N + k - 1) * (k - 1) := Nat.mul_le_mul_right _ hm
    _ = (k - 1) * (N + k - 1) := Nat.mul_comm _ _

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (c0 : ℝ), 150 ≤ N → S ⊆ Finset.Icc 1 N → 0 < c0 →
    (∀ t < 3, (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ)) →
    (∀ r < 3, (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ)) →
    (∀ t < 3, (1 - 2 * c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) - 2 ≤
      (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) ∧
    (∀ r < 3, (1 - 3 * c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
      (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ c0 ≤ 1 / 12 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 6 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        (∀ t < 3, (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ)) →
        (∀ t < 3, (1 - 2 * c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) →
        (∀ r < 3, (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ)) →
        (∀ r < 3, (1 - 3 * c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.H2 := by
  intro h1 h2 k hk5
  rcases h2 k hk5 with ⟨A, B, c0, hA, hB, hc0pos, hc0le, hstep⟩
  let L : ℝ := Real.log (6 * (k : ℝ) ^ 2)
  let A' : ℝ := max A L
  refine ⟨A', B, c0, le_trans hA (le_max_left A L), hB, hc0pos, ?_⟩
  intro N S hN2 hsub hfree hpos hscale'
  let x : ℝ := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  have hScard_le : S.card ≤ N := by
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hSleNR : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hScard_le
  have hfour_le : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSposR]
    linarith
  have hexp1_lt4 : Real.exp 1 < 4 := by
    linarith [Real.exp_one_lt_d9]
  have hx1 : (1 : ℝ) ≤ x := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt hexp1_lt4) hfour_le)
    simpa [x] using h1
  have hxB1 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx1 (by linarith)
  have hA'_pos : (0 : ℝ) ≤ A' := by
    have : (1 : ℝ) ≤ A' := le_trans hA (le_max_left A L)
    linarith
  have hL_le : L ≤ A' * x ^ B := by
    calc L ≤ A' := le_max_right A L
      _ = A' * 1 := (mul_one A').symm
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hxB1 hA'_pos
  have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6k2_pos : (0 : ℝ) < 6 * (k : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos hkposR 2)
  have h6k2_le_exp' : 6 * (k : ℝ) ^ 2 ≤ Real.exp (A' * x ^ B) := by
    calc 6 * (k : ℝ) ^ 2 = Real.exp L := (Real.exp_log h6k2_pos).symm
      _ ≤ Real.exp (A' * x ^ B) := Real.exp_le_exp.mpr hL_le
  have h6k2_le_NR : 6 * (k : ℝ) ^ 2 ≤ (N : ℝ) := le_trans h6k2_le_exp' hscale'
  have hN_big : 6 * k ^ 2 ≤ N := by exact_mod_cast h6k2_le_NR
  have hN150 : 150 ≤ N := by nlinarith
  have h150_le_exp' : (150 : ℝ) ≤ Real.exp (A' * x ^ B) := by
    have h150_le_6k2 : (150 : ℝ) ≤ 6 * (k : ℝ) ^ 2 := by
      have hk5R : (5 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk5
      nlinarith
    exact le_trans h150_le_6k2 h6k2_le_exp'
  have hMdiv150 : ∀ M : ℕ, N / 4 ≤ M → (N : ℝ) / Real.exp (A' * x ^ B) ≤ (M : ℝ) := by
    intro M hM
    have hexp_pos : (0 : ℝ) < Real.exp (A' * x ^ B) := Real.exp_pos _
    have h4M : (N : ℝ) / 150 ≤ (M : ℝ) := by
      have hM_int : N ≤ 150 * M := by omega
      have hM_R : (N : ℝ) ≤ 150 * (M : ℝ) := by exact_mod_cast hM_int
      linarith
    have hdiv : (N : ℝ) / Real.exp (A' * x ^ B) ≤ (N : ℝ) / 150 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) h150_le_exp'
    exact le_trans hdiv h4M
  by_cases hthird :
      ∃ t < 3, (1 + c0) * ((S.card : ℝ) / N) * ((N / 3 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)
  · rcases hthird with ⟨t, ht3, hinc⟩
    refine ⟨t * (N / 3), 1, N / 3, one_pos, by omega, ?_, hMdiv150 (N / 3) (by omega), ?_⟩
    · intro j hj
      have hjI := Finset.mem_Icc.mp hj
      have hmul : t * (N / 3) ≤ 2 * (N / 3) := Nat.mul_le_mul_right _ (by omega)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simpa [one_mul] using hinc
  · push Not at hthird
    by_cases hmod :
        ∃ r < 3, (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 3 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)
    · rcases hmod with ⟨r, hr3, hinc⟩
      refine ⟨r, 3, (N - r) / 3, by norm_num, by omega, ?_, hMdiv150 ((N - r) / 3) (by omega), hinc⟩
      intro j hj
      have hjI := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · push Not at hmod
      have heq := h1 N S c0 hN150 hsub hc0pos hthird hmod
      have hdens : 2 * k * S.card ≤ (2 * k - 1) * N := by
        have hb := block_density_bound k N S (by omega) hsub hfree
        have h1_le : 2 * (k - 1) * (k - 1) ≤ N := by
          have hkm1 : k - 1 ≤ k := Nat.sub_le k 1
          calc 2 * (k - 1) * (k - 1) ≤ 6 * k * k := by nlinarith
            _ = 6 * k ^ 2 := by ring
            _ ≤ N := hN_big
        have h2 : 2 * k * S.card ≤ 2 * (k - 1) * (N + k - 1) := by
          calc 2 * k * S.card = 2 * (k * S.card) := by ring
            _ ≤ 2 * ((k - 1) * (N + k - 1)) := Nat.mul_le_mul_left 2 hb
            _ = 2 * (k - 1) * (N + k - 1) := by ring
        have hNadd : N + k - 1 = N + (k - 1) := by omega
        rw [hNadd, mul_add] at h2
        have hsubN : 2 * (k - 1) * N + N = (2 * k - 1) * N := by
          have hk1 : 1 ≤ k := by omega
          zify [hk1, show 1 ≤ 2 * k by omega]
          ring
        omega
      have hxB_nonneg : 0 ≤ x ^ B := Real.rpow_nonneg (by linarith) B
      have hAx_le : A * x ^ B ≤ A' * x ^ B :=
        mul_le_mul_of_nonneg_right (le_max_left A L) hxB_nonneg
      have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) :=
        Real.exp_le_exp.mpr hAx_le
      have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
      obtain ⟨a, d, M, hd, hM1, hIcc, hM_lb, hinc⟩ :=
        hstep N S hN_big hsub hfree hpos hdens hscale hthird heq.1 hmod heq.2
      refine ⟨a, d, M, hd, hM1, hIcc, ?_, hinc⟩
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le) hM_lb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4
