import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3
import Mathlib

/-!
# Cauchy-Schwarz Additive Energy Reduction for Pseudorandom Color Classes

Establishes `2 * k < N` (`N > 0`, forcing `A.Nonempty`), proves the sumset range upper
bound `|A + A| < 2 * N`, and proves the Cauchy-Schwarz additive energy inequality
`|A|^4 <= |A + A| * E(A)`. Splits the pseudorandom branch along the geometric midpoint
`|A + A|^2 <= r * |A|^2` (forcing high additive energy `|A|^6 <= r * E(A)^2` in `H1`)
versus `r * |A|^2 < |A + A|^2` (large sumset expansion with `|A + A| < 2 * N` in `H2`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1

theorem two_mul_k_lt_N {k N r D : ℕ} {K : ℝ} (hk : 4 ≤ k) (hr : 2 ≤ r) (hK : Real.log (2 * k : ℝ) + 1 ≤ K)
    (hNlog : K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ)) : 2 * k < N := by
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by exact_mod_cast (show 0 < 2 * k by omega)
  have h2k_ge1 : (1 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k by omega)
  have hlog2k_nn : 0 ≤ Real.log (2 * k : ℝ) := Real.log_nonneg h2k_ge1
  have hK_nn : 0 ≤ K := by linarith
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr_ge1
  have hpow_ge1 : (1 : ℝ) ≤ (2 + Real.log (r : ℝ)) ^ D := one_le_pow₀ (by linarith)
  have hlog_lt : Real.log (2 * k : ℝ) < Real.log (N : ℝ) := by
    have hmul : K * 1 ≤ K * (2 + Real.log (r : ℝ)) ^ D := mul_le_mul_of_nonneg_left hpow_ge1 hK_nn
    linarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, Real.log_zero] at hlog_lt
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hlt_real : (2 * k : ℝ) < (N : ℝ) := by
    rw [← Real.exp_log h2k_pos, ← Real.exp_log hN_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  exact_mod_cast hlt_real

theorem sumset_card_lt {N : ℕ} {A : Finset ℕ} (hAsub : A ⊆ Finset.range N) (hN : 0 < N) :
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card < 2 * N := by
  have hsub : (A ×ˢ A).image (fun p => p.1 + p.2) ⊆ Finset.range (2 * N - 1) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h1 : p.1 < N := Finset.mem_range.mp (hAsub hp1)
    have h2 : p.2 < N := Finset.mem_range.mp (hAsub hp2)
    exact Finset.mem_range.mpr (by omega)
  have hle : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤ (Finset.range (2 * N - 1)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

theorem cauchy_schwarz_additive_energy (A : Finset ℕ) :
    A.card ^ 4 ≤
      ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  classical
  set S := (A ×ˢ A).image (fun p => p.1 + p.2)
  set P := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  set f : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hf_mem : ∀ p ∈ A ×ˢ A, f p ∈ S := fun p hp => Finset.mem_image_of_mem f hp
  have hsum1 : ∑ s ∈ S, ((A ×ˢ A).filter (fun p => f p = s)).card = A.card ^ 2 := by
    have hc := Finset.card_eq_sum_card_fiberwise hf_mem
    rw [Finset.card_product, ← sq] at hc
    exact hc.symm
  have hfib_sq : ∀ s ∈ S,
      (((A ×ˢ A).filter (fun p => f p = s)).card) ^ 2 =
        (P.filter (fun q => q.1.1 + q.1.2 = s)).card := by
    intro s _
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨p1, p2⟩
    simp only [P, Finset.mem_product, Finset.mem_filter, f]
    constructor
    · rintro ⟨⟨hp1, hp1s⟩, ⟨hp2, hp2s⟩⟩
      exact ⟨⟨⟨hp1, hp2⟩, by omega⟩, hp1s⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, hsum⟩, hp1s⟩
      exact ⟨⟨hp1, hp1s⟩, ⟨hp2, by omega⟩⟩
  have hP_mem : ∀ q ∈ P, q.1.1 + q.1.2 ∈ S := fun q hq =>
    hf_mem q.1 (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
  have hsum2 : ∑ s ∈ S, (((A ×ˢ A).filter (fun p => f p = s)).card) ^ 2 = P.card := by
    have hc := Finset.card_eq_sum_card_fiberwise hP_mem
    rw [hc]
    refine Finset.sum_congr rfl fun s hs => hfib_sq s hs
  let g : ℕ → ℤ := fun s => (((A ×ˢ A).filter (fun p => f p = s)).card : ℤ)
  have hcs_nonneg : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_id : (∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2) =
      2 * ((S.card : ℤ) * (∑ s ∈ S, g s ^ 2) - (∑ s ∈ S, g s) ^ 2) := by
    have hinner : ∀ x : ℕ, ∑ y ∈ S, (g x - g y) ^ 2 =
        (S.card : ℤ) * g x ^ 2 - (2 * ∑ y ∈ S, g y) * g x + ∑ y ∈ S, g y ^ 2 := by
      intro x
      have hsub : ∀ y : ℕ, (g x - g y) ^ 2 = g x ^ 2 - (2 * g x) * g y + g y ^ 2 := fun y => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hcs : (∑ s ∈ S, g s) ^ 2 ≤ (S.card : ℤ) * (∑ s ∈ S, g s ^ 2) := by linarith
  have hsum1_int : (∑ s ∈ S, g s) = (A.card : ℤ) ^ 2 := by
    dsimp only [g]
    exact_mod_cast hsum1
  have hsum2_int : (∑ s ∈ S, g s ^ 2) = (P.card : ℤ) := by
    dsimp only [g]
    exact_mod_cast hsum2
  rw [hsum1_int, hsum2_int] at hcs
  have hpow : ((A.card : ℤ) ^ 2) ^ 2 = (A.card : ℤ) ^ 4 := by ring
  rw [hpow] at hcs
  exact_mod_cast hcs

theorem energy_lower_of_small_doubling {A : Finset ℕ} {r : ℕ} (hAne : A.Nonempty)
    (hS_le : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * A.card ^ 2) :
    A.card ^ 6 ≤
      r * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 := by
  set S := (A ×ˢ A).image (fun p => p.1 + p.2)
  set E := (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
  have hcs : A.card ^ 4 ≤ S.card * E := cauchy_schwarz_additive_energy A
  have hsq : (A.card ^ 4) ^ 2 ≤ (S.card * E) ^ 2 := Nat.pow_le_pow_left hcs 2
  have hmul : S.card ^ 2 * E ^ 2 ≤ (r * A.card ^ 2) * E ^ 2 := Nat.mul_le_mul_right (E ^ 2) hS_le
  have hcomb : A.card ^ 2 * A.card ^ 6 ≤ A.card ^ 2 * (r * E ^ 2) := by
    calc A.card ^ 2 * A.card ^ 6
        = (A.card ^ 4) ^ 2 := by ring
      _ ≤ (S.card * E) ^ 2 := hsq
      _ = S.card ^ 2 * E ^ 2 := by ring
      _ ≤ (r * A.card ^ 2) * E ^ 2 := hmul
      _ = A.card ^ 2 * (r * E ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (pow_pos (Finset.card_pos.mpr hAne) 2)

/-- Structured small-doubling / high-additive-energy regime: `|A + A|^2 <= r * |A|^2` and `|A|^6 <= r * E(A)^2`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) → 2 * k < N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → A.Nonempty → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * A.card ^ 2 →
        A.card ^ 6 ≤ r *
          (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Large-doubling expansion regime: `r * |A|^2 < |A + A|^2` with `|A + A| < 2 * N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) → 2 * k < N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → A.Nonempty → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        r * A.card ^ 2 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
        ((A ×ˢ A).image (fun p => p.1 + p.2)).card < 2 * N →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Combines the structured energy and large-doubling regimes into the pseudorandom VdW branch. -/
theorem main :
    H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H1 := by
  intro h1 h2 k hk
  obtain ⟨K1, D1, hK1, hD1, force1⟩ := h1 k hk
  obtain ⟨K2, D2, hK2, hD2, force2⟩ := h2 k hk
  let K : ℝ := max (max K1 K2) (Real.log (2 * k : ℝ) + 1)
  let D : ℕ := max D1 D2
  have hK_ge1 : 1 ≤ K := hK1.trans ((le_max_left K1 K2).trans (le_max_left _ _))
  have hD_pos : 0 < D := lt_of_lt_of_le hD1 (le_max_left D1 D2)
  refine ⟨K, D, hK_ge1, hD_pos, ?_⟩
  intro N r hr2 hNlog A hAsub hdense hunif
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hbase_ge1 : (1 : ℝ) ≤ 2 + Real.log (r : ℝ) := by linarith
  have hK1_le : K1 ≤ K := (le_max_left K1 K2).trans (le_max_left _ _)
  have hK2_le : K2 ≤ K := (le_max_right K1 K2).trans (le_max_left _ _)
  have hpow1_le : (2 + Real.log (r : ℝ)) ^ D1 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hbase_ge1 (le_max_left D1 D2)
  have hpow2_le : (2 + Real.log (r : ℝ)) ^ D2 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hbase_ge1 (le_max_right D1 D2)
  have hNlog1 : K1 * (2 + Real.log (r : ℝ)) ^ D1 ≤ Real.log (N : ℝ) :=
    (mul_le_mul hK1_le hpow1_le (by positivity) (by linarith)).trans hNlog
  have hNlog2 : K2 * (2 + Real.log (r : ℝ)) ^ D2 ≤ Real.log (N : ℝ) :=
    (mul_le_mul hK2_le hpow2_le (by positivity) (by linarith)).trans hNlog
  have hkN : 2 * k < N :=
    two_mul_k_lt_N hk hr2 (le_max_right (max K1 K2) (Real.log (2 * k : ℝ) + 1)) hNlog
  have hNpos : 0 < N := by omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by
    by_contra hc0
    have hA0 : A.card = 0 := by omega
    rw [hA0, mul_zero] at hdense
    omega)
  by_cases hdoub : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * A.card ^ 2
  · have hE := energy_lower_of_small_doubling hAne hdoub
    exact force1 N r hr2 hNlog1 hkN A hAsub hAne hdense hunif hdoub hE
  · have hgt : r * A.card ^ 2 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 := by omega
    have hlt2N : ((A ×ˢ A).image (fun p => p.1 + p.2)).card < 2 * N :=
      sumset_card_lt hAsub hNpos
    exact force2 N r hr2 hNlog2 hkN A hAsub hAne hdense hunif hgt hlt2N

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1
