import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R2.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R2.H1
-- Credit: @drdedge

/-!
# Cauchy-Schwarz Additive Energy Split for 3x-Regular Boosted Subsets

Splits `R2.H2.R3.H2.R2.H1` along the geometric midpoint `|B + B|^2 <= r * |B|^2`:
- `H1`: Proved sumset range bound `|B + B| < 2 * N'` and Cauchy-Schwarz energy inequality
  `|B|^6 <= r * E(B)^2` whenever `|B + B|^2 <= r * |B|^2` (`prove_H1`).
- `H2`: Structured small-doubling / high-additive-energy regime.
- `H3`: Large-doubling expansion regime with `|B + B| < 2 * N'`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2

open Finset Real

/-- Sumset range bound and Cauchy-Schwarz additive energy lower bound under small doubling. -/
def H1 : Prop :=
  ∀ (N' r : ℕ) (B : Finset ℕ), 0 < N' → B ⊆ Finset.range N' → B.Nonempty →
    ((B ×ˢ B).image (fun p => p.1 + p.2)).card < 2 * N' ∧
    (((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * B.card ^ 2 →
      B.card ^ 6 ≤ r *
        (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2)

/-- Structured small-doubling / high-additive-energy regime for 3x-regular boosted sets. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N' r : ℕ, 2 ≤ r → 3 ≤ N' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N' : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range N' → 3 * N' < 2 * r * B.card →
        (∀ t' M' : ℕ, N' ≤ 2 * r * M' → r * (B ∩ Finset.Icc t' (t' + M')).card ≤ 3 * M') →
        ((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * B.card ^ 2 →
        B.card ^ 6 ≤ r *
          (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N' ∧ ∀ i : Fin k, a + i.val * d ∈ B

/-- Large-doubling expansion regime for 3x-regular boosted sets. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N' r : ℕ, 2 ≤ r → 3 ≤ N' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N' : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range N' → 3 * N' < 2 * r * B.card →
        (∀ t' M' : ℕ, N' ≤ 2 * r * M' → r * (B ∩ Finset.Icc t' (t' + M')).card ≤ 3 * M') →
        r * B.card ^ 2 < ((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 →
        ((B ×ˢ B).image (fun p => p.1 + p.2)).card < 2 * N' →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N' ∧ ∀ i : Fin k, a + i.val * d ∈ B

lemma sumset_card_lt {N : ℕ} {A : Finset ℕ} (hAsub : A ⊆ Finset.range N) (hN : 0 < N) :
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

lemma cauchy_schwarz_additive_energy (A : Finset ℕ) :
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

lemma energy_lower_of_small_doubling {A : Finset ℕ} {r : ℕ} (hAne : A.Nonempty)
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

theorem prove_H1 : H1 := fun _ r B hN' hBsub hBne =>
  ⟨sumset_card_lt hBsub hN', fun hS => energy_lower_of_small_doubling hBne hS⟩

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2.H1 := by
  intro h1 h2 h3 k hk
  obtain ⟨K1, D1, hK1, hD1, force1⟩ := h2 k hk
  obtain ⟨K2, D2, hK2, hD2, force2⟩ := h3 k hk
  let K : ℝ := max K1 K2
  let D : ℕ := max D1 D2
  have hK_ge1 : 1 ≤ K := hK1.trans (le_max_left K1 K2)
  have hD_pos : 0 < D := lt_of_lt_of_le hD1 (le_max_left D1 D2)
  refine ⟨K, D, hK_ge1, hD_pos, ?_⟩
  intro N' r hr2 hN'3 hN'log B hBsub hBdense hBunif
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hbase_ge1 : (1 : ℝ) ≤ 2 + Real.log (r : ℝ) := by linarith
  have hK1_le : K1 ≤ K := le_max_left K1 K2
  have hK2_le : K2 ≤ K := le_max_right K1 K2
  have hpow1_le : (2 + Real.log (r : ℝ)) ^ D1 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hbase_ge1 (le_max_left D1 D2)
  have hpow2_le : (2 + Real.log (r : ℝ)) ^ D2 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hbase_ge1 (le_max_right D1 D2)
  have hNlog1 : K1 * (2 + Real.log (r : ℝ)) ^ D1 ≤ Real.log (N' : ℝ) :=
    (mul_le_mul hK1_le hpow1_le (by positivity) (by linarith)).trans hN'log
  have hNlog2 : K2 * (2 + Real.log (r : ℝ)) ^ D2 ≤ Real.log (N' : ℝ) :=
    (mul_le_mul hK2_le hpow2_le (by positivity) (by linarith)).trans hN'log
  have hN'pos : 0 < N' := by omega
  have hBne : B.Nonempty := Finset.card_pos.mp (by
    by_contra hc0
    have hB0 : B.card = 0 := by omega
    rw [hB0, mul_zero] at hBdense
    omega)
  obtain ⟨hlt2N, hE_of⟩ := h1 N' r B hN'pos hBsub hBne
  by_cases hdoub : ((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * B.card ^ 2
  · exact force1 N' r hr2 hN'3 hNlog1 B hBsub hBdense hBunif hdoub (hE_of hdoub)
  · have hgt : r * B.card ^ 2 < ((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 := by omega
    exact force2 N' r hr2 hN'3 hNlog2 B hBsub hBdense hBunif hgt hlt2N

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2
