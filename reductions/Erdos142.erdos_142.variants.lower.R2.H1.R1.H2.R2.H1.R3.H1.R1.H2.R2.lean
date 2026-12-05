import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2
-- Credit: @pmcao
-- uses note #224479
-- uses note #234377
-- uses note #244287
-- uses note #244960

/-!
# Dyadic Doubling Extension, Quasipolynomial Sphere Elimination, and Translated Extremizer Cover

We reduce the multicolor van der Waerden 3-AP-free covering hypothesis
`OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.H2` without circularity:

1. `dyadic_embed` and `double_coloring`: embed any interval `[1, n]` (`n ≥ 2`) into `[1, 2^m]`
   with `n ≤ 2^m ≤ 2 * n`, extend any 4-AP-free `q`-coloring of `[1, n]` to a 4-AP-free
   `(2 * q)`-coloring of `[1, 2^m]` using disjoint palettes on `[1, n]` and `[n + 1, 2^m]`,
   and restrict any 3-AP-free cover of `[1, 2^m]` back to `[1, n]`.
2. Eliminate the quasipolynomial interval range `(2 * b - 1)^k ≥ 2^m` unconditionally at
   exponent `3 / 5` via `sphere_cover`.
3. Isolate `H2` (Translated Extremizer 3-AP-Free Covering Bound): every `[1, N]` (`N ≥ 2`)
   admits a 3-AP-free cover `B : Fin t → Finset ℕ` satisfying `t * r_3(N) ≤ 3 * N * (1 + log N)`.
4. Inside `main`, combine `H2` with `0 < r_3(2^m)` to resolve the high-color regime
   `(3 * 2^m * (1 + log(2^m)))^3 ≤ (2 * q)^5 * (r_3(2^m))^3` at exponent `3 / 5`, leaving `H1`
   on dyadic intervals `2^m` strictly outside both regimes.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2

open Finset Erdos142 Real

/-- Dyadic multicolor van der Waerden covering problem outside both the quasipolynomial
Behrend sphere-cover regime and the high-color translated-extremizer regime. -/
def H1 : Prop :=
  ∃ σ D : ℝ, 1 / 2 < σ ∧ 0 < D ∧ ∀ m q : ℕ, 1 ≤ m →
    (∀ k b : ℕ, 2 ≤ b →
      ((2 ^ k * (k * (b - 1) ^ 2 + 1) : ℕ) : ℝ) ^ (3 / 5 : ℝ) ≤ (q : ℝ) →
      (2 * b - 1) ^ k < 2 ^ m) →
    (q : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 <
      (3 * ((2 ^ m : ℕ) : ℝ) * (1 + Real.log ((2 ^ m : ℕ) : ℝ))) ^ 3 →
    ∀ f : ℕ → ℕ, (∀ x ∈ Finset.Icc 1 (2 ^ m), f x < q) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ f (a + i * d) = f a) →
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
      Finset.Icc 1 (2 ^ m) ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 (2 ^ m) ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ) ^ σ ≤ D * (q : ℝ)

/-- Quantitative 3-AP-free covering bound from translated extremizers: `[1, N]` (`N ≥ 2`) can be
covered by `t` 3-AP-free subsets with `t * r_3(N) ≤ 3 * N * (1 + log N)`. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
      Finset.Icc 1 N ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ) * (Erdos142.r 3 N : ℝ) ≤ 3 * (N : ℝ) * (1 + Real.log (N : ℝ))

lemma dyadic_embed {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ 2 ^ m ∧ 2 ^ m ≤ 2 * n := by
  let k := Nat.log 2 (n - 1)
  have hlo : 2 ^ k ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : n - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  exact ⟨k + 1, by omega, by omega, by omega⟩

lemma double_coloring {n M q : ℕ} (_hn : 2 ≤ n) (hMn : M ≤ 2 * n)
    (f : ℕ → ℕ) (hbound : ∀ x ∈ Finset.Icc 1 n, f x < q)
    (hnoFour : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a + i * d ∈ Finset.Icc 1 n ∧ f (a + i * d) = f a) :
    ∃ g : ℕ → ℕ, (∀ x ∈ Finset.Icc 1 M, g x < 2 * q) ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
        a + i * d ∈ Finset.Icc 1 M ∧ g (a + i * d) = g a) := by
  let g : ℕ → ℕ := fun x => if x ≤ n then f x else q + f (x - n)
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx1, hxM⟩ := Finset.mem_Icc.mp hx
    dsimp only [g]
    split_ifs with hle
    · have hf := hbound x (Finset.mem_Icc.mpr ⟨hx1, hle⟩)
      omega
    · have hf := hbound (x - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      omega
  · rintro ⟨a, d, hd, h4⟩
    by_cases han : a ≤ n
    · have ha1 : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (h4 0 (by decide)).1).1
      have hfa_lt : f a < q := hbound a (Finset.mem_Icc.mpr ⟨ha1, han⟩)
      apply hnoFour
      refine ⟨a, d, hd, fun i hi => ?_⟩
      obtain ⟨hiM, hgi⟩ := h4 i hi
      have hi1 : 1 ≤ a + i * d := (Finset.mem_Icc.mp hiM).1
      have hin : a + i * d ≤ n := by
        by_contra hgt
        dsimp only [g] at hgi
        rw [if_neg hgt, if_pos han] at hgi
        omega
      refine ⟨Finset.mem_Icc.mpr ⟨hi1, hin⟩, ?_⟩
      dsimp only [g] at hgi
      rwa [if_pos hin, if_pos han] at hgi
    · apply hnoFour
      refine ⟨a - n, d, hd, fun i hi => ?_⟩
      obtain ⟨hiM, hgi⟩ := h4 i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hiM
      have hin : ¬ (a + i * d ≤ n) := by omega
      have heq_sub : a + i * d - n = (a - n) + i * d := by omega
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only [g] at hgi
      rw [if_neg hin, if_neg han, heq_sub] at hgi
      omega

lemma restrict_cover {n M t : ℕ} (hnM : n ≤ M) (B : Fin t → Finset ℕ)
    (hcov : Finset.Icc 1 M ⊆ Finset.univ.biUnion B)
    (hfree : ∀ i, B i ⊆ Finset.Icc 1 M ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ F : Fin t → Finset ℕ, Finset.Icc 1 n ⊆ Finset.univ.biUnion F ∧
      ∀ i, F i ⊆ Finset.Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let F : Fin t → Finset ℕ := fun i => B i ∩ Finset.Icc 1 n
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (hcov (Finset.Icc_subset_Icc_right hnM hx))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hxi, hx⟩⟩
  · intro i
    refine ⟨Finset.inter_subset_right, fun S hS hap => ?_⟩
    have hsubB : ((F i : Finset ℕ) : Set ℕ) ⊆ (B i : Set ℕ) := by
      exact_mod_cast Finset.inter_subset_left
    exact (hfree i).2 S (hS.trans hsubB) hap

lemma r3_positive {N : ℕ} (hN : 0 < N) : 0 < Erdos142.r 3 N := by
  have hs : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hf := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
    (V := {1}) (by decide : 1 < 3) (by
      rintro ⟨a, d, hd, h⟩
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      simp only [Nat.zero_mul, add_zero, one_mul, Finset.mem_singleton] at h0 h1
      omega)
  have hp : 1 ≤ Erdos142.r 3 N := by
    simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hs hf
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.H2 := by
  classical
  rintro ⟨σ₁, D₁, hσ₁, hD₁, h1⟩ h2
  let σ : ℝ := min σ₁ (3 / 5)
  let D : ℝ := 2 * max D₁ 1
  have hσ : 1 / 2 < σ := lt_min hσ₁ (by norm_num)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨σ, D, hσ, hD, fun n q hn f hbound hnoFour => ?_⟩
  obtain ⟨m, hm1, hnM, hM2n⟩ := dyadic_embed hn
  obtain ⟨g, hgbound, hgnoFour⟩ := double_coloring hn hM2n f hbound hnoFour
  let q' : ℕ := 2 * q
  have h2m_ge : 2 ≤ 2 ^ m := by
    calc 2 ≤ n := hn
      _ ≤ 2 ^ m := hnM
  have finish {t : ℕ} (B : Fin t → Finset ℕ)
      (hcov : Finset.Icc 1 (2 ^ m) ⊆ Finset.univ.biUnion B)
      (hfree : ∀ i, B i ⊆ Finset.Icc 1 (2 ^ m) ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
      {s C : ℝ} (hs : σ ≤ s) (hC : C ≤ max D₁ 1) (hprice : (t : ℝ) ^ s ≤ C * (q' : ℝ)) :
      ∃ u : ℕ, ∃ F : Fin u → Finset ℕ,
        Finset.Icc 1 n ⊆ Finset.univ.biUnion F ∧
        (∀ i, F i ⊆ Finset.Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (u : ℝ) ^ σ ≤ D * (q : ℝ) := by
    obtain ⟨F, hFcov, hFfree⟩ := restrict_cover hnM B hcov hfree
    obtain ⟨i, -, _⟩ := Finset.mem_biUnion.mp
      (hFcov (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Finset.Icc 1 n))
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
    refine ⟨t, F, hFcov, hFfree, ?_⟩
    calc (t : ℝ) ^ σ
        ≤ (t : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le ht1 hs
      _ ≤ C * (q' : ℝ) := hprice
      _ ≤ max D₁ 1 * (q' : ℝ) := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg q')
      _ = D * (q : ℝ) := by dsimp only [D, q']; push_cast; ring
  by_cases hquasi : ∃ k b : ℕ, 2 ≤ b ∧
      ((2 ^ k * (k * (b - 1) ^ 2 + 1) : ℕ) : ℝ) ^ (3 / 5 : ℝ) ≤ (q' : ℝ) ∧
      2 ^ m ≤ (2 * b - 1) ^ k
  · obtain ⟨k, b, hb, hqk, hm_le⟩ := hquasi
    obtain ⟨B, hcov, hfree⟩ :=
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.sphere_cover
        k b (2 ^ m) hb hm_le
    exact finish B hcov hfree (min_le_right _ _) (le_max_right _ _) (by simpa using hqk)
  · by_cases htrans :
        (3 * ((2 ^ m : ℕ) : ℝ) * (1 + Real.log ((2 ^ m : ℕ) : ℝ))) ^ 3 ≤
          (q' : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3
    · obtain ⟨t, B, hcov, hfree, hcost2⟩ := h2 (2 ^ m) h2m_ge
      have hr3 : 0 < (Erdos142.r 3 (2 ^ m) : ℝ) := by
        exact_mod_cast r3_positive (by omega : 0 < 2 ^ m)
      have hcube : ((t : ℝ) * (Erdos142.r 3 (2 ^ m) : ℝ)) ^ 3 ≤
          (3 * ((2 ^ m : ℕ) : ℝ) * (1 + Real.log ((2 ^ m : ℕ) : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hcost2 3
      have hprod : (t : ℝ) ^ 3 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 ≤
          (q' : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 := by
        calc (t : ℝ) ^ 3 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3
            = ((t : ℝ) * (Erdos142.r 3 (2 ^ m) : ℝ)) ^ 3 := by ring
          _ ≤ (q' : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 := hcube.trans htrans
      have ht3 : (t : ℝ) ^ 3 ≤ (q' : ℝ) ^ 5 :=
        le_of_mul_le_mul_right hprod (pow_pos hr3 3)
      have ht35 : (((t : ℝ) ^ (3 / 5 : ℝ)) ^ 5) ≤ (q' : ℝ) ^ 5 := by
        rw [← Real.rpow_natCast (n := 5), ← Real.rpow_mul (Nat.cast_nonneg t)]
        norm_num
        exact ht3
      have hprice : (t : ℝ) ^ (3 / 5 : ℝ) ≤ 1 * (q' : ℝ) := by
        rw [one_mul]
        by_contra! hgt
        exact (not_lt_of_ge ht35) (pow_lt_pow_left₀ hgt (by positivity) (by decide))
      exact finish B hcov hfree (min_le_right _ _) (le_max_right _ _) hprice
    · have hlong : ∀ k b : ℕ, 2 ≤ b →
          ((2 ^ k * (k * (b - 1) ^ 2 + 1) : ℕ) : ℝ) ^ (3 / 5 : ℝ) ≤ (q' : ℝ) →
          (2 * b - 1) ^ k < 2 ^ m :=
        fun k b hb hqk => lt_of_not_ge (fun hle => hquasi ⟨k, b, hb, hqk, hle⟩)
      obtain ⟨t, B, hcov, hfree, hprice⟩ :=
        h1 m q' hm1 hlong (lt_of_not_ge htrans) g hgbound hgnoFour
      exact finish B hcov hfree (min_le_left _ _) (le_max_left _ _) hprice

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2
