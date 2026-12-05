import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1

/-! From residues to Dirichlet series in the relative residue bound of Sawin's Lemma 9.

The target bounds `res_{s=1} ζ_K / res_{s=1} ζ_F = L(1, χ_{K/F})`, where `F` is the maximal real
subfield of the CM field `K` and `d = [F : ℚ]`. Mathlib's analytic class number formula
(`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`) identifies `dedekindZeta_residue` with the
limit of `(s - 1) ζ(s)` as `s → 1⁺`, so the target follows from the same bound, up to any `ε > 0`,
for the Dirichlet series themselves near `s = 1`. Each hypothesis says exactly that, and is
equivalent to its case of the target:

* `H1`: the case `d = 1` (`K` imaginary quadratic, `F = ℚ`), the classical bound
  `L(1, χ) ≤ e · log |D_K|` for the quadratic character of `K`;
* `H2`: the case `d ≥ 2`, Louboutin's bound for relative quadratic extensions.
-/
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1
open NumberField Real Module Filter Topology
open scoped NumberField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := finrank ℚ F
    d = 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖dedekindZeta K (s : ℂ)‖ ≤ ‖dedekindZeta F (s : ℂ)‖ *
        ((2 * (exp 1 * log (|(discr K : ℝ)| / |(discr F : ℝ)|) / (2*(d : ℝ)))^d) + ε)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := finrank ℚ F
    2 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖dedekindZeta K (s : ℂ)‖ ≤ ‖dedekindZeta F (s : ℂ)‖ *
        ((2 * (exp 1 * log (|(discr K : ℝ)| / |(discr F : ℝ)|) / (2*(d : ℝ)))^d) + ε)

/-- The residue `res_{s=1} ζ_L` is the limit of `(s - 1) ‖ζ_L(s)‖` as `s → 1⁺`. -/
theorem tendsto_norm (L : Type*) [Field L] [NumberField L] :
    Tendsto (fun s : ℝ => (s - 1) * ‖dedekindZeta L (s : ℂ)‖) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue L)) := by
  have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT L).norm
  have hr : ‖((dedekindZeta_residue L : ℝ) : ℂ)‖ = dedekindZeta_residue L := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dedekindZeta_residue_pos L)]
  rw [hr] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : 0 ≤ s - 1 := by simp only [Set.mem_Ioi] at hs; linarith
  rw [norm_mul]
  congr 1
  rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs1]

/-- A bound on the Dirichlet series near `1`, up to every `ε`, bounds the residues. -/
theorem residue_le_of_eventually (K F : Type*) [Field K] [NumberField K] [Field F]
    [NumberField F] (b : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖dedekindZeta K (s : ℂ)‖ ≤ ‖dedekindZeta F (s : ℂ)‖ * (b + ε)) :
    dedekindZeta_residue K ≤ dedekindZeta_residue F * b := by
  have hF := dedekindZeta_residue_pos F
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < δ / dedekindZeta_residue F := div_pos hδ hF
  have lim := (tendsto_norm F).mul_const (b + δ / dedekindZeta_residue F)
  have le := le_of_tendsto_of_tendsto (tendsto_norm K) lim (by
    filter_upwards [h _ hε, self_mem_nhdsWithin] with s hs hs1
    have : 0 ≤ s - 1 := by simp only [Set.mem_Ioi] at hs1; linarith
    calc (s - 1) * ‖dedekindZeta K (s : ℂ)‖
        ≤ (s - 1) * (‖dedekindZeta F (s : ℂ)‖ * (b + δ / dedekindZeta_residue F)) :=
          mul_le_mul_of_nonneg_left hs this
      _ = (s - 1) * ‖dedekindZeta F (s : ℂ)‖ * (b + δ / dedekindZeta_residue F) := by ring)
  calc dedekindZeta_residue K ≤ dedekindZeta_residue F * (b + δ / dedekindZeta_residue F) := le
    _ = dedekindZeta_residue F * b + δ := by field_simp

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 K _ _ _
  intro F d
  have hd : 1 ≤ d := Module.finrank_pos
  rcases Nat.lt_or_ge d 2 with hlt | hge
  · have h1d : d = 1 := by omega
    exact residue_le_of_eventually K F _ (h1 K h1d)
  · exact residue_le_of_eventually K F _ (h2 K hge)

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1
