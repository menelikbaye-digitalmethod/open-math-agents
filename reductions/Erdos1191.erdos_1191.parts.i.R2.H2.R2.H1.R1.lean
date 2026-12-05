import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1 of step Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1

/-!
# Single-scale and near-extremal / moderate-density split

We reduce the interval-triggered irregular-regime step `H1` of the parent
(`J ≤ K` with an excess trigger at some `j₀ ∈ [J, K]`) to two single-scale
hypotheses at a starting scale `j₀ ≥ 1`:

* `H1`: near-extremal at `j₀`, where `2 ^ j₀ < 4 * |S ∩ [1, 2 ^ j₀]| ^ 2`.
* `H2`: moderate-density at `j₀`, where `4 * |S ∩ [1, 2 ^ j₀]| ^ 2 ≤ 2 ^ j₀`.

For `J = 0`, `j = 0` unconditionally satisfies `d * _ * 0 ≤ 2 ^ 0`. For `1 ≤ J`,
taking `C = max C1 C2` and `K' = max K ((Finset.Icc J K).sup (fun j₀ => max (K1 j₀) (K2 j₀)))`,
any Sidon set `S ⊆ [1, 2 ^ K']` triggering at `j₀ ∈ [J, K]` can be restricted to
`S.filter (· ≤ 2 ^ K_target)` (preserving `IsSidon` and all intersections
`S ∩ [1, 2 ^ j]` for `j ≤ K_target`) to obtain a scale `j ∈ [j₀, K_target] ⊆ [J, K']`.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1

open Set

private lemma restrict_inter_eq (S : Finset ℕ) {K_t j : ℕ} (hj : j ≤ K_t) :
    ((S.filter (· ≤ 2 ^ K_t) : Finset ℕ) : Set ℕ) ∩ Set.Icc 1 (2 ^ j) =
      (S : Set ℕ) ∩ Set.Icc 1 (2 ^ j) := by
  have hp : 2 ^ j ≤ 2 ^ K_t := Nat.pow_le_pow_right (by decide) hj
  ext a
  simp only [Finset.coe_filter, mem_inter_iff, mem_ofPred_eq, Finset.mem_coe, mem_Icc]
  constructor
  · rintro ⟨⟨haS, _⟩, ha1, haj⟩
    exact ⟨haS, ha1, haj⟩
  · rintro ⟨haS, ha1, haj⟩
    exact ⟨⟨haS, haj.trans hp⟩, ha1, haj⟩

private lemma restrict_filter_ok (S : Finset ℕ) {K_t K' : ℕ}
    (hsub : (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K')) (hsid : IsSidon (S : Set ℕ)) :
    ((S.filter (· ≤ 2 ^ K_t) : Finset ℕ) : Set ℕ) ⊆ Set.Icc 1 (2 ^ K_t) ∧
      IsSidon ((S.filter (· ≤ 2 ^ K_t) : Finset ℕ) : Set ℕ) := by
  refine ⟨fun a ha => ?_, fun a ha b hb c hc e he heq => ?_⟩
  · simp only [Finset.coe_filter, mem_ofPred_eq] at ha
    exact ⟨(hsub ha.1).1, ha.2⟩
  · simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb hc he
    exact hsid a ha.1 b hb.1 c hc.1 e he.1 heq

private lemma apply_at_scale {d J K' j₀ K_t : ℕ}
    (hJ : J ≤ j₀) (hKK' : K_t ≤ K') (hjK : j₀ ≤ K_t)
    {S : Finset ℕ} (hsub : (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K')) (hsid : IsSidon (S : Set ℕ))
    (hstep : ∀ S' : Finset ℕ, (S' : Set ℕ) ⊆ Set.Icc 1 (2 ^ K_t) → IsSidon (S' : Set ℕ) →
      (S' : Set ℕ) ∩ Set.Icc 1 (2 ^ j₀) = (S : Set ℕ) ∩ Set.Icc 1 (2 ^ j₀) →
      ∃ j ∈ Finset.Icc j₀ K_t, d * ((S' : Set ℕ) ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j) :
    ∃ j ∈ Finset.Icc J K', d * ((S : Set ℕ) ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j := by
  let S' := S.filter (· ≤ 2 ^ K_t)
  obtain ⟨hsub', hsid'⟩ := restrict_filter_ok S hsub hsid
  have heq0 : (S' : Set ℕ) ∩ Set.Icc 1 (2 ^ j₀) = (S : Set ℕ) ∩ Set.Icc 1 (2 ^ j₀) :=
    restrict_inter_eq S hjK
  obtain ⟨j, hj, hle⟩ := hstep S' hsub' hsid' heq0
  obtain ⟨hj0j, hjKt⟩ := Finset.mem_Icc.mp hj
  refine ⟨j, Finset.mem_Icc.mpr ⟨hJ.trans hj0j, hjKt.trans hKK'⟩, ?_⟩
  have heqj : (S' : Set ℕ) ∩ Set.Icc 1 (2 ^ j) = (S : Set ℕ) ∩ Set.Icc 1 (2 ^ j) :=
    restrict_inter_eq S hjKt
  simpa [heqj] using hle

/-- Near-extremal single-scale irregular-regime step at starting scale `j₀ ≥ 1`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    2 ^ j₀ < 4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

/-- Moderate-density single-scale irregular-regime step at starting scale `j₀ ≥ 1`. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 ≤ 2 ^ j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2.H1 := by
  intro h1 h2 d hd
  obtain ⟨C1, hC1⟩ := h1 d hd
  obtain ⟨C2, hC2⟩ := h2 d hd
  refine ⟨max C1 C2, ?_⟩
  intro J K hJK
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ⟨K, le_rfl, ?_⟩
    intro S _ _ _
    exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, hJK⟩, by simp⟩
  · let K1 : ℕ → ℕ := fun j₀ => if hj : 1 ≤ j₀ then (hC1 j₀ hj).choose else j₀
    let K2 : ℕ → ℕ := fun j₀ => if hj : 1 ≤ j₀ then (hC2 j₀ hj).choose else j₀
    let K' := max K ((Finset.Icc J K).sup (fun j₀ => max (K1 j₀) (K2 j₀)))
    refine ⟨K', le_max_left _ _, ?_⟩
    intro S hsub hsid ⟨j₀, hj₀, hbig⟩
    obtain ⟨hj₀J, _⟩ := Finset.mem_Icc.mp hj₀
    have hj₀1 : 1 ≤ j₀ := Nat.succ_le_of_lt (hJ.trans_le hj₀J)
    have hsup : max (K1 j₀) (K2 j₀) ≤ K' :=
      le_trans (Finset.le_sup (f := fun x => max (K1 x) (K2 x)) hj₀) (le_max_right _ _)
    rcases lt_or_ge (2 ^ j₀) (4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2) with hlt | hle
    · obtain ⟨hK1_ge, hK1_spec⟩ := (hC1 j₀ hj₀1).choose_spec
      have hK1_eq : K1 j₀ = (hC1 j₀ hj₀1).choose := dif_pos hj₀1
      have hK1_le : (hC1 j₀ hj₀1).choose ≤ K' :=
        hK1_eq ▸ (le_trans (le_max_left _ _) hsup)
      refine apply_at_scale hj₀J hK1_le hK1_ge hsub hsid fun S' hsub' hsid' heq => ?_
      refine hK1_spec S' hsub' hsid' ?_ ?_
      · simpa [heq] using hlt
      · simpa [heq] using lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left C1 C2)) hbig
    · obtain ⟨hK2_ge, hK2_spec⟩ := (hC2 j₀ hj₀1).choose_spec
      have hK2_eq : K2 j₀ = (hC2 j₀ hj₀1).choose := dif_pos hj₀1
      have hK2_le : (hC2 j₀ hj₀1).choose ≤ K' :=
        hK2_eq ▸ (le_trans (le_max_right _ _) hsup)
      refine apply_at_scale hj₀J hK2_le hK2_ge hsub hsid fun S' hsub' hsid' heq => ?_
      refine hK2_spec S' hsub' hsid' ?_ ?_
      · simpa [heq] using hle
      · simpa [heq] using lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right C1 C2)) hbig

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1
