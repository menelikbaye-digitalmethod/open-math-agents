import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy–influence conjecture: the chain rule over Fourier levels

Write `a S = f̂(S)²` and `W k = ∑_{|S| = k} a S` for the Fourier weight of `f` at level `k`.
Grouping the spectral distribution by level gives the exact identity (lemma `chain_rule`,
proved below, with the conventions `0 · log(1/0) = 0` of the statement):

  `H(f̂²) = ∑_k W k · log₂(1 / W k)  +  ∑_S a S · log₂(W |S| / a S)`.

The first term is the entropy of the level-weight distribution; the second is the entropy of
the spectrum conditioned on the level. The conjecture `H(f̂²) ≤ C · I(f)` therefore splits into:

* `H1`, the level-weight entropy bound `∑_k W k log₂(1/W k) ≤ C · I(f)`. This is a known
  theorem for Boolean functions (O'Donnell, Wright and Zhou, *The Fourier entropy–influence
  conjecture for certain classes of Boolean functions*, ICALP 2011, with constant 3). A direct
  argument: the mass on levels `k ≥ 1` is `Var f ≤ I(f)`, a distribution on `{1, 2, …}` with mean
  `μ` has entropy at most `log₂(e μ)`, and the remaining term `Var f · log₂(1 / Var f)` is
  `O(I(f))` by the edge-isoperimetric inequality `I(f) ≥ 2 p log₂(1/p)`, `p = min Pr[f = ±1]`.
* `H2`, the within-level bound `∑_S a S log₂(W |S| / a S) ≤ C · I(f)`. This is the open core:
  since the level-weight entropy is nonnegative, `H2` follows from the conjecture, so given the
  known `H1` it is equivalent to it.

`main` adds the two bounds through the chain rule.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R1

open OMA.S_wpc_entropy_influence_conjecture

/-- Level-weight entropy bound (known: O'Donnell–Wright–Zhou 2011): the entropy of the
distribution of Fourier weight over the levels `0, …, n` is `O(I(f))`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2) *
        Real.logb 2 (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          fourier f S ^ 2)
      ≤ C * totalInfluence f

/-- Within-level entropy bound (open): the spectral entropy conditioned on the level is
`O(I(f))`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    ∑ S : Finset (Fin n), fourier f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2)
      ≤ C * totalInfluence f

/-- Summing a level-dependent factor against the level weights is the same as summing it
against the individual squared coefficients. -/
lemma sum_levels {n : ℕ} (a : Finset (Fin n) → ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), a S) * g k
      = ∑ S : Finset (Fin n), a S * g S.card := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun S : Finset (Fin n) => S.card)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2]
  · intro S _
    have h := Finset.card_le_univ S
    rw [Fintype.card_fin] at h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)

/-- The chain rule for the spectral entropy over Fourier levels. -/
lemma chain_rule {n : ℕ} (f : (Fin n → Bool) → Bool) :
    spectralEntropy f =
      (∑ k ∈ Finset.range (n + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2) *
          Real.logb 2 (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            fourier f S ^ 2)) +
      ∑ S : Finset (Fin n), fourier f S ^ 2 *
        Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2) := by
  rw [sum_levels (fun S => fourier f S ^ 2) (fun k => Real.logb 2
    (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2))]
  unfold spectralEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases ha : fourier f S ^ 2 = 0
  · simp [ha]
  · have hpos : 0 < fourier f S ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha)
    have hW : fourier f S ^ 2 ≤
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2 :=
      Finset.single_le_sum (f := fun T => fourier f T ^ 2) (fun T _ => sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩)
    have hWpos : 0 < ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2 := lt_of_lt_of_le hpos hW
    rw [← mul_add, ← Real.logb_mul (one_div_ne_zero hWpos.ne') (div_ne_zero hWpos.ne' ha)]
    congr 2
    field_simp

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨C₁ + C₂, fun n f => ?_⟩
  rw [chain_rule f, add_mul]
  exact add_le_add (h₁ n f) (h₂ n f)

end OMA.R_wpc_entropy_influence_conjecture_R1
