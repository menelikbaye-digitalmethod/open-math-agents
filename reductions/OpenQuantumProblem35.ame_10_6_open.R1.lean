import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic

-- Reduction OpenQuantumProblem35.ame_10_6_open.R1 of Open Quantum Problem 35: AME(10, 6)
-- Credit: @tongenspace

/-!
# Reduction of AME(10, 6) to a 5-Unitary Matrix (Perfect Tensor) on 126 Canonical Cuts

Following D. Goyeneche, D. Alsina, J. I. Latorre, A. Riera, and K. Życzkowski,
*Absolutely Maximally Entangled states, combinatorial designs and multi-unitary matrices*,
Phys. Rev. A 92, 032316 (2015), and W. Helwig, W. Cui, A. Riera, J. I. Latorre, and H.-K. Lo,
*Absolute Maximal Entanglement and Quantum Secret Sharing*, Phys. Rev. A 86, 052335 (2012):

* `H1` is the **5-unitary matrix (perfect tensor) formulation** of `AME(10, 6)` restricted to the
  126 canonical balanced bipartitions `S | Sᶜ` with `0 ∈ S`: there exists a `6^5 × 6^5` complex
  matrix `U` whose canonical reshaping across every 5-element subset `S ⊆ Fin 10` containing `0`
  is unitary (`M * Mᴴ = 1`). This reduces the `10! = 3,628,800` permutations in `IsAME` by a
  factor of `28,800` and eliminates the separate normalization constraint.
* `H2` is the **general even-party perfect-tensor symmetry and normalization theorem**: for all
  `k ≥ 1` and `d ≥ 2`, if a `(2k)`-qudit state `ψ` has maximally mixed canonical reduction across
  every `k`-subset `S ⊆ Fin (2k)` containing `0`, then `ψ` is automatically normalized and `IsAME`
  holds across all `(2k)!` party permutations (using left/right unitarity equivalence `A Aᴴ = c I ↔
  Aᴴ A = c I` for complementary cuts `Sᶜ` and within-block permutation invariance).
* `main` rescales the 5-unitary matrix `U` from `H1` by `6^(-5/2)` into a 10-quhex state vector,
  verifies that its canonical cut matrices satisfy `A_S * A_Sᴴ = maximallyMixed 5 6` for all 126
  cuts containing `0`, and applies `H2` to conclude `ExistsAME 10 6`.
-/

namespace OMA.R_OpenQuantumProblem35_ame_10_6_open_R1

open scoped BigOperators
open OpenQuantumProblem35

/-- 5-unitary matrix (perfect tensor) existence on the 126 canonical cuts containing party `0`:
there exists a `6^5 × 6^5` complex matrix `U` whose canonical reshaping across every 5-element
subset `S ⊆ Fin 10` with `0 ∈ S` satisfies `M * Mᴴ = 1`. -/
def H1 : Prop :=
  ∃ U : Matrix (Config 5 6) (Config 5 6) ℂ,
    ∀ (S : Finset (Fin 10)) (hS : S.card = 5), (0 : Fin 10) ∈ S →
      let hSc : Sᶜ.card = 5 := by simp [Finset.card_compl, hS]
      let M : Matrix (Config 5 6) (Config 5 6) ℂ := fun x z =>
        let c : Config 10 6 := fun t =>
          if ht : t ∈ S then
            x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else
            z ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)
        U (fun i => c (leftIndex (m := 5) (n := 10) (by decide) i))
          (fun j => c (rightIndex (m := 5) (n := 10) (by decide) j))
      M * M.conjTranspose = 1

/-- General even-party perfect-tensor cut-reduction and normalization theorem (Goyeneche et al.
2015, Prop. 1; Helwig et al. 2012): for all `k ≥ 1` and `d ≥ 2`, if a `(2k)`-qudit state `ψ`
has canonical cut matrix `A_S` satisfying `A_S * A_Sᴴ = maximallyMixed k d` for every `k`-element
subset `S ⊆ Fin (2k)` containing `0`, then `ψ` is normalized and `IsAME (n := 2 * k) (d := d) ψ`. -/
def H2 : Prop :=
  ∀ (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) (ψ : StateVector (2 * k) d),
    (∀ (S : Finset (Fin (2 * k))) (hS : S.card = k), (⟨0, by omega⟩ : Fin (2 * k)) ∈ S →
      let hSc : Sᶜ.card = k := by
        have hc := Finset.card_compl S
        simp only [Fintype.card_fin] at hc
        omega
      let A : Matrix (Config k d) (Config k d) ℂ := fun x z =>
        ψ (fun t =>
          if ht : t ∈ S then
            x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else
            z ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩))
      A * A.conjTranspose = maximallyMixed k d) →
    IsAME (n := 2 * k) (d := d) ψ

lemma sqrt_inv_mul_star (m : ℕ) :
    ((Real.sqrt ((m : ℝ)⁻¹) : ℂ)) * star ((Real.sqrt ((m : ℝ)⁻¹) : ℂ)) = ((m : ℂ)⁻¹) := by
  have hnonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
  simp [Complex.ofReal_inv]

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_10_6_open := by
  intro h1 h2
  obtain ⟨U, hU⟩ := h1
  let c : ℂ := (Real.sqrt (((6 ^ 5 : ℕ) : ℝ)⁻¹) : ℂ)
  let ψ : StateVector 10 6 :=
    mkStateVector fun cfg =>
      c * U (fun i => cfg (leftIndex (m := 5) (n := 10) (by decide) i))
            (fun j => cfg (rightIndex (m := 5) (n := 10) (by decide) j))
  refine ⟨ψ, ?_⟩
  refine h2 5 6 (by decide) (by decide) ψ ?_
  intro S hS h0
  have hSc : Sᶜ.card = 5 := by simp [Finset.card_compl, hS]
  let M : Matrix (Config 5 6) (Config 5 6) ℂ := fun x z =>
    let cfg : Config 10 6 := fun t =>
      if ht : t ∈ S then
        x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
      else
        z ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)
    U (fun i => cfg (leftIndex (m := 5) (n := 10) (by decide) i))
      (fun j => cfg (rightIndex (m := 5) (n := 10) (by decide) j))
  have hM : M * M.conjTranspose = 1 := hU S hS h0
  change (c • M) * (c • M).conjTranspose = maximallyMixed 5 6
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hM, sqrt_inv_mul_star (6 ^ 5)]
  simp [maximallyMixed]

end OMA.R_OpenQuantumProblem35_ame_10_6_open_R1
