import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1

/-! Combine density of generic data with finite-sample persistence. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1

open Arxiv.«2607.27197» Filter Set
open scoped BigOperators Topology

/-- Every neighborhood of admissible data contains nonneutral Morse data with
distinct critical values. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q₀ : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a₀ → (∀ j, q₀ j ≠ 0) →
    ∀ U : Set ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3))),
      IsOpen U → (q₀, a₀) ∈ U →
      ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        (q, a) ∈ U ∧ Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
        (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
        Set.InjOn (potential q a) (equilibria q a)

/-- A finite sample of Morse equilibria embeds into the Morse equilibria of
every sufficiently close parameter pair. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ p : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3)),
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S.Finite →
      S ⊆ nondegenerateEquilibria p.1 p.2 →
        ∀ᶠ z in 𝓝 p, Nonempty (S ↪ nondegenerateEquilibria z.1 z.2)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.H1 := by
  classical
  intro hDensity hPersist n hn q₀ a₀ ha₀ hq₀ T hT
  obtain ⟨U, hU, hUopen, hUoriginal⟩ := mem_nhds_iff.mp
    (hPersist n (q₀, a₀) (T : Set (EuclideanSpace ℝ (Fin 3))) T.finite_toSet
      (fun x hx => hT x (Finset.mem_coe.mp hx)))
  obtain ⟨q, a, hmem, ha, hq, htotal, hmorse, hdistinct⟩ :=
    hDensity n hn q₀ a₀ ha₀ hq₀ U hUopen hUoriginal
  obtain ⟨embedding⟩ := hU hmem
  let root (x : T) : EuclideanSpace ℝ (Fin 3) := embedding x
  have hinj : Function.Injective root := fun _ _ h => embedding.injective (Subtype.ext h)
  refine ⟨q, a, ha, hq, htotal, hmorse, hdistinct, Finset.univ.image root, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact (embedding y).property.1
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1
