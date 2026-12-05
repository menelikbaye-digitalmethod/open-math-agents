import Mathlib

/-!
# Extending a holomorphic map on diffeomorphic affine varieties

Source: https://mathoverflow.net/questions/301291
Credit: @Aryan-Poonacha

The question asks ‘If there exists open dense subsets $U\subset X$ and $V\subset Y$ such that $U$ is biholomophic to $V$, does there exist an extension to a biholomorphism between $X$ and $Y$?’
Dense open sets use the analytic topology, and the word extension requires agreement with the given map. The example is also Zariski open. Smooth maps on the embedded smooth loci use ambient Fréchet derivatives within the loci. The proposed generalizations and the motivation involving the Grothendieck ring are omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_301291

def diffeoOn (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (s : Set E) (t : Set F) (f : E → F) : Prop :=
  ∃ g : F → E, Set.MapsTo f s t ∧ Set.MapsTo g t s ∧
    Set.LeftInvOn g f s ∧ Set.LeftInvOn f g t ∧
    (∀ k : ℕ, ContDiffOn 𝕜 k f s) ∧ (∀ k : ℕ, ContDiffOn 𝕜 k g t)

theorem main :
    ¬ (∀ (n a b : ℕ) (I : Ideal (MvPolynomial (Fin a) ℂ))
        (J : Ideal (MvPolynomial (Fin b) ℂ)),
      3 ≤ n → I.IsPrime → J.IsPrime →
      Algebra.Smooth ℂ ((MvPolynomial (Fin a) ℂ) ⧸ I) →
      Algebra.Smooth ℂ ((MvPolynomial (Fin b) ℂ) ⧸ J) →
      let X : Set (Fin a → ℂ) := {z | ∀ p ∈ I, MvPolynomial.eval z p = 0}
      let Y : Set (Fin b → ℂ) := {z | ∀ p ∈ J, MvPolynomial.eval z p = 0}
      (∃ f : (Fin a → ℂ) → (Fin (2 * n) → ℝ), diffeoOn ℝ X Set.univ f) →
      (∃ g : (Fin b → ℂ) → (Fin (2 * n) → ℝ), diffeoOn ℝ Y Set.univ g) →
      ∀ (U : Set (Fin a → ℂ)) (V : Set (Fin b → ℂ))
        (h : (Fin a → ℂ) → (Fin b → ℂ)),
        U ⊆ X → V ⊆ Y →
        IsOpen ((fun x : X => x.val) ⁻¹' U) → IsOpen ((fun y : Y => y.val) ⁻¹' V) →
        X ⊆ closure U → Y ⊆ closure V → diffeoOn ℂ U V h →
        ∃ H : (Fin a → ℂ) → (Fin b → ℂ), diffeoOn ℂ X Y H ∧ Set.EqOn H h U) := by
  sorry

end OMA.S_mo_301291
