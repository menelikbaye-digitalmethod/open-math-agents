import OMAStatements.S_mo_416045
import Mathlib
open OMA.S_mo_416045
noncomputable section
private abbrev L (I : Type) : Type := lp (fun _ : I => ℂ) 2
private def rep (I : Type) : ℂ →⋆ₐ[ℂ] (L I →L[ℂ] L I) := StarAlgHom.ofId ℂ _
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416045.main) := by
  classical
  intro h
  let H : Type := L ℕ
  let K : Type := L (Set H)
  obtain ⟨U, _⟩ := h ℂ H K (rep ℕ) (rep (Set H)) (by
    intro c hc
    by_contra hn
    have he : (id : H → H) = c⁻¹ • (⇑((rep ℕ) c) : H → H) := by
      funext x
      change x = c⁻¹ • c • x
      simp [smul_smul, hn]
    have hid : IsCompactOperator (id : H → H) := he ▸ hc.smul c⁻¹
    haveI := hid.finiteDimensional (𝕜 := ℂ)
    have hi : LinearIndependent ℂ (fun n : ℕ => lp.single 2 n (1 : ℂ)) := by
      rw [linearIndependent_iff']
      intro s g hg i his
      let F : H →+ ℂ := (Pi.evalAddMonoidHom _ i).comp (lp.coeFnAddMonoidHom _ _)
      have e := congrArg F hg
      rw [map_sum, map_zero] at e
      change ∑ j ∈ s, g j * (Pi.single j (1 : ℂ) : ℕ → ℂ) i = 0 at e
      simpa [Pi.single_apply, his, Finset.sum_ite_eq', eq_comm] using e
    haveI := hi.finite
    exact not_finite ℕ)
  let f := fun s : Set H => (U 0).symm (WithLp.toLp 2 ((0 : H), lp.single 2 s (1 : ℂ)))
  have hi : Function.Injective f := by
    intro s t he
    have eq := (U 0).symm.injective he
    have e := congrArg (fun z : WithLp 2 (H × K) => (WithLp.ofLp z).2 s) eq
    by_contra hn
    simpa [lp.single_apply, hn, Ne.symm hn] using e
  exact Function.cantor_injective f hi
