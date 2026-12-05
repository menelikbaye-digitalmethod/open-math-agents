import OMAStatements.S_mo_245413
import Mathlib

open OMA.S_mo_245413

theorem OMA.solution : type_of% @OMA.S_mo_245413.main := by
  intro B D _ _ _ f g onto rad u
  obtain ⟨v, hf, hg⟩ := onto 1 u
  obtain ⟨w, hf', hg'⟩ := onto 1 (↑u⁻¹)
  have j := rad (v*w-1) (by simp [hf,hf']) (by simp [hg,hg'])
  have un := Ideal.mem_jacobson_bot.mp j 1
  simp only [mul_one, sub_add_cancel] at un
  have hv := (IsUnit.mul_iff.mp un).1
  let t : kernelLine f g u := ⟨v, by change g v = _; simp [hf,hg]⟩
  let l : (f.eqLocus g) →ₗ[f.eqLocus g] kernelLine f g u := LinearMap.toSpanSingleton _ _ t
  have form (a : f.eqLocus g) : ((l a : kernelLine f g u) : B) = (a : B) * v := rfl
  have bij : Function.Bijective l := by
    constructor
    · intro a b h
      apply Subtype.ext
      have H := congrArg (fun x : kernelLine f g u => (x : B)) h
      rw [form, form] at H
      exact hv.mul_left_inj.mp H
    · intro b
      let a := (b : B) * (↑hv.unit⁻¹ : B)
      have iv : (↑hv.unit⁻¹ : B) * v = 1 := calc
        _ = (↑hv.unit⁻¹ : B) * ↑hv.unit := congrArg _ hv.unit_spec.symm
        _ = 1 := by simp
      have av : a * v = b := by change ((b:B) * _) * v = _; rw [mul_assoc, iv, mul_one]
      have ar : f a = g a := by
        have h := b.property
        change g (b : B) = (u : D) * f (b : B) at h
        rw [← av, g.map_mul a v, f.map_mul a v, hf, hg, mul_one, mul_comm (↑u : D)] at h
        exact (u.isUnit.mul_left_inj.mp h).symm
      refine ⟨⟨a,ar⟩, Subtype.ext ?_⟩
      exact av
  refine ⟨LinearEquiv.ofBijective l bij, ?_⟩
  change IsUnit ((1 : B)*v) ∧ f ((1:B)*v) = 1 ∧ g ((1:B)*v) = ↑u
  simpa using And.intro hv (And.intro hf hg)
