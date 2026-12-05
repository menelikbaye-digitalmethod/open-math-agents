import OMAStatements.S_mo_323458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323458.main := by
  intro G H _ _ _ _ q Z _ hker _ hqc hqo hopen hl hinv _ g
  have key : ∀ f : G → G, Continuous f → f 1 ∈ connectedComponent (1 : G) →
      ∀ a ∈ connectedComponent (1 : G), f a ∈ connectedComponent (1 : G) := by
    intro f hf h1 a ha
    have hs : f '' connectedComponent (1 : G) ⊆ connectedComponent (f 1) :=
      (isConnected_connectedComponent.image f hf.continuousOn).isPreconnected.subset_connectedComponent
        ⟨1, mem_connectedComponent, rfl⟩
    rw [← connectedComponent_eq h1] at hs
    exact hs ⟨a, ha, rfl⟩
  have hinvm : ∀ a ∈ connectedComponent (1 : G), a⁻¹ ∈ connectedComponent (1 : G) :=
    key _ hinv (by simpa using mem_connectedComponent)
  have hmulm : ∀ a ∈ connectedComponent (1 : G), ∀ b ∈ connectedComponent (1 : G),
      a * b ∈ connectedComponent (1 : G) := fun a ha b hb =>
    key _ (hl a) (by simpa using ha) b hb
  set U := q '' connectedComponent (1 : G) with hU
  have hUo : IsOpen U := hqo _ hopen
  have h1U : (1 : H) ∈ U := ⟨1, mem_connectedComponent, map_one q⟩
  have hdiv : ∀ x ∈ U, ∀ y ∈ U, x * y⁻¹ ∈ U := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b⁻¹, hmulm _ ha _ (hinvm b hb), by simp⟩
  have hUc : IsClosed U := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨(fun x => y⁻¹ * x) ⁻¹' U, ?_, (hUo.preimage (by fun_prop)), by simpa using h1U⟩
    intro x hx hxU
    apply hy
    have := hdiv _ hxU _ hx
    simpa using this
  have hUconn : IsConnected U := isConnected_connectedComponent.image q hqc.continuousOn
  constructor
  · intro hg
    have hsub := (IsClopen.connectedComponent_subset ⟨hUc, hUo⟩ h1U) hg
    obtain ⟨c, hc, hqc'⟩ := hsub
    refine ⟨c, hc, c⁻¹ * g, ?_, by simp⟩
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hqc', inv_mul_cancel]
  · rintro ⟨c, hc, z, hz, rfl⟩
    rw [← hker, MonoidHom.mem_ker] at hz
    rw [map_mul, hz, mul_one]
    exact hUconn.isPreconnected.subset_connectedComponent h1U ⟨c, hc, rfl⟩
