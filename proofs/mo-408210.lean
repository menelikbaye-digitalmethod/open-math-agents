import OMAStatements.S_mo_408210
import Mathlib
open OMA.S_mo_408210

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408210.main) := by
  classical
  intro h
  let G := Multiplicative ℤ
  let W := ℕ →₀ ℂ
  let H : Subgroup G := ⊤
  let K : Subgroup G := ⊥
  let σ := Representation.trivial ℂ H W
  let B : Module.Basis ℕ ℂ W := Finsupp.basisSingleOne
  let S := fixed H K 1 σ
  have hall (w : W) : w ∈ S := by
    intro a
    rfl
  let e : S ≃ₗ[ℂ] W := LinearEquiv.ofBijective S.subtype ⟨Subtype.val_injective, fun w => ⟨⟨w, hall w⟩, rfl⟩⟩
  let b := B.map e.symm
  have hc : IsCompact (K : Set G) := by simp [K]
  have ht := h G W H K (by simp [H]) (isOpen_discrete _) hc σ (fun _ => isOpen_discrete _) ⟨ℕ, inferInstance, ⟨B⟩⟩ 1 ℕ b
  let f := b.constr ℂ (fun _ => (1 : ℂ))
  have hf : f ∈ Submodule.span ℂ (Set.range b.coord) := ht.symm ▸ Submodule.mem_top
  have fin (u : Module.Dual ℂ S) (hu : u ∈ Submodule.span ℂ (Set.range b.coord)) : {i | u (b i) ≠ 0}.Finite := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j,rfl⟩ := hu
      apply (Set.finite_singleton j).subset
      intro i hi
      by_contra hn
      exact hi (by simp [Module.Basis.coord_apply, Ne.symm (show i ≠ j from hn)])
    | zero => simp
    | add u v _ _ hu hv =>
      apply (hu.union hv).subset
      intro i hi
      by_contra! hn
      exact hi (by simp_all)
    | smul a u _ hu =>
      apply hu.subset
      intro i hi
      contrapose! hi
      simp_all
  apply (Set.infinite_univ (α := ℕ))
  simpa [f] using fin f hf
