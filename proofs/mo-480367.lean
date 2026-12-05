import OMAStatements.S_mo_480367
import Mathlib

open Filter Topology Set OMA.S_mo_480367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480367.main) := by
  intro H
  have hnorm : ∀ k : OnePoint ℕ, ((fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) k).Normal :=
    fun k => Subgroup.normal_bot
  have hc : Continuous (fun x : Bundle (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) => x.1) := by
    apply continuous_coinduced_dom.2
    exact continuous_fst
  have hinj : Function.Injective
      (fun x : Bundle (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) => x.1) := by
    rintro ⟨k, z⟩ ⟨k', z'⟩ h
    obtain rfl : k = k' := h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective z'
    rfl
  have hT2 : T2Space (Bundle (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit)) :=
    T2Space.of_injective_continuous hinj hc
  obtain ⟨L, -, hL, -, -⟩ := H PUnit (fun _ => ⊥) (fun k _ => rfl) (fun a b _ => le_rfl)
    (fun n => Finite.of_surjective _ QuotientGroup.mk_surjective) hT2
  have hpt : Continuous (fun k : OnePoint ℕ =>
      point (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) k 1) :=
    (continuous_coinduced_rng (f := fun p : OnePoint ℕ × PUnit =>
      point (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) p.1 p.2)).comp
      (continuous_id.prodMk continuous_const)
  have hF : Continuous (fun k : OnePoint ℕ => L (MonoidAlgebra.of ℂ PUnit 1)
      (point (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) k 1)) :=
    (map_continuous (L (MonoidAlgebra.of ℂ PUnit 1))).comp hpt
  have heq : (fun k : OnePoint ℕ => L (MonoidAlgebra.of ℂ PUnit 1)
      (point (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) k 1)) = fun _ => (1 : ℂ) := by
    apply Continuous.ext_on OnePoint.denseRange_coe hF continuous_const
    rintro _ ⟨n, rfl⟩
    show L _ _ = 1
    rw [hL]
    refine Set.indicator_of_mem ?_ _
    exact ⟨n, rfl⟩
  have h0 : L (MonoidAlgebra.of ℂ PUnit 1)
      (point (fun _ => ⊥ : OnePoint ℕ → Subgroup PUnit) OnePoint.infty 1) = 0 := by
    rw [hL]
    apply Set.indicator_of_notMem
    rintro ⟨n, hn⟩
    have h1 := congrArg Sigma.fst hn
    exact OnePoint.coe_ne_infty _ h1
  have h2 := congrFun heq OnePoint.infty
  simp only [h0] at h2
  exact zero_ne_one h2
