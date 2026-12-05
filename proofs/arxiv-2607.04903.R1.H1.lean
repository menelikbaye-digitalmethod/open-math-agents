import OMAReductions.R_arxiv_2607_04903_R1
import Mathlib


namespace OMAH1

lemma cyc_int (c : Multiplicative ℤ) : ∃ n : ℤ, (Multiplicative.ofAdd (1:ℤ)) ^ n = c :=
  ⟨Multiplicative.toAdd c, by simp [← ofAdd_zsmul]⟩

lemma cyc_zmod (m : ℕ) (c : Multiplicative (ZMod m)) :
    ∃ n : ℤ, (Multiplicative.ofAdd (1:ZMod m)) ^ n = c := by
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := m) (Multiplicative.toAdd c)
  exact ⟨n, by rw [← ofAdd_zsmul]; simp [hn]⟩

lemma key (G : Type) [CommGroup G] [Group.FG G] :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → G),
      (∀ s : κ → ℤ, (∏ j, g j ^ s j) = 1 → ∀ j, g j ^ s j = 1) ∧
      Subgroup.closure (Set.range g) = ⊤ := by
  classical
  obtain ⟨ι, j, _, _, p, _, e, ⟨φ⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let h : j ⊕ ι → (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
    Sum.elim (fun a => (Pi.mulSingle a (Multiplicative.ofAdd 1), 1))
      (fun b => (1, Pi.mulSingle b (Multiplicative.ofAdd 1)))
  refine ⟨j ⊕ ι, inferInstance, fun k => φ.symm (h k), ?_, ?_⟩
  · intro s hs
    have hs' : (∏ k, h k ^ s k) = 1 := by
      have := congrArg φ hs
      rw [map_prod] at this
      simpa using this
    have h1 := congrArg (MonoidHom.fst _ _) hs'
    have h2 := congrArg (MonoidHom.snd _ _) hs'
    rw [map_prod] at h1 h2
    rw [Fintype.prod_sum_type] at h1 h2
    simp only [map_zpow, h, Sum.elim_inl, Sum.elim_inr, MonoidHom.coe_fst, MonoidHom.coe_snd,
      map_one, one_zpow, Finset.prod_const_one, mul_one, one_mul, map_one,
      ← Pi.mulSingle_zpow] at h1 h2
    rw [Finset.univ_prod_mulSingle] at h1 h2
    intro k
    rw [← map_zpow]
    rcases k with a | b
    · have := congrFun h1 a
      simp only [Sum.elim_inl, Pi.one_apply] at this ⊢
      simp [h, ← Pi.mulSingle_zpow, this]
    · have := congrFun h2 b
      simp only [Pi.one_apply] at this ⊢
      simp [h, ← Pi.mulSingle_zpow, this]
  · rw [eq_top_iff]
    intro x _
    set S := Subgroup.closure (Set.range (fun k => φ.symm (h k))) with hS
    have hk : ∀ k, φ.symm (h k) ∈ S := fun k => Subgroup.subset_closure ⟨k, rfl⟩
    have hA : ∀ u : j → Multiplicative ℤ, φ.symm (u, 1) ∈ S := by
      intro u
      have e1 : (u, (1 : (i : ι) → Multiplicative (ZMod (p i ^ e i)))) =
          ∏ a, MonoidHom.inl _ _ (Pi.mulSingle a (u a)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_prod, Finset.univ_prod_mulSingle]
        · simp [Prod.snd_prod]
      rw [e1, map_prod]
      refine Subgroup.prod_mem _ fun a _ => ?_
      obtain ⟨n, hn⟩ := cyc_int (u a)
      rw [← hn, Pi.mulSingle_zpow, map_zpow, map_zpow]
      exact Subgroup.zpow_mem _ (hk (Sum.inl a)) _
    have hB : ∀ v : (i : ι) → Multiplicative (ZMod (p i ^ e i)), φ.symm (1, v) ∈ S := by
      intro v
      have e1 : ((1 : j → Multiplicative ℤ), v) =
          ∏ a, MonoidHom.inr _ _ (Pi.mulSingle a (v a)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_prod]
        · simp [Prod.snd_prod, Finset.univ_prod_mulSingle]
      rw [e1, map_prod]
      refine Subgroup.prod_mem _ fun a _ => ?_
      obtain ⟨n, hn⟩ := cyc_zmod _ (v a)
      rw [← hn, Pi.mulSingle_zpow, map_zpow, map_zpow]
      exact Subgroup.zpow_mem _ (hk (Sum.inr a)) _
    have : x = φ.symm ((φ x).1, 1) * φ.symm (1, (φ x).2) := by
      rw [← map_mul]; simp
    rw [this]
    exact S.mul_mem (hA _) (hB _)


theorem solAux : OMA.R_arxiv_2607_04903_R1.H1 := by
  classical
  intro d f
  set H : Subgroup (ℕ+ →* Circle) := Subgroup.closure (Set.range f) with hH
  have hfg : Group.FG H := by
    rw [Group.fg_iff_subgroup_fg]
    refine ⟨Finset.univ.image f, ?_⟩
    simp [hH]
  obtain ⟨κ, hκ, g, hind, hgen⟩ := key H
  let σ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun j => ((g (σ j) : H) : ℕ+ →* Circle), ?_, ?_⟩
  · intro s hs
    have h1 : (∏ j, g (σ j) ^ s j) = 1 := by
      apply Subtype.ext
      simpa using hs
    have h2 : (∏ k, g k ^ (s (σ.symm k))) = 1 := by
      rw [← h1]
      exact Fintype.prod_equiv σ.symm _ _ (fun k => by simp)
    intro j
    have := hind _ h2 (σ j)
    simp only [Equiv.symm_apply_apply] at this
    have := congrArg Subtype.val this
    simpa using this
  · intro i
    have hr : Set.range (fun j => ((g (σ j) : H) : ℕ+ →* Circle)) = H.subtype '' Set.range g := by
      rw [← σ.surjective.range_comp g, ← Set.range_comp]
      rfl
    rw [hr, ← MonoidHom.map_closure, hgen]
    have : f i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
    simpa using this

end OMAH1

theorem OMA.solution : OMA.R_arxiv_2607_04903_R1.H1 := OMAH1.solAux

