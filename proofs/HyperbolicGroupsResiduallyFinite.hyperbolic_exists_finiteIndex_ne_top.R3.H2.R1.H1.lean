import OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H2_R1
import Mathlib

/-!
# A torsion-free virtually cyclic group is abelian

Credit: @csjune

The normal core of a finite-index cyclic subgroup is central. Conjugation
by any nonidentity element fixes a nonzero power of the core generator,
and hence fixes that generator. Transfer to the finite-index center then
embeds the entire group in an abelian group.
-/

private theorem cyclic_normal_le_center {G : Type} [Group G] (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] [IsCyclic N]
    (tf : ∀ (g : G) (n : ℕ), 0 < n → g^n=1 → g=1) : N ≤ Subgroup.center G := by
  let : CommGroup N := IsCyclic.commGroup
  let : IsMulTorsionFree N := isMulTorsionFree_iff_not_isOfFinOrder.mpr (by
    intro a ne finite
    obtain ⟨m,hm,eq⟩ := finite.exists_pow_eq_one
    exact ne (Subtype.ext (tf a m hm (congrArg Subtype.val eq))))
  obtain ⟨z,gen⟩ := exists_zpow_surjective N
  have cent : (z : G) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    by_cases trivial : g=1
    · simp [trivial]
    let v : N := ⟨g^N.index,N.pow_index_mem g⟩
    obtain ⟨k,hk⟩ := gen v
    have exp : (z:G)^k=g^N.index := congrArg Subtype.val hk
    have nk : k≠0 := by
      intro zero
      apply trivial
      exact tf g N.index (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
        (by simpa [zero] using exp.symm)
    let c := MulAut.conj g
    let w : N := ⟨c z, (inferInstance : N.Normal).conj_mem _ z.property g⟩
    have fixed : w^k=z^k := by
      apply Subtype.ext
      change (c (z:G))^k=(z:G)^k
      rw [← map_zpow, exp, map_pow]
      simp [c, MulAut.conj_apply]
    have same : w=z := zpow_left_injective nk fixed
    have cg : g*(z:G)*g⁻¹=(z:G) := congrArg Subtype.val same
    exact mul_inv_eq_iff_eq_mul.mp cg
  intro y hy
  obtain ⟨m,hm⟩ := gen ⟨y,hy⟩
  have eq : (z:G)^m=y := congrArg Subtype.val hm
  exact eq ▸ (Subgroup.center G).zpow_mem cent m

theorem OMA.solution :
    OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H2_R1.H1 := by
  intro G groupG tf cyclic
  obtain ⟨K,finite,cyc⟩ := cyclic
  let : IsCyclic K.normalCore := Subgroup.isCyclic_of_le K.normalCore_le
  have central := cyclic_normal_le_center K.normalCore tf
  let : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_le central
  let f := MonoidHom.transferCenterPow G
  have faithful : Function.Injective f := (injective_iff_map_eq_one f).mpr fun g h =>
    tf g (Subgroup.center G).index (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (congrArg Subtype.val h)
  intro a b
  apply faithful
  simp only [map_mul]
  exact Subtype.ext (Subgroup.mem_center_iff.mp (f b).property (f a))
