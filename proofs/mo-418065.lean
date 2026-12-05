import OMAStatements.S_mo_418065
import Mathlib

namespace OMA.P_mo_418065
open OMA.S_mo_418065

theorem finite_hom (G : Type) [Group G] [Group.FG G] (H : Type) [Group H] [Finite H] :
    Finite (G →* H) := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_def.mp ‹Group.FG G›
  haveI : Finite (↥(S : Set G) → H) := inferInstance
  refine Finite.of_injective (fun f : G →* H => fun s : ↥(S : Set G) => f s) ?_
  intro f g hfg
  apply MonoidHom.eq_of_eqOn_dense hS
  intro x hx
  exact congrFun hfg ⟨x, hx⟩

/-- the permutation representation of `G` on a finite quotient, transported to `Fin k` -/
noncomputable def permRep (G : Type) [Group G] (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    : G →* Equiv.Perm (Fin (Nat.card (G ⧸ N))) :=
  let e : G ⧸ N ≃ Fin (Nat.card (G ⧸ N)) := Finite.equivFin _
  { toFun := fun g => e.permCongr (MulAction.toPermHom G (G ⧸ N) g)
    map_one' := by ext x; simp
    map_mul' := by intro a b; ext x; simp [Equiv.permCongr_apply, mul_smul] }

theorem permRep_ker (G : Type) [Group G] (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (g : G) (hg : permRep G N g = 1) : g ∈ N := by
  have h1 := congrArg
    (fun σ : Equiv.Perm (Fin (Nat.card (G ⧸ N))) => σ (Finite.equivFin (G ⧸ N) (1 : G ⧸ N))) hg
  simp only [permRep, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    Equiv.Perm.coe_one, id_eq] at h1
  have h2 : g • (1 : G ⧸ N) = (1 : G ⧸ N) := (Finite.equivFin _).injective h1
  rw [← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
    QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at h2
  exact h2

end OMA.P_mo_418065

open OMA.S_mo_418065 OMA.P_mo_418065 in
theorem OMA.solution : type_of% @OMA.S_mo_418065.main := by
  intro G _ _ _
  refine ⟨?_, ?_, fun n => ⟨?_, ?_⟩, ?_⟩
  · unfold actionKernel
    haveI : IsEmpty ((k : Fin 0) × (G →* Equiv.Perm (Fin k.val))) :=
      ⟨fun a => a.1.elim0⟩
    exact iInf_of_empty _
  · intro n m hnm
    unfold actionKernel
    refine le_iInf fun a => iInf_le_of_le ⟨Fin.castLE hnm a.1, a.2⟩ le_rfl
  · unfold actionKernel
    exact Subgroup.normal_iInf_normal fun a => a.2.normal_ker
  · unfold actionKernel
    haveI : ∀ k : Fin n, Finite (G →* Equiv.Perm (Fin k.val)) := fun k => finite_hom G _
    exact Subgroup.finiteIndex_iInf fun a => inferInstance
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hne
    obtain ⟨H, hH⟩ := Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp
      ‹Group.ResiduallyFinite G› g hne
    haveI : H.toSubgroup.Normal := H.isNormal'
    haveI : H.toSubgroup.FiniteIndex := H.isFiniteIndex'
    haveI : Finite (G ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    set k := Nat.card (G ⧸ H.toSubgroup)
    have hmem := Subgroup.mem_iInf.mp hg (k + 1)
    unfold actionKernel at hmem
    have := Subgroup.mem_iInf.mp hmem ⟨⟨k, Nat.lt_succ_self k⟩, permRep G H.toSubgroup⟩
    rw [MonoidHom.mem_ker] at this
    exact hH (permRep_ker G H.toSubgroup g this)
