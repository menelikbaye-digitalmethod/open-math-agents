import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Group

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H1`:
Every finite solvable group `G` admits a normal nilpotent subgroup `F` containing its own
centralizer (`C_G(F) ≤ F`).

Choose a maximal normal nilpotent subgroup `F` of `G`. If `C_G(F) ≤ F` failed, the image
of `C_G(F)` in the solvable quotient `G ⧸ F` would be a nontrivial normal subgroup and hence
contain a nontrivial abelian minimal normal subgroup `M` of `G ⧸ F`. Pulling `M` back inside
`C_G(F)` produces a normal subgroup `B ≤ C_G(F)` not contained in `F` whose commutator lies in
`F ∩ B ≤ Z(B)`, making `B` nilpotent of class at most two. Since `B` centralizes `F`,
multiplication `F × B →* ↥(F ⊔ B)` is a surjective homomorphism, so `F ⊔ B` is a strictly
larger normal nilpotent subgroup of `G`, contradicting maximality of `F`.
-/

namespace OMA.FittingFaithful

lemma centralizer_normal_of_normal {G : Type*} [Group G] (F : Subgroup G) [hF : F.Normal] :
    (Subgroup.centralizer (F : Set G)).Normal := by
  refine ⟨fun c hc g x hx => ?_⟩
  have hx' : g⁻¹ * x * g ∈ F := by
    simpa [mul_assoc] using hF.conj_mem x hx g⁻¹
  have hc' := hc (g⁻¹ * x * g) hx'
  calc x * (g * c * g⁻¹)
      = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [← hc']
    _ = (g * c * g⁻¹) * x := by group

lemma map_normal_of_surjective {G Q : Type*} [Group G] [Group Q]
    {π : G →* Q} (hsurj : Function.Surjective π) (H : Subgroup G) [hH : H.Normal] :
    (H.map π).Normal := by
  refine ⟨fun y hy q => ?_⟩
  obtain ⟨h, hh, rfl⟩ := hy
  obtain ⟨g, rfl⟩ := hsurj q
  refine ⟨g * h * g⁻¹, hH.conj_mem h hh g, ?_⟩
  simp [map_mul, map_inv]

lemma nilpotent_bot (G : Type*) [Group G] : Group.IsNilpotent (⊥ : Subgroup G) := by
  letI : CommGroup (⊥ : Subgroup G) :=
    { (inferInstance : Group (⊥ : Subgroup G)) with
      mul_comm := fun _ _ => Subsingleton.elim _ _ }
  infer_instance

lemma exists_abelian_minimal_normal_le {Q : Type*} [Group Q] [Finite Q] [Group.IsSolvable Q]
    (K : Subgroup Q) [hK : K.Normal] (hne : K ≠ ⊥) :
    ∃ M : Subgroup Q, M.Normal ∧ M ≠ ⊥ ∧ M ≤ K ∧ IsMulCommutative M := by
  classical
  let _ : Finite (Subgroup Q) :=
    Finite.of_injective (fun A : Subgroup Q => (A : Set Q)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup Q → Subgroup Q → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let S := {M : Subgroup Q | M.Normal ∧ M ≠ ⊥ ∧ M ≤ K}
  obtain ⟨M, ⟨hMn, hMne, hMK⟩, hmin⟩ := wf.has_min S ⟨K, hK, hne, le_rfl⟩
  letI : M.Normal := hMn
  have hlt : ⁅M, M⁆ < M := Group.IsSolvable.commutator_lt_of_ne_bot hMne
  have hcomm_eq : ⁅M, M⁆ = ⊥ := by
    by_contra hcb
    exact hmin ⁅M, M⁆ ⟨inferInstance, hcb, hlt.le.trans hMK⟩ hlt
  exact ⟨M, hMn, hMne, hMK, Subgroup.commutator_self_eq_bot_iff.mp hcomm_eq⟩

lemma nilpotent_of_centralizer_pullback {G : Type*} [Group G]
    (F : Subgroup G) [F.Normal]
    (M : Subgroup (G ⧸ F)) [hMcomm : IsMulCommutative M] :
    Group.IsNilpotent ↥(Subgroup.centralizer (F : Set G) ⊓ M.comap (QuotientGroup.mk' F)) := by
  set C := Subgroup.centralizer (F : Set G)
  set B := C ⊓ M.comap (QuotientGroup.mk' F)
  apply Group.of_quotient_center_nilpotent
  let QZ := B ⧸ Subgroup.center B
  have hcomm : ∀ u v : QZ, u * v = v * u := by
    intro u v
    refine QuotientGroup.induction_on u (fun x => QuotientGroup.induction_on v (fun y => ?_))
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    rw [QuotientGroup.eq]
    let z : B := (x * y)⁻¹ * (y * x)
    change z ∈ Subgroup.center B
    have hzF : (z : G) ∈ F := by
      have hxM : QuotientGroup.mk' F x.1 ∈ M := x.2.2
      have hyM : QuotientGroup.mk' F y.1 ∈ M := y.2.2
      have hxy : (⟨QuotientGroup.mk' F x.1, hxM⟩ : M) * ⟨QuotientGroup.mk' F y.1, hyM⟩ =
          ⟨QuotientGroup.mk' F y.1, hyM⟩ * ⟨QuotientGroup.mk' F x.1, hxM⟩ :=
        hMcomm.is_comm.comm _ _
      have hq : QuotientGroup.mk' F x.1 * QuotientGroup.mk' F y.1 =
          QuotientGroup.mk' F y.1 * QuotientGroup.mk' F x.1 := congrArg Subtype.val hxy
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' F ((x.1 * y.1)⁻¹ * (y.1 * x.1)) = 1
      simp only [map_mul, map_inv, hq, inv_mul_cancel]
    rw [Subgroup.mem_center_iff]
    intro b
    apply Subtype.ext
    exact (b.2.1 z.1 hzF).symm
  letI : CommGroup QZ := { (inferInstance : Group QZ) with mul_comm := hcomm }
  infer_instance

lemma nilpotent_sup_of_centralizes {G : Type*} [Group G]
    (F B : Subgroup G) [Group.IsNilpotent F] [Group.IsNilpotent B]
    (hcent : B ≤ Subgroup.centralizer (F : Set G)) :
    Group.IsNilpotent ↥(F ⊔ B) := by
  let φ : F × B →* ↥(F ⊔ B) :=
    { toFun := fun p => ⟨p.1.1 * p.2.1, mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun p q => by
        ext
        have hc : q.1.1 * p.2.1 = p.2.1 * q.1.1 := hcent p.2.2 q.1.1 q.1.2
        change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
        calc (p.1.1 * q.1.1) * (p.2.1 * q.2.1)
            = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hc]
          _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by group }
  let ψ : F × B →* G := (F ⊔ B).subtype.comp φ
  have hle : F ⊔ B ≤ ψ.range := by
    refine sup_le ?_ ?_
    · intro f hf
      exact ⟨(⟨f, hf⟩, 1), by simp [ψ, φ]⟩
    · intro b hb
      exact ⟨(1, ⟨b, hb⟩), by simp [ψ, φ]⟩
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨p, hp⟩ := hle y.2
    exact ⟨p, Subtype.ext hp⟩
  exact Group.nilpotent_of_surjective φ hsurj

theorem exists_self_centralizing_normal_nilpotent (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] :
    ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧ Subgroup.centralizer (F : Set G) ≤ F := by
  classical
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun A : Subgroup G => (A : Set G)) SetLike.coe_injective
  have wf : WellFounded ((· > ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let S := {F : Subgroup G | F.Normal ∧ Group.IsNilpotent F}
  obtain ⟨F, ⟨hFn, hFnil⟩, hmax⟩ := wf.has_min S ⟨⊥, inferInstance, nilpotent_bot G⟩
  letI : F.Normal := hFn
  letI : Group.IsNilpotent F := hFnil
  refine ⟨F, hFn, hFnil, ?_⟩
  by_contra hnotle
  let C := Subgroup.centralizer (F : Set G)
  letI : C.Normal := centralizer_normal_of_normal F
  let π := QuotientGroup.mk' F
  let K := C.map π
  letI : K.Normal := map_normal_of_surjective (QuotientGroup.mk'_surjective F) C
  have hKne : K ≠ ⊥ := by
    intro hKb
    apply hnotle
    intro c hc
    have hmem : π c ∈ K := ⟨c, hc, rfl⟩
    rw [hKb, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff c).mp hmem
  obtain ⟨M, hMn, hMne, hMK, hMcomm⟩ := exists_abelian_minimal_normal_le K hKne
  letI : M.Normal := hMn
  letI : IsMulCommutative M := hMcomm
  let B := C ⊓ M.comap π
  have hMcomap : (M.comap π).Normal :=
    ⟨fun x hx g => by
      change π (g * x * g⁻¹) ∈ M
      simpa [map_mul, map_inv] using hMn.conj_mem (π x) hx (π g)⟩
  let _ : (M.comap π).Normal := hMcomap
  let _ : B.Normal := inferInstance
  letI : Group.IsNilpotent B := nilpotent_of_centralizer_pullback F M
  have hBnotle : ¬ (B ≤ F) := by
    intro hBF
    apply hMne
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨c, hc, rfl⟩ := hMK hy
    have hcB : c ∈ B := ⟨hc, hy⟩
    have hcF : c ∈ F := hBF hcB
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff c).mpr hcF
  let FB := F ⊔ B
  letI : FB.Normal := Subgroup.sup_normal F B
  have hFBnil : Group.IsNilpotent FB := nilpotent_sup_of_centralizes F B inf_le_left
  have hlt : F < FB := lt_of_le_of_ne le_sup_left (fun heq => hBnotle (le_sup_right.trans heq.symm.le))
  exact hmax FB ⟨inferInstance, hFBnil⟩ hlt

end OMA.FittingFaithful

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro G hsol
  letI : Group.IsSolvable G := hsol
  exact OMA.FittingFaithful.exists_self_centralizing_normal_nilpotent G
