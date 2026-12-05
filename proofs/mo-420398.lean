import OMAStatements.S_mo_420398
import Mathlib
open Subgroup
private lemma move {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G} (P : Sylow p G) (hp : P.toSubgroup ≤ H) (K : Subgroup G) (hk : IsPGroup p K) (le : K ≤ H) : ∃ a ∈ H, ∀ x ∈ K, a*x*a⁻¹ ∈ P.toSubgroup := by
 let Q := P.subtype hp
 have hi : IsPGroup p (K.subgroupOf H) := hk.of_equiv (Subgroup.subgroupOfEquivOfLe le).symm
 obtain ⟨T,hT⟩ := hi.exists_le_sylow
 obtain ⟨a,ha⟩ := MulAction.exists_smul_eq H T Q
 refine ⟨a,a.property,?_⟩
 intro x hx
 have hx' : (⟨x,le hx⟩ : H) ∈ T := hT hx
 have hh : a * (⟨x,le hx⟩ : H) * a⁻¹ ∈ a • T := by
   rw [Sylow.smul_def]
   exact ⟨_,hx',rfl⟩
 rwa [ha] at hh

theorem OMA.solution : type_of% @OMA.S_mo_420398.main := by
 intro G _ _ p _ H P hp
 constructor
 · intro F S hS g hg
   let K := Subgroup.closure S
   have hK : K ≤ P.toSubgroup := (Subgroup.closure_le _).mpr hS
   have hmap : K ≤ H.comap (MulAut.conj g).toMonoidHom := (Subgroup.closure_le _).mpr (fun x hx => hp (hg x hx))
   obtain ⟨h,hh,hc⟩ := F K (P.isPGroup'.to_le hK) (hK.trans hp) g (fun _ hx => hmap hx)
   refine ⟨h,hh,fun x hx => ?_⟩
   have e := Subgroup.mem_centralizer_iff.mp hc x (Subgroup.subset_closure hx)
   calc
     g*x*g⁻¹ = h*((h⁻¹*g)*x)*(g⁻¹) := by group
     _ = h*(x*(h⁻¹*g))*g⁻¹ := by rw [← e]
     _ = h*x*h⁻¹ := by group
 · intro F K hk le g hg
   let L := K.map (MulAut.conj g).toMonoidHom
   have hl : L ≤ H := by rintro _ ⟨x,hx,rfl⟩; exact hg x hx
   obtain ⟨a,ha,ha'⟩ := move P hp K hk le
   obtain ⟨b,hb,hb'⟩ := move P hp L (hk.map _) hl
   let S := (fun x : G => a*x*a⁻¹) '' (K : Set G)
   have hs : S ⊆ (P.toSubgroup : Set G) := by rintro _ ⟨x,hx,rfl⟩; exact ha' x hx
   have ht : ∀ y ∈ S, (b*g*a⁻¹)*y*(b*g*a⁻¹)⁻¹ ∈ P.toSubgroup := by
     rintro _ ⟨x,hx,rfl⟩
     convert hb' (g*x*g⁻¹) ⟨x,hx,rfl⟩ using 1 <;> group
   obtain ⟨h,hh,e⟩ := F S hs _ ht
   refine ⟨b⁻¹*h*a,H.mul_mem (H.mul_mem (H.inv_mem hb) hh) ha,Subgroup.mem_centralizer_iff.mpr ?_⟩
   intro x hx
   have he := e _ ⟨x,hx,rfl⟩
   calc
     x * ((b⁻¹*h*a)⁻¹*g) = a⁻¹*h⁻¹*(h*(a*x*a⁻¹)*h⁻¹)*b*g := by group
     _ = a⁻¹*h⁻¹*((b*g*a⁻¹)*(a*x*a⁻¹)*(b*g*a⁻¹)⁻¹)*b*g := by rw [he]
     _ = ((b⁻¹*h*a)⁻¹*g) * x := by group
