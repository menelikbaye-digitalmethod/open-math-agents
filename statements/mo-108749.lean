import Mathlib
/-! # Generalized Skorokhod spaces
https://mathoverflow.net/questions/108749
-/
namespace OMA.S_mo_108749
open Set Filter Topology
structure Path (T X : Type*) [TopologicalSpace T] [PartialOrder T] [TopologicalSpace X] where
  val : T → X
  right : ∀ t, ContinuousWithinAt val (Ici t) t
  leftLim : ∀ t, (𝓝[<] t).NeBot → ∃ x, Tendsto val (𝓝[<] t) (𝓝 x)

def tube {T X : Type*} [TopologicalSpace T] [PartialOrder T] [TopologicalSpace X] (U : Set (T × T)) (V : Set (X × X)) (f g : Path T X) : Prop :=
  ∃ h : T ≃ₜ T, (∀ a b, h a ≤ h b ↔ a ≤ b) ∧ ∀ t, (t,h t) ∈ U ∧ (f.val t,g.val (h t)) ∈ V

def wiggle (T X : Type*) [TopologicalSpace T] [PartialOrder T] [TopologicalSpace X] : TopologicalSpace (Path T X) where
  IsOpen S := ∀ f ∈ S, ∃ U : Set (T × T), ∃ V : Set (X × X), IsOpen U ∧ IsOpen V ∧ (∀ t, (t,t) ∈ U) ∧ (∀ x, (x,x) ∈ V) ∧ ∀ g, tube U V f g → g ∈ S
  isOpen_univ := by intro f _; exact ⟨univ,univ,isOpen_univ,isOpen_univ,fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  isOpen_inter := by
    rintro A B hA hB f ⟨ha,hb⟩
    obtain ⟨U,V,u,v,i,j,H⟩ := hA f ha
    obtain ⟨W,Z,w,z,k,l,K⟩ := hB f hb
    refine ⟨U ∩ W,V ∩ Z,u.inter w,v.inter z,fun t => ⟨i t,k t⟩,fun x => ⟨j x,l x⟩,?_⟩
    rintro g ⟨h,m,q⟩
    exact ⟨H g ⟨h,m,fun t => ⟨(q t).1.1,(q t).2.1⟩⟩,K g ⟨h,m,fun t => ⟨(q t).1.2,(q t).2.2⟩⟩⟩
  isOpen_sUnion := by
    rintro F H f ⟨A,a,b⟩
    obtain ⟨U,V,u,v,i,j,K⟩ := H A a f b
    exact ⟨U,V,u,v,i,j,fun g q => ⟨A,a,K g q⟩⟩

theorem main : ∀ (T X : Type*) [MetricSpace T] [LinearOrder T] [OrderTopology T] [CompactSpace T] [MetricSpace X] (S : Set (Path T X)), (wiggle T X).IsOpen S ↔ ∀ f ∈ S, ∃ ε : ℝ, 0 < ε ∧ ∀ g, tube {p | dist p.1 p.2 < ε} {p | dist p.1 p.2 < ε} f g → g ∈ S := by sorry
end OMA.S_mo_108749
