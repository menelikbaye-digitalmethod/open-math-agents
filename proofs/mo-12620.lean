import OMAStatements.S_mo_12620
import Mathlib
namespace OMA.Sol
theorem homle {G : Type*} (g h : SimpleGraph G) (f : g →g h) (a b : G) :
    h.edist (f a) (f b) ≤ g.edist a b := by
  by_cases ht : g.edist a b = ⊤
  · rw [ht]; exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top ht
    calc h.edist (f a) (f b) ≤ ((p.map f).length : ℕ∞) := SimpleGraph.edist_le _
      _ = g.edist a b := by rw [SimpleGraph.Walk.length_map]; exact hp

def hom {G : Type*} [Group G] (S : Set G) (ψ : G ≃* G) (h : ∀ g, ψ g ∈ S ↔ g ∈ S) :
    SimpleGraph.mulCayley S →g SimpleGraph.mulCayley S where
  toFun := ψ
  map_rel' := by
    intro a b hab
    rw [SimpleGraph.mulCayley_adj] at hab ⊢
    obtain ⟨hne, h2⟩ := hab
    refine ⟨fun e => hne (ψ.injective e), ?_⟩
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, h, h]
    exact h2

theorem pres {G : Type*} [Group G] (S : Set G) (ψ : G ≃* G) (h : ∀ g, ψ g ∈ S ↔ g ∈ S)
    (a b : G) :
    (SimpleGraph.mulCayley S).edist (ψ a) (ψ b) = (SimpleGraph.mulCayley S).edist a b := by
  apply le_antisymm (homle _ _ (hom S ψ h) a b)
  have h' : ∀ g, ψ.symm g ∈ S ↔ g ∈ S := fun g => by
    rw [← h (ψ.symm g)]; simp
  have := homle _ _ (hom S ψ.symm h') (ψ a) (ψ b)
  simpa [hom] using this
end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_12620.main := by
  intro G _ S hS hcl n hn
  have key : ∀ φ : {φ : G ≃* G // ∀ g, φ g ∈ S ↔ g ∈ S}, ∀ x : OMA.S_mo_12620.CayleyBall S n,
      (SimpleGraph.mulCayley S).edist 1 (φ.val x.val) ≤ n := by
    intro φ x
    have := OMA.Sol.pres S φ.val φ.property 1 x.val
    rw [map_one] at this
    rw [this]; exact x.property
  have symm' : ∀ φ : {φ : G ≃* G // ∀ g, φ g ∈ S ↔ g ∈ S}, ∀ g, φ.val.symm g ∈ S ↔ g ∈ S :=
    fun φ g => by rw [← φ.property (φ.val.symm g)]; simp
  let F : {φ : G ≃* G // ∀ g, φ g ∈ S ↔ g ∈ S} → Equiv.Perm (OMA.S_mo_12620.CayleyBall S n) :=
    fun φ => 
    { toFun := fun x => ⟨φ.val x.val, key φ x⟩
      invFun := fun x => ⟨φ.val.symm x.val, key ⟨φ.val.symm, symm' φ⟩ x⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  refine ⟨⟨F, ?_⟩, fun φ => ⟨fun x => rfl, fun x y => ?_⟩⟩
  · intro φ ψ hF
    apply Subtype.ext
    have hS : ∀ s ∈ S, φ.val s = ψ.val s := by
      intro s hs
      by_cases s1 : s = 1
      · rw [s1, map_one, map_one]
      have hadj : (SimpleGraph.mulCayley S).Adj 1 s := by
        rw [SimpleGraph.mulCayley_adj]
        exact ⟨fun e => s1 e.symm, Or.inl (by simpa using hs)⟩
      have hb : (SimpleGraph.mulCayley S).edist 1 s ≤ n := by
        have h1 : (SimpleGraph.mulCayley S).edist 1 s ≤ 1 := by
          have := SimpleGraph.edist_le hadj.toWalk
          simpa using this
        exact le_trans h1 (by exact_mod_cast hn)
      have := congrArg (fun p => (p ⟨s, hb⟩).val) hF
      exact this
    have h2 : Set.EqOn (φ.val : G →* G) (ψ.val : G →* G) (Subgroup.closure S : Set G) :=
      MonoidHom.eqOn_closure (fun s hs => hS s hs)
    rw [hcl] at h2
    ext g
    exact h2 (Subgroup.mem_top g)
  · exact OMA.Sol.pres S φ.val φ.property x.val y.val
