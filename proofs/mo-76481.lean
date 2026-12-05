import OMAStatements.S_mo_76481

namespace GraphFamily76481

open OMA.S_mo_76481

abbrev K := ZMod 2
abbrev V (n : ℕ) := Fin n → K
abbrev Maps := V 2 →ₗ[K] V 3

lemma dist_map {E : Type} [AddCommGroup E] [Module K E] {n : ℕ}
    (e : E ≃ₗ[K] V n) (P Q : Submodule K E) :
    dS (P.map e.toLinearMap) (Q.map e.toLinearMap) =
      Module.finrank K ↥(P ⊔ Q) - Module.finrank K ↥(P ⊓ Q) := by
  unfold dS
  rw [← Submodule.map_sup, ← Submodule.map_inf _ e.injective,
    e.finrank_map_eq, e.finrank_map_eq]

def shear (B : Maps) : (V 2 × V 3) ≃ₗ[K] V 2 × V 3 :=
  (LinearEquiv.refl K (V 2)).skewProd (LinearEquiv.refl K (V 3)) B

lemma map_graph (A B : Maps) :
    A.graph.map (shear B).toLinearMap = (A + B).graph := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q.2 + B q.1 = A q.1 + B q.1
    change q.2 = A q.1 at hq
    rw [hq]
  · intro hp
    refine ⟨(p.1, A p.1), rfl, ?_⟩
    exact Prod.ext rfl (((A + B).mem_graph_iff p).mp hp).symm

def space (e : (V 2 × V 3) ≃ₗ[K] V 5) (A : Maps) : Sub 5 :=
  A.graph.map e.toLinearMap

lemma space_injective (e : (V 2 × V 3) ≃ₗ[K] V 5) : Function.Injective (space e) := by
  intro A B h
  have hg : A.graph = B.graph := Submodule.map_injective_of_injective e.injective h
  apply LinearMap.ext
  intro x
  have hx : (x, A x) ∈ A.graph := rfl
  rw [hg] at hx
  exact hx

lemma compatible_eq (e : (V 2 × V 3) ≃ₗ[K] V 5) (A B : Maps) :
    dS (space e (A + B)) (space e 0) = dS (space e A) (space e B) := by
  have hB : B + B = 0 := by
    ext x i
    exact CharTwo.add_self_eq_zero _
  have shifted (C : Maps) : space e (C + B) = space ((shear B).trans e) C := by
    unfold space
    rw [← map_graph]
    exact (Submodule.map_comp (shear B).toLinearMap e.toLinearMap C.graph).symm
  rw [← hB, shifted, shifted]
  exact (dist_map ((shear B).trans e) A.graph B.graph).trans (dist_map e A.graph B.graph).symm

end GraphFamily76481

open GraphFamily76481 OMA.S_mo_76481

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76481.main) := by
  classical
  intro h
  let e : (V 2 × V 3) ≃ₗ[K] V 5 := LinearEquiv.ofFinrankEq _ _ (by
    simp [V, Module.finrank_prod])
  let G := Set.range (space e)
  let f : Maps ≃ G := Equiv.ofInjective _ (space_injective e)
  let t : G ≃ Multiplicative Maps := f.symm
  let inst : CommGroup G := t.commGroup
  have hc : Compatible G inst := by
    intro X Y
    change dS (space e (f.symm X + f.symm Y)) (space e 0) = dS X.val Y.val
    rw [compatible_eq]
    exact congrArg₂ dS (congrArg Subtype.val (f.apply_symm_apply X))
      (congrArg Subtype.val (f.apply_symm_apply Y))
  have bound := (h 5).1 G inst hc
  have count : Nat.card Maps = 64 := by
    rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]
    norm_num [V, K, Nat.card_eq_fintype_card, ZMod.card]
  rw [← Nat.card_congr f, count] at bound
  norm_num at bound
