import OMAStatements.S_mo_144853
import Mathlib
namespace OMA.P144853

def V : Fin 7 → Fin 3 → Fin 5 :=
  ![![0,0,1], ![0,2,1], ![0,1,2], ![0,3,1], ![0,1,3], ![0,1,4], ![1,0,4]]

def Ed : Fin 7 → Fin 3 → Fin 11 :=
  ![![0,1,2], ![5,6,1], ![3,6,5], ![7,8,3], ![4,8,7], ![2,10,9], ![4,9,10]]

def OT : Fin 7 → Fin 3 → Fin 7 :=
  ![![0,1,5], ![2,2,0], ![3,1,1], ![4,4,2], ![6,3,3], ![0,6,6], ![4,5,5]]

def OI : Fin 7 → Fin 3 → Fin 3 :=
  ![![0,2,0], ![2,1,1], ![2,1,0], ![2,1,0], ![0,1,0], ![2,2,1], ![0,2,1]]

def Op (d : Fin 7 × Fin 3) : Fin 7 × Fin 3 := (OT d.1 d.2, OI d.1 d.2)

def NC (d : Fin 7 × Fin 3) : Fin 7 × Fin 3 := ((Op d).1, (Op d).2 + 1)

theorem link : ∀ x : Fin 5, (∃ d : Fin 7 × Fin 3, V d.1 d.2 = x) ∧
    ∀ d₁ d₂ : Fin 7 × Fin 3, V d₁.1 d₁.2 = x → V d₂.1 d₂.2 = x →
      ∃ k ∈ Finset.range 9, NC^[k] d₁ = d₂ := by
  decide

theorem adj0 : ∀ u : Fin 5, u ≠ 0 →
    (∃ t i, V t i = u ∧ V t (i + 1) = 0) ∧ (∃ t i, V t i = 0 ∧ V t (i + 1) = u) := by
  decide

def Tr : OMA.S_mo_144853.DiskTriangulation 4 where
  numEdges := 11
  numFaces := 7
  eb := 0
  vert := V
  edge := Ed
  bdry_dart := (0, 0)
  opp := Op
  bdry_unique := by decide
  bdry_loop := by decide
  no_interior_loops := by decide
  opp_bdry := by decide
  opp_ne_self := by decide
  opp_invol := by decide
  opp_edge := by decide
  opp_orient := by decide
  edge_unique := by decide
  edge_surj := by decide
  no_interior_multiedge := by decide
  vertex_link_single := by
    intro x
    refine ⟨(link x).1, fun d₁ d₂ h₁ h₂ => ?_⟩
    obtain ⟨k, -, hk⟩ := (link x).2 d₁ d₂ h₁ h₂
    exact ⟨k, hk⟩
  connected := by
    have key : ∀ u : Fin 5,
        Relation.ReflTransGen (fun a b => ∃ t i, V t i = a ∧ V t (i + 1) = b) u 0 ∧
        Relation.ReflTransGen (fun a b => ∃ t i, V t i = a ∧ V t (i + 1) = b) 0 u := by
      intro u
      by_cases hu : u = 0
      · subst hu; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · exact ⟨Relation.ReflTransGen.single ((adj0 u hu).1),
          Relation.ReflTransGen.single ((adj0 u hu).2)⟩
    intro u v
    exact (key u).1.trans (key v).2
  euler_disk := by norm_num

theorem nbrs : ∀ y : Fin 5, 2 ≤ y.val → ∀ z : Fin 5, Tr.Adj y z → z = 0 ∨ z = 1 := by
  intro y hy z ⟨t, i, h1, h2⟩
  revert h1 h2
  revert t i y z
  decide

end OMA.P144853

open OMA.P144853 in
theorem OMA.solution : type_of% @OMA.S_mo_144853.main := by
  intro h
  obtain ⟨f, hf⟩ := h 4 Tr
  have key : ∀ y : Fin 5, 2 ≤ y.val → f (f.symm y + 1) = 0 ∨ f (f.symm y + 1) = 1 := by
    intro y hy
    have := hf (f.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact nbrs y hy _ this
  have inj : ∀ a b : Fin 5, f (f.symm a + 1) = f (f.symm b + 1) → a = b := by
    intro a b hab
    have := add_right_cancel (f.injective hab)
    simpa using congrArg f this
  rcases key 2 (by decide) with h2 | h2 <;> rcases key 3 (by decide) with h3 | h3 <;>
    rcases key 4 (by decide) with h4 | h4
  all_goals first
    | exact absurd (inj 2 3 (h2.trans h3.symm)) (by decide)
    | exact absurd (inj 2 4 (h2.trans h4.symm)) (by decide)
    | exact absurd (inj 3 4 (h3.trans h4.symm)) (by decide)

