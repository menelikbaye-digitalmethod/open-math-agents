import Mathlib

/-! # Uniqueness of the JSJ deformation space
Source: https://mathoverflow.net/questions/405025

A deformation space is represented by the collection of subgroups fixing a
point. Domination is represented by an equivariant map on vertices. -/
namespace OMA.S_mo_405025
universe u
variable (G : Type u) [Group G]

structure GTree where
  V : Type u
  nonempty : Nonempty V
  graph : SimpleGraph V
  tree : graph.IsTree
  action : MulAction G V
  preserves : ∀ (g : G) (v w : V), graph.Adj v w → graph.Adj (action.smul g v) (action.smul g w)
  noInversion : ∀ (g : G) (v w : V), graph.Adj v w → action.smul g v = w → action.smul g w = v → v = w

def Elliptic (T : GTree G) (H : Subgroup G) : Prop :=
  letI := T.action
  ∃ v : T.V, ∀ h : H, (h : G) • v = v

def EdgeGroup (T : GTree G) (v w : T.V) : Subgroup G :=
  letI := T.action
  MulAction.stabilizer G v ⊓ MulAction.stabilizer G w

def Over (A : Set (Subgroup G)) (T : GTree G) : Prop :=
  ∀ v w, T.graph.Adj v w → EdgeGroup G T v w ∈ A

def UniversallyElliptic (A : Set (Subgroup G)) (T : GTree G) : Prop :=
  ∀ (S : GTree G), Over G A S → ∀ v w, T.graph.Adj v w →
    Elliptic G S (EdgeGroup G T v w)

def Dominates (T S : GTree G) : Prop :=
  letI := T.action
  letI := S.action
  ∃ f : T.V → S.V, ∀ (g : G) (v : T.V), f (g • v) = g • f v

def IsJSJ (A : Set (Subgroup G)) (T : GTree G) : Prop :=
  Over G A T ∧ UniversallyElliptic G A T ∧
    ∀ S : GTree G, Over G A S → UniversallyElliptic G A S → Dominates G T S

/-- Any two JSJ trees belong to the same deformation space. -/
theorem main : ∀ (A : Set (Subgroup G)) (T S : GTree G),
    IsJSJ G A T → IsJSJ G A S →
    {H : Subgroup G | Elliptic G T H} = {H : Subgroup G | Elliptic G S H} := by
  sorry
end OMA.S_mo_405025
