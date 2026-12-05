import Mathlib

/-!
# OEIS A341941: alternating counts of unlabeled even graphs

Graph, action, and counting definitions adapted from Sarvesh Kapre's statement draft
in https://github.com/lefttosolve2/open-math-agents/pull/46384 at commit
6d1cc7a56a88c7b77b879d727f059b335da75ce5.

Peter Luschny's conjecture. Sources: https://oeis.org/A341941 and
https://oeis.org/A263626.

Graphs are binary functions on unordered distinct pairs of vertices.
A cut toggles precisely those pairs whose endpoint labels differ. The
switching group acts by relabeling vertices and toggling a cut. A switching
class is self-complementary when it contains the complement of a representative.

A graph has even degree at each vertex exactly when its dot product with
every cut vanishes. For a singleton vertex label the dot product is that
vertex's degree modulo two, and all vertex labelings are sums of singleton
labelings. Taking permutation orbits then counts the unlabeled graphs.
-/

namespace OMA.S_oeis_a341941

open scoped Classical Sym2
open MulAction

abbrev GraphVector (E : Type*) := E → ZMod 2

section DotProduct
variable {E : Type*} [Fintype E]

def dot (h x : GraphVector E) : ZMod 2 := ∑ i, h i * x i

end DotProduct

variable {α : Type*}

abbrev Edge (α : Type*) := {e : Sym2 α // ¬ e.IsDiag}
abbrev Labels (α : Type*) := α → ZMod 2

def edgePerm (p : Equiv.Perm α) : Equiv.Perm (Edge α) where
  toFun e := ⟨e.1.map p, fun h => e.2 ((Sym2.isDiag_map p.injective).mp h)⟩
  invFun e := ⟨e.1.map p.symm, fun h => e.2 ((Sym2.isDiag_map p.symm.injective).mp h)⟩
  left_inv e := by
    apply Subtype.ext
    change Sym2.map p.symm (Sym2.map p e.1) = e.1
    rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id]
    rfl
  right_inv e := by
    apply Subtype.ext
    change Sym2.map p (Sym2.map p.symm e.1) = e.1
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id]
    rfl

def relabel (p : Equiv.Perm α) : GraphVector (Edge α) ≃+ GraphVector (Edge α) where
  toFun x e := x (edgePerm p.symm e)
  invFun x e := x (edgePerm p e)
  left_inv x := by
    funext e
    change x ((edgePerm p).symm (edgePerm p e)) = x e
    rw [Equiv.symm_apply_apply]
  right_inv x := by
    funext e
    change x (edgePerm p ((edgePerm p).symm e)) = x e
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl

def relabelVertices (p : Equiv.Perm α) : MulAut (Multiplicative (Labels α)) where
  toFun t := Multiplicative.ofAdd (fun i => t.toAdd (p.symm i))
  invFun t := Multiplicative.ofAdd (fun i => t.toAdd (p i))
  left_inv t := by
    change Multiplicative.ofAdd (fun i => t.toAdd (p.symm (p i))) = t
    simp
  right_inv t := by
    change Multiplicative.ofAdd (fun i => t.toAdd (p (p.symm i))) = t
    simp
  map_mul' _ _ := rfl

def vertexPermHom : Equiv.Perm α →* MulAut (Multiplicative (Labels α)) where
  toFun := relabelVertices
  map_one' := rfl
  map_mul' _ _ := rfl

private def endpointSum (t : Labels α) : Sym2 α → ZMod 2 :=
  Sym2.lift ⟨fun a b => t a + t b, fun _ _ => add_comm _ _⟩

def cut : Labels α →+ GraphVector (Edge α) where
  toFun t e := endpointSum t e.1
  map_zero' := by
    funext e
    change endpointSum 0 e.1 = 0
    induction e.1 using Sym2.inductionOn with
    | _ a b => rfl
  map_add' t s := by
    funext e
    change endpointSum (t+s) e.1 = endpointSum t e.1 + endpointSum s e.1
    induction e.1 using Sym2.inductionOn with
    | _ a b =>
      change (t a + s a) + (t b + s b) = (t a + t b) + (s a + s b)
      abel

variable [Fintype α] [DecidableEq α]

abbrev Graph (α : Type*) := GraphVector (Edge α)
abbrev SwitchGroup (α : Type*) :=
  SemidirectProduct (Multiplicative (Labels α)) (Equiv.Perm α) vertexPermHom

noncomputable instance : Fintype (SwitchGroup α) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

instance : MulAction (SwitchGroup α) (Graph α) where
  smul g x := relabel g.right x + cut g.left.toAdd
  one_smul x := by
    change relabel 1 x + cut 0 = x
    rw [map_zero, add_zero]
    funext e
    apply congrArg x
    apply Subtype.ext
    change Sym2.map id e.1 = e.1
    simp
  mul_smul g h x := by
    change relabel (g.right * h.right) x +
        cut (g.left.toAdd + (vertexPermHom g.right h.left).toAdd) =
      relabel g.right (relabel h.right x + cut h.left.toAdd) + cut g.left.toAdd
    have hmul : relabel (g.right * h.right) x = relabel g.right (relabel h.right x) := by
      funext e
      apply congrArg x
      apply Subtype.ext
      change Sym2.map (h.right.symm ∘ g.right.symm) e.1 =
        Sym2.map h.right.symm (Sym2.map g.right.symm e.1)
      rw [Sym2.map_map]
    have hcut : relabel g.right (cut h.left.toAdd) =
        cut ((relabelVertices g.right h.left).toAdd) := by
      funext e
      change endpointSum h.left.toAdd (e.1.map g.right.symm) =
        endpointSum (fun i => h.left.toAdd (g.right.symm i)) e.1
      induction e.1 using Sym2.inductionOn with
      | _ a b => rfl
    rw [hmul, map_add, map_add, hcut]
    abel

def allEdges : Graph α := fun _ => 1

def complement (x : Graph α) : Graph α := x + allEdges

abbrev EvenGraph (α : Type*) [Fintype α] [DecidableEq α] :=
  {x : Graph α // ∀ t, dot x (cut t) = 0}

instance : MulAction (Equiv.Perm α) (EvenGraph α) where
  smul p x := ⟨relabel p x.1, fun t => by
    refine Eq.trans ?_ (x.2 (fun i => t (p i)))
    unfold dot
    apply Fintype.sum_equiv (edgePerm p.symm)
    intro e
    change x.1 (edgePerm p.symm e) * _ = x.1 (edgePerm p.symm e) * _
    congr 1
    change endpointSum t e.1 = endpointSum (fun i => t (p i)) (e.1.map p.symm)
    induction e.1 using Sym2.inductionOn with
    | _ a b =>
      change t a + t b = t (p (p.symm a)) + t (p (p.symm b))
      simp⟩
  one_smul x := by
    apply Subtype.ext
    funext e
    apply congrArg x.1
    apply Subtype.ext
    change Sym2.map id e.1 = e.1
    simp
  mul_smul p q x := by
    apply Subtype.ext
    funext e
    apply congrArg x.1
    apply Subtype.ext
    change Sym2.map (q.symm ∘ p.symm) e.1 = Sym2.map q.symm (Sym2.map p.symm e.1)
    rw [Sym2.map_map]

abbrev SwitchingClasses (α : Type*) [Fintype α] [DecidableEq α] :=
  orbitRel.Quotient (SwitchGroup α) (Graph α)

abbrev EvenClasses (α : Type*) [Fintype α] [DecidableEq α] :=
  orbitRel.Quotient (Equiv.Perm α) (EvenGraph α)

noncomputable instance : Fintype (SwitchingClasses α) := Fintype.ofFinite _
noncomputable instance : Fintype (EvenClasses α) := Fintype.ofFinite _

abbrev orbitClass {G X : Type*} [Group G] [MulAction G X] (x : X) :
    orbitRel.Quotient G X := @Quotient.mk'' X (orbitRel G X) x

def SelfComplementary (q : SwitchingClasses α) : Prop :=
  orbitClass (G := SwitchGroup α) (complement q.out) = q

noncomputable def numberSelfComplementary (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  Fintype.card {q : SwitchingClasses α // SelfComplementary q}

def edgeCount (x : Graph α) : ℕ := (Finset.univ.filter (fun e => x e ≠ 0)).card

noncomputable def rowEntry (n k : ℕ) : ℕ :=
  Fintype.card {q : EvenClasses (Fin n) // edgeCount q.out.1 = k}

def Conjecture : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n.choose 2 + 1), (-1 : ℤ)^k * (rowEntry n k : ℤ)) =
    (numberSelfComplementary (Fin n) : ℤ)

theorem main : Conjecture := by
  sorry

end OMA.S_oeis_a341941
