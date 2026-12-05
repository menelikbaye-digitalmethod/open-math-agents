import OMAReductions.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1
import Mathlib
/-! Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (CompleteCrossing). Apache-2.0. -/
section
namespace Qo
namespace Zarankiewicz
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
abbrev Plane := ℝ × ℝ
abbrev QV (m n : ℕ) := Fin m ⊕ Fin n
abbrev Xb (m n : ℕ) := Fin m × Fin n
structure ContinuousDrawing (m n : ℕ) where
 vertex : QV m n → Plane
 vertex_injective : Function.Injective vertex
 edge : ∀ e : Xb m n, Path (vertex (.inl e.1)) (vertex (.inr e.2))
 edge_injective : ∀ e, Function.Injective (edge e)
 interior_avoids_vertices : ∀ e t, t ∈ Set.Ioo (0 : unitInterval) 1 →
  ∀ v, edge e t ≠ vertex v
def edgeInterior {m n : ℕ} (D : ContinuousDrawing m n) (e : Xb m n) : Set Plane :=
 D.edge e '' Set.Ioo (0 : unitInterval) 1
def ProperCrossing (A B : Set Plane) (x : Plane) : Prop :=
 ∃ chart : OpenPartialHomeomorph Plane Plane,
  x ∈ chart.source ∧ chart x = (0,0) ∧
  chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
  chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}
def crossingPoints {m n : ℕ} (D : ContinuousDrawing m n) : Set Plane :=
 {x | ∃ e f : Xb m n, e ≠ f ∧ x ∈ edgeInterior D e ∧ x ∈ edgeInterior D f}
structure AdmissibleDrawing (m n : ℕ) extends ContinuousDrawing m n where
 crossings_finite : (crossingPoints toContinuousDrawing).Finite
 crossings_proper : ∀ e f, e ≠ f → ∀ x,
  x ∈ edgeInterior toContinuousDrawing e → x ∈ edgeInterior toContinuousDrawing f →
  ProperCrossing (edgeInterior toContinuousDrawing e) (edgeInterior toContinuousDrawing f) x
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  edgeInterior toContinuousDrawing e ∩ edgeInterior toContinuousDrawing f ∩
   edgeInterior toContinuousDrawing g = ∅
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qc
abbrev Plane := ℝ × ℝ
def Qa (x : Plane) : ℝ := x.1 ^ 2 + x.2 ^ 2
def QG (x y : Plane) : ℝ := x.1 * y.2 - x.2 * y.1
def Qk (a b : Plane) (t : ℝ) : Plane := (1 - t) • a + t • b
structure Qz (V E : Type) where
 src : E → V
 dst : E → V
 loopless : ∀ e, src e ≠ dst e
 simple : ∀ e f, ((src e = src f ∧ dst e = dst f) ∨
  (src e = dst f ∧ dst e = src f)) → e = f
abbrev CompleteEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
instance (n : ℕ) : Fintype (CompleteEdge n) := Fintype.ofFinite _
def completeGraph (n : ℕ) : Qz (Fin n) (CompleteEdge n) where
 src e := e.val.1
 dst e := e.val.2
 loopless e := ne_of_lt e.property
 simple e f h := by
  rcases h with h | h
  ·exact Subtype.ext (Prod.ext h.1 h.2)
  ·have he := e.property
   have hf := f.property
   rw [h.1, h.2] at he
   exact (lt_asymm he hf).elim
variable {V E : Type} (G : Qz V E)
namespace Qz
abbrev QbZ (v : V) := {e : E // G.src e = v ∨ G.dst e = v}
end Qz
structure ContinuousDrawing where
 vertex : V → Plane
 vertex_injective : Function.Injective vertex
 edge : ∀ e : E, Path (vertex (G.src e)) (vertex (G.dst e))
 edge_injective : ∀ e, Function.Injective (edge e)
 interior_avoids_vertices : ∀ e t, t ∈ Ioo (0 : unitInterval) 1 →
  ∀ v, edge e t ≠ vertex v
variable {G}
def edgeInterior (D : ContinuousDrawing G) (e : E) : Set Plane :=
 D.edge e '' Ioo (0 : unitInterval) 1
structure ProperCrossing (A B : Set Plane) (x : Plane) : Prop where
 chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
  x ∈ chart.source ∧ chart x = (0, 0) ∧
  chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
  chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}
def crossingPoints (D : ContinuousDrawing G) : Set Plane :=
 {x | ∃ e f : E, e ≠ f ∧ x ∈ edgeInterior D e ∧ x ∈ edgeInterior D f}
structure AdmissibleDrawing (G : Qz V E) extends ContinuousDrawing G where
 crossings_finite : (crossingPoints toContinuousDrawing).Finite
 crossings_proper : ∀ e f, e ≠ f → ∀ x,
  x ∈ edgeInterior toContinuousDrawing e → x ∈ edgeInterior toContinuousDrawing f →
   ProperCrossing (edgeInterior toContinuousDrawing e) (edgeInterior toContinuousDrawing f) x
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  edgeInterior toContinuousDrawing e ∩ edgeInterior toContinuousDrawing f ∩
   edgeInterior toContinuousDrawing g = ∅
def crossingCount (D : AdmissibleDrawing G) : ℕ := D.crossings_finite.toFinset.card
structure Qr {a b : Plane} (γ : Path a b) where
 pieces : ℕ
 positive : 0 < pieces
 knot : Fin (pieces + 1) → unitInterval
 increasing : StrictMono knot
 first : knot 0 = 0
 last : knot (Fin.last pieces) = 1
 affine : ∀ i : Fin pieces, ∀ t : unitInterval,
  knot i.castSucc ≤ t → t ≤ knot i.succ →
  γ t = Qk (γ (knot i.castSucc)) (γ (knot i.succ))
   (((t : ℝ) - knot i.castSucc) / ((knot i.succ : ℝ) - knot i.castSucc))
def Qr.vertices {a b : Plane} {γ : Path a b}
  (P : Qr γ) (i : ℕ) : Plane :=
 γ (P.knot ⟨min i P.pieces, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
structure Xh (G : Qz V E) extends AdmissibleDrawing G where
 QE : ∀ e, Qr (edge e)
 Qi7 : ∀ e f, e ≠ f →
  (G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f) →
  Disjoint (edgeInterior toContinuousDrawing e) (edgeInterior toContinuousDrawing f)
 QfW : ∀ e (i : Fin ((QE e).pieces + 1)),
  edge e ((QE e).knot i) ∉ crossingPoints toContinuousDrawing
def QbX (a b c d : Plane) : ℝ :=
 if ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
   Qk a b s = Qk c d t then
  if 0 < QG (b - a) (d - c) then 1
  else if QG (b - a) (d - c) < 0 then -1 else 0
 else 0
def ZQ (N : Xh G) (e f : E) : ℝ :=
 if e = f then 0 else
  ∑ i ∈ Finset.range (N.QE e).pieces,
   ∑ j ∈ Finset.range (N.QE f).pieces,
    QbX ((N.QE e).vertices i) ((N.QE e).vertices (i + 1))
     ((N.QE f).vertices j) ((N.QE f).vertices (j + 1))
def Wz (N : Xh G) (v : V) (e : E) : Plane :=
 if G.src e = v then (N.QE e).vertices 1 - (N.QE e).vertices 0
 else (N.QE e).vertices ((N.QE e).pieces - 1) -
  (N.QE e).vertices (N.QE e).pieces
def Qa8 (cut : ℝ) (a : Plane) : ℝ :=
 Complex.arg (Complex.exp (-(cut : ℂ) * Complex.I) * (⟨a.1, a.2⟩ : ℂ))
structure W8 (N : Xh G) where
 cut : V → ℝ
 order : ∀ v, LinearOrder (G.QbZ v)
 QmJ : ∀ v (e : G.QbZ v), Qa8 (cut v) (Wz N v e.val) ≠ Real.pi
 compatible : ∀ v (e f : G.QbZ v),
  @LT.lt _ (order v).toLT e f ↔
   Qa8 (cut v) (Wz N v e.val) <
    Qa8 (cut v) (Wz N v f.val)
def XM (G : Qz V E) (v : V) (e : E) : ℝ :=
 if G.src e = v then 1 else if G.dst e = v then -1 else 0
def Zl {N : Xh G} (O : W8 N) (v : V) (e f : E) : ℝ :=
 if he : G.src e = v ∨ G.dst e = v then if hf : G.src f = v ∨ G.dst f = v then
  if @LT.lt _ (O.order v).toLT ⟨e, he⟩ ⟨f, hf⟩ then 1
  else if @LT.lt _ (O.order v).toLT ⟨f, hf⟩ ⟨e, he⟩ then -1 else 0
 else 0 else 0
variable [Fintype V] [Fintype E]
def ZM {N : Xh G} (O : W8 N) (e f : E) : ℝ :=
 ZQ N e f + (1 / 2 : ℝ) *
  ∑ v, XM G v e * XM G v f * Zl O v e f
def Xk (J : E → E → ℝ) (z z' : E → ℝ) : ℝ :=
 ∑ e, ∑ f, z e * z' f * J e f
def boundary (G : Qz V E) (z : E → ℝ) (v : V) : ℝ :=
 ∑ e, z e * ((if G.dst e = v then 1 else 0) - (if G.src e = v then 1 else 0))
def Zz {n : ℕ} (i p : Fin n) : CompleteEdge n → ℝ :=
 fun e => if e.val.1 = i ∧ e.val.2 = p then 1
  else if e.val.1 = p ∧ e.val.2 = i then -1 else 0
def Xy {n : ℕ} {N : Xh (completeGraph n)}
  (O : W8 N) (i p k q : Fin n) : ℝ :=
 Xk (ZM O) (Zz i p) (Zz k q)
structure Xm (G : Qz V E) where
 length : ℕ
 three_le : 3 ≤ length
 vertex : Fin length → V
 vertex_injective : Function.Injective vertex
 edge : Fin length → E
 follows : ∀ i,
  let j : Fin length := ⟨(i.val + 1) % length,
   Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 3) three_le)⟩
  (G.src (edge i) = vertex i ∧ G.dst (edge i) = vertex j) ∨
   (G.dst (edge i) = vertex i ∧ G.src (edge i) = vertex j)
def Xm.ZO (C : Xm G) : E → ℝ :=
 fun e => ∑ i, if C.edge i = e then (if G.src e = C.vertex i then 1 else -1) else 0
def inversion (z : Plane) : Plane := (z.1 / Qa z, z.2 / Qa z)
end Qc
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qf4 (D : Qc.ContinuousDrawing graph) (e : Edge) :
  Qc.edgeInterior D e ⊆ Set.range (D.edge e) := by
 rintro x ⟨t,_,he⟩
 exact ⟨t,he⟩
theorem WK (D : Qc.ContinuousDrawing graph) (e : Edge)
  (x : Plane) (hx : x ∈ Set.range (D.edge e)) (hvertex : ∀ j, x ≠ D.vertex j) :
  x ∈ Qc.edgeInterior D e := by
 obtain ⟨t,he⟩ := hx
 have ht0 : t ≠ 0 := by
  intro ht
  subst t
  exact hvertex _ (he.symm.trans (D.edge e).source)
 have ht1 : t ≠ 1 := by
  intro ht
  subst t
  exact hvertex _ (he.symm.trans (D.edge e).target)
 exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,he⟩
theorem Qax (D : Qc.ContinuousDrawing graph) (e : Edge)
  (x : Plane) (hx : x ∈ Qc.edgeInterior D e) (j : Vertex) : x ≠ D.vertex j := by
 obtain ⟨t,ht,he⟩ := hx
 exact fun hj => D.interior_avoids_vertices e t ht j (he.trans hj)
end Qd
end
end
section
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
theorem Qix (D : Qc.ContinuousDrawing graph) (e : Edge)
  (t : unitInterval) (v : Vertex) (he : D.edge e t=D.vertex v) :
  (t=0 ∧ v=(graph.src e)) ∨ (t=1 ∧ v=(graph.dst e)) := by
 by_cases ht0 : t=0
 ·subst t
  exact Or.inl ⟨rfl,(D.vertex_injective ((D.edge e).source.symm.trans he)).symm⟩
 by_cases ht1 : t=1
 ·subst t
  exact Or.inr ⟨rfl,(D.vertex_injective ((D.edge e).target.symm.trans he)).symm⟩
 exact False.elim (D.interior_avoids_vertices e t
  ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),lt_of_le_of_ne t.property.2 ht1⟩ v he)
end Qd
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
structure Qg (graph : Qc.Qz Vertex Edge) extends Qc.ContinuousDrawing graph where
 crossings_finite : (Qc.crossingPoints toContinuousDrawing).Finite
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  Qc.edgeInterior toContinuousDrawing e ∩ Qc.edgeInterior toContinuousDrawing f ∩
   Qc.edgeInterior toContinuousDrawing g = ∅
abbrev toQg  (D : Qc.AdmissibleDrawing graph) :
  Qg graph where
 toContinuousDrawing := D.toContinuousDrawing
 crossings_finite := D.crossings_finite
 no_triples := D.no_triples
instance Qf9  :
  CoeOut (Qc.AdmissibleDrawing graph) (Qg graph) :=
 ⟨toQg⟩
end Qd
namespace Qc.AdmissibleDrawing
abbrev toQg {V E : Type} {G : Qz V E} (D : AdmissibleDrawing G) :
  Qd.Qg G := Qd.toQg D
end Qc.AdmissibleDrawing
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
open scoped BigOperators Classical
theorem Qle (D : Qc.AdmissibleDrawing graph) (x : Plane)
  (e f : Edge) (hef : e ≠ f)
  (he : x ∈ Qc.edgeInterior D.toContinuousDrawing e)
  (hf : x ∈ Qc.edgeInterior D.toContinuousDrawing f) (g : Edge) :
  x ∈ Qc.edgeInterior D.toContinuousDrawing g ↔ g = e ∨ g = f := by
 constructor
 ·intro hg
  by_contra hh
  have hge : e ≠ g := by tauto
  have hgf : f ≠ g := by tauto
  have hmem : x ∈ Qc.edgeInterior D.toContinuousDrawing e ∩ Qc.edgeInterior D.toContinuousDrawing f ∩
    Qc.edgeInterior D.toContinuousDrawing g := ⟨⟨he,hf⟩,hg⟩
  rw [D.no_triples e f g hef hge hgf] at hmem
  exact hmem
 ·rintro (rfl | rfl) <;> assumption
theorem Ql8 (D : Qc.AdmissibleDrawing graph) (x : Plane)
  (hx : x ∈ Qc.crossingPoints D.toContinuousDrawing) :
  ∃ e f : Edge, e ≠ f ∧
   ∀ g, x ∈ Qc.edgeInterior D.toContinuousDrawing g ↔ g = e ∨ g = f := by
 obtain ⟨e,f,hef,he,hf⟩ := hx
 exact ⟨e,f,hef,Qle D x e f hef he hf⟩
def QfG (D : Qc.AdmissibleDrawing graph) (e f : Edge) : Finset Plane :=
 D.crossings_finite.toFinset.filter (fun x => e ≠ f ∧
  x ∈ Qc.edgeInterior D.toContinuousDrawing e ∧ x ∈ Qc.edgeInterior D.toContinuousDrawing f)
variable [Fintype Edge]
theorem Qjx (D : Qc.AdmissibleDrawing graph) (x : Plane)
  (hx : x ∈ Qc.crossingPoints D.toContinuousDrawing) :
  (∑ e : Edge, ∑ f : Edge,
   if e ≠ f ∧ x ∈ Qc.edgeInterior D.toContinuousDrawing e ∧
    x ∈ Qc.edgeInterior D.toContinuousDrawing f then (1 : ℕ) else 0) = 2 := by
 classical
 obtain ⟨e,f,hef,hinc⟩ := Ql8 D x hx
 simp_rw [hinc]
 have hp : ∀ a b : Edge,
   (a ≠ b ∧ (a = e ∨ a = f) ∧ (b = e ∨ b = f)) ↔
    ((a = e ∧ b = f) ∨ (a = f ∧ b = e)) := by
  intro a b
  constructor
  ·rintro ⟨hab, rfl | rfl, rfl | rfl⟩ <;> tauto
  ·rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> tauto
 simp_rw [hp]
 have hi : ∀ a b : Edge,
   (if (a = e ∧ b = f) ∨ (a = f ∧ b = e) then (1 : ℕ) else 0) =
    (if a = e ∧ b = f then 1 else 0) + (if a = f ∧ b = e then 1 else 0) := by
  intro a b
  split_ifs <;> simp_all
 simp_rw [hi, Finset.sum_add_distrib]
 simp [ite_and]
theorem QkW (D : Qc.AdmissibleDrawing graph) :
  (∑ e : Edge, ∑ f : Edge, (QfG D e f).card) =
   2 * Qc.crossingCount D := by
 classical
 simp only [QfG, Finset.card_filter]
 rw [Finset.sum_comm]
 conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
 rw [Finset.sum_comm]
 have he : ∀ x ∈ D.crossings_finite.toFinset,
   (∑ f : Edge, ∑ e : Edge,
    if e ≠ f ∧ x ∈ Qc.edgeInterior D.toContinuousDrawing e ∧
     x ∈ Qc.edgeInterior D.toContinuousDrawing f then (1 : ℕ) else 0) = 2 := by
  intro x hx
  rw [Finset.sum_comm]
  exact Qjx D x (by simpa using hx)
 simp_rw [Finset.sum_congr rfl he]
 simp [Qc.crossingCount, Nat.mul_comm]
end Qd
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
variable {V E : Type} {G : Qz V E}
namespace Xm
def next (C : Xm G) (i : Fin C.length) : Fin C.length :=
 ⟨(i.val+1)%C.length, Nat.mod_lt _ (by have := C.three_le; omega)⟩
theorem Qgg (C : Xm G) (i : Fin C.length) :
  (G.src (C.edge i)=C.vertex i ∧ G.dst (C.edge i)=C.vertex (C.next i)) ∨
   (G.dst (C.edge i)=C.vertex i ∧ G.src (C.edge i)=C.vertex (C.next i)) := C.follows i
theorem Qmq (C : Xm G) : C.next = finRotate C.length := by
 funext i
 apply Fin.ext
 have hL : 1 < C.length := by have := C.three_le; omega
 simp [next, finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt hL]
theorem Qnb (C : Xm G) (i : Fin C.length) :
  (C.next i).val = if i.val+1<C.length then i.val+1 else 0 := by
 change (i.val+1)%C.length = _
 by_cases h : i.val+1<C.length
 ·simp [h, Nat.mod_eq_of_lt h]
 ·have he : i.val+1=C.length := by omega
  simp [he]
theorem Qh4 (C : Xm G) (i : Fin C.length) : C.next i≠i := by
 intro h
 have he := congrArg Fin.val h
 rw [Qnb] at he
 have := C.three_le
 split_ifs at he <;> omega
theorem QjH (C : Xm G) (i : Fin C.length) : C.next (C.next i)≠i := by
 intro h
 have he := congrArg Fin.val h
 simp only [Qnb] at he
 have := C.three_le
 split_ifs at he <;> omega
theorem edge_injective (C : Xm G) : Function.Injective C.edge := by
 intro i j hij
 have hi := C.Qgg i
 have hj := C.Qgg j
 rw [hij] at hi
 rcases hi with hi | hi <;> rcases hj with hj | hj
 ·exact C.vertex_injective (hi.1.symm.trans hj.1)
 ·have h1 := C.vertex_injective (hi.1.symm.trans hj.2)
  have h2 := C.vertex_injective (hi.2.symm.trans hj.1)
  exact False.elim (C.QjH j (by rw [← h1,h2]))
 ·have h1 := C.vertex_injective (hi.1.symm.trans hj.2)
  have h2 := C.vertex_injective (hi.2.symm.trans hj.1)
  exact False.elim (C.QjH j (by rw [← h1,h2]))
 ·exact C.vertex_injective (hi.1.symm.trans hj.1)
theorem Qmr (C : Xm G) (i : Fin C.length) :
  C.ZO (C.edge i) = if G.src (C.edge i)=C.vertex i then 1 else -1 := by
 classical
 simp only [ZO, C.edge_injective.eq_iff]
 simp
theorem Qf5 (C : Xm G) (i : Fin C.length) :
  C.ZO (C.edge i) ≠ 0 := by
 rw [Qmr]
 split_ifs <;> norm_num
theorem QgQ (C : Xm G) {e : E}
  (he : e∉Set.range C.edge) : C.ZO e=0 := by
 classical
 apply Finset.sum_eq_zero
 intro i _
 rw [if_neg (fun h => he ⟨i,h⟩)]
theorem Qms (C : Xm G) (e : E) :
  C.ZO e≠0 ↔ e∈Set.range C.edge := by
 constructor
 ·exact fun h => Classical.byContradiction (fun he => h (C.QgQ he))
 ·rintro ⟨i,rfl⟩
  exact C.Qf5 i
theorem QlC (C : Xm G) (i : Fin C.length) (v : V) :
  (if G.src (C.edge i)=C.vertex i then (1:ℝ) else -1) *
   ((if G.dst (C.edge i)=v then 1 else 0)-(if G.src (C.edge i)=v then 1 else 0)) =
  (if C.vertex (C.next i)=v then 1 else 0)-(if C.vertex i=v then 1 else 0) := by
 classical
 rcases C.Qgg i with h | h
 ·simp [h.1,h.2]
 ·have hn : C.vertex (C.next i)≠C.vertex i := fun h => C.Qh4 i (C.vertex_injective h)
  simp only [h.1,h.2,if_neg hn]
  ring
theorem Qi8 [Fintype E] (C : Xm G) (v : V) : boundary G C.ZO v=0 := by
 classical
 unfold boundary ZO
 simp only [Finset.sum_mul]
 rw [Finset.sum_comm]
 have hi (i : Fin C.length) :
   (∑e, (if C.edge i=e then (if G.src e=C.vertex i then (1:ℝ) else -1) else 0) *
    ((if G.dst e=v then 1 else 0)-(if G.src e=v then 1 else 0))) =
   (if C.vertex (C.next i)=v then 1 else 0)-(if C.vertex i=v then 1 else 0) := by
  rw [Finset.sum_eq_single (C.edge i)]
  ·simpa using C.QlC i v
  ·intro e _ he
   simp [Ne.symm he]
  ·simp
 simp_rw [hi]
 rw [Finset.sum_sub_distrib, Qmq]
 exact sub_eq_zero.mpr (Equiv.sum_comp (finRotate C.length)
  (fun i => if C.vertex i=v then (1:ℝ) else 0))
end Xm
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
omit [Fintype V] in
lemma QhJ (z : E → ℝ) (hz : ∀ v, boundary G z v = 0)
  (v : V) (e : E)
  (he : (G.dst e = v ∧ 0 < z e) ∨ (G.src e = v ∧ z e < 0)) :
  ∃ f, ((G.src f = v ∧ 0 < z f) ∨ (G.dst f = v ∧ z f < 0)) := by
 by_contra hn
 have hn' (f : E) : ¬ ((G.src f = v ∧ 0 < z f) ∨ (G.dst f = v ∧ z f < 0)) := fun hf => hn ⟨f, hf⟩
 let term := fun f : E => z f * ((if G.dst f = v then 1 else 0) -
  (if G.src f = v then 1 else 0))
 have hnonneg (f : E) : 0 ≤ term f := by
  by_cases hdst : G.dst f = v
  ·by_cases hsrc : G.src f = v
   ·exact (G.loopless f (hsrc.trans hdst.symm)).elim
   ·have hf : 0 ≤ z f := by
     by_contra! h
     exact hn' f (Or.inr ⟨hdst, h⟩)
    simpa [term, hdst, hsrc] using hf
  ·by_cases hsrc : G.src f = v
   ·have hf : z f ≤ 0 := by
     by_contra! h
     exact hn' f (Or.inl ⟨hsrc, h⟩)
    simpa [term, hdst, hsrc] using neg_nonneg.mpr hf
   ·simp [term, hdst, hsrc]
 have hpos : 0 < term e := by
  rcases he with ⟨hdst, he⟩ | ⟨hsrc, he⟩
  ·have hsrc : G.src e ≠ v := fun h => G.loopless e (h.trans hdst.symm)
   simpa [term, hdst, hsrc] using he
  ·have hdst : G.dst e ≠ v := fun h => G.loopless e (hsrc.trans h.symm)
   simpa [term, hdst, hsrc] using neg_pos.mpr he
 have ht : 0 < ∑ f, term f := Finset.sum_pos' (fun f _ => hnonneg f)
  ⟨e, Finset.mem_univ e, hpos⟩
 have hzero : (∑ f, term f) = 0 := hz v
 linarith
abbrev Qeo (z : E → ℝ) := {v : V // ∃ e, ((G.src e = v ∧ 0 < z e) ∨ (G.dst e = v ∧ z e < 0))}
omit [Fintype V] in
lemma QeW (z : E → ℝ) (hz : ∀ v, boundary G z v = 0)
  (v : Qeo G z) : ∃ w : Qeo G z, ∃ e, ((G.src e = v.val ∧ G.dst e = w.val ∧ 0 < z e) ∨
  (G.dst e = v.val ∧ G.src e = w.val ∧ z e < 0)) := by
 obtain ⟨e, he⟩ := v.property
 rcases he with ⟨hsrc, he⟩ | ⟨hdst, he⟩
 ·refine ⟨⟨G.dst e, QhJ G z hz (G.dst e) e (Or.inl ⟨rfl, he⟩)⟩,
   e, Or.inl ⟨hsrc, rfl, he⟩⟩
 ·refine ⟨⟨G.src e, QhJ G z hz (G.src e) e (Or.inr ⟨rfl, he⟩)⟩,
   e, Or.inr ⟨hdst, rfl, he⟩⟩
def QiS (z : E → ℝ) (hz : ∀ v, boundary G z v = 0) (v : Qeo G z) :
  Qeo G z := (QeW G z hz v).choose
def Qao (z : E → ℝ) (hz : ∀ v, boundary G z v = 0) (v : Qeo G z) : E :=
 (QeW G z hz v).choose_spec.choose
omit [Fintype V] in
lemma QfH (z : E → ℝ) (hz : ∀ v, boundary G z v = 0) (v : Qeo G z) :
  ((G.src (Qao G z hz v) = v.val ∧ G.dst (Qao G z hz v) = (QiS G z hz v).val ∧ 0 < z (Qao G z hz v)) ∨
  (G.dst (Qao G z hz v) = v.val ∧ G.src (Qao G z hz v) = (QiS G z hz v).val ∧ z (Qao G z hz v) < 0)) :=
 (QeW G z hz v).choose_spec.choose_spec
omit [Fintype V] [Fintype E] in
lemma QmR (z : E → ℝ) (v : V) (e : E) : ¬ ((G.src e = v ∧ G.dst e = v ∧ 0 < z e) ∨
  (G.dst e = v ∧ G.src e = v ∧ z e < 0)) := by
 rintro (⟨hs, hd, _⟩ | ⟨hd, hs, _⟩) <;> exact G.loopless e (hs.trans hd.symm)
omit [Fintype V] [Fintype E] in
lemma Ql2 (z : E → ℝ) (v w : V) (e f : E)
  (he : ((G.src e = v ∧ G.dst e = w ∧ 0 < z e) ∨
  (G.dst e = v ∧ G.src e = w ∧ z e < 0))) (hf : ((G.src f = w ∧ G.dst f = v ∧ 0 < z f) ∨
  (G.dst f = w ∧ G.src f = v ∧ z f < 0))) : False := by
 have hef : e = f := by
  apply G.simple e f
  rcases he with ⟨he1, he2, _⟩ | ⟨he1, he2, _⟩ <;>
   rcases hf with ⟨hf1, hf2, _⟩ | ⟨hf1, hf2, _⟩
  ·exact Or.inr ⟨he1.trans hf2.symm, he2.trans hf1.symm⟩
  ·exact Or.inl ⟨he1.trans hf2.symm, he2.trans hf1.symm⟩
  ·exact Or.inl ⟨he2.trans hf1.symm, he1.trans hf2.symm⟩
  ·exact Or.inr ⟨he2.trans hf1.symm, he1.trans hf2.symm⟩
 subst f
 rcases he with ⟨he1, he2, hp⟩ | ⟨he1, he2, hp⟩ <;>
  rcases hf with ⟨hf1, hf2, hq⟩ | ⟨hf1, hf2, hq⟩
 ·exact G.loopless e (he1.trans hf2.symm)
 ·linarith
 ·linarith
 ·exact G.loopless e (hf2.trans he1.symm)
lemma QkX {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
  ∃ a, 0 < Function.minimalPeriod f a := by
 let x : α := Classical.arbitrary α
 obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] x)
 have helper {m n : ℕ} (hmn : m < n) (h : f^[m] x = f^[n] x) :
   ∃ a, 0 < Function.minimalPeriod f a := by
  have hperiod : Function.IsPeriodicPt f (n - m) (f^[m] x) := by
   change f^[n-m] (f^[m] x) = f^[m] x
   rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
   exact h.symm
  exact ⟨f^[m] x, hperiod.minimalPeriod_pos (Nat.sub_pos_of_lt hmn)⟩
 rcases lt_or_gt_of_ne hne with hlt | hlt
 ·exact helper hlt heq
 ·exact helper hlt heq.symm
end Qc
end
end
section
noncomputable section
namespace Qd
open Qc (Qz)
variable {V E : Type} {G : Qz V E}
structure QD (G : Qz V E) where
 edge : E
 forward : Bool
namespace QD
def fst (d : QD G) : V := if d.forward then G.src d.edge else G.dst d.edge
def snd (d : QD G) : V := if d.forward then G.dst d.edge else G.src d.edge
def symm (d : QD G) : QD G := ⟨d.edge,!d.forward⟩
@[simp] theorem symm_fst (d : QD G) : d.symm.fst = d.snd := by
 cases d with | mk e b => cases b <;> rfl
@[simp] theorem symm_snd (d : QD G) : d.symm.snd = d.fst := by
 cases d with | mk e b => cases b <;> rfl
@[simp] theorem symm_symm (d : QD G) : d.symm.symm = d := by
 cases d with | mk e b => cases b <;> rfl
end QD
def Qb0 (G : Qz V E) (e : E) : QD G := ⟨e,true⟩
def Qnc (G : Qz V E) (e : E) : QD G := ⟨e,false⟩
def WA (d : QD G) : ℝ := if d.forward then 1 else -1
theorem Qep (d : QD G) :
  (∃ e, d = Qb0 G e) ∨ (∃ e, d = Qnc G e) := by
 cases d with
 | mk e b =>
  cases b
  ·exact Or.inr ⟨e,rfl⟩
  ·exact Or.inl ⟨e,rfl⟩
theorem QlD (d : QD G) :
  d.fst = G.src d.edge ∨ d.fst = G.dst d.edge := by
 cases d with
 | mk e b =>
  cases b
  ·exact Or.inr rfl
  ·exact Or.inl rfl
theorem QlE (d : QD G) :
  d.snd = G.src d.edge ∨ d.snd = G.dst d.edge := by
 cases d with
 | mk e b =>
  cases b
  ·exact Or.inl rfl
  ·exact Or.inr rfl
@[simp] theorem QnA (d : QD G) : WA d.symm = -WA d := by
 cases d with | mk e b => cases b <;> norm_num [WA,QD.symm]
end Qd
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
variable {V E : Type} [Fintype E] (G : Qz V E)
def QgA : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
 toFun z := boundary G z
 map_add' z w := by
  funext v
  simp [boundary, add_mul, Finset.sum_add_distrib]
 map_smul' a z := by
  funext v
  simp [boundary, mul_assoc, Finset.mul_sum]
def Qct (z : E → ℝ) : Finset E := Finset.univ.filter fun e => z e≠0
theorem Qho (z : E → ℝ) (e : E) : e∈Qct z ↔ z e≠0 := by
 simp [Qct]
theorem QkY (z : E → ℝ)
  (hz : z∈Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO))) :
  ∀v, boundary G z v=0 := by
 have hle : Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO)) ≤
   LinearMap.ker (QgA G) := by
  rw [Submodule.span_le]
  rintro _ ⟨C,rfl⟩
  exact funext C.Qi8
 exact fun v => congrFun (hle hz) v
theorem Qga
  (hex : ∀z : E → ℝ, (∀v, boundary G z v=0) → z≠0 →
   ∃C : Xm G, ∀i, z (C.edge i)≠0) (z : E → ℝ) :
  (∀v, boundary G z v=0) ↔ z∈Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO)) := by
 constructor
 ·intro hz
  suffices h : ∀m (w : E → ℝ), (Qct w).card=m → (∀v, boundary G w v=0) →
    w∈Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO)) from
   h _ z rfl hz
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
   intro w hm hw
   by_cases hw0 : w=0
   ·simp [hw0]
   obtain ⟨C,hC⟩ := hex w hw hw0
   let i : Fin C.length := ⟨0,by have := C.three_le; omega⟩
   let e := C.edge i
   have hc : C.ZO e≠0 := C.Qf5 i
   let a := w e / C.ZO e
   let w' := w-a • C.ZO
   have hw' : ∀v, boundary G w' v=0 := by
    have hmapw : QgA G w=0 := funext hw
    have hmapC : QgA G C.ZO=0 := funext C.Qi8
    have hmap : QgA G w'=0 := by
     simp only [w',map_sub,map_smul,hmapw,hmapC,smul_zero,sub_self]
    exact fun v => congrFun hmap v
   have he0 : w' e=0 := by
    change w e-(w e/C.ZO e)*C.ZO e=0
    rw [div_mul_cancel₀ _ hc,sub_self]
   have hsub : Qct w' ⊆ Qct w := by
    intro f hf
    rw [Qho] at hf ⊢
    by_contra hwf
    have hCf : C.ZO f=0 := by
     by_contra hh
     obtain ⟨j,hj⟩ := (C.Qms f).mp hh
     exact hC j (hj ▸ hwf)
    apply hf
    change w f-a*C.ZO f=0
    rw [hwf,hCf,mul_zero,sub_self]
   have hproper : Qct w' ⊂ Qct w := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub,?_⟩
    intro heq
    have hew : e∈Qct w := (Qho w e).mpr (hC i)
    rw [← heq,Qho] at hew
    exact hew he0
   have hcard : (Qct w').card< m := by
    rw [← hm]
    exact Finset.card_lt_card hproper
   have hind := ih _ hcard w' rfl hw'
   have hchain : C.ZO∈Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO)) :=
    Submodule.subset_span ⟨C,rfl⟩
   have hsum := (Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO))).add_mem
    hind ((Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO))).smul_mem a hchain)
   simpa only [w',sub_add_cancel] using hsum
 ·exact QkY G z
end Qc
end
end
section
noncomputable section
open scoped Classical
namespace Qc
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
omit [Fintype V] in
lemma Qmt (z : E → ℝ) (hz : ∀ v, boundary G z v = 0)
  (a : Qeo G z) (hp : 0 < Function.minimalPeriod (QiS G z hz) a) :
  3 ≤ Function.minimalPeriod (QiS G z hz) a := by
 let f := QiS G z hz
 have hone : Function.minimalPeriod f a ≠ 1 := by
  intro h
  have heq : f a = a := by
   simpa [h] using (Function.iterate_minimalPeriod (f := f) (x := a))
  have hs := QfH G z hz a
  change ((G.src (Qao G z hz a) = a.val ∧ G.dst (Qao G z hz a) = (f a).val ∧ 0 < z (Qao G z hz a)) ∨
   (G.dst (Qao G z hz a) = a.val ∧ G.src (Qao G z hz a) = (f a).val ∧ z (Qao G z hz a) < 0)) at hs
  rw [heq] at hs
  exact QmR G z a.val _ hs
 have htwo : Function.minimalPeriod f a ≠ 2 := by
  intro h
  have heq : f (f a) = a := by
   simpa [h, Function.iterate_succ_apply'] using
    (Function.iterate_minimalPeriod (f := f) (x := a))
  have hs := QfH G z hz (f a)
  change ((G.src (Qao G z hz (f a)) = (f a).val ∧ G.dst (Qao G z hz (f a)) = (f (f a)).val ∧ 0 < z (Qao G z hz (f a))) ∨
   (G.dst (Qao G z hz (f a)) = (f a).val ∧ G.src (Qao G z hz (f a)) = (f (f a)).val ∧ z (Qao G z hz (f a)) < 0)) at hs
  rw [heq] at hs
  exact Ql2 G z a.val (f a).val _ _ (QfH G z hz a) hs
 change 0 < Function.minimalPeriod f a at hp
 change 3 ≤ Function.minimalPeriod f a
 omega
theorem Qiy (z : E → ℝ) (hz : ∀ v, boundary G z v = 0)
  (hne : z ≠ 0) : ∃ C : Xm G, ∀ i, z (C.edge i) ≠ 0 := by
 obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
  by_contra! h
  exact hne (funext h)
 have hnonempty : Nonempty (Qeo G z) := by
  rcases lt_or_gt_of_ne he with h | h
  ·exact ⟨⟨G.dst e, e, Or.inr ⟨rfl, h⟩⟩⟩
  ·exact ⟨⟨G.src e, e, Or.inl ⟨rfl, h⟩⟩⟩
 let := hnonempty
 let f := QiS G z hz
 obtain ⟨a, ha⟩ := QkX f
 let n := Function.minimalPeriod f a
 have hn : 3 ≤ n := Qmt G z hz a ha
 have hstep (i : Fin n) :
   f^[((i.val + 1) % n)] a = f (f^[i.val] a) := by
  rw [Function.iterate_mod_minimalPeriod_eq]
  exact Function.iterate_succ_apply' _ _ _
 let C : Xm G :=
  {length := n
   three_le := hn
   vertex := fun i => (f^[i.val] a).val
   vertex_injective := by
    intro i j hij
    apply Fin.ext
    exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (Subtype.ext hij)
   edge := fun i => Qao G z hz (f^[i.val] a)
   follows := by
    intro i
    change (G.src (Qao G z hz (f^[i.val] a)) = (f^[i.val] a).val ∧
     G.dst (Qao G z hz (f^[i.val] a)) = (f^[((i.val + 1) % n)] a).val) ∨
     (G.dst (Qao G z hz (f^[i.val] a)) = (f^[i.val] a).val ∧
     G.src (Qao G z hz (f^[i.val] a)) = (f^[((i.val + 1) % n)] a).val)
    rw [hstep]
    rcases QfH G z hz (f^[i.val] a) with ⟨hs, hd, _⟩ | ⟨hd, hs, _⟩
    ·exact Or.inl ⟨hs, hd⟩
    ·exact Or.inr ⟨hd, hs⟩ }
 refine ⟨C, ?_⟩
 intro i
 rcases QfH G z hz (f^[i.val] a) with ⟨_, _, hp⟩ | ⟨_, _, hn⟩
 ·exact ne_of_gt hp
 ·exact ne_of_lt hn
end Qc
end
end
section
noncomputable section
open scoped Classical
namespace Qc.Xm
open Qd
variable {V E : Type} {G : Qz V E}
def dart (C : Xm G) (i : Fin C.length) : QD G :=
 ⟨C.edge i,decide (G.src (C.edge i)=C.vertex i)⟩
theorem Qnu (C : Xm G) (i : Fin C.length) : (C.dart i).fst = C.vertex i := by
 rcases C.Qgg i with h | h
 ·simp [dart,QD.fst,h.1]
 ·have hn : G.src (C.edge i) ≠ C.vertex i := by
   rw [h.2]
   exact fun he => C.Qh4 i (C.vertex_injective he)
  simp [dart,QD.fst,hn,h.1]
theorem Qnv (C : Xm G) (i : Fin C.length) : (C.dart i).snd = C.vertex (C.next i) := by
 rcases C.Qgg i with h | h
 ·simp [dart,QD.snd,h.1,h.2]
 ·have hn : G.src (C.edge i) ≠ C.vertex i := by
   rw [h.2]
   exact fun he => C.Qh4 i (C.vertex_injective he)
  simpa only [dart,QD.snd,decide_eq_true_eq,if_neg hn] using h.2
theorem Qm3 (C : Xm G) (i : Fin C.length) : (C.dart i).edge = C.edge i := rfl
theorem Qnq (C : Xm G) (i : Fin C.length) :
  WA (C.dart i) = if G.src (C.edge i)=C.vertex i then 1 else -1 := by
 simp [dart,WA]
def Qhp (C : Xm G) (i : ℕ) : Fin C.length :=
 ⟨i % C.length,Nat.mod_lt _ (by have := C.three_le; omega)⟩
theorem Ql0 (C : Xm G) (i : ℕ) : C.Qhp (i+1)=C.next (C.Qhp i) := by
 apply Fin.ext
 simp [Qhp,next,Nat.add_mod]
theorem QmK (C : Xm G) : C.Qhp C.length=C.Qhp 0 := by
 apply Fin.ext
 simp [Qhp]
def QaF (C : Xm G) (i : ℕ) : QD G := C.dart (C.Qhp i)
theorem QkQ (C : Xm G) (i : ℕ) :
  (C.QaF i).snd = (C.QaF (i+1)).fst := by
 simp only [QaF,Qnv,Qnu,Ql0]
theorem QjI (C : Xm G) : C.QaF C.length = C.QaF 0 := by
 rw [QaF,QaF,QmK]
theorem QgK (C : Xm G) (i : ℕ) :
  (C.QaF (i+1)).edge ≠ (C.QaF i).edge := by
 simp only [QaF,Qm3,Ql0]
 exact fun he => C.Qh4 _ (C.edge_injective he)
end Qc.Xm
end
end
section
noncomputable section
namespace Qc
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
theorem Qi9 (z : E → ℝ) :
  (∀v, boundary G z v=0) ↔
   z∈Submodule.span ℝ (Set.range (fun C : Xm G => C.ZO)) :=
 Qga G (Qiy G) z
end Qc
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Classical
def QG (u v : Plane) : ℝ := u.1*v.2-u.2*v.1
def Qk (a b : Plane) (t : ℝ) : Plane := (1-t) • a+t • b
def QJ (a b : Plane) : Set Plane := Qk a b '' Set.Ioo 0 1
def Xl (a b c d : Plane) : Prop :=
 QG (b-a) (d-c) ≠ 0 ∧
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
   Qk a b t = Qk c d u
def Qt (a b c d : Plane) : ℝ :=
 if Xl a b c d then
  (if 0 < QG (b-a) (d-c) then 1 else -1) else 0
@[simp] theorem Qbl (a b : Plane) : Qk a b 0 = a := by
 simp [Qk]
@[simp] theorem Qcd (a b : Plane) : Qk a b 1 = b := by
 simp [Qk]
theorem Qfo (a b : Plane) (t : ℝ) :
  Qk b a (1-t) = Qk a b t := by
 simp [Qk, add_comm]
theorem Qce (u v : Plane) : QG v u = -QG u v := by
 simp only [QG]
 ring
theorem Qhm (u v : Plane) : QG (-u) v = -QG u v := by
 simp [QG]
 ring
theorem QmS (u v : Plane) : QG u (-v) = -QG u v := by
 simp [QG]
 ring
theorem Wb (a b c d : Plane)
  (hn : QG (b-a) (d-c) ≠ 0) (t u t' u' : ℝ)
  (h : Qk a b t = Qk c d u)
  (h' : Qk a b t' = Qk c d u') : t = t' ∧ u = u' := by
 have h₁ := congrArg Prod.fst h
 have h₂ := congrArg Prod.snd h
 have h₁' := congrArg Prod.fst h'
 have h₂' := congrArg Prod.snd h'
 change (1-t)*a.1+t*b.1 = (1-u)*c.1+u*d.1 at h₁
 change (1-t)*a.2+t*b.2 = (1-u)*c.2+u*d.2 at h₂
 change (1-t')*a.1+t'*b.1 = (1-u')*c.1+u'*d.1 at h₁'
 change (1-t')*a.2+t'*b.2 = (1-u')*c.2+u'*d.2 at h₂'
 have ht : (t-t') * QG (b-a) (d-c) = 0 := by
  dsimp [QG]
  linear_combination (d.2-c.2)*h₁ - (d.1-c.1)*h₂ - (d.2-c.2)*h₁' + (d.1-c.1)*h₂'
 have hu : (u-u') * QG (b-a) (d-c) = 0 := by
  dsimp [QG]
  linear_combination (b.2-a.2)*h₁ - (b.1-a.1)*h₂ - (b.2-a.2)*h₁' + (b.1-a.1)*h₂'
 exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hn),
  sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hn)⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open Polynomial
open scoped BigOperators Classical
def Qa5 (z a v : Plane) : ℝ[X] :=
 C v.2 * X - C v.1 * X^2 + C (QG (z-a) v)
theorem QiT (z a v : Plane) (t : ℝ) :
  (Qa5 z a v).eval t = QG (z+(t,t^2)-a) v := by
 simp [Qa5,QG]
 ring
theorem QhU (z a v : Plane) (hv : v ≠ 0) :
  Qa5 z a v ≠ 0 := by
 intro h
 have h₁ := congrArg (fun p : ℝ[X] => p.coeff 1) h
 have h₂ := congrArg (fun p : ℝ[X] => p.coeff 2) h
 norm_num [Qa5,coeff_C_mul] at h₁ h₂
 apply hv
 exact Prod.ext h₂ h₁
theorem QfI {ι : Type*} [Fintype ι] (a v : ι → Plane)
  (hv : ∀ i, v i ≠ 0) (z : Plane) (ε : ℝ) (hε : 0 < ε) :
  ∃ o : Plane, dist o z < ε ∧ ∀ i, QG (o-a i) (v i) ≠ 0 := by
 let bad : Finset ℝ := Finset.univ.biUnion (fun i => (Qa5 z (a i) (v i)).roots.toFinset)
 have hδ : 0 < min ε 1 := lt_min hε (by norm_num)
 obtain ⟨t,ht⟩ := ((Set.Ioo_infinite hδ).sdiff bad.finite_toSet).nonempty
 have ht0 : 0 < t := ht.1.1
 have htε : t < ε := lt_of_lt_of_le ht.1.2 (min_le_left _ _)
 have ht1 : t < 1 := lt_of_lt_of_le ht.1.2 (min_le_right _ _)
 refine ⟨z+(t,t^2),?_,?_⟩
 ·have ht2 : t^2 < ε := by nlinarith
  simp only [Prod.dist_eq,Prod.fst_add,Prod.snd_add,Real.dist_eq,add_sub_cancel_left]
  exact max_lt (by simpa [abs_of_pos ht0] using htε) (by simpa [abs_of_nonneg (sq_nonneg t)] using ht2)
 ·intro i hi
  have hp : (Qa5 z (a i) (v i)).eval t = 0 := by
   rwa [QiT]
  apply ht.2
  change t ∈ bad
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ i,?_⟩
  simpa [mem_roots (QhU z (a i) (v i) (hv i))] using hp
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Classical
theorem Qjy (a b c d : Plane) :
  Xl c d a b ↔ Xl a b c d := by
 constructor
 ·rintro ⟨hn,t,ht,u,hu,he⟩
  refine ⟨?_,u,hu,t,ht,he.symm⟩
  rw [Qce] at hn
  exact neg_ne_zero.mp hn
 ·rintro ⟨hn,t,ht,u,hu,he⟩
  refine ⟨?_,u,hu,t,ht,he.symm⟩
  rw [Qce]
  exact neg_ne_zero.mpr hn
theorem QgR (a b c d : Plane) :
  Xl b a c d ↔ Xl a b c d := by
 have forward : ∀ a b c d : Plane,
   Xl a b c d → Xl b a c d := by
  intro a b c d h
  obtain ⟨hn,t,ht,u,hu,he⟩ := h
  refine ⟨?_,1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,u,hu,?_⟩
  ·rw [← neg_sub b a, Qhm]
   exact neg_ne_zero.mpr hn
  ·rwa [Qfo]
 exact ⟨forward b a c d, forward a b c d⟩
theorem QeX (r : ℝ) (hr : r ≠ 0) :
  (if 0 < -r then (1 : ℝ) else -1) = -(if 0 < r then 1 else -1) := by
 by_cases hpos : 0 < r
 ·have hn : ¬ 0 < -r := by linarith
  simp [hpos,hn]
 ·have hn : 0 < -r := by rcases lt_or_gt_of_ne hr with hh | hh <;> linarith
  simp [hpos,hn]
theorem WB (a b c d : Plane) :
  Qt c d a b = -Qt a b c d := by
 unfold Qt
 rw [Qjy]
 by_cases h : Xl a b c d
 ·rw [if_pos h, if_pos h, Qce]
  exact QeX _ h.1
 ·simp [h]
theorem Wq (a b c d : Plane) :
  Qt b a c d = -Qt a b c d := by
 unfold Qt
 rw [QgR]
 by_cases h : Xl a b c d
 ·rw [if_pos h, if_pos h, ← neg_sub b a, Qhm]
  exact QeX _ h.1
 ·simp [h]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def XO (a b c d : Plane) : ℝ :=
 QG (d-c) (a-c) / QG (b-a) (d-c)
def Xc (a b c d : Plane) : ℝ :=
 -QG (b-a) (c-a) / QG (b-a) (d-c)
theorem QaB (a b c d : Plane) (hn : QG (b-a) (d-c) ≠ 0) :
  Qk a b (XO a b c d) =
   Qk c d (Xc a b c d) := by
 apply Prod.ext
 ·change (1-XO a b c d)*a.1+XO a b c d*b.1 =
   (1-Xc a b c d)*c.1+Xc a b c d*d.1
  unfold XO Xc
  field_simp
  dsimp [QG]
  ring
 ·change (1-XO a b c d)*a.2+XO a b c d*b.2 =
   (1-Xc a b c d)*c.2+Xc a b c d*d.2
  unfold XO Xc
  field_simp
  dsimp [QG]
  ring
theorem W2 (a b c d : Plane) (hn : QG (b-a) (d-c) ≠ 0) :
  Xl a b c d ↔
   XO a b c d ∈ Set.Ioo (0 : ℝ) 1 ∧
   Xc a b c d ∈ Set.Ioo (0 : ℝ) 1 := by
 constructor
 ·rintro ⟨_,t,ht,u,hu,he⟩
  have hh := Wb a b c d hn t u
   (XO a b c d) (Xc a b c d)
   he (QaB a b c d hn)
  exact ⟨hh.1 ▸ ht,hh.2 ▸ hu⟩
 ·rintro ⟨ht,hu⟩
  exact ⟨hn,_,ht,_,hu,QaB a b c d hn⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Xd (a b c : Plane) : ℝ := QG (b-a) (c-a)
theorem Qab (a b : Plane) (t : ℝ) : Xd a b (Qk a b t) = 0 := by
 dsimp [Xd, QG, Qk]
 ring
theorem Qh5 (a b c d : Plane) (u : ℝ) :
  Xd a b (Qk c d u) = (1-u)*Xd a b c+u*Xd a b d := by
 dsimp [Xd,QG,Qk]
 ring
theorem Qgh (a b c d : Plane) :
  Xd a b d-Xd a b c = QG (b-a) (d-c) := by
 dsimp [Xd,QG]
 ring
theorem Qj5 (a b c d : Plane) :
  Xd c d a-Xd c d b = QG (b-a) (d-c) := by
 dsimp [Xd,QG]
 ring
theorem Qgb (a b c d : Plane)
  (hc : Xd a b c < 0) (hd : 0 < Xd a b d)
  (ha : 0 < Xd c d a) (hb : Xd c d b < 0) :
  Qt a b c d = 1 := by
 have hdiff := Qgh a b c d
 have hother := Qj5 a b c d
 have hdet : 0 < QG (b-a) (d-c) := by linarith
 have hcros : Xl a b c d := by
  apply (W2 a b c d (ne_of_gt hdet)).mpr
  constructor
  ·change 0 < Xd c d a / QG (b-a) (d-c) ∧ Xd c d a / QG (b-a) (d-c) < 1
   exact ⟨div_pos ha hdet, (div_lt_one hdet).mpr (by linarith)⟩
  ·change 0 < -Xd a b c / QG (b-a) (d-c) ∧ -Xd a b c / QG (b-a) (d-c) < 1
   exact ⟨div_pos (neg_pos.mpr hc) hdet, (div_lt_one hdet).mpr (by linarith)⟩
 simp [Qt,hcros,hdet]
theorem QcQ (a b c d : Plane)
  (hside : (0 < Xd a b c ∧ 0 < Xd a b d) ∨
   (Xd a b c < 0 ∧ Xd a b d < 0)) : ¬ Xl a b c d := by
 rintro ⟨_,t,ht,u,hu,he⟩
 have hzero := congrArg (Xd a b) he
 rw [Qab,Qh5] at hzero
 have hpos : 0 < 1-u := by linarith [hu.2]
 rcases hside with ⟨hc,hd⟩ | ⟨hc,hd⟩
 ·have := add_pos (mul_pos hpos hc) (mul_pos hu.1 hd)
  linarith
 ·have := add_neg (mul_neg_of_pos_of_neg hpos hc) (mul_neg_of_pos_of_neg hu.1 hd)
  linarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
def Qdu (root before after t : ℝ) : ℝ := if t < root then before else after
def Qfe {n : ℕ} (r lo hi : Fin n → ℝ) (i : Fin n) : ℝ :=
 if 0 < r i ∧ r i < 1 then
  (hi i-lo i) * ∏ j, if j=i then 1 else Qdu (r j) (lo j) (hi j) (r i)
 else 0
theorem Qm5 (n : ℕ) (r lo hi : Fin n → ℝ) (hr : StrictMono r)
  (h0 : ∀ i, r i ≠ 0) (h1 : ∀ i, r i ≠ 1) :
  (∑ i, Qfe r lo hi i) =
   (∏ i, Qdu (r i) (lo i) (hi i) 1) - ∏ i, Qdu (r i) (lo i) (hi i) 0 := by
 induction n with
 | zero => simp
 | succ n ih =>
  let rt := fun i : Fin n => r i.succ
  let lt := fun i : Fin n => lo i.succ
  let ht := fun i : Fin n => hi i.succ
  have hrt : StrictMono rt := hr.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
  have hind := ih rt lt ht hrt (fun i => h0 i.succ) (fun i => h1 i.succ)
  have hfirst : ∀ i : Fin n, r 0 < r i.succ := fun i => hr (Fin.succ_pos i)
  have hhead : Qfe r lo hi 0 =
    if 0 < r 0 ∧ r 0 < 1 then (hi 0-lo 0) * ∏ i : Fin n, lt i else 0 := by
   unfold Qfe
   rw [Fin.prod_univ_succ]
   simp only [ite_true,one_mul,Fin.succ_ne_zero,ite_false]
   congr 1
   congr 1
   apply Finset.prod_congr rfl
   intro i hi
   exact if_pos (hfirst i)
  have htail : ∀ i : Fin n, Qfe r lo hi i.succ = hi 0 * Qfe rt lt ht i := by
   intro i
   unfold Qfe
   rw [Fin.prod_univ_succ]
   simp only [(Fin.succ_ne_zero i).symm,ite_false,Fin.succ_inj]
   rw [show Qdu (r 0) (lo 0) (hi 0) (r i.succ) = hi 0 from if_neg (not_lt.mpr (hfirst i).le)]
   change (if 0 < rt i ∧ rt i < 1 then (ht i-lt i) *
    (hi 0 * ∏ j, if j=i then 1 else Qdu (rt j) (lt j) (ht j) (rt i)) else 0) = _
   split_ifs <;> ring
  rw [Fin.sum_univ_succ,hhead]
  simp_rw [htail]
  rw [← Finset.mul_sum,hind,Fin.prod_univ_succ,Fin.prod_univ_succ]
  rcases lt_or_gt_of_ne (h0 0) with hrneg | hrpos
  ·have hn1 : ¬ 1 < r 0 := by linarith
   have hn0 : ¬ 0 < r 0 := by linarith
   simp only [hn0,false_and,ite_false,Qdu,hn1]
   ring
  ·rcases lt_or_gt_of_ne (h1 0) with hrlt | hrgt
   ·have hn1 : ¬ 1 < r 0 := by linarith
    have ht0 : (∏ i : Fin n, Qdu (rt i) (lt i) (ht i) 0) = ∏ i : Fin n, lt i := by
     apply Finset.prod_congr rfl
     intro i hi
     exact if_pos (hrpos.trans (hfirst i))
    rw [ht0]
    simp only [hrpos,hrlt,and_self,ite_true,Qdu,hn1,ite_false]
    ring
   ·have ht0 : (∏ i : Fin n, Qdu (rt i) (lt i) (ht i) 0) = ∏ i : Fin n, lt i := by
     apply Finset.prod_congr rfl
     intro i hi
     exact if_pos (hrpos.trans (hfirst i))
    have ht1 : (∏ i : Fin n, Qdu (rt i) (lt i) (ht i) 1) = ∏ i : Fin n, lt i := by
     apply Finset.prod_congr rfl
     intro i hi
     exact if_pos (hrgt.trans (hfirst i))
    rw [ht0,ht1]
    simp [Qdu,hrpos,hrgt,not_lt.mpr hrgt.le]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
def Ze (x : ℝ) : ℝ := if 0 < x then 1 else 0
def Qeq (b : ℝ) : ℝ := if 0 < b then 1 else -1
def Qfp (b : ℝ) : ℝ := if 0 < b then 0 else 1
def Qgi (b : ℝ) : ℝ := if 0 < b then 1 else 0
theorem QlF (b : ℝ) : Qgi b-Qfp b = Qeq b := by
 unfold Qgi Qfp Qeq
 split_ifs <;> norm_num
theorem QdR (b r t : ℝ) (hb : b ≠ 0) (ht : t ≠ r) :
  Ze (b*(t-r)) = Qdu r (Qfp b) (Qgi b) t := by
 rcases lt_or_gt_of_ne hb with hb | hb
 ·by_cases htr : t<r
  ·have hprod := mul_pos_of_neg_of_neg hb (sub_neg.mpr htr)
   simp [Ze,Qdu,Qfp,htr,hprod,not_lt.mpr hb.le]
  ·have hrt : r<t := lt_of_le_of_ne (le_of_not_gt htr) ht.symm
   have hprod := mul_neg_of_neg_of_pos hb (sub_pos.mpr hrt)
   simp [Ze,Qdu,Qgi,htr,not_lt.mpr hprod.le,not_lt.mpr hb.le]
 ·by_cases htr : t<r
  ·have hprod := mul_neg_of_pos_of_neg hb (sub_neg.mpr htr)
   simp [Ze,Qdu,Qfp,htr,not_lt.mpr hprod.le,hb]
  ·have hrt : r<t := lt_of_le_of_ne (le_of_not_gt htr) ht.symm
   have hprod := mul_pos hb (sub_pos.mpr hrt)
   simp [Ze,Qdu,Qgi,htr,hprod,hb]
theorem QkZ (n : ℕ) (r b : Fin n → ℝ)
  (hr : StrictMono r) (hb : ∀ i, b i ≠ 0) (h0 : ∀ i, r i ≠ 0) (h1 : ∀ i, r i ≠ 1) :
  (∑ i, if 0<r i ∧ r i<1 then Qeq (b i) *
   (∏ j, if j=i then 1 else Ze (b j*(r i-r j))) else 0) =
   (∏ i, Ze (b i*(1-r i))) - ∏ i, Ze (b i*(0-r i)) := by
 have hh := Qm5 n r (fun i => Qfp (b i)) (fun i => Qgi (b i)) hr h0 h1
 have he : ∀ i : Fin n, Qfe r (fun i => Qfp (b i)) (fun i => Qgi (b i)) i =
   if 0<r i ∧ r i<1 then Qeq (b i) *
    (∏ j, if j=i then 1 else Ze (b j*(r i-r j))) else 0 := by
  intro i
  unfold Qfe
  rw [QlF]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hji : j=i
  ·simp [hji]
  ·rw [if_neg hji,if_neg hji]
   exact (QdR (b j) (r j) (r i) (hb j) (hr.injective.ne (Ne.symm hji))).symm
 simp_rw [he] at hh
 rw [hh]
 congr 1
 ·apply Finset.prod_congr rfl
  intro i hi
  exact (QdR (b i) (r i) 1 (hb i) (h1 i).symm).symm
 ·apply Finset.prod_congr rfl
  intro i hi
  exact (QdR (b i) (r i) 0 (hb i) (h0 i).symm).symm
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Classical
theorem Qff (a b c : Plane) (t : ℝ) :
  Xd b c (Qk a b t) = (1-t)*Xd a b c := by
 dsimp [Xd,QG,Qk]
 ring
theorem QgZ (a b c : Plane) (t : ℝ) :
  Xd c a (Qk a b t) = t*Xd a b c := by
 dsimp [Xd,QG,Qk]
 ring
theorem Qj6 (a b c d e : Plane)
  (harea : 0 < Xd a b c) (hn : QG (b-a) (e-d) ≠ 0) :
  (0 < Xd b c (Qk d e (Xc a b d e)) ↔
   XO a b d e < 1) ∧
  (0 < Xd c a (Qk d e (Xc a b d e)) ↔
   0 < XO a b d e) := by
 rw [← QaB a b d e hn,
  Qff, QgZ]
 constructor
 ·rw [mul_pos_iff_of_pos_right harea]
  constructor <;> intro h <;> linarith
 ·exact mul_pos_iff_of_pos_right harea
theorem QbR (a b c d e : Plane)
  (harea : 0 < Xd a b c) (hn : QG (b-a) (e-d) ≠ 0) :
  Qt a b d e =
   if 0 < Xc a b d e ∧ Xc a b d e < 1 then
    Qeq (QG (b-a) (e-d)) *
     (Ze (Xd b c (Qk d e (Xc a b d e))) *
      Ze (Xd c a (Qk d e (Xc a b d e))))
   else 0 := by
 obtain ⟨hleft,hright⟩ := Qj6 a b c d e harea hn
 rw [Qt, W2 a b d e hn]
 simp only [Set.mem_Ioo,Ze,hleft,hright]
 by_cases hu : 0 < Xc a b d e ∧ Xc a b d e < 1
 ·by_cases ht0 : 0 < XO a b d e <;>
   by_cases ht1 : XO a b d e < 1 <;>
   simp [hu,ht0,ht1,Qeq]
 ·simp [hu]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
theorem QjM (n : ℕ) (r : Fin n → ℝ) (hr : Function.Injective r) :
  ∃ e : Equiv.Perm (Fin n), StrictMono (r ∘ e) := by
 let e := @Fintype.orderIsoFinOfCardEq (Fin n) (LinearOrder.lift' r hr)
  inferInstance n (Fintype.card_fin n)
 refine ⟨e.toEquiv, ?_⟩
 intro i j hij
 exact @OrderIso.strictMono (Fin n) (Fin n) inferInstance
  (LinearOrder.lift' r hr).toPreorder e i j hij
theorem Qhq (n : ℕ) (r b : Fin n → ℝ)
  (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0) (h0 : ∀ i, r i ≠ 0) (h1 : ∀ i, r i ≠ 1) :
  (∑ i, if 0<r i ∧ r i<1 then Qeq (b i) *
   (∏ j, if j=i then 1 else Ze (b j*(r i-r j))) else 0) =
   (∏ i, Ze (b i*(1-r i))) - ∏ i, Ze (b i*(0-r i)) := by
 obtain ⟨e,he⟩ := QjM n r hr
 have h := QkZ n (r ∘ e) (b ∘ e) he
  (fun i => hb (e i)) (fun i => h0 (e i)) (fun i => h1 (e i))
 simp only [Function.comp_apply] at h
 have hprod : ∀ i, (∏ j : Fin n, if j=i then (1 : ℝ) else
   Ze (b (e j)*(r (e i)-r (e j)))) =
   ∏ j : Fin n, if j=e i then 1 else Ze (b j*(r (e i)-r j)) := by
  intro i
  rw [← Equiv.prod_comp e (fun j => if j=e i then (1 : ℝ) else Ze (b j*(r (e i)-r j)))]
  simp only [e.injective.eq_iff]
 simp_rw [hprod] at h
 rw [Equiv.sum_comp e (fun i => if 0<r i ∧ r i<1 then Qeq (b i) *
   (∏ j, if j=i then 1 else Ze (b j*(r i-r j))) else 0),
  Equiv.prod_comp e (fun i => Ze (b i*(1-r i))),
  Equiv.prod_comp e (fun i => Ze (b i*(0-r i)))] at h
 exact h
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
def Qm (v w : ℕ → Plane) (n m : ℕ) : ℝ :=
 ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
  Qt (v i) (v (i+1)) (w j) (w (j+1))
theorem Wf (v w : ℕ → Plane) (n m : ℕ) :
  Qm w v m n = -Qm v w n m := by
 unfold Qm
 rw [Finset.sum_comm]
 calc
  _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
    -Qt (v i) (v (i+1)) (w j) (w (j+1)) := by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   exact WB _ _ _ _
  _ = _ := by simp only [Finset.sum_neg_distrib]
theorem Qh6 (f : ℕ → ℝ) (n : ℕ) :
  (∑ i ∈ Finset.range n, (f i-f (i+1))) = f 0-f n := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [Finset.sum_range_succ,ih]
  ring
def Zo (o a b c d : Plane) : ℝ :=
 Qt o a c d + Qt a b c d + Qt b o c d
theorem QjN (v : ℕ → Plane) (n : ℕ) (hv : v n = v 0)
  (o c d : Plane) :
  (∑ i ∈ Finset.range n, Zo o (v i) (v (i+1)) c d) =
   ∑ i ∈ Finset.range n, Qt (v i) (v (i+1)) c d := by
 unfold Zo
 have hrev : ∀ i, Qt (v (i+1)) o c d = -Qt o (v (i+1)) c d :=
  fun i => Wq o (v (i+1)) c d
 simp only [hrev, Finset.sum_add_distrib]
 have htele := Qh6 (fun i => Qt o (v i) c d) n
 rw [hv,sub_self] at htele
 rw [Finset.sum_sub_distrib] at htele
 rw [Finset.sum_neg_distrib]
 linarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators Classical
def ZT (a b c : Plane) : Fin 3 → Plane := ![a,b,c]
def WO (a b c : Plane) : Fin 3 → Plane := ![b,c,a]
def QbS (a b c z : Plane) : ℝ :=
 ∏ i : Fin 3, Ze (Xd (ZT a b c i) (WO a b c i) z)
theorem Qaq (a b c : Plane) : Xd b c a = Xd a b c := by
 dsimp [Xd,QG]
 ring
theorem Qgj (a b c d : Plane) (hn : QG (b-a) (d-c) ≠ 0) (t : ℝ) :
  Xd a b (Qk c d t) =
   QG (b-a) (d-c) * (t-Xc a b c d) := by
 rw [Qh5]
 change (1-t)*Xd a b c+t*Xd a b d =
  QG (b-a) (d-c)*(t-(-Xd a b c / QG (b-a) (d-c)))
 field_simp
 linear_combination t * (Qgh a b c d)
theorem Qja (a b c d e : Plane)
  (harea : 0 < Xd a b c)
  (hn : ∀ i : Fin 3, QG (WO a b c i-ZT a b c i) (e-d) ≠ 0)
  (hr : Function.Injective (fun i : Fin 3 =>
   Xc (ZT a b c i) (WO a b c i) d e))
  (h0 : ∀ i : Fin 3, Xc (ZT a b c i) (WO a b c i) d e ≠ 0)
  (h1 : ∀ i : Fin 3, Xc (ZT a b c i) (WO a b c i) d e ≠ 1) :
  Zo a b c d e = QbS a b c e-QbS a b c d := by
 let r := fun i : Fin 3 => Xc (ZT a b c i) (WO a b c i) d e
 let b' := fun i : Fin 3 => QG (WO a b c i-ZT a b c i) (e-d)
 have hf (i : Fin 3) (t : ℝ) : b' i*(t-r i) =
   Xd (ZT a b c i) (WO a b c i) (Qk d e t) :=
  (Qgj _ _ d e (hn i) t).symm
 have hc1 : 0 < Xd b c a := by rwa [Qaq]
 have hc2 : 0 < Xd c a b := by rwa [Qaq,Qaq]
 have hs (i : Fin 3) :
   Qt (ZT a b c i) (WO a b c i) d e =
    if 0<r i ∧ r i<1 then Qeq (b' i) *
     (∏ j : Fin 3, if j=i then 1 else Ze
      (Xd (ZT a b c j) (WO a b c j) (Qk d e (r i)))) else 0 := by
  fin_cases i
  ·simpa [r,b',ZT,WO,Fin.prod_univ_succ] using
    QbR a b c d e harea (hn 0)
  ·simpa [r,b',ZT,WO,Fin.prod_univ_succ,mul_comm] using
    QbR b c a d e hc1 (hn 1)
  ·simpa [r,b',ZT,WO,Fin.prod_univ_succ] using
    QbR c a b d e hc2 (hn 2)
 have h := Qhq 3 r b' hr hn h0 h1
 simp_rw [hf] at h
 simp only [Qcd,Qbl] at h
 calc
  Zo a b c d e =
    ∑ i : Fin 3, Qt (ZT a b c i) (WO a b c i) d e := by
   simp [Zo,ZT,WO,Fin.sum_univ_succ]
   ring
  _ = _ := by simpa only [hs,QbS] using h
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qay (a b c d e : Plane) : Prop :=
 (∀ i : Fin 3, QG (WO a b c i-ZT a b c i) (e-d) ≠ 0) ∧
 (∀ i : Fin 3, Xd d e (ZT a b c i) ≠ 0) ∧
 (∀ i : Fin 3, Xd (ZT a b c i) (WO a b c i) d ≠ 0 ∧
  Xd (ZT a b c i) (WO a b c i) e ≠ 0)
theorem QcK (a b c d e : Plane)
  (ha : Xd a b c ≠ 0) (h₀ : QG (b-a) (e-d) ≠ 0)
  (h₁ : QG (c-b) (e-d) ≠ 0) (hb : Xd d e b ≠ 0) :
  Xc a b d e ≠ Xc b c d e := by
 intro heq
 have hz : Xd b c (Qk a b (XO a b d e)) = 0 := by
  rw [QaB a b d e h₀,heq,
   ← QaB b c d e h₁,Qab]
 rw [Qff] at hz
 have ht : XO a b d e = 1 := by
  have := (mul_eq_zero.mp hz).resolve_right ha
  linarith
 have hp := QaB a b d e h₀
 rw [ht,Qcd] at hp
 apply hb
 rw [hp,Qab]
theorem Qj7 (a b c d : Plane)
  (hn : QG (b-a) (d-c) ≠ 0) (hc : Xd a b c ≠ 0) :
  Xc a b c d ≠ 0 := by
 intro h
 have hh := Qgj a b c d hn 0
 rw [h,Qbl] at hh
 apply hc
 simpa using hh
theorem Qkt (a b c d : Plane)
  (hn : QG (b-a) (d-c) ≠ 0) (hd : Xd a b d ≠ 0) :
  Xc a b c d ≠ 1 := by
 intro h
 have hh := Qgj a b c d hn 1
 rw [h,Qcd] at hh
 apply hd
 simpa using hh
theorem Qj8 (a b c d e : Plane) (ha : Xd a b c ≠ 0)
  (h : Qay a b c d e) :
  Function.Injective (fun i : Fin 3 =>
   Xc (ZT a b c i) (WO a b c i) d e) := by
 have h₀ := QcK a b c d e ha (h.1 0) (h.1 1) (h.2.1 1)
 have ha₁ : Xd b c a ≠ 0 := by rwa [Qaq]
 have ha₂ : Xd c a b ≠ 0 := by rwa [Qaq,Qaq]
 have h₁ := QcK b c a d e ha₁ (h.1 1) (h.1 2) (h.2.1 2)
 have h₂ := QcK c a b d e ha₂ (h.1 2) (h.1 0) (h.2.1 0)
 intro i j hij
 fin_cases i <;> fin_cases j <;> simp_all [ZT,WO]
theorem QcH (a b c d e : Plane)
  (ha : 0 < Xd a b c) (h : Qay a b c d e) :
  Zo a b c d e = QbS a b c e-QbS a b c d := by
 exact Qja a b c d e ha h.1
  (Qj8 a b c d e (ne_of_gt ha) h)
  (fun i => Qj7 _ _ _ _ (h.1 i) (h.2.2 i).1)
  (fun i => Qkt _ _ _ _ (h.1 i) (h.2.2 i).2)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators Classical
theorem W0 (a b c : Plane) : Xd b a c = -Xd a b c := by
 dsimp [Xd,QG]
 ring
theorem Qdv (a b c d : Plane) : QG (a-b) (d-c) = -QG (b-a) (d-c) := by
 dsimp [QG]
 ring
theorem QjO (a b c d e : Plane)
  (h : Qay a b c d e) : Qay a c b d e := by
 refine ⟨?_,?_,?_⟩
 ·intro i
  fin_cases i
  ·change QG (c-a) (e-d) ≠ 0
   rw [Qdv c a d e]
   exact neg_ne_zero.mpr (h.1 2)
  ·change QG (b-c) (e-d) ≠ 0
   rw [Qdv b c d e]
   exact neg_ne_zero.mpr (h.1 1)
  ·change QG (a-b) (e-d) ≠ 0
   rw [Qdv a b d e]
   exact neg_ne_zero.mpr (h.1 0)
 ·intro i
  fin_cases i
  ·exact h.2.1 0
  ·exact h.2.1 2
  ·exact h.2.1 1
 ·intro i
  fin_cases i
  ·change Xd a c d ≠ 0 ∧ Xd a c e ≠ 0
   rw [W0 c a d,W0 c a e]
   exact ⟨neg_ne_zero.mpr (h.2.2 2).1,neg_ne_zero.mpr (h.2.2 2).2⟩
  ·change Xd c b d ≠ 0 ∧ Xd c b e ≠ 0
   rw [W0 b c d,W0 b c e]
   exact ⟨neg_ne_zero.mpr (h.2.2 1).1,neg_ne_zero.mpr (h.2.2 1).2⟩
  ·change Xd b a d ≠ 0 ∧ Xd b a e ≠ 0
   rw [W0 a b d,W0 a b e]
   exact ⟨neg_ne_zero.mpr (h.2.2 0).1,neg_ne_zero.mpr (h.2.2 0).2⟩
theorem Qiz (a b c d e : Plane) :
  Zo a c b d e = -Zo a b c d e := by
 unfold Zo
 rw [Wq c a d e,
  Wq b c d e,Wq a b d e]
 ring
def Qac (a b c z : Plane) : ℝ :=
 if 0 < Xd a b c then QbS a b c z else -QbS a c b z
theorem QiU (a b c d e : Plane) (ha : Xd a b c ≠ 0)
  (h : Qay a b c d e) :
  Zo a b c d e =
   Qac a b c e-Qac a b c d := by
 rcases lt_or_gt_of_ne ha with ha | ha
 ·have hac : 0 < Xd a c b := by
   rw [Qaq b a c,W0]
   exact neg_pos.mpr ha
  have hh := QcH a c b d e hac (QjO a b c d e h)
  rw [Qiz] at hh
  simp only [Qac,not_lt.mpr ha.le,ite_false]
  linarith
 ·simpa only [Qac,ha,ite_true] using QcH a b c d e ha h
theorem QfX (a b c : Plane) (ha : Xd a b c ≠ 0)
  (w : ℕ → Plane) (m : ℕ) (hw : w m = w 0)
  (h : ∀ j ∈ Finset.range m, Qay a b c (w j) (w (j+1))) :
  (∑ j ∈ Finset.range m, Zo a b c (w j) (w (j+1))) = 0 := by
 have hs := Qh6 (fun j => Qac a b c (w j)) m
 rw [hw,sub_self,Finset.sum_sub_distrib] at hs
 calc
  _ = ∑ j ∈ Finset.range m,
    (Qac a b c (w (j+1))-Qac a b c (w j)) := by
   apply Finset.sum_congr rfl
   intro j hj
   exact QiU a b c _ _ ha (h j hj)
  _ = 0 := by rw [Finset.sum_sub_distrib]; linarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QjP (v w : ℕ → Plane) (n m : ℕ)
  (hv : ∀ i : Fin n, v (i.val+1) ≠ v i.val)
  (hw : ∀ j : Fin m, w (j.val+1) ≠ w j.val)
  (hvw : ∀ i : Fin (n+1), ∀ j : Fin (m+1), w j.val ≠ v i.val) :
  ∃ o : Plane,
   (∀ i : Fin n, Xd o (v i.val) (v (i.val+1)) ≠ 0) ∧
   (∀ j : Fin m, Xd (w j.val) (w (j.val+1)) o ≠ 0) ∧
   (∀ i : Fin (n+1), ∀ j : Fin m, QG (v i.val-o) (w (j.val+1)-w j.val) ≠ 0) ∧
   (∀ i : Fin (n+1), ∀ j : Fin (m+1), Xd o (v i.val) (w j.val) ≠ 0) := by
 let ι := (Fin n ⊕ Fin m) ⊕ ((Fin (n+1) × Fin m) ⊕ (Fin (n+1) × Fin (m+1)))
 let base : ι → Plane
  | .inl (.inl i) => v i.val
  | .inl (.inr j) => w j.val
  | .inr (.inl (i,_)) => v i.val
  | .inr (.inr (i,_)) => v i.val
 let direction : ι → Plane
  | .inl (.inl i) => v (i.val+1)-v i.val
  | .inl (.inr j) => w (j.val+1)-w j.val
  | .inr (.inl (_,j)) => w (j.val+1)-w j.val
  | .inr (.inr (i,j)) => w j.val-v i.val
 have hd : ∀ k, direction k ≠ 0 := by
  rintro ((i|j)|(⟨i,j⟩|⟨i,j⟩))
  ·exact sub_ne_zero.mpr (hv i)
  ·exact sub_ne_zero.mpr (hw j)
  ·exact sub_ne_zero.mpr (hw j)
  ·exact sub_ne_zero.mpr (hvw i j)
 obtain ⟨o,_,ho⟩ := QfI base direction hd (0 : Plane) 1 (by norm_num)
 refine ⟨o,?_,?_,?_,?_⟩
 ·intro i
  rw [← Qaq o (v i.val) (v (i.val+1))]
  change QG (v (i.val+1)-v i.val) (o-v i.val) ≠ 0
  rw [Qce]
  exact neg_ne_zero.mpr (ho (.inl (.inl i)))
 ·intro j
  change QG (w (j.val+1)-w j.val) (o-w j.val) ≠ 0
  rw [Qce]
  exact neg_ne_zero.mpr (ho (.inl (.inr j)))
 ·intro i j
  rw [Qdv (v i.val) o (w j.val) (w (j.val+1))]
  exact neg_ne_zero.mpr (ho (.inr (.inl (i,j))))
 ·intro i j
  rw [← Qaq o (v i.val) (w j.val)]
  change QG (w j.val-v i.val) (o-v i.val) ≠ 0
  rw [Qce]
  exact neg_ne_zero.mpr (ho (.inr (.inr (i,j))))
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
theorem Qg0 (v w : ℕ → Plane) (n m : ℕ)
  (hv : v n = v 0) (hw : w m = w 0) (o : Plane)
  (ha : ∀ i ∈ Finset.range n, Xd o (v i) (v (i+1)) ≠ 0)
  (hp : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range m,
   Qay o (v i) (v (i+1)) (w j) (w (j+1))) :
  Qm v w n m = 0 := by
 unfold Qm
 calc
  _ = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
    Qt (v i) (v (i+1)) (w j) (w (j+1)) := Finset.sum_comm
  _ = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
    Zo o (v i) (v (i+1)) (w j) (w (j+1)) := by
   apply Finset.sum_congr rfl
   intro j hj
   exact (QjN v n hv o _ _).symm
  _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
    Zo o (v i) (v (i+1)) (w j) (w (j+1)) := Finset.sum_comm
  _ = 0 := by
   apply Finset.sum_eq_zero
   intro i hi
   exact QfX o _ _ (ha i hi) w m hw (hp i hi)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def QiQ (v w : ℕ → Plane) (n m : ℕ) : Prop :=
 (∀ i : Fin n, ∀ j : Fin m, QG (v (i.val+1)-v i.val) (w (j.val+1)-w j.val) ≠ 0) ∧
 (∀ i : Fin (n+1), ∀ j : Fin m, Xd (w j.val) (w (j.val+1)) (v i.val) ≠ 0) ∧
 (∀ i : Fin n, ∀ j : Fin (m+1), Xd (v i.val) (v (i.val+1)) (w j.val) ≠ 0)
theorem QeY (v w : ℕ → Plane) (n m : ℕ)
  (hc : v n = v 0) (hd : w m = w 0)
  (hv : ∀ i : Fin n, v (i.val+1) ≠ v i.val)
  (hw : ∀ j : Fin m, w (j.val+1) ≠ w j.val)
  (hvw : ∀ i : Fin (n+1), ∀ j : Fin (m+1), w j.val ≠ v i.val)
  (hp : QiQ v w n m) : Qm v w n m = 0 := by
 obtain ⟨o,ha,hb,hpar,hcorn⟩ := QjP v w n m hv hw hvw
 apply Qg0 v w n m hc hd o
 ·intro i hi
  exact ha ⟨i,Finset.mem_range.mp hi⟩
 ·intro i hi j hj
  have hin := Finset.mem_range.mp hi
  have hjm := Finset.mem_range.mp hj
  let ii : Fin n := ⟨i,Finset.mem_range.mp hi⟩
  let jj : Fin m := ⟨j,Finset.mem_range.mp hj⟩
  let i₀ : Fin (n+1) := ⟨i,by omega⟩
  let i₁ : Fin (n+1) := ⟨i+1,by omega⟩
  let j₀ : Fin (m+1) := ⟨j,by omega⟩
  let j₁ : Fin (m+1) := ⟨j+1,by omega⟩
  refine ⟨?_,?_,?_⟩
  ·intro k
   fin_cases k
   ·exact hpar i₀ jj
   ·exact hp.1 ii jj
   ·change QG (o-v (i+1)) (w (j+1)-w j) ≠ 0
    rw [Qdv o (v (i+1)) (w j) (w (j+1))]
    exact neg_ne_zero.mpr (hpar i₁ jj)
  ·intro k
   fin_cases k
   ·exact hb jj
   ·exact hp.2.1 i₀ jj
   ·exact hp.2.1 i₁ jj
  ·intro k
   fin_cases k
   ·exact ⟨hcorn i₀ j₀,hcorn i₀ j₁⟩
   ·exact ⟨hp.2.2 ii j₀,hp.2.2 ii j₁⟩
   ·change Xd (v (i+1)) o (w j) ≠ 0 ∧ Xd (v (i+1)) o (w (j+1)) ≠ 0
    rw [W0 o _ _,W0 o _ _]
    exact ⟨neg_ne_zero.mpr (hcorn i₁ j₀),neg_ne_zero.mpr (hcorn i₁ j₁)⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qh7 {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (p : ι → Plane) (q : ν → Plane) (a v : κ → Plane)
  (hv : ∀ k, v k ≠ 0) (hpq : ∀ i j, q j ≠ p i)
  (z : Plane) (ε : ℝ) (hε : 0 < ε) :
  ∃ x : Plane, dist x z < ε ∧
   (∀ i, x ≠ p i) ∧ (∀ j, q j ≠ x) ∧
   (∀ k, QG (x-a k) (v k) ≠ 0) ∧
   (∀ i k, QG (x-p i) (v k) ≠ 0) ∧
   (∀ i j, Xd (p i) x (q j) ≠ 0) := by
 let J := κ ⊕ (ν ⊕ (ι ⊕ ((ι × κ) ⊕ (ι × ν))))
 let base : J → Plane
  | .inl k => a k
  | .inr (.inl j) => q j
  | .inr (.inr (.inl i)) => p i
  | .inr (.inr (.inr (.inl (i,_)))) => p i
  | .inr (.inr (.inr (.inr (i,_)))) => p i
 let direction : J → Plane
  | .inl k => v k
  | .inr (.inl _) => (1,0)
  | .inr (.inr (.inl _)) => (1,0)
  | .inr (.inr (.inr (.inl (_,k)))) => v k
  | .inr (.inr (.inr (.inr (i,j)))) => q j-p i
 have hd : ∀ k, direction k ≠ 0 := by
  rintro (k|(j|(i|(⟨i,k⟩|⟨i,j⟩))))
  ·exact hv k
  ·norm_num [direction]
  ·norm_num [direction]
  ·exact hv k
  ·exact sub_ne_zero.mpr (hpq i j)
 obtain ⟨x,hx,havoid⟩ := QfI base direction hd z ε hε
 refine ⟨x,hx,?_,?_,?_,?_,?_⟩
 ·intro i heq
  have hh := havoid (.inr (.inr (.inl i)))
  simp [base,direction,heq,QG] at hh
 ·intro j heq
  have hh := havoid (.inr (.inl j))
  simp [base,direction,← heq,QG] at hh
 ·intro k
  exact havoid (.inl k)
 ·intro i k
  exact havoid (.inr (.inr (.inr (.inl (i,k)))))
 ·intro i j
  exact havoid (.inr (.inr (.inr (.inr (i,j)))))
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qfh {κ ν : Type*} [Fintype κ] [Fintype ν]
  (q : ν → Plane) (a v : κ → Plane) (hv : ∀ k, v k ≠ 0)
  (n : ℕ) (z : Fin n → Plane) (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i) :
  ∃ p : Fin n → Plane, (∀ i, dist (p i) (z i) < ε i) ∧ Function.Injective p ∧
   (∀ i j, q j ≠ p i) ∧
   (∀ i k, QG (p i-a k) (v k) ≠ 0) ∧
   (∀ i j, i ≠ j → ∀ k, QG (p j-p i) (v k) ≠ 0) ∧
   (∀ i j, i ≠ j → ∀ l, Xd (p i) (p j) (q l) ≠ 0) := by
 induction n with
 | zero =>
  refine ⟨Fin.elim0,?_,?_,?_,?_,?_,?_⟩ <;> intro i <;> exact Fin.elim0 i
 | succ n ih =>
  obtain ⟨p,hp,hinj,hpq,hline,hpar,hcorn⟩ :=
   ih (fun i => z i.succ) (fun i => ε i.succ) (fun i => hε i.succ)
  obtain ⟨x,hx,hxp,hxq,hxl,hxpar,hxcorn⟩ :=
   Qh7 p q a v hv hpq (z 0) (ε 0) (hε 0)
  refine ⟨Fin.cons x p,?_,?_,?_,?_,?_,?_⟩
  ·intro i
   refine Fin.cases ?_ (fun i => ?_) i
   ·exact hx
   ·exact hp i
  ·apply Fin.cons_injective_of_injective _ hinj
   rintro ⟨i,hi⟩
   exact hxp i hi.symm
  ·intro i
   refine Fin.cases ?_ (fun i => ?_) i
   ·exact hxq
   ·exact hpq i
  ·intro i
   refine Fin.cases ?_ (fun i => ?_) i
   ·exact hxl
   ·exact hline i
  ·intro i
   refine Fin.cases ?_ (fun i => ?_) i
   ·intro j
    refine Fin.cases ?_ (fun j => ?_) j
    ·intro h
     exact False.elim (h rfl)
    ·intro _ k
     change QG (p j-x) (v k) ≠ 0
     have hh : QG (p j-x) (v k) = -QG (x-p j) (v k) := by
      dsimp [QG]
      ring
     rw [hh]
     exact neg_ne_zero.mpr (hxpar j k)
   ·intro j
    refine Fin.cases ?_ (fun j => ?_) j
    ·intro _ k
     exact hxpar i k
    ·intro hij k
     exact hpar i j (fun h => hij (congrArg Fin.succ h)) k
  ·intro i
   refine Fin.cases ?_ (fun i => ?_) i
   ·intro j
    refine Fin.cases ?_ (fun j => ?_) j
    ·intro h
     exact False.elim (h rfl)
    ·intro _ l
     change Xd x (p j) (q l) ≠ 0
     rw [W0]
     exact neg_ne_zero.mpr (hxcorn j l)
   ·intro j
    refine Fin.cases ?_ (fun j => ?_) j
    ·intro _ l
     exact hxcorn i l
    ·intro hij l
     exact hcorn i j (fun h => hij (congrArg Fin.succ h)) l
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology Classical
def Xg (a b c d : Plane) : Prop :=
 ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1,
  Qk a b t = Qk c d u
theorem QcU (a b c d : Plane) (h : Xl a b c d) :
  Xg a b c d := by
 obtain ⟨_,t,ht,u,hu,he⟩ := h
 exact ⟨t,⟨ht.1.le,ht.2.le⟩,u,⟨hu.1.le,hu.2.le⟩,he⟩
theorem QbT (c d : Plane) :
  IsClosed {ab : Plane × Plane | Xg ab.1 ab.2 c d} := by
 let P := (Plane × Plane) × (unitInterval × unitInterval)
 let S : Set P := {x | Qk x.1.1 x.1.2 x.2.1.val = Qk c d x.2.2.val}
 have hS : IsClosed S := by
  apply isClosed_eq
  ·dsimp [Qk]
   fun_prop
  ·dsimp [Qk]
   fun_prop
 have hproj := (isClosedMap_fst_of_compactSpace : IsClosedMap (Prod.fst : P → Plane × Plane)) S hS
 have heq : Prod.fst '' S = {ab : Plane × Plane | Xg ab.1 ab.2 c d} := by
  ext ab
  constructor
  ·rintro ⟨⟨ab',t,u⟩,hx,h⟩
   change ab'=ab at h
   subst ab'
   exact ⟨t.val,t.property,u.val,u.property,hx⟩
  ·rintro ⟨t,ht,u,hu,h⟩
   exact ⟨(ab,(⟨t,ht⟩,⟨u,hu⟩)),h,rfl⟩
 rwa [heq] at hproj
theorem Qcu (a b c d : Plane)
  (h : Xl a b c d) :
  ∀ᶠ ab : Plane × Plane in 𝓝 (a,b),
   Qt ab.1 ab.2 c d = Qt a b c d := by
 have hD : Continuous (fun ab : Plane × Plane => QG (ab.2-ab.1) (d-c)) := by
  dsimp [QG]
  fun_prop
 have hF : ContinuousAt (fun ab : Plane × Plane => XO ab.1 ab.2 c d) (a,b) := by
  apply ContinuousAt.div
  ·dsimp [QG]
   fun_prop
  ·exact hD.continuousAt
  ·exact h.1
 have hS : ContinuousAt (fun ab : Plane × Plane => Xc ab.1 ab.2 c d) (a,b) := by
  apply ContinuousAt.div
  ·dsimp [QG]
   fun_prop
  ·exact hD.continuousAt
  ·exact h.1
 obtain ⟨ht,hu⟩ := (W2 a b c d h.1).mp h
 have ht' := hF.eventually (isOpen_Ioo.mem_nhds ht)
 have hu' := hS.eventually (isOpen_Ioo.mem_nhds hu)
 by_cases hpos : 0 < QG (b-a) (d-c)
 ·have hd' : ∀ᶠ ab : Plane × Plane in 𝓝 (a,b), 0 < QG (ab.2-ab.1) (d-c) :=
   continuousAt_const.eventually_lt hD.continuousAt hpos
  filter_upwards [ht',hu',hd'] with ab ht hu hd
  have hc := (W2 ab.1 ab.2 c d (ne_of_gt hd)).mpr ⟨ht,hu⟩
  simp [Qt,h,hc,hpos,hd]
 ·have hneg : QG (b-a) (d-c) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h.1
  have hd' : ∀ᶠ ab : Plane × Plane in 𝓝 (a,b), QG (ab.2-ab.1) (d-c) < 0 :=
   hD.continuousAt.eventually_lt continuousAt_const hneg
  filter_upwards [ht',hu',hd'] with ab ht hu hd
  have hc := (W2 ab.1 ab.2 c d (ne_of_lt hd)).mpr ⟨ht,hu⟩
  simp [Qt,h,hc,hpos,not_lt.mpr hd.le]
def Q8 (a b c d : Plane) : Prop :=
 ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
  Qk a b t = Qk c d u →
   QG (b-a) (d-c) ≠ 0 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ u ∈ Set.Ioo (0 : ℝ) 1
theorem Qer (a b c d : Plane) (h : Q8 a b c d) :
  ∀ᶠ ab : Plane × Plane in 𝓝 (a,b),
   Qt ab.1 ab.2 c d = Qt a b c d := by
 by_cases hc : Xl a b c d
 ·exact Qcu a b c d hc
 ·have hn : ¬ Xg a b c d := by
   rintro ⟨t,ht,u,hu,he⟩
   obtain ⟨hd,ht',hu'⟩ := h t ht u hu he
   exact hc ⟨hd,t,ht',u,hu',he⟩
  have hevent := (QbT c d).isOpen_compl.mem_nhds
   (show (a,b) ∈ {ab : Plane × Plane | Xg ab.1 ab.2 c d}ᶜ from hn)
  filter_upwards [hevent] with ab hab
  have hn' : ¬ Xl ab.1 ab.2 c d :=
   fun hx => hab (QcU _ _ _ _ hx)
  simp [Qt,hc,hn']
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Xx {ι : Type*} (S : Finset ι) (f : ι → ℝ)
  (hf : ∀ i ∈ S, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε < f i := by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,by norm_num,by simp⟩
 | @insert i S hi ih =>
  obtain ⟨ε,hε,hbound⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hfi := hf i (Finset.mem_insert_self i S)
  refine ⟨min (ε/2) (f i/2),lt_min (by linarith) (by linarith),?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  ·exact (min_le_right _ _).trans_lt (by linarith)
  ·exact (min_le_left _ _).trans_lt (by have hh := hbound j hj; linarith)
theorem Qk0 {ι : Type*} [Fintype ι] [DecidableEq ι]
  (node : ι → ℝ) (hn : Function.Injective node) :
  ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → ε < |node i-node j| := by
 obtain ⟨ε,hε,hb⟩ := Xx
  (Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2))
  (fun ij => |node ij.1-node ij.2|) (by
   intro ij hij
   exact abs_pos.mpr (sub_ne_zero.mpr (hn.ne (Finset.mem_filter.mp hij).2)))
 exact ⟨ε,hε,fun i j hij => hb (i,j) (by simpa using hij)⟩
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Classical BigOperators
theorem Qb1 (v w : ℕ → Plane) (n m : ℕ)
  (h : ∀ i : Fin n, ∀ j : Fin m,
   Q8 (v i.val) (v (i.val+1)) (w j.val) (w (j.val+1))) :
  ∃ ε : ℝ, 0 < ε ∧ ∀ v' : ℕ → Plane,
   (∀ i : Fin (n+1), dist (v' i.val) (v i.val) < ε) →
   Qm v' w n m = Qm v w n m := by
 have hh : ∀ ij : Fin n × Fin m, ∃ ε : ℝ, 0 < ε ∧
   ∀ ab : Plane × Plane, dist ab (v ij.1.val,v (ij.1.val+1)) < ε →
    Qt ab.1 ab.2 (w ij.2.val) (w (ij.2.val+1)) =
     Qt (v ij.1.val) (v (ij.1.val+1)) (w ij.2.val) (w (ij.2.val+1)) := by
  intro ij
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
   (Qer _ _ _ _ (h ij.1 ij.2))
  exact ⟨ε,hε,fun ab hab => he hab⟩
 choose radius hpos hstable using hh
 obtain ⟨ε,hε,hbound⟩ := Xx Finset.univ radius (fun ij _ => hpos ij)
 refine ⟨ε,hε,?_⟩
 intro v' hv'
 unfold Qm
 apply Finset.sum_congr rfl
 intro i hi
 apply Finset.sum_congr rfl
 intro j hj
 have hin := Finset.mem_range.mp hi
 have hjm := Finset.mem_range.mp hj
 let ii : Fin n := ⟨i,hin⟩
 let jj : Fin m := ⟨j,hjm⟩
 apply hstable (ii,jj) (v' i,v' (i+1))
 rw [Prod.dist_eq]
 exact (max_lt (hv' ⟨i,by omega⟩) (hv' ⟨i+1,by omega⟩)).trans (hbound (ii,jj) (Finset.mem_univ _))
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def QdL (n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt i hn⟩
def Qcv (n : ℕ) (hn : 0 < n) (p : Fin n → Plane) (i : ℕ) : Plane := p (QdL n hn i)
theorem QjJ (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i<n) :
  QdL n hn i = ⟨i,hi⟩ := by
 apply Fin.ext
 exact Nat.mod_eq_of_lt hi
theorem Ql9 (n : ℕ) (hn : 0 < n) : QdL n hn n = QdL n hn 0 := by
 apply Fin.ext
 simp [QdL]
theorem QeA (n : ℕ) (hn : 0 < n) (p : Fin n → Plane) :
  Qcv n hn p n = Qcv n hn p 0 := by
 exact congrArg p (Ql9 n hn)
theorem Qd6 (n : ℕ) (hn : 1 < n) (i : Fin n) :
  QdL n (by omega) (i.val+1) ≠ QdL n (by omega) i.val := by
 intro h
 have he := congrArg Fin.val h
 change (i.val+1)%n = i.val%n at he
 rw [Nat.mod_eq_of_lt i.isLt] at he
 by_cases hh : i.val+1=n
 ·rw [hh,Nat.mod_self] at he
  omega
 ·have hlt : i.val+1<n := by omega
  rw [Nat.mod_eq_of_lt hlt] at he
  omega
theorem Qh8 (n : ℕ) (hn : 0 < n) (v : ℕ → Plane) (hv : v n=v 0)
  (p : Fin n → Plane) (ε : ℝ) (hp : ∀ i, dist (p i) (v i.val) < ε) :
  ∀ i : Fin (n+1), dist (Qcv n hn p i.val) (v i.val) < ε := by
 intro i
 by_cases hi : i.val<n
 ·simpa only [Qcv,QjJ n hn i.val hi] using hp ⟨i.val,hi⟩
 ·have hin : i.val=n := by omega
  rw [hin,QeA,hv]
  simpa only [Qcv,QjJ n hn 0 hn] using hp ⟨0,hn⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QeJ (a c d : Plane) : Qt a a c d = 0 := by
 simp [Qt,Xl,QG]
theorem Qgk (v w : ℕ → Plane) (n m : ℕ)
  (hc : v n=v 0) (hd : w m=w 0)
  (hw : ∀ j : Fin m, w (j.val+1) ≠ w j.val)
  (ht : ∀ i : Fin n, ∀ j : Fin m,
   Q8 (v i.val) (v (i.val+1)) (w j.val) (w (j.val+1))) :
  Qm v w n m = 0 := by
 by_cases hn : 1<n
 ·have hn0 : 0<n := by omega
  obtain ⟨ε,hε,hstable⟩ := Qb1 v w n m ht
  obtain ⟨p,hnear,hinj,hpq,hline,hpar,hcorn⟩ := Qfh
   (fun j : Fin (m+1) => w j.val) (fun j : Fin m => w j.val)
   (fun j : Fin m => w (j.val+1)-w j.val) (fun j => sub_ne_zero.mpr (hw j))
   n (fun i => v i.val) (fun _ => ε) (fun _ => hε)
  let v' := Qcv n hn0 p
  have hclose : v' n=v' 0 := QeA n hn0 p
  have hv' (i : Fin n) : v' (i.val+1) ≠ v' i.val :=
   hinj.ne (Qd6 n hn i)
  have hpoint (i : Fin (n+1)) (j : Fin (m+1)) : w j.val ≠ v' i.val := hpq _ j
  have hposition : QiQ v' w n m := by
   refine ⟨?_,?_,?_⟩
   ·intro i j
    exact hpar _ _ (Ne.symm (Qd6 n hn i)) j
   ·intro i j
    change QG (w (j.val+1)-w j.val) (p (QdL n hn0 i.val)-w j.val) ≠ 0
    rw [Qce]
    exact neg_ne_zero.mpr (hline _ j)
   ·intro i j
    exact hcorn _ _ (Ne.symm (Qd6 n hn i)) j
  have hzero := QeY v' w n m hclose hd hv' hw hpoint hposition
  have heq := hstable v' (Qh8 n hn0 v hc p ε hnear)
  rwa [heq] at hzero
 ·have hn' : n=0 ∨ n=1 := by omega
  rcases hn' with rfl | rfl
  ·simp [Qm]
  ·simp only [Qm,Finset.sum_range_one]
   rw [hc]
   simp only [QeJ,Finset.sum_const_zero]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology Classical
theorem QhV (a b c d : Plane) (h : Xl a b c d) :
  Q8 a b c d := by
 obtain ⟨hn,t₀,ht₀,u₀,hu₀,he₀⟩ := h
 intro t ht u hu he
 obtain ⟨rfl,rfl⟩ := Wb a b c d hn t u t₀ u₀ he he₀
 exact ⟨hn,ht₀,hu₀⟩
theorem QaC (a b c d : Plane) (h : Q8 a b c d) :
  Q8 c d a b := by
 intro t ht u hu he
 obtain ⟨hn,hu',ht'⟩ := h u hu t ht he.symm
 refine ⟨?_,ht',hu'⟩
 rw [Qce]
 exact neg_ne_zero.mpr hn
theorem QdS (a b c d : Plane) (h : Q8 a b c d) :
  ∀ᶠ ab : Plane × Plane in 𝓝 (a,b), Q8 ab.1 ab.2 c d := by
 by_cases hc : Xl a b c d
 ·have hsign : Qt a b c d ≠ 0 := by
   unfold Qt
   rw [if_pos hc]
   split_ifs <;> norm_num
  filter_upwards [Qcu a b c d hc] with ab hab
  apply QhV
  by_contra hn
  have hz : Qt ab.1 ab.2 c d = 0 := by simp [Qt,hn]
  exact hsign (hab.symm.trans hz)
 ·have hn : ¬ Xg a b c d := by
   rintro ⟨t,ht,u,hu,he⟩
   obtain ⟨hd,ht',hu'⟩ := h t ht u hu he
   exact hc ⟨hd,t,ht',u,hu',he⟩
  have hevent := (QbT c d).isOpen_compl.mem_nhds
   (show (a,b) ∈ {ab : Plane × Plane | Xg ab.1 ab.2 c d}ᶜ from hn)
  filter_upwards [hevent] with ab hab
  intro t ht u hu he
  exact False.elim (hab ⟨t,ht,u,hu,he⟩)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Classical
theorem Qgl (v w : ℕ → Plane) (n m : ℕ)
  (h : ∀ i : Fin n, ∀ j : Fin m,
   Q8 (v i.val) (v (i.val+1)) (w j.val) (w (j.val+1))) :
  ∃ ε : ℝ, 0 < ε ∧ ∀ v' : ℕ → Plane,
   (∀ i : Fin (n+1), dist (v' i.val) (v i.val) < ε) →
   (∀ i : Fin n, ∀ j : Fin m,
    Q8 (v' i.val) (v' (i.val+1)) (w j.val) (w (j.val+1))) ∧
   Qm v' w n m = Qm v w n m := by
 have hh : ∀ ij : Fin n × Fin m, ∃ ε : ℝ, 0 < ε ∧
   ∀ ab : Plane × Plane, dist ab (v ij.1.val,v (ij.1.val+1)) < ε →
    Q8 ab.1 ab.2 (w ij.2.val) (w (ij.2.val+1)) := by
  intro ij
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
   (QdS _ _ _ _ (h ij.1 ij.2))
  exact ⟨ε,hε,fun ab hab => he hab⟩
 choose radius hpos hstable using hh
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun ij _ => hpos ij)
 obtain ⟨η,hη,hcount⟩ := Qb1 v w n m h
 refine ⟨min δ η,lt_min hδ hη,?_⟩
 intro v' hv'
 constructor
 ·intro i j
  apply hstable (i,j) (v' i.val,v' (i.val+1))
  rw [Prod.dist_eq]
  have h₀ := (hv' ⟨i.val,by omega⟩).trans_le (min_le_left δ η)
  have h₁ := (hv' ⟨i.val+1,by omega⟩).trans_le (min_le_left δ η)
  exact (max_lt h₀ h₁).trans (hbound (i,j) (Finset.mem_univ _))
 ·exact hcount v' (fun i => (hv' i).trans_le (min_le_right δ η))
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qhr (v w : ℕ → Plane) (n m : ℕ)
  (hc : v n=v 0) (hd : w m=w 0)
  (ht : ∀ i : Fin n, ∀ j : Fin m,
   Q8 (v i.val) (v (i.val+1)) (w j.val) (w (j.val+1))) :
  Qm v w n m = 0 := by
 by_cases hm : 1< m
 ·have hm0 : 0< m := by omega
  have hswap (j : Fin m) (i : Fin n) :
    Q8 (w j.val) (w (j.val+1)) (v i.val) (v (i.val+1)) :=
   QaC _ _ _ _ (ht i j)
  obtain ⟨ε,hε,hstable⟩ := Qgl w v m n hswap
  obtain ⟨p,hnear,hinj,_⟩ := Qfh
   (fun i : Fin 0 => (Fin.elim0 i : Plane)) (fun i : Fin 0 => (Fin.elim0 i : Plane))
   (fun i : Fin 0 => (Fin.elim0 i : Plane)) (fun i => Fin.elim0 i)
   m (fun i => w i.val) (fun _ => ε) (fun _ => hε)
  let w' := Qcv m hm0 p
  have hclose : w' m=w' 0 := QeA m hm0 p
  have hw' (j : Fin m) : w' (j.val+1) ≠ w' j.val := hinj.ne (Qd6 m hm j)
  obtain ⟨htrans,heq⟩ := hstable w' (Qh8 m hm0 w hd p ε hnear)
  have hzero := Qgk v w' n m hc hclose hw'
   (fun i j => QaC _ _ _ _ (htrans j i))
  have hrev := Wf v w' n m
  rw [hzero,neg_zero,heq] at hrev
  rw [Wf v w n m] at hrev
  exact neg_eq_zero.mp hrev
 ·have hm' : m=0 ∨ m=1 := by omega
  rcases hm' with rfl | rfl
  ·simp [Qm]
  ·have hz : Qm w v 1 n = 0 := by
    simp only [Qm,Finset.sum_range_one]
    rw [hd]
    simp only [QeJ,Finset.sum_const_zero]
   rw [Wf v w n 1] at hz
   exact neg_eq_zero.mp hz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
def QY (a b t : unitInterval) : unitInterval :=
 ⟨(1-t.val)*a.val+t.val*b.val,by
  constructor
  ·exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1)
    (mul_nonneg t.property.1 b.property.1)
  ·have h₀ := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr t.property.2)
   have h₁ := mul_le_mul_of_nonneg_left b.property.2 t.property.1
   linarith⟩
theorem QcM (a b t : unitInterval) (hab : a ≤ b) :
  a ≤ QY a b t ∧ QY a b t ≤ b := by
 have hab' : a.val ≤ b.val := hab
 have h₀ := mul_nonneg t.property.1 (sub_nonneg.mpr hab')
 have h₁ := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hab')
 change a.val ≤ (1-t.val)*a.val+t.val*b.val ∧ (1-t.val)*a.val+t.val*b.val ≤ b.val
 constructor <;> nlinarith
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Ww (a b : unitInterval) (hab : a < b)
  (t : unitInterval) (ht : a ≤ t ∧ t ≤ b) : ∃ u : unitInterval, QY a b u=t := by
 have hd : 0 < b.val-a.val := sub_pos.mpr hab
 have ht0 : 0 ≤ (t.val-a.val)/(b.val-a.val) := div_nonneg (sub_nonneg.mpr ht.1) hd.le
 have ht1 : (t.val-a.val)/(b.val-a.val) ≤ 1 :=
  (div_le_one hd).mpr (sub_le_sub_right (show t.val ≤ b.val from ht.2) a.val)
 refine ⟨⟨(t.val-a.val)/(b.val-a.val),ht0,ht1⟩,?_⟩
 apply Subtype.ext
 change (1-(t.val-a.val)/(b.val-a.val))*a.val+((t.val-a.val)/(b.val-a.val))*b.val=t.val
 field_simp
 ring
def QmL {a b : Plane} (γ : Path a b) (u v : unitInterval) : Path (γ u) (γ v) where
 toFun := fun t => γ (QY u v t)
 continuous_toFun := by
  apply γ.continuous.comp
  unfold QY
  fun_prop
 source' := by simp [QY]
 target' := by simp [QY]
theorem Qj9 {a b : Plane} (γ : Path a b) (u v : unitInterval) (huv : u < v) :
  Set.range (QmL γ u v)=γ '' Set.Icc u v := by
 apply Set.Subset.antisymm
 ·rintro x ⟨t,rfl⟩
  exact ⟨QY u v t,QcM u v t huv.le,rfl⟩
 ·rintro x ⟨t,ht,rfl⟩
  obtain ⟨s,hs⟩ := Ww u v huv t ht
  exact ⟨s,congrArg γ hs⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Qcw (a b t : unitInterval) (hab : a < b)
  (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
  a < QY a b t ∧ QY a b t < b := by
 have hab' : a.val < b.val := hab
 have ht0 : 0 < t.val := ht.1
 have ht1 : t.val < 1 := ht.2
 have h₀ := mul_pos ht0 (sub_pos.mpr hab')
 have h₁ := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hab')
 change a.val < (1-t.val)*a.val+t.val*b.val ∧ (1-t.val)*a.val+t.val*b.val < b.val
 constructor <;> nlinarith
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qb2 (t : unitInterval) : unitInterval := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def QbC (t : unitInterval) : unitInterval := ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem Qku : StrictMono Qb2 := by
 intro s t hst
 change s.val/2 < t.val/2
 exact div_lt_div_of_pos_right hst (by norm_num)
theorem Qka : StrictMono QbC := by
 intro s t hst
 change (1+s.val)/2 < (1+t.val)/2
 have hh : s.val < t.val := hst
 linarith
theorem QlG (a b t : unitInterval) :
  QY (Qb2 a) (Qb2 b) t=Qb2 (QY a b t) := by
 apply Subtype.ext
 change (1-t.val)*(a.val/2)+t.val*(b.val/2)=((1-t.val)*a.val+t.val*b.val)/2
 ring
theorem Qlf (a b t : unitInterval) :
  QY (QbC a) (QbC b) t=QbC (QY a b t) := by
 apply Subtype.ext
 change (1-t.val)*((1+a.val)/2)+t.val*((1+b.val)/2)=(1+((1-t.val)*a.val+t.val*b.val))/2
 ring
theorem Qkv {a b c : Plane} (γ : Path a b) (η : Path b c) (t : unitInterval) :
  (γ.trans η) (Qb2 t)=γ t := by
 rw [← (γ.trans η).extend_extends' (Qb2 t)]
 rw [Path.extend_trans_of_le_half γ η (show (Qb2 t).val ≤ 1/2 by
  change t.val/2 ≤ 1/2
  linarith [t.property.2])]
 have he : 2*(Qb2 t).val=t.val := by change 2*(t.val/2)=t.val; ring
 rw [he,γ.extend_extends']
theorem Qkb {a b c : Plane} (γ : Path a b) (η : Path b c) (t : unitInterval) :
  (γ.trans η) (QbC t)=η t := by
 rw [← (γ.trans η).extend_extends' (QbC t)]
 rw [Path.extend_trans_of_half_le γ η (show 1/2 ≤ (QbC t).val by
  change 1/2 ≤ (1+t.val)/2
  linarith [t.property.1])]
 have he : 2*(QbC t).val-1=t.val := by change 2*((1+t.val)/2)-1=t.val; ring
 rw [he,η.extend_extends']
theorem Qgm (t : unitInterval) : QY 0 1 t=t := by
 apply Subtype.ext
 change (1-t.val)*0+t.val*1=t.val
 ring
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Zt (v : ℕ → Plane) : (n : ℕ) → Path (v 0) (v n)
 | 0 => Path.refl (v 0)
 | 1 => Path.segment (v 0) (v 1)
 | n+2 => (Zt v (n+1)).trans (Path.segment (v (n+1)) (v (n+2)))
structure Qe (O : Set Plane) (a b : Plane) where
 pieces : ℕ
 vertices : ℕ → Plane
 first : vertices 0=a
 last : vertices pieces=b
 QaR : a ∈ O
 inside : ∀ i, i < pieces → segment ℝ (vertices i) (vertices (i+1)) ⊆ O
namespace Qe
variable {O : Set Plane} {a b : Plane}
def point (O : Set Plane) (a : Plane) (ha : a ∈ O) : Qe O a a where
 pieces := 0
 vertices := fun _ => a
 first := rfl
 last := rfl
 QaR := ha
 inside := by intro i hi; omega
def path (P : Qe O a b) : Path a b :=
 (Zt P.vertices P.pieces).cast P.first.symm P.last.symm
end Qe
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qcx {a b : Plane} (γ : Path a b) : Prop :=
 ∃ S : Finset (unitInterval × unitInterval),
  (∀ ab ∈ S, ab.1 < ab.2) ∧
  (∀ t : unitInterval, ∃ ab ∈ S, ab.1 ≤ t ∧ t ≤ ab.2) ∧
  (∀ ab ∈ S, ∀ t : unitInterval,
   γ (QY ab.1 ab.2 t)=Qk (γ ab.1) (γ ab.2) t.val)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qjb (a b u v t : unitInterval) :
  QY (QY a b u) (QY a b v) t=
   QY a b (QY u v t) := by
 apply Subtype.ext
 dsimp [QY]
 ring
theorem Qkc (a b : Plane) (u v t : ℝ) :
  Qk (Qk a b u) (Qk a b v) t=
   Qk a b ((1-t)*u+t*v) := by
 ext <;> dsimp [Qk] <;> ring
theorem QlH {a b : Plane} (γ : Path a b) (l r : unitInterval) (hlr : l < r)
  (haff : ∀ t : unitInterval, γ (QY l r t)=Qk (γ l) (γ r) t.val)
  (u v : unitInterval) (hu : l ≤ u ∧ u ≤ r) (hv : l ≤ v ∧ v ≤ r) (t : unitInterval) :
  γ (QY u v t)=Qk (γ u) (γ v) t.val := by
 obtain ⟨u',rfl⟩ := Ww l r hlr u hu
 obtain ⟨v',rfl⟩ := Ww l r hlr v hv
 rw [Qjb,haff,haff,haff,Qkc]
 rfl
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
structure Qg (m n : ℕ) extends ContinuousDrawing m n where
 crossings_finite : (crossingPoints toContinuousDrawing).Finite
 no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
  edgeInterior toContinuousDrawing e ∩ edgeInterior toContinuousDrawing f ∩
   edgeInterior toContinuousDrawing g = ∅
abbrev AdmissibleDrawing.toQg {m n : ℕ} (D : AdmissibleDrawing m n) :
  Qg m n where
 toContinuousDrawing := D.toContinuousDrawing
 crossings_finite := D.crossings_finite
 no_triples := D.no_triples
instance Qf9 {m n : ℕ} :
  CoeOut (AdmissibleDrawing m n) (Qg m n) :=
 ⟨AdmissibleDrawing.toQg⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators Classical
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
def WC (D : Qg m n) : Set Plane :=
 Set.range D.vertex ∪ crossingPoints D.toContinuousDrawing
theorem QcR (D : Qg m n) (x : Plane)
  (hx : x ∈ crossingPoints D.toContinuousDrawing) (v : QV m n) : x ≠ D.vertex v := by
 obtain ⟨e,f,hef,⟨t,ht,he⟩,hf⟩ := hx
 intro hh
 exact D.interior_avoids_vertices e t ht v (he.trans hh)
theorem QeZ (D : Qg m n) (e : Xb m n) :
  (0 : unitInterval) ∈ (D.edge e) ⁻¹' WC D := by
 exact Or.inl ⟨.inl e.1,(D.edge e).source.symm⟩
theorem Qfq (D : Qg m n) (e : Xb m n) :
  (1 : unitInterval) ∈ (D.edge e) ⁻¹' WC D := by
 exact Or.inl ⟨.inr e.2,(D.edge e).target.symm⟩
theorem QaX (D : Qg m n) (e : Xb m n)
  (t : unitInterval) (ht : D.edge e t ∉ WC D) : t ∈ Set.Ioo (0 : unitInterval) 1 := by
 have ht0 : t ≠ 0 := by
  intro he
  subst t
  exact ht (QeZ D e)
 have ht1 : t ≠ 1 := by
  intro he
  subst t
  exact ht (Qfq D e)
 exact ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
theorem Qcq (D : Qg m n)
  (e f : Xb m n) (s t : unitInterval)
  (he : D.edge e s=D.edge f t) (hs : D.edge e s ∉ WC D) : e=f := by
 by_contra hef
 have hsi := QaX D e s hs
 have hti := QaX D f t (he ▸ hs)
 exact hs (Or.inr ⟨e,f,hef,⟨s,hsi,rfl⟩,⟨t,hti,he.symm⟩⟩)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qg1 (S : Finset unitInterval)
  (h0 : (0 : unitInterval) ∈ S) (h1 : (1 : unitInterval) ∈ S) :
  ∃ k : ℕ, 0 < k ∧ ∃ t : Fin (k+1) → unitInterval,
   StrictMono t ∧ t 0=0 ∧ t (Fin.last k)=1 ∧ Set.range t=(S : Set unitInterval) := by
 have hc : 1 < S.card := Finset.one_lt_card.mpr ⟨0,h0,1,h1,zero_ne_one⟩
 let k := S.card-1
 have hk : 0 < k := by dsimp [k]; omega
 have hcard : S.card=k+1 := by dsimp [k]; omega
 let e := S.orderEmbOfFin hcard
 have hrange : Set.range e=(S : Set unitInterval) := Finset.range_orderEmbOfFin S hcard
 obtain ⟨i,hi⟩ : ∃ i, e i=0 := by
  have hm : (0 : unitInterval) ∈ Set.range e := hrange.symm ▸ h0
  exact hm
 obtain ⟨j,hj⟩ : ∃ j, e j=1 := by
  have hm : (1 : unitInterval) ∈ Set.range e := hrange.symm ▸ h1
  exact hm
 have he0 : e 0=0 := by
  apply le_antisymm
  ·exact (e.monotone (Fin.zero_le i)).trans_eq hi
  ·exact (e 0).property.1
 have he1 : e (Fin.last k)=1 := by
  apply le_antisymm
  ·exact (e (Fin.last k)).property.2
  ·exact hj.symm.trans_le (e.monotone (Fin.le_last j))
 exact ⟨k,hk,e,e.strictMono,he0,he1,hrange⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Qlg (u v w : Plane) : QG u (v+w) = QG u v+QG u w := by
 dsimp [QG]
 ring
theorem QiV (u v w : Plane) : QG u (v-w) = QG u v-QG u w := by
 dsimp [QG]
 ring
theorem QdQ (r : ℝ) (u v : Plane) : QG (r • u) v = r*QG u v := by
 dsimp [QG]
 ring
theorem Zy (r : ℝ) (u v : Plane) : QG u (r • v) = r*QG u v := by
 dsimp [QG]
 ring
@[simp] theorem Qgn (u : Plane) : QG u u = 0 := by
 dsimp [QG]
 ring
@[simp] theorem Qnx (u : Plane) : QG 0 u = 0 := by simp [QG]
@[simp] theorem QkR (u : Plane) : QG u 0 = 0 := by simp [QG]
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Xv (v : Plane) : Plane := (-v.2,v.1)
def Qa (v : Plane) : ℝ := v.1^2+v.2^2
theorem ZG (v : Plane) (hv : v ≠ 0) : 0 < Qa v := by
 have hx := sq_nonneg v.1
 have hy := sq_nonneg v.2
 have hnon : 0 ≤ Qa v := by dsimp [Qa]; linarith
 rcases eq_or_lt_of_le hnon with hzero | hpos
 ·have h₁ : v.1=0 := by dsimp [Qa] at hzero; nlinarith
  have h₂ : v.2=0 := by dsimp [Qa] at hzero; nlinarith
  exact False.elim (hv (Prod.ext h₁ h₂))
 ·exact hpos
def WQ (v : Plane) : Plane := (Qa v)⁻¹ • Xv v
theorem Qhs (v : Plane) (hv : v ≠ 0) : QG v (WQ v) = 1 := by
 have hn := ne_of_gt (ZG v hv)
 unfold WQ
 rw [Zy]
 have he : QG v (Xv v) = Qa v := by
  dsimp [QG,Xv,Qa]
  ring
 rw [he,inv_mul_cancel₀ hn]
def Qg2 (u v : Plane) : Plane := (QG u v)⁻¹ • (v-u)
theorem Qlh (u v : Plane) (hn : QG u v ≠ 0) :
  QG u (Qg2 u v) = 1 := by
 unfold Qg2
 rw [Zy,QiV,Qgn,sub_zero,inv_mul_cancel₀ hn]
theorem Qk1 (u v : Plane) (hn : QG u v ≠ 0) :
  QG v (Qg2 u v) = 1 := by
 unfold Qg2
 rw [Zy,QiV,Qgn,Qce u v,zero_sub,neg_neg,inv_mul_cancel₀ hn]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Ql3 (a b qa qb : Plane) (ε t : ℝ)
  (ha : QG (b-a) qa=1) (hb : QG (b-a) qb=1) :
  Xd a b (Qk (a+ε • qa) (b+ε • qb) t) = ε := by
 dsimp [Xd,QG,Qk] at *
 linear_combination ε*(1-t)*ha+ε*t*hb
theorem QjQ (a b qa qb : Plane) (ε : ℝ) (hε : ε ≠ 0)
  (ha : QG (b-a) qa=1) (hb : QG (b-a) qb=1) (s t : ℝ) :
  Qk a b s ≠ Qk (a+ε • qa) (b+ε • qb) t := by
 intro he
 have hh := congrArg (Xd a b) he
 rw [Qab,Ql3 a b qa qb ε t ha hb] at hh
 exact hε hh.symm
theorem Qk2 (u v q : Plane) (ε : ℝ) (hε : ε ≠ 0)
  (hu : QG u q=ε) (hv : QG v q=ε)
  (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
  q+α • v+β • u ≠ 0 := by
 intro he
 have h₁ := congrArg (QG u) he
 have h₂ := congrArg (QG v) he
 simp only [Qlg,Zy,Qgn,QkR,hu,hv,
  mul_zero,add_zero] at h₁ h₂
 rw [Qce u v] at h₂
 have hprod : (α+β)*QG u v=0 := by nlinarith
 rcases mul_eq_zero.mp hprod with hz | hz
 ·have hα0 : α=0 := by linarith
  rw [hα0,zero_mul,add_zero] at h₁
  exact hε h₁
 ·rw [hz,mul_zero,add_zero] at h₁
  exact hε h₁
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
def Qbx (u v : Plane) : ℝ := u.1*v.1+u.2*v.2
theorem Qjc (u v : Plane) :
  Qa u • v = Qbx u v • u+QG u v • Xv u := by
 apply Prod.ext <;> dsimp [Qa,Qbx,QG,Xv] <;> ring
theorem ZR (u v : Plane) (hu : u ≠ 0) (h : QG u v=0) :
  v = (Qbx u v/Qa u) • u := by
 have hs := ne_of_gt (ZG u hu)
 have hh := Qjc u v
 rw [h,zero_smul,add_zero] at hh
 calc
  v = (Qa u)⁻¹ • (Qa u • v) := by rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
  _ = (Qa u)⁻¹ • (Qbx u v • u) := by rw [hh]
  _ = _ := by rw [smul_smul,div_eq_mul_inv,mul_comm]
theorem QjR (a b qa qb : Plane) (ε : ℝ)
  (ha : QG (b-a) qa=1) (hb : QG (b-a) qb=1) :
  QG (b-a) ((b+ε • qb)-(a+ε • qa)) = 0 := by
 dsimp [QG] at *
 linear_combination ε*hb-ε*ha
theorem QiW (a b qa qb : Plane) (hab : b ≠ a)
  (ha : QG (b-a) qa=1) (hb : QG (b-a) qb=1) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, |ε|<δ →
   ∃ r : ℝ, 0<r ∧ (b+ε • qb)-(a+ε • qa) = r • (b-a) := by
 have hn : b-a ≠ 0 := sub_ne_zero.mpr hab
 have hlen := ZG (b-a) hn
 let f : ℝ → ℝ := fun ε => Qbx (b-a) ((b+ε • qb)-(a+ε • qa)) / Qa (b-a)
 have hf : Continuous f := by
  dsimp [f,Qbx,Qa]
  fun_prop
 have hf0 : 0<f 0 := by
  have he : f 0=1 := by
   dsimp [f]
   simp only [zero_smul,add_zero]
   have hd : Qbx (b-a) (b-a)=Qa (b-a) := by dsimp [Qbx,Qa]; ring
   rw [hd]
   exact div_self (ne_of_gt hlen)
  rw [he]
  norm_num
 have hevent : ∀ᶠ ε : ℝ in 𝓝 0, 0<f ε := continuousAt_const.eventually_lt hf.continuousAt hf0
 obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hevent
 refine ⟨δ,hδ,?_⟩
 intro ε hε
 refine ⟨f ε,hd (by simpa [Real.dist_eq] using hε),?_⟩
 exact ZR (b-a) _ hn (QjR a b qa qb ε ha hb)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def QN (v : ℕ → Plane) (i : ℕ) : Plane := v (i+1)-v i
def Wg (v : ℕ → Plane) (n i : ℕ) : Plane :=
 if i=0 then WQ (QN v 0)
 else if i < n then Qg2 (QN v (i-1)) (QN v i)
 else WQ (QN v (n-1))
def Xj (v : ℕ → Plane) (n : ℕ) (t : ℝ) (i : ℕ) : Plane :=
 v i+t • Wg v n i
theorem W3 (v : ℕ → Plane) (n : ℕ)
  (hv : ∀ i, i < n → QN v i ≠ 0)
  (hb : ∀ i, 0 < i → i < n → QG (QN v (i-1)) (QN v i) ≠ 0)
  (i : ℕ) (hi : i < n) :
  QG (QN v i) (Wg v n i)=1 ∧
   QG (QN v i) (Wg v n (i+1))=1 := by
 constructor
 ·by_cases hz : i=0
  ·subst i
   simpa [Wg] using Qhs (QN v 0) (hv 0 hi)
  ·have hip : 0 < i := by omega
   simpa [Wg,hz,hi] using
    Qk1 (QN v (i-1)) (QN v i) (hb i hip hi)
 ·by_cases hnext : i+1 < n
  ·simpa [Wg,hnext] using
    Qlh (QN v i) (QN v (i+1))
     (by simpa using hb (i+1) (by omega) hnext)
  ·have hn : n=i+1 := by omega
   subst n
   simpa [Wg] using Qhs (QN v i) (hv i hi)
theorem QhW (v : ℕ → Plane) (n : ℕ)
  (hv : ∀ i, i < n → QN v i ≠ 0)
  (hb : ∀ i, 0 < i → i < n → QG (QN v (i-1)) (QN v i) ≠ 0)
  (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ≠ 0) (s r : ℝ) :
  Qk (v i) (v (i+1)) s ≠
   Qk (Xj v n t i) (Xj v n t (i+1)) r := by
 have hlevels := W3 v n hv hb i hi
 exact QjQ _ _ _ _ t ht hlevels.1 hlevels.2 s r
theorem Qdw (v : ℕ → Plane) (n : ℕ)
  (hv : ∀ i, i < n → QN v i ≠ 0)
  (hb : ∀ i, 0 < i → i < n → QG (QN v (i-1)) (QN v i) ≠ 0) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i : Fin n,
   ∃ r : ℝ, 0 < r ∧ Xj v n t (i.val+1)-Xj v n t i.val = r • QN v i.val := by
 have hh (i : Fin n) := QiW (v i.val) (v (i.val+1))
  (Wg v n i.val) (Wg v n (i.val+1))
  (sub_ne_zero.mp (hv i.val i.isLt))
  (W3 v n hv hb i.val i.isLt).1
  (W3 v n hv hb i.val i.isLt).2
 choose radius hpos hdir using hh
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun i _ => hpos i)
 exact ⟨δ,hδ,fun t ht i => hdir i t (ht.trans (hbound i (Finset.mem_univ _)))⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
structure Qr {a b : Plane} (γ : Path a b) where
 pieces : ℕ
 knot : Fin (pieces+1) → unitInterval
 increasing : StrictMono knot
 first : knot 0=0
 last : knot (Fin.last pieces)=1
 affine : ∀ i : Fin pieces, ∀ t : unitInterval,
  γ (QY (knot i.castSucc) (knot i.succ) t) =
   Qk (γ (knot i.castSucc)) (γ (knot i.succ)) t.val
namespace Qr
variable {a b : Plane} {γ : Path a b}
def vertices (P : Qr γ) (i : ℕ) : Plane :=
 γ (P.knot ⟨min i P.pieces,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
theorem QdM (P : Qr γ) (i : Fin (P.pieces+1)) :
  P.vertices i.val=γ (P.knot i) := by
 unfold vertices
 congr 2
 apply Fin.ext
 exact Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)
theorem Qbj (P : Qr γ) : P.vertices 0=a := by
 have he := P.QdM (0 : Fin (P.pieces+1))
 rw [P.first] at he
 simpa using he.trans γ.source
theorem QbD (P : Qr γ) : P.vertices P.pieces=b := by
 have he := P.QdM (Fin.last P.pieces)
 rw [P.last] at he
 simpa using he.trans γ.target
theorem Qdh (P : Qr γ) (i : Fin P.pieces) (t : unitInterval) :
  γ (QY (P.knot i.castSucc) (P.knot i.succ) t)=
   Qk (P.vertices i.val) (P.vertices (i.val+1)) t.val := by
 have he := P.affine i t
 rw [← P.QdM i.castSucc,← P.QdM i.succ] at he
 simpa using he
theorem Qav (P : Qr γ) (hγ : Function.Injective γ)
  (i : ℕ) (hi : i < P.pieces) : QN P.vertices i ≠ 0 := by
 let j : Fin P.pieces := ⟨i,hi⟩
 intro hzero
 have he : P.vertices (i+1)=P.vertices i := sub_eq_zero.mp hzero
 have h₀ : P.vertices i=γ (P.knot j.castSucc) := by simpa [j] using P.QdM j.castSucc
 have h₁ : P.vertices (i+1)=γ (P.knot j.succ) := by simpa [j] using P.QdM j.succ
 rw [h₁,h₀] at he
 have hlt := P.increasing (show j.castSucc < j.succ by change i < i+1; omega)
 exact hlt.ne (hγ he).symm
end Qr
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QdT {k : ℕ} (t : Fin (k+1) → unitInterval)
  (ht : StrictMono t) (i : Fin k) (j : Fin (k+1)) :
  ¬ (t i.castSucc < t j ∧ t j < t i.succ) := by
 intro h
 have hlo : i.castSucc < j := by
  by_contra hn
  exact h.1.not_ge (ht.monotone (le_of_not_gt hn))
 have hhi : j < i.succ := by
  by_contra hn
  exact h.2.not_ge (ht.monotone (le_of_not_gt hn))
 change i.val < j.val at hlo
 change j.val < i.val+1 at hhi
 omega
theorem Qcx.Qg3 {a b : Plane} {γ : Path a b}
  (hγ : Qcx γ) : Nonempty (Qr γ) := by
 classical
 obtain ⟨S,hSlt,hScov,hSaff⟩ := hγ
 let T : Finset unitInterval := insert 0 (insert 1 (S.image Prod.fst ∪ S.image Prod.snd))
 obtain ⟨k,hk,t,ht,h0,h1,hR⟩ := Qg1 T (by simp [T]) (by simp [T])
 have hleft (ab : unitInterval × unitInterval) (hab : ab ∈ S) : ab.1 ∈ Set.range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩)))
 have hright (ab : unitInterval × unitInterval) (hab : ab ∈ S) : ab.2 ∈ Set.range t := by
  rw [hR]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩)))
 refine ⟨{pieces:=k,knot:=t,increasing:=ht,first:=h0,last:=h1,affine:=?_}⟩
 intro i u
 let mid : unitInterval := ⟨1/2,by norm_num⟩
 let z := QY (t i.castSucc) (t i.succ) mid
 have hz : t i.castSucc < z ∧ z < t i.succ :=
  Qcw _ _ mid (ht (by change i.val < i.val+1; omega)) (by
   constructor <;> change (_ : ℝ) < _ <;> norm_num [mid])
 obtain ⟨ab,hab,ha,hb⟩ := hScov z
 have hlo : ab.1 ≤ t i.castSucc := by
  by_contra hn
  obtain ⟨j,hj⟩ := hleft ab hab
  exact QdT t ht i j
   ⟨by rw [hj]; exact lt_of_not_ge hn,by rw [hj]; exact ha.trans_lt hz.2⟩
 have hhi : t i.succ ≤ ab.2 := by
  by_contra hn
  obtain ⟨j,hj⟩ := hright ab hab
  exact QdT t ht i j
   ⟨by rw [hj]; exact hz.1.trans_le hb,by rw [hj]; exact lt_of_not_ge hn⟩
 have hle : t i.castSucc ≤ t i.succ := ht.monotone (by change i.val ≤ i.val+1; omega)
 exact QlH γ ab.1 ab.2 (hSlt ab hab) (hSaff ab hab)
  (t i.castSucc) (t i.succ) ⟨hlo,hle.trans hhi⟩ ⟨hlo.trans hle,hhi⟩ u
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QeK (v : ℕ → Plane) (O : Set Plane) (h0 : v 0 ∈ O) :
  (n : ℕ) → (∀ i, i < n → segment ℝ (v i) (v (i+1)) ⊆ O) →
   Set.range (Zt v n) ⊆ O
 | 0, _ => by rintro x ⟨t,rfl⟩; exact h0
 | 1, h => by
  rw [Zt,Path.range_segment]
  exact h 0 (by omega)
 | n+2, h => by
  rw [Zt,Path.trans_range,Set.union_subset_iff]
  refine ⟨QeK v O h0 (n+1) (fun i hi => h i (by omega)),?_⟩
  rw [Path.range_segment]
  exact h (n+1) (by omega)
namespace Qe
variable {O : Set Plane} {a b : Plane}
theorem Qdx (P : Qe O a b) : Set.range P.path ⊆ O := by
 change Set.range (Zt P.vertices P.pieces) ⊆ O
 exact QeK P.vertices O (by rw [P.first]; exact P.QaR) P.pieces P.inside
end Qe
theorem QiA {O : Set Plane} {a b : Plane}
  (h : Nonempty (Qe O a b)) :
  ∃ P : Qe O a b, ∀ Q : Qe O a b, P.pieces ≤ Q.pieces := by
 classical
 obtain ⟨P⟩ := h
 have hex : ∃ n : ℕ, ∃ Q : Qe O a b, Q.pieces=n := ⟨P.pieces,P,rfl⟩
 obtain ⟨Q,hQ⟩ := Nat.find_spec hex
 refine ⟨Q,?_⟩
 intro R
 rw [hQ]
 exact Nat.find_min' hex ⟨R,rfl⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
def W5 (v w : ℕ → Plane) (n : ℕ) (i : ℕ) : Plane :=
 if i<n then v i else w (i-n)
theorem Qbo (v w : ℕ → Plane) (n : ℕ) (h : v n=w 0)
  (i : ℕ) (hi : i≤n) : W5 v w n i=v i := by
 unfold W5
 by_cases hin : i<n
 ·rw [if_pos hin]
 ·have he : i=n := by omega
  subst i
  simp [h]
theorem Qa9 (v w : ℕ → Plane) (n j : ℕ) :
  W5 v w n (n+j)=w j := by
 simp [W5,show ¬ n+j<n by omega]
theorem QeL (v w z : ℕ → Plane) (n m k : ℕ) (h : v n=w 0) :
  Qm (W5 v w n) z (n+m) k =
   Qm v z n k+Qm w z m k := by
 unfold Qm
 rw [Finset.sum_range_add]
 congr 1
 ·apply Finset.sum_congr rfl
  intro i hi
  have hin := Finset.mem_range.mp hi
  rw [Qbo v w n h i (by omega),Qbo v w n h (i+1) (by omega)]
 ·apply Finset.sum_congr rfl
  intro i hi
  rw [Qa9,show n+i+1=n+(i+1) by omega,Qa9]
theorem Qh9 (v w z : ℕ → Plane) (n m k : ℕ) (h : w m=z 0) :
  Qm v (W5 w z m) n (m+k) =
   Qm v w n m+Qm v z n k := by
 have hh := QeL w z v m k n h
 rw [Wf v (W5 w z m) n (m+k),
  Wf v w n m,Wf v z n k] at hh
 linarith
def QcV (v : ℕ → Plane) (n i : ℕ) : Plane := v (n-i)
theorem Qht (v w : ℕ → Plane) (n m : ℕ) :
  Qm (QcV v n) w n m = -Qm v w n m := by
 unfold Qm
 have he : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
   Qt (v (n-1-i)) (v (n-1-i+1)) (w j) (w (j+1))) =
   ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
    Qt (v i) (v (i+1)) (w j) (w (j+1)) :=
  Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range m,
   Qt (v i) (v (i+1)) (w j) (w (j+1))) n
 rw [← he,← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 have hin := Finset.mem_range.mp hi
 rw [← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 have h₀ : n-i=n-1-i+1 := by omega
 have h₁ : n-(i+1)=n-1-i := by omega
 simp only [QcV,h₀,h₁]
 exact Wq _ _ _ _
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O : Set Plane} {a b c : Plane}
theorem vertex_mem (P : Qe O a b) (i : ℕ) (hi : i ≤ P.pieces) : P.vertices i ∈ O := by
 by_cases h0 : i=0
 ·subst i
  rw [P.first]
  exact P.QaR
 ·have hp : 0 < i := by omega
  have hh := P.inside (i-1) (by omega) (right_mem_segment ℝ (P.vertices (i-1)) (P.vertices (i-1+1)))
  simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using hh
def single (O : Set Plane) (a b : Plane) (ha : a ∈ O) (h : segment ℝ a b ⊆ O) : Qe O a b where
 pieces := 1
 vertices := fun i => if i=0 then a else b
 first := by simp
 last := by simp
 QaR := ha
 inside := by
  intro i hi
  have he : i = 0 := by omega
  subst i
  simpa using h
def take (P : Qe O a b) (k : ℕ) (hk : k ≤ P.pieces) : Qe O a (P.vertices k) where
 pieces := k
 vertices := P.vertices
 first := P.first
 last := rfl
 QaR := P.QaR
 inside := fun i hi => P.inside i (by omega)
def drop (P : Qe O a b) (k : ℕ) (hk : k ≤ P.pieces) : Qe O (P.vertices k) b where
 pieces := P.pieces-k
 vertices := fun i => P.vertices (k+i)
 first := by simp
 last := by simpa [Nat.add_sub_of_le hk] using P.last
 QaR := P.vertex_mem k hk
 inside := by
  intro i hi
  simpa [Nat.add_assoc] using P.inside (k+i) (by omega)
def join (P : Qe O a b) (Q : Qe O b c) : Qe O a c where
 pieces := P.pieces+Q.pieces
 vertices := W5 P.vertices Q.vertices P.pieces
 first := (Qbo _ _ _ (P.last.trans Q.first.symm) 0 (Nat.zero_le _)).trans P.first
 last := (Qa9 _ _ P.pieces Q.pieces).trans Q.last
 QaR := P.QaR
 inside := by
  intro i hi
  have hglue : P.vertices P.pieces=Q.vertices 0 := P.last.trans Q.first.symm
  by_cases hin : i < P.pieces
  ·rw [Qbo _ _ _ hglue i (by omega),Qbo _ _ _ hglue (i+1) (by omega)]
   exact P.inside i hin
  ·have hbase : i=P.pieces+(i-P.pieces) := by omega
   have hnext : i+1=P.pieces+((i-P.pieces)+1) := by omega
   have h₀ : W5 P.vertices Q.vertices P.pieces i = Q.vertices (i-P.pieces) := by
    conv_lhs => rw [hbase]
    exact Qa9 _ _ _ _
   have h₁ : W5 P.vertices Q.vertices P.pieces (i+1) = Q.vertices ((i-P.pieces)+1) := by
    rw [hnext, Qa9]
   rw [h₀,h₁]
   exact Q.inside (i-P.pieces) (by omega)
@[simp] theorem QnB (ha : a ∈ O) (h : segment ℝ a b ⊆ O) : (single O a b ha h).pieces=1 := rfl
@[simp] theorem Qng (P : Qe O a b) (k : ℕ) (hk : k ≤ P.pieces) : (P.take k hk).pieces=k := rfl
@[simp] theorem Qnh (P : Qe O a b) (k : ℕ) (hk : k ≤ P.pieces) : (P.drop k hk).pieces=P.pieces-k := rfl
@[simp] theorem Qni (P : Qe O a b) (Q : Qe O b c) : (P.join Q).pieces=P.pieces+Q.pieces := rfl
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O : Set Plane} {a b : Plane}
def Qm6 (P : Qe O a b) {a' b' : Plane}
  (ha : a'=a) (hb : b'=b) : Qe O a' b' where
 pieces := P.pieces
 vertices := P.vertices
 first := P.first.trans ha.symm
 last := P.last.trans hb.symm
 QaR := ha.symm ▸ P.QaR
 inside := P.inside
theorem Qb3 (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i j : ℕ) (hij : i ≤ j) (hj : j ≤ P.pieces)
  (Q : Qe O (P.vertices i) (P.vertices j)) : j-i ≤ Q.pieces := by
 have hh := hmin (((P.take i (by omega)).join Q).join (P.drop j hj))
 simp only [Qni,Qng,Qnh] at hh
 omega
theorem QaS (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i j : ℕ) (hij : i < j) (hj : j ≤ P.pieces) : P.vertices i ≠ P.vertices j := by
 intro he
 let Q := (point O (P.vertices i) (P.vertex_mem i (by omega))).Qm6 rfl he.symm
 have hh := P.Qb3 hmin i j (by omega) hj Q
 change j-i ≤ 0 at hh
 omega
theorem QbE (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i j : ℕ) (hij : i+1 < j) (hj : j < P.pieces) :
  Disjoint (segment ℝ (P.vertices i) (P.vertices (i+1)))
   (segment ℝ (P.vertices j) (P.vertices (j+1))) := by
 apply Set.disjoint_left.mpr
 intro x hxi hxj
 have hleft : segment ℝ (P.vertices i) x ⊆ O :=
  ((convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) hxi).trans
   (P.inside i (by omega))
 have hright : segment ℝ x (P.vertices (j+1)) ⊆ O :=
  ((convex_segment (𝕜 := ℝ) _ _).segment_subset hxj (right_mem_segment ℝ _ _)).trans
   (P.inside j hj)
 let Q := (single O (P.vertices i) x (P.vertex_mem i (by omega)) hleft).join
  (single O x (P.vertices (j+1)) (P.inside i (by omega) hxi) hright)
 have hh := P.Qb3 hmin i (j+1) (by omega) (by omega) Q
 change j+1-i ≤ 1+1 at hh
 omega
theorem Qjd (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) :
  ¬ segment ℝ (P.vertices i) (P.vertices (i+2)) ⊆ O := by
 intro h
 have hh := P.Qb3 hmin i (i+2) (by omega) hi
  (single O (P.vertices i) (P.vertices (i+2)) (P.vertex_mem i (by omega)) h)
 change i+2-i ≤ 1 at hh
 omega
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qia (a b c : Plane) (hac : a ≠ c)
  (h : QG (b-a) (c-b)=0) :
  segment ℝ a c ⊆ segment ℝ a b ∪ segment ℝ b c := by
 have hd : QG (c-a) (b-a)=0 := by
  have he : QG (c-a) (b-a) = -QG (b-a) (c-b) := by dsimp [QG]; ring
  rw [he,h,neg_zero]
 have hp := ZR (c-a) (b-a) (sub_ne_zero.mpr (Ne.symm hac)) hd
 have hb : b ∈ Set.range (AffineMap.lineMap a c : ℝ → Plane) := by
  refine ⟨Qbx (c-a) (b-a)/Qa (c-a),?_⟩
  rw [AffineMap.lineMap_apply]
  change (Qbx (c-a) (b-a)/Qa (c-a)) • (c-a)+a=b
  rw [← hp,sub_add_cancel]
 intro x hx
 rw [← insert_endpoints_openSegment] at hx
 rcases hx with hxa | hxc | hxo
 ·subst x
  exact Or.inl (left_mem_segment ℝ a b)
 ·subst x
  exact Or.inr (right_mem_segment ℝ b c)
 ·rcases openSegment_subset_union a c hb hxo with hxb | hx'
  ·subst x
   exact Or.inl (right_mem_segment ℝ a b)
  ·exact hx'.elim (fun hh => Or.inl (openSegment_subset_segment ℝ a b hh))
    (fun hh => Or.inr (openSegment_subset_segment ℝ b c hh))
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QgB (a b c : Plane)
  (h : QG (b-a) (c-b) ≠ 0) {x : Plane}
  (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ b c) : x=b := by
 rw [← Path.range_segment] at hx hy
 obtain ⟨s,hs⟩ := hx
 obtain ⟨t,ht⟩ := hy
 have hs' : Qk a b s.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs
 have ht' : Qk b c t.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
 have he := Wb a b b c h s.val t.val 1 0
  (hs'.trans ht'.symm) (by simp)
 rw [he.1,Qcd] at hs'
 exact hs'.symm
namespace Qe
variable {O : Set Plane} {a b : Plane}
theorem Qau (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i < P.pieces) : P.vertices (i+1)-P.vertices i ≠ 0 := by
 exact sub_ne_zero.mpr (Ne.symm (P.QaS hmin i (i+1) (by omega) (by omega)))
theorem Qcy (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) :
  QG (P.vertices (i+1)-P.vertices i) (P.vertices (i+2)-P.vertices (i+1)) ≠ 0 := by
 intro he
 apply P.Qjd hmin i hi
 exact (Qia _ _ _ (P.QaS hmin i (i+2) (by omega) hi) he).trans
  (Set.union_subset (P.inside i (by omega)) (P.inside (i+1) (by omega)))
theorem QeM (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) {x : Plane}
  (hx : x ∈ segment ℝ (P.vertices i) (P.vertices (i+1)))
  (hy : x ∈ segment ℝ (P.vertices (i+1)) (P.vertices (i+2))) : x=P.vertices (i+1) := by
 exact QgB _ _ _ (P.Qcy hmin i hi) hx hy
end Qe
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem QgL {X : Type*} [TopologicalSpace X] {a b c : X}
  (γ : Path a b) (η : Path b c) (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hm : ∀ x, x ∈ Set.range γ → x ∈ Set.range η → x=b)
  (s t : unitInterval) (he : γ s=η t) : s=1 ∧ t=0 := by
 have hx : γ s=b := hm _ ⟨s,rfl⟩ ⟨t,he.symm⟩
 exact ⟨hγ (hx.trans γ.target.symm),hη (he.symm.trans (hx.trans η.source.symm))⟩
theorem Qba {X : Type*} [TopologicalSpace X] {a b c : X}
  (γ : Path a b) (η : Path b c) (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hm : ∀ x, x ∈ Set.range γ → x ∈ Set.range η → x=b) :
  Function.Injective (γ.trans η) := by
 intro s t he
 by_cases hs : (s : ℝ) ≤ 1/2 <;> by_cases ht : (t : ℝ) ≤ 1/2
 ·simp only [Path.trans_apply,dif_pos hs,dif_pos ht] at he
  have hh := congrArg Subtype.val (hγ he)
  apply Subtype.ext
  change 2*(s : ℝ)=2*(t : ℝ) at hh
  linarith
 ·simp only [Path.trans_apply,dif_pos hs,dif_neg ht] at he
  have hh := congrArg Subtype.val (QgL γ η hγ hη hm _ _ he).2
  change 2*(t : ℝ)-1=0 at hh
  exfalso
  linarith
 ·simp only [Path.trans_apply,dif_neg hs,dif_pos ht] at he
  have hh := congrArg Subtype.val (QgL γ η hγ hη hm _ _ he.symm).2
  change 2*(s : ℝ)-1=0 at hh
  exfalso
  linarith
 ·simp only [Path.trans_apply,dif_neg hs,dif_neg ht] at he
  have hh := congrArg Subtype.val (hη he)
  apply Subtype.ext
  change 2*(s : ℝ)-1=2*(t : ℝ)-1 at hh
  linarith
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QaY (v : ℕ → Plane) :
  (n : ℕ) → 0 < n → ∀ x ∈ Set.range (Zt v n),
   ∃ i, i < n ∧ x ∈ segment ℝ (v i) (v (i+1))
 | 0, hn, _, _ => by omega
 | 1, _, x, hx => by
  refine ⟨0,by omega,?_⟩
  simpa only [Zt,Path.range_segment] using hx
 | n+2, _, x, hx => by
  rw [Zt,Path.trans_range] at hx
  rcases hx with hx | hx
  ·obtain ⟨i,hi,hh⟩ := QaY v (n+1) (by omega) x hx
   exact ⟨i,by omega,hh⟩
  ·exact ⟨n+1,by omega,by simpa only [Path.range_segment] using hx⟩
theorem QfJ (v : ℕ → Plane) : (n : ℕ) → 0 < n →
  (∀ i, i < n → v i ≠ v (i+1)) →
  (∀ i j, i < j → j < n → ∀ x,
   x ∈ segment ℝ (v i) (v (i+1)) → x ∈ segment ℝ (v j) (v (j+1)) →
   j=i+1 ∧ x=v j) → Function.Injective (Zt v n)
 | 0, hn, _, _ => by omega
 | 1, _, hn, _ => Path.segment_injective_of_ne (hn 0 (by omega))
 | n+2, _, hn, hm => by
  apply Qba
  ·exact QfJ v (n+1) (by omega)
    (fun i hi => hn i (by omega)) (fun i j hij hj => hm i j hij (by omega))
  ·exact Path.segment_injective_of_ne (hn (n+1) (by omega))
  ·intro x hx hy
   obtain ⟨i,hi,hh⟩ := QaY v (n+1) (by omega) x hx
   rw [Path.range_segment] at hy
   exact (hm i (n+1) hi (by omega) x hh hy).2
namespace Qe
variable {O : Set Plane} {a b : Plane}
theorem Qc6 (P : Qe O a b) (hab : a ≠ b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces) : Function.Injective P.path := by
 have hp : 0 < P.pieces := by
  by_contra h
  have hz : P.pieces=0 := by omega
  exact hab (P.first.symm.trans (hz ▸ P.last))
 change Function.Injective (Zt P.vertices P.pieces)
 apply QfJ P.vertices P.pieces hp
 ·intro i hi
  exact P.QaS hmin i (i+1) (by omega) (by omega)
 ·intro i j hij hj x hx hy
  by_cases he : j=i+1
  ·subst j
   exact ⟨rfl,P.QeM hmin i (by omega) hx hy⟩
  ·exact False.elim ((Set.disjoint_left.mp (P.QbE hmin i j (by omega) hj)) hx hy)
end Qe
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qc
theorem QmM (a b : Plane) (t : ℝ) :
  Qk a b t = Zarankiewicz.Qk a b t := rfl
theorem Qny (a b : Plane) : QG a b = Zarankiewicz.QG a b := rfl
theorem Qcf (a b c d : Plane) :
  QbX a b c d = Zarankiewicz.Qt a b c d := by
 simp only [QbX, QmM, Qny,
  Zarankiewicz.Qt, Zarankiewicz.Xl]
 by_cases h : ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
   Zarankiewicz.Qk a b s = Zarankiewicz.Qk c d t
 ·simp only [h, ite_true, and_true]
  rcases lt_trichotomy (Zarankiewicz.QG (b-a) (d-c)) 0 with hd | hd | hd
  ·simp [hd, ne_of_lt hd, not_lt.mpr hd.le]
  ·simp [hd]
  ·simp [hd, ne_of_gt hd]
 ·simp only [h, ite_false, and_false]
theorem Qkd (a b c d : Plane) :
  QbX c d a b = -QbX a b c d := by
 simpa only [Qcf] using
  Zarankiewicz.WB a b c d
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
def toZarankiewiczParametrization {a b : Plane} {γ : Path a b}
  (P : Qr γ) : Zarankiewicz.Qr γ where
 pieces := P.pieces
 knot := P.knot
 increasing := P.increasing
 first := P.first
 last := P.last
 affine := by
  intro i t
  have hlt : P.knot i.castSucc < P.knot i.succ := P.increasing Fin.castSucc_lt_succ
  have hlohi := Zarankiewicz.QcM
   (P.knot i.castSucc) (P.knot i.succ) t hlt.le
  have he := P.affine i _ hlohi.1 hlohi.2
  have hd : (P.knot i.succ : ℝ) - P.knot i.castSucc ≠ 0 :=
   sub_ne_zero.mpr (ne_of_gt (show (P.knot i.castSucc : ℝ) < P.knot i.succ from hlt))
  have hquot : (((Zarankiewicz.QY (P.knot i.castSucc) (P.knot i.succ) t :
    unitInterval) : ℝ) - P.knot i.castSucc) /
     ((P.knot i.succ : ℝ) - P.knot i.castSucc) = (t : ℝ) := by
   apply (div_eq_iff hd).mpr
   dsimp [Zarankiewicz.QY]
   ring
  rw [hquot] at he
  exact he
theorem Qr.QbF {V E : Type} {G : Qz V E}
  (D : ContinuousDrawing G) (e : E) (P : Qr (D.edge e))
  (i : Fin P.pieces) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
  Qk (P.vertices i.val) (P.vertices (i.val+1)) s ∈ edgeInterior D e := by
 let t : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
 let u := Zarankiewicz.QY (P.knot i.castSucc) (P.knot i.succ) t
 have hlt : P.knot i.castSucc < P.knot i.succ := P.increasing Fin.castSucc_lt_succ
 have hu := Zarankiewicz.Qcw
  (P.knot i.castSucc) (P.knot i.succ) t hlt (show t ∈ Ioo (0 : unitInterval) 1 from hs)
 refine ⟨u,⟨lt_of_le_of_lt (P.knot i.castSucc).property.1 hu.1,
  lt_of_lt_of_le hu.2 (P.knot i.succ).property.2⟩,?_⟩
 exact (toZarankiewiczParametrization P).Qdh i t
theorem Qr.Qbj {a b : Plane} {γ : Path a b}
  (P : Qr γ) : P.vertices 0 = a :=
 (toZarankiewiczParametrization P).Qbj
theorem Qr.QbD {a b : Plane} {γ : Path a b}
  (P : Qr γ) : P.vertices P.pieces = b :=
 (toZarankiewiczParametrization P).QbD
theorem Qr.Qav {a b : Plane} {γ : Path a b}
  (P : Qr γ) (hγ : Function.Injective γ)
  (i : ℕ) (hi : i < P.pieces) : P.vertices (i+1) - P.vertices i ≠ 0 :=
 (toZarankiewiczParametrization P).Qav hγ i hi
end Qc
end
end
section
noncomputable section
open Set Zarankiewicz
open scoped BigOperators
namespace Qd
theorem Qjz {A B : Type} [Fintype A] [Fintype B]
  (f : A → ℝ) (g : B → ℝ) (R : A → B → Prop)
  (hf : ∀a, f a≠0 → ∃!b, g b≠0 ∧ R a b)
  (hg : ∀b, g b≠0 → ∃!a, f a≠0 ∧ R a b)
  (heq : ∀a b, f a≠0 → g b≠0 → R a b → f a=g b) :
  ∑a, f a = ∑b, g b := by
 classical
 have hrow (a : A) : f a = ∑b : B, if f a≠0 ∧ g b≠0 ∧ R a b then f a else 0 := by
  by_cases ha : f a=0
  ·simp [ha]
  ·obtain ⟨b, hb, hu⟩ := hf a ha
   symm
   rw [Finset.sum_eq_single b]
   ·rw [if_pos ⟨ha, hb.1, hb.2⟩]
   ·intro c _ hcb
    have hn : ¬(f a≠0 ∧ g c≠0 ∧ R a c) := fun h => hcb (hu c h.2)
    simp only [if_neg hn]
   ·simp
 have hcol (b : B) : (∑a : A, if f a≠0 ∧ g b≠0 ∧ R a b then f a else 0) = g b := by
  by_cases hb : g b=0
  ·simp [hb]
  ·obtain ⟨a, ha, hu⟩ := hg b hb
   rw [Finset.sum_eq_single a]
   ·rw [if_pos ⟨ha.1,hb,ha.2⟩]
    exact heq a b ha.1 hb ha.2
   ·intro c _ hca
    have hn : ¬(f c≠0 ∧ g b≠0 ∧ R c b) := fun h => hca (hu c ⟨h.1,h.2.2⟩)
    simp only [if_neg hn]
   ·simp
 calc
  ∑a, f a = ∑a, ∑b, if f a≠0 ∧ g b≠0 ∧ R a b then f a else 0 :=
   Finset.sum_congr rfl (fun a _ => hrow a)
  _ = ∑b, ∑a, if f a≠0 ∧ g b≠0 ∧ R a b then f a else 0 := Finset.sum_comm
  _ = ∑b, g b := Finset.sum_congr rfl (fun b _ => hcol b)
theorem Qea (a b c d : Plane) :
  Qt a b c d ≠ 0 ↔ Xl a b c d := by
 unfold Qt
 split_ifs <;> simp_all
theorem Qfi (a b c d x : Plane)
  (hx : x∈QJ a b) (hy : x∈QJ c d) :
  ∃s∈Ioo (0:ℝ) 1, ∃t∈Ioo (0:ℝ) 1, Qk a b s=Qk c d t := by
 obtain ⟨s,hs,hsx⟩ := hx
 obtain ⟨t,ht,htx⟩ := hy
 exact ⟨s,hs,t,ht,hsx.trans htx.symm⟩
theorem Qeb (a b c d : Plane) (hdet : QG (b-a) (d-c)≠0) :
  (QJ a b ∩ QJ c d).Subsingleton := by
 rintro x ⟨⟨s,hs,hsx⟩,⟨t,ht,htx⟩⟩ y ⟨⟨u,hu,huy⟩,⟨v,hv,hvy⟩⟩
 have he := Wb a b c d hdet s t u v
  (hsx.trans htx.symm) (huy.trans hvy.symm)
 exact hsx.symm.trans ((congrArg (Qk a b) he.1).trans huy)
theorem Qfr
  (a b c d a' b' c' d' x : Plane) (r s : ℝ) (hr : 0<r) (hs : 0<s)
  (he : b-a=r • (b'-a')) (hf : d-c=s • (d'-c'))
  (hxa : x∈QJ a b) (hxc : x∈QJ c d)
  (hxa' : x∈QJ a' b') (hxc' : x∈QJ c' d') :
  Qt a b c d = Qt a' b' c' d' := by
 have hm := Qfi a b c d x hxa hxc
 have hm' := Qfi a' b' c' d' x hxa' hxc'
 simp only [Qt, Xl, hm, hm', and_true,
  he, hf, QdQ, Zy, ne_eq, mul_eq_zero,
  ne_of_gt hr, ne_of_gt hs, false_or, mul_pos_iff_of_pos_left hr,
  mul_pos_iff_of_pos_left hs]
theorem Qib (v w : ℕ → Plane) (n m : ℕ) :
  Qm v w n m = ∑i : Fin n, ∑j : Fin m,
   Qt (v i.val) (v (i.val+1)) (w j.val) (w (j.val+1)) := by
 unfold Qm
 rw [← Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro i _
 rw [← Fin.sum_univ_eq_sum_range]
end Qd
end
end
section
noncomputable section
open Set
namespace Qc
theorem Qk3 {a b : Plane} (γ η : Path a b)
  (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hrange : Set.range γ = Set.range η) :
  ∃ f : unitInterval → unitInterval, Continuous f ∧ StrictMono f ∧
   f 0 = 0 ∧ f 1 = 1 ∧ ∀ t, γ (f t) = η t := by
 let e := (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
 let lift : unitInterval → Set.range γ := fun t =>
  ⟨η t, hrange.symm ▸ Set.mem_range_self t⟩
 let f : unitInterval → unitInterval := fun t => e.symm (lift t)
 have heval (t) : γ (f t) = η t := by
  have h := congrArg Subtype.val (e.apply_symm_apply (lift t))
  exact h
 have hzero : f 0 = 0 := hγ (by simpa using heval 0)
 have hone : f 1 = 1 := hγ (by simpa using heval 1)
 have hc : Continuous f := e.symm.continuous.comp
  (η.continuous.subtype_mk (fun t => hrange.symm ▸ Set.mem_range_self t))
 have hi : Function.Injective f := by
  intro s t hst
  apply hη
  rw [← heval s, ← heval t, hst]
 refine ⟨f, hc, ?_, hzero, hone, heval⟩
 apply hc.strictMono_of_inj_boundedOrder _ hi
 simpa only [show (⊥ : unitInterval) = 0 from rfl,
  show (⊤ : unitInterval) = 1 from rfl, hzero, hone] using
  (show (0 : unitInterval) ≤ 1 from zero_le_one)
end Qc
end
end
section
noncomputable section
open Set Zarankiewicz
namespace Qc
lemma Qc7 {a b p q : unitInterval} (hab : a < b) :
  QY a b p < QY a b q ↔ p < q := by
 have hd : 0 < b.val - a.val := sub_pos.mpr hab
 change (1 - p.val) * a.val + p.val * b.val <
  (1 - q.val) * a.val + q.val * b.val ↔ p.val < q.val
 have he : ((1 - q.val) * a.val + q.val * b.val) -
   ((1 - p.val) * a.val + p.val * b.val) =
   (q.val - p.val) * (b.val - a.val) := by ring
 rw [← sub_pos, he, mul_pos_iff_of_pos_right hd, sub_pos]
lemma QeN (A B : Plane) (p q : ℝ) :
  Qc.Qk A B q - Qc.Qk A B p = (q-p) • (B-A) := by
 ext <;> simp [Qc.Qk] <;> ring
theorem Qef {a b : Plane} (γ η : Path a b)
  (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hrange : Set.range γ = Set.range η)
  (a₀ a₁ b₀ b₁ : unitInterval) (ha : a₀ < a₁) (hb : b₀ < b₁)
  (A B C D : Plane)
  (hγseg : ∀t, γ (QY a₀ a₁ t) = Qc.Qk A B t.val)
  (hηseg : ∀t, η (QY b₀ b₁ t) = Qc.Qk C D t.val)
  (p q : unitInterval) (hp : p < 1) (hq : q < 1)
  (hpoint : Qc.Qk A B p.val = Qc.Qk C D q.val) :
  ∃ r : ℝ, 0 < r ∧ D-C = r • (B-A) := by
 obtain ⟨f, hc, hf, _, _, heval⟩ := Qk3 γ η hγ hη hrange
 let u := QY a₀ a₁ p
 let v := QY b₀ b₁ q
 have hmatch : f v = u := hγ (by rw [heval, hηseg, hγseg, hpoint])
 have hu : u < a₁ := by
  simpa [u, QY] using (Qc7 ha).mpr hp
 have hv : v < b₁ := by
  simpa [v, QY] using (Qc7 hb).mpr hq
 obtain ⟨c, huc, hcmin⟩ := exists_between (lt_min hu (hmatch ▸ hf hv))
 have hfc : f v < c := by rwa [hmatch]
 obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo hv.le hc.continuousOn
  ⟨hfc, (lt_min_iff.mp hcmin).2⟩
 have hctop : c < a₁ := (lt_min_iff.mp hcmin).1
 obtain ⟨p', hp'⟩ := Ww a₀ a₁ ha c
  ⟨(QcM a₀ a₁ p ha.le).1.trans huc.le, hctop.le⟩
 obtain ⟨q', hq'⟩ := Ww b₀ b₁ hb t
  ⟨(QcM b₀ b₁ q hb.le).1.trans ht.1.le, ht.2.le⟩
 have hpp : p < p' := (Qc7 ha).mp (by simpa [hp'] using huc)
 have hqq : q < q' := (Qc7 hb).mp (by simpa [hq'] using ht.1)
 have hpoint' : Qc.Qk A B p'.val =
   Qc.Qk C D q'.val := by
  rw [← hγseg, ← hηseg, hp', hq', ← hft, heval]
 have heq : (p'.val-p.val) • (B-A) = (q'.val-q.val) • (D-C) := by
  rw [← QeN, ← QeN,
   hpoint, hpoint']
 have hα : 0 < p'.val-p.val := sub_pos.mpr hpp
 have hβ : 0 < q'.val-q.val := sub_pos.mpr hqq
 refine ⟨(q'.val-q.val)⁻¹ * (p'.val-p.val), mul_pos (inv_pos.mpr hβ) hα, ?_⟩
 calc
  D-C = (q'.val-q.val)⁻¹ • ((q'.val-q.val) • (D-C)) := by
   rw [smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
  _ = (q'.val-q.val)⁻¹ • ((p'.val-p.val) • (B-A)) := by rw [heq]
  _ = _ := by rw [smul_smul]
theorem Qic {a b : Plane} (γ η : Path a b)
  (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hrange : Set.range γ = Set.range η)
  (a₀ a₁ b₀ b₁ : unitInterval) (ha : a₀ < a₁) (hb : b₀ < b₁)
  (A B C D : Plane)
  (hγseg : ∀t, γ (QY a₀ a₁ t) = Qc.Qk A B t.val)
  (hηseg : ∀t, η (QY b₀ b₁ t) = Qc.Qk C D t.val)
  (x : Plane) (hx : x ∈ QJ A B) (hy : x ∈ QJ C D) :
  ∃ r : ℝ, 0 < r ∧ D-C = r • (B-A) := by
 obtain ⟨p, hp, hpx⟩ := hx
 obtain ⟨q, hq, hqx⟩ := hy
 exact Qef γ η hγ hη hrange a₀ a₁ b₀ b₁ ha hb A B C D
  hγseg hηseg ⟨p, hp.1.le, hp.2.le⟩ ⟨q, hq.1.le, hq.2.le⟩ hp.2 hq.2
  (hpx.trans hqx.symm)
end Qc
end
end
section
noncomputable section
open Set Zarankiewicz
namespace Qc
lemma Qid {a b : Plane} (γ : Path a b)
  (a₀ a₁ : unitInterval) (A B : Plane)
  (hseg : ∀t, γ (QY a₀ a₁ t) = Qc.Qk A B t.val) :
  ∀t, γ.symm (QY (unitInterval.symm a₁) (unitInterval.symm a₀) t) =
   Qc.Qk B A t.val := by
 intro t
 have hi : unitInterval.symm
   (QY (unitInterval.symm a₁) (unitInterval.symm a₀) t) =
   QY a₀ a₁ (unitInterval.symm t) := by
  apply Subtype.ext
  simp only [unitInterval.symm, QY]
  ring
 rw [Path.symm_apply, Function.comp_apply, hi, hseg]
 ext <;> simp [Qc.Qk, unitInterval.symm] <;> ring
theorem QiB {a b : Plane} (γ η : Path a b)
  (hγ : Function.Injective γ) (hη : Function.Injective η)
  (hrange : Set.range γ = Set.range η)
  (a₀ a₁ b₀ b₁ : unitInterval) (ha : a₀ < a₁) (hb : b₀ < b₁)
  (A B C D : Plane)
  (hγseg : ∀t, γ (QY a₀ a₁ t) = Qc.Qk A B t.val)
  (hηseg : ∀t, η (QY b₀ b₁ t) = Qc.Qk C D t.val)
  (hpoint : B = D) :
  ∃ r : ℝ, 0 < r ∧ C-D = r • (A-B) := by
 apply Qef γ.symm η.symm
  (hγ.comp unitInterval.symmHomeomorph.injective)
  (hη.comp unitInterval.symmHomeomorph.injective)
  (by simpa only [Path.symm_range] using hrange)
  (unitInterval.symm a₁) (unitInterval.symm a₀)
  (unitInterval.symm b₁) (unitInterval.symm b₀)
  (unitInterval.symm_lt_symm.mpr ha) (unitInterval.symm_lt_symm.mpr hb)
  B A D C (Qid γ a₀ a₁ A B hγseg)
  (Qid η b₀ b₁ C D hηseg) 0 0
  (by norm_num) (by norm_num)
 simpa [Qc.Qk] using hpoint
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open Polynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def QmT (node : ι → ℝ) : ℝ[X] := ∏ i, (X-C (node i))
def QmC (node : ι → ℝ) (i : ι) : ℝ :=
 (QmT node).derivative.eval (node i)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
open scoped BigOperators Classical
noncomputable section
namespace Qc
abbrev Qf6 := MvPolynomial (Fin 4) ℝ
def QjS {ι : Type*} [Fintype ι] (node : ι → ℝ) (i : ι) : ℝ :=
 (Zarankiewicz.QmC node i)⁻¹
def Qma (d : ℕ) : Submodule ℝ Qf6 :=
 MvPolynomial.degreesLE ℝ (Fin 4) (d • (Finset.univ : Finset (Fin 4)).val)
def QfK : Qf6 →ₗ[ℝ] Qf6 :=
 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1)).toLinearMap
def Qe0 : Qf6 →ₗ[ℝ] Qf6 :=
 (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3)).toLinearMap
def Qbk (s : ℕ) : Submodule ℝ Qf6 :=
 Qma (s - 2) ⊓ LinearMap.ker (QfK - LinearMap.id) ⊓
  LinearMap.ker (Qe0 - LinearMap.id)
def QlI (x u y v : ℝ) : Qf6 →ₗ[ℝ] ℝ :=
 (MvPolynomial.aeval ![x, u, y, v]).toLinearMap
def QhK {ι : Type*} (order : LinearOrder ι) (p q : ι) : ℝ :=
 letI := order
 if p < q then 1 / 2 else if q < p then -(1 / 2) else 0
abbrev QbG (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
def Qhn {n : ℕ} (z : Fin n → Fin n → ℝ) (v : Fin n) : ℝ :=
 (∑ i, z i v) - ∑ p, z v p
def Qke {n : ℕ} (J : QbG n)
  (z z' : Fin n → Fin n → ℝ) : ℝ :=
 ∑ i, ∑ p, ∑ k, ∑ q, J i p k q * z i p * z' k q
def Qli {n : ℕ} (node : Fin n → ℝ) (J : QbG n)
  (H : Qf6) : ℝ :=
 ∑ i, ∑ p, ∑ k, ∑ q, J i p k q * QjS node i * QjS node p *
  QjS node k * QjS node q * QlI (node i) (node p) (node k) (node q) H
def Qlj {n : ℕ} (J : QbG n) :
  Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
 Finset.univ.filter fun a =>
  a.1.1 < a.1.2 ∧ a.2.1 < a.2.2 ∧
  a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧
  a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2 ∧
  J a.1.1 a.1.2 a.2.1 a.2.2 ≠ 0
end Qc
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open PolynomialModule
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
def Bounded (k : ℕ) (p : PolynomialModule ℝ W) : Prop :=
 ∀ n, k ≤ n → p.coeff n = 0
theorem Qnd (k : ℕ) : Bounded k (0 : PolynomialModule ℝ W) := by
 intro n hn
 simp
theorem Qnj {k : ℕ} {p q : PolynomialModule ℝ W}
  (hp : Bounded k p) (hq : Bounded k q) : Bounded k (p + q) := by
 intro n hn
 simp [hp n hn, hq n hn]
variable {ι : Type*}
def constrained (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
  (k : ℕ) : Submodule ℝ (PolynomialModule ℝ Z) where
 carrier := {p | Bounded k p ∧ ∀ i, Z.subtype (eval (node i) p) ∈ U i}
 zero_mem' := ⟨Qnd k, by simp⟩
 add_mem' := by
  intro p q hp hq
  refine ⟨Qnj hp.1 hq.1, ?_⟩
  intro i
  simpa using (U i).add_mem (hp.2 i) (hq.2 i)
 smul_mem' := by
  intro c p hp
  refine ⟨?_, ?_⟩
  ·intro n hn
   change c • p.coeff n = 0
   rw [hp.1 n hn, smul_zero]
  ·intro i
   simpa using (U i).smul_mem c (hp.2 i)
variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
def QgM (k : ℕ) : constrained U node Z k →ₗ[ℝ] (Fin k → Z) where
 toFun p n := p.val.coeff n
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
theorem Qg4 (k : ℕ) :
  Function.Injective (QgM U node Z k) := by
 intro p q he
 apply Subtype.ext
 apply PolynomialModule.ext
 apply Finsupp.ext
 intro n
 by_cases hn : n < k
 ·exact congrFun he ⟨n, hn⟩
 ·rw [p.property.1 n (by omega), q.property.1 n (by omega)]
instance QmQ [FiniteDimensional ℝ W] (k : ℕ) :
  FiniteDimensional ℝ (constrained U node Z k) :=
 FiniteDimensional.of_injective (QgM U node Z k)
  (Qg4 U node Z k)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open PolynomialModule
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {ι : Type*}
variable [Fintype ι]
variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open PolynomialModule
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
open Finset
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open PolynomialModule
open Finset
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
open scoped BigOperators
noncomputable section
namespace Qc
theorem QkS (d : ℕ) (P : Qf6) :
  P ∈ Qma d ↔ ∀ i, P.degreeOf i ≤ d := by
 change P.degrees ≤ _ ↔ _
 rw [Multiset.le_iff_count]
 simp [← MvPolynomial.degreeOf_def]
theorem QfL (s : ℕ) (P : Qf6) :
  P ∈ Qbk s ↔
   (∀ i, P.degreeOf i ≤ s - 2) ∧ QfK P = P ∧ Qe0 P = P := by
 simp [Qbk, QkS, sub_eq_zero, and_assoc]
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators
open Module
namespace Qc
def Qmb : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ where
 toFun m := (m 0, m 1)
 invFun p := Finsupp.equivFunOnFinite.symm ![p.1, p.2]
 left_inv m := by
  ext i
  fin_cases i <;> simp
 right_inv p := by simp
@[simp] theorem Qnk (a b : ℕ) : Qmb.symm (a,b) 0 = a := rfl
@[simp] theorem Qnl (a b : ℕ) : Qmb.symm (a,b) 1 = b := rfl
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open MvPolynomial
namespace Qc
end Qc
end
end
section
noncomputable section
open MvPolynomial
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
open Module MvPolynomial
namespace Qc
abbrev Qap (d : ℕ) := Fin 4 → Fin (d + 1)
def Qam {d : ℕ} (t : Qap d) : Fin 4 →₀ ℕ :=
 Finsupp.equivFunOnFinite.symm (fun i => (t i).val)
@[simp] lemma Qnp {d : ℕ} (t : Qap d) (i : Fin 4) :
  Qam t i = (t i).val := rfl
def QmD (d : ℕ) :
  {m : Fin 4 →₀ ℕ // ∀ i, m i ≤ d} ≃ Qap d where
 toFun m i := ⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩
 invFun t := ⟨Qam t, fun i => Nat.le_of_lt_succ (t i).isLt⟩
 left_inv m := by apply Subtype.ext; ext i; rfl
 right_inv t := rfl
lemma Qk4 (d : ℕ) :
  Qma d = MvPolynomial.restrictSupport ℝ {m | ∀ i, m i ≤ d} := by
 ext P
 rw [QkS, MvPolynomial.mem_restrictSupport_iff]
 simp only [degreeOf_le_iff, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]
 exact ⟨fun h m hm i => h i m hm, fun h i m hm => h m hm i⟩
def QlJ (d : ℕ) : Basis (Qap d) ℝ (Qma d) :=
 ((MvPolynomial.basisRestrictSupport ℝ _).reindex (QmD d)).map
  (LinearEquiv.ofEq _ _ (Qk4 d).symm)
@[simp] lemma QnC (d : ℕ) (P : Qma d) (t : Qap d) :
  (QlJ d).repr P t = P.val.coeff (Qam t) := by
 rfl
end Qc
end
end
section
noncomputable section
namespace Qc
@[simp] lemma Qns (P Q : Qf6) :
  QfK (P * Q) = QfK P * QfK Q := by
 exact map_mul (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1)) P Q
@[simp] lemma Qnr (P Q : Qf6) :
  Qe0 (P * Q) = Qe0 P * Qe0 Q := by
 exact map_mul (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3)) P Q
end Qc
end
end
section
noncomputable section
open MvPolynomial
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qc
theorem Qje {d : ℕ} (e : Equiv.Perm (Fin 4)) (P : Qf6)
  (t : Qap d) :
  (rename e P).coeff (Qam t) =
   P.coeff (Qam (fun i => t (e i))) := by
 have he : (Qam (fun i => t (e i))).mapDomain e = Qam t := by
  ext i
  simp [Finsupp.mapDomain_equiv_apply]
 rw [← he, coeff_rename_mapDomain e e.injective]
theorem Qnm {α : Type*} (t : Fin 4 → α) : ![t 0, t 1, t 2, t 3] = t := by
 funext i
 fin_cases i <;> simp
abbrev Qd7 (d : ℕ) := Sym2 (Fin (d + 1)) × Sym2 (Fin (d + 1))
def QjT {d : ℕ} (t : Qap d) : Qd7 d :=
 (s(t 0, t 1), s(t 2, t 3))
theorem Qlk {s : ℕ} (P : Qbk s)
  (a b c d : Fin (s - 2 + 1)) :
  P.val.coeff (Qam ![a, b, c, d]) = P.val.coeff (Qam ![b, a, c, d]) := by
 have he : (fun i => (![a, b, c, d] : Qap (s - 2))
   (Equiv.swap (0 : Fin 4) 1 i)) = ![b, a, c, d] := by
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
 have hp := ((QfL s P.val).mp P.property).2.1
 change rename (Equiv.swap (0 : Fin 4) 1) P.val = P.val at hp
 have hc := Qje (Equiv.swap (0 : Fin 4) 1) P.val ![a, b, c, d]
 rwa [he, hp] at hc
theorem Qk5 {s : ℕ} (P : Qbk s)
  (a b c d : Fin (s - 2 + 1)) :
  P.val.coeff (Qam ![a, b, c, d]) = P.val.coeff (Qam ![a, b, d, c]) := by
 have he : (fun i => (![a, b, c, d] : Qap (s - 2))
   (Equiv.swap (2 : Fin 4) 3 i)) = ![a, b, d, c] := by
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
 have hp := ((QfL s P.val).mp P.property).2.2
 change rename (Equiv.swap (2 : Fin 4) 3) P.val = P.val at hp
 have hc := Qje (Equiv.swap (2 : Fin 4) 3) P.val ![a, b, c, d]
 rwa [he, hp] at hc
def QhL {s : ℕ} (P : Qbk s) :
  Qd7 (s - 2) → ℝ := fun q =>
 Sym2.lift₂ ⟨(fun a b c d => P.val.coeff (Qam ![a, b, c, d])),
  fun a b c d => ⟨Qlk P a b c d, Qk5 P a b c d⟩⟩ q.1 q.2
@[simp] theorem Qm4 {s : ℕ} (P : Qbk s)
  (t : Qap (s - 2)) :
  QhL P (QjT t) = P.val.coeff (Qam t) := by
 simp [QhL, QjT, Qnm]
def Qnn (d : ℕ) (f : Qd7 d → ℝ) : Qma d :=
 (QlJ d).equivFun.symm (fun t => f (QjT t))
@[simp] theorem Qnw (d : ℕ) (f : Qd7 d → ℝ)
  (t : Qap d) :
  (Qnn d f).val.coeff (Qam t) = f (QjT t) := by
 change (QlJ d).equivFun ((QlJ d).equivFun.symm _) t = _
 rw [LinearEquiv.apply_symm_apply]
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qc
end Qc
end
end
section
noncomputable section
namespace Qc
@[simp] lemma QnD (x u y v : ℝ) (P Q : Qf6) :
  QlI x u y v (P * Q) = QlI x u y v P * QlI x u y v Q :=
 map_mul (MvPolynomial.aeval ![x, u, y, v]) P Q
end Qc
end
end
section
noncomputable section
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
namespace Qc
end Qc
end
end
section
noncomputable section
open PolynomialModule
open Zarankiewicz
namespace Qc
end Qc
end
end
section
noncomputable section
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open PolynomialModule Zarankiewicz
namespace Qc
end Qc
end
end
section
noncomputable section
open PolynomialModule Zarankiewicz MvPolynomial
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
section
noncomputable section
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
section QbG
variable {s : ℕ} (hs : 2 ≤ s) (node : Fin (2*s+1) → ℝ)
  (hnode : Function.Injective node) (J : QbG (2*s+1))
  (orders : ∀i : Fin (2*s+1), LinearOrder {j : Fin (2*s+1) // j≠i})
  (hloopLeft : ∀i k q, J i i k q=0) (hloopRight : ∀i p k, J i p k k=0)
  (hreverseLeft : ∀i p k q, J p i k q = -J i p k q)
  (hreverseRight : ∀i p k q, J i p q k = -J i p k q)
  (hskew : ∀i p k q, J k q i p = -J i p k q)
  (hlocal : ∀i (p q : {j : Fin (2*s+1) // j≠i}), J i p.val i q.val=QhK (orders i) p q)
  (htests : ∀H ∈ Qma (2*s-1), Qli node J H=0)
end QbG
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
namespace Qc
section QbG
variable {s : ℕ} (hs : 2 ≤ s) (node : Fin (2 * s + 1) → ℝ)
  (hnode : Function.Injective node) (J : QbG (2 * s + 1))
  (orders : ∀ i : Fin (2 * s + 1), LinearOrder {j : Fin (2 * s + 1) // j ≠ i})
  (hloopLeft : ∀ i k q, J i i k q = 0)
  (hloopRight : ∀ i p k, J i p k k = 0)
  (hreverseLeft : ∀ i p k q, J p i k q = -J i p k q)
  (hreverseRight : ∀ i p k q, J i p q k = -J i p k q)
  (hskew : ∀ i p k q, J k q i p = -J i p k q)
  (hlocal : ∀ i (p q : {j : Fin (2 * s + 1) // j ≠ i}),
   J i p.val i q.val = QhK (orders i) p q)
  (htests : ∀ H ∈ Qma (2 * s - 1), Qli node J H = 0)
include hs hnode orders hloopLeft hloopRight hreverseLeft hreverseRight hskew hlocal htests
end QbG
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qc
variable {V E : Type} {G : Qz V E}
theorem QjU (N : Xh G) (e f : E) :
  ZQ N f e = -ZQ N e f := by
 by_cases h : e = f
 ·subst f
  simp [ZQ]
 ·simp only [ZQ, h, Ne.symm h, ite_false]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact Qkd _ _ _ _
theorem QlK {N : Xh G} (O : W8 N)
  (v : V) (e f : E) : Zl O v f e = -Zl O v e f := by
 by_cases he : G.src e = v ∨ G.dst e = v
 ·by_cases hf : G.src f = v ∨ G.dst f = v
  ·let : LinearOrder (G.QbZ v) := O.order v
   rcases lt_trichotomy (⟨e,he⟩ : G.QbZ v) ⟨f,hf⟩ with h | h | h
   ·simp [Zl, he, hf, h, not_lt.mpr h.le]
   ·simp [Zl, he, hf, h]
   ·simp [Zl, he, hf, h, not_lt.mpr h.le]
  ·simp [Zl, he, hf]
 ·simp [Zl, he]
variable [Fintype V]
theorem Qkw {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
  (N : Xh G) (O : W8 N) (e f : E) :
  ZM O f e = -ZM O e f := by
 have hs : (∑ v, XM G v f * XM G v e * Zl O v f e) =
   -(∑ v, XM G v e * XM G v f * Zl O v e f) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [QlK]
  ring
 unfold ZM
 rw [QjU, hs]
 ring
variable [Fintype E]
theorem QlL (J : E → E → ℝ) (z z' : E → ℝ) :
  Xk J (-z) z' = -Xk J z z' := by
 simp [Xk, Finset.sum_neg_distrib]
theorem Qll (J : E → E → ℝ) (z z' : E → ℝ) :
  Xk J z (-z') = -Xk J z z' := by
 simp [Xk, Finset.sum_neg_distrib]
theorem QmE (J : E → E → ℝ) (hJ : ∀ e f, J f e = -J e f)
  (z z' : E → ℝ) : Xk J z' z = -Xk J z z' := by
 unfold Xk
 rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro e _
 rw [← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro f _
 rw [hJ]
 ring
theorem Qeg {n : ℕ} (i : Fin n) : Zz i i = 0 := by
 funext e
 have h : ¬(e.val.1 = i ∧ e.val.2 = i) := by
  rintro ⟨h1,h2⟩
  exact (ne_of_lt e.property) (h1.trans h2.symm)
 simp [Zz, h]
theorem Qca {n : ℕ} (i p : Fin n) :
  Zz p i = -Zz i p := by
 funext e
 by_cases h : e.val.1 = i ∧ e.val.2 = p
 ·have hn : ¬(e.val.1 = p ∧ e.val.2 = i) := by
   rintro ⟨h1,h2⟩
   exact (ne_of_lt e.property) (h.1.trans h2.symm)
  simp only [Zz, Pi.neg_apply, if_pos h, if_neg hn]
 ·by_cases hr : e.val.1 = p ∧ e.val.2 = i
  ·simp only [Zz, Pi.neg_apply, if_neg h, if_pos hr, neg_neg]
  ·simp only [Zz, Pi.neg_apply, if_neg h, if_neg hr, neg_zero]
theorem Qie {n : ℕ} (N : Xh (completeGraph n))
  (O : W8 N) :
  (∀ i k q, Xy O i i k q = 0) ∧
  (∀ i p k, Xy O i p k k = 0) ∧
  (∀ i p k q, Xy O p i k q = -Xy O i p k q) ∧
  (∀ i p k q, Xy O i p q k = -Xy O i p k q) ∧
  (∀ i p k q, Xy O k q i p = -Xy O i p k q) := by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·intro i k q
  simp [Xy, Qeg, Xk]
 ·intro i p k
  simp [Xy, Qeg, Xk]
 ·intro i p k q
  unfold Xy
  rw [Qca i p, QlL]
 ·intro i p k q
  unfold Xy
  rw [Qca k q, Qll]
 ·intro i p k q
  exact QmE _ (Qkw _ N O) _ _
end Qc
end
end
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qc
theorem Qaj {n : ℕ} (e : CompleteEdge n) :
  Zz e.val.1 e.val.2 = Pi.single e 1 := by
 funext f
 by_cases h : f = e
 ·subst f
  simp only [Zz, and_self, ite_true, Pi.single_eq_same]
 ·have hne : ¬(f.val.1 = e.val.1 ∧ f.val.2 = e.val.2) := by
   rintro ⟨h1,h2⟩
   exact h (Subtype.ext (Prod.ext h1 h2))
  have hrev : ¬(f.val.1 = e.val.2 ∧ f.val.2 = e.val.1) := by
   rintro ⟨h1,h2⟩
   have hf := f.property
   rw [h1,h2] at hf
   exact lt_asymm e.property hf
  simp only [Zz, if_neg hne, if_neg hrev, Pi.single_eq_of_ne h]
theorem Qif {n : ℕ} {N : Xh (completeGraph n)}
  (O : W8 N) (e f : CompleteEdge n) :
  Xy O e.val.1 e.val.2 f.val.1 f.val.2 = ZM O e f := by
 rw [Xy, Qaj, Qaj]
 simp [Xk, Pi.single_apply, ite_mul, mul_ite]
theorem QiC {n : ℕ} {N : Xh (completeGraph n)}
  (O : W8 N) (e f : CompleteEdge n)
  (h11 : e.val.1 ≠ f.val.1) (h12 : e.val.1 ≠ f.val.2)
  (h21 : e.val.2 ≠ f.val.1) (h22 : e.val.2 ≠ f.val.2) :
  ZM O e f = ZQ N e f := by
 have hs : (∑ v, XM (completeGraph n) v e *
   XM (completeGraph n) v f * Zl O v e f) = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  by_cases he1 : e.val.1 = v
  ·have hf1 : f.val.1 ≠ v := fun h => h11 (he1.trans h.symm)
   have hf2 : f.val.2 ≠ v := fun h => h12 (he1.trans h.symm)
   simp [XM, completeGraph, hf1, hf2]
  ·by_cases he2 : e.val.2 = v
   ·have hf1 : f.val.1 ≠ v := fun h => h21 (he2.trans h.symm)
    have hf2 : f.val.2 ≠ v := fun h => h22 (he2.trans h.symm)
    simp [XM, completeGraph, hf1, hf2]
   ·simp [XM, completeGraph, he1, he2]
 simp [ZM, hs]
theorem Qc5 {V E : Type} {G : Qz V E}
  (N : Xh G) (e f : E) (h : ZQ N e f ≠ 0) :
  (Qd.QfG N.toAdmissibleDrawing e f).Nonempty := by
 have hef : e ≠ f := by
  intro he
  subst f
  exact h (by simp [ZQ])
 rw [ZQ, if_neg hef] at h
 obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
 obtain ⟨j,hj,hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
 have hc : ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
   Qk ((N.QE e).vertices i) ((N.QE e).vertices (i+1)) s =
    Qk ((N.QE f).vertices j) ((N.QE f).vertices (j+1)) t := by
  by_contra hn
  exact hij (by unfold QbX; rw [if_neg hn])
 obtain ⟨s,hs,t,ht,hst⟩ := hc
 let x := Qk ((N.QE e).vertices i) ((N.QE e).vertices (i+1)) s
 have he : x ∈ edgeInterior N.toContinuousDrawing e :=
  (N.QE e).QbF N.toContinuousDrawing e ⟨i,Finset.mem_range.mp hi⟩ s hs
 have hf : x ∈ edgeInterior N.toContinuousDrawing f := by
  rw [show x = _ from hst]
  exact (N.QE f).QbF N.toContinuousDrawing f
   ⟨j,Finset.mem_range.mp hj⟩ t ht
 refine ⟨x, Finset.mem_filter.mpr ⟨?_,hef,he,hf⟩⟩
 exact N.crossings_finite.mem_toFinset.mpr ⟨e,f,hef,he,hf⟩
theorem QlM {n : ℕ} (N : Xh (completeGraph n))
  (O : W8 N) :
  (Qlj (Xy O)).card ≤ 2 * crossingCount N.toAdmissibleDrawing := by
 let W := ↥(Qlj (Xy O))
 let e : W → CompleteEdge n := fun w => ⟨w.val.1,(Finset.mem_filter.mp w.property).2.1⟩
 let f : W → CompleteEdge n := fun w => ⟨w.val.2,(Finset.mem_filter.mp w.property).2.2.1⟩
 have hc (w : W) : (Qd.QfG N.toAdmissibleDrawing (e w) (f w)).Nonempty := by
  obtain ⟨_,_,_,h11,h12,h21,h22,hJ⟩ := Finset.mem_filter.mp w.property
  apply Qc5
  have hr := Qif O (e w) (f w)
  rw [QiC O (e w) (f w) h11 h12 h21 h22] at hr
  exact fun hz => hJ (hr.trans hz)
 choose x hx using hc
 let φ : W → (Σ a : CompleteEdge n, Σ b : CompleteEdge n,
   ↥(Qd.QfG N.toAdmissibleDrawing a b)) :=
  fun w => ⟨e w,f w,⟨x w,hx w⟩⟩
 have hφ : Function.Injective φ := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun z => (z.1.val,z.2.1.val)) hab
 have hcard := Fintype.card_le_of_injective φ hφ
 have hs := Qd.QkW N.toAdmissibleDrawing
 simpa only [W, Fintype.card_coe, Fintype.card_sigma, hs] using hcard
end Qc
end
end
section
noncomputable section
open Set
open scoped BigOperators Classical
namespace Qc
variable {V E : Type} {G : Qz V E}
theorem Qz.Qk6 (G : Qz V E) (e f : E) (hef : e ≠ f)
  (i v : V) (hei : G.src e = i ∨ G.dst e = i) (hfi : G.src f = i ∨ G.dst f = i)
  (hev : G.src e = v ∨ G.dst e = v) (hfv : G.src f = v ∨ G.dst f = v) : v = i := by
 by_contra hvi
 apply hef
 apply G.simple e f
 rcases hei with hei | hei <;> rcases hfi with hfi | hfi <;>
  rcases hev with hev | hev <;> rcases hfv with hfv | hfv <;> simp_all
theorem Qig (G : Qz V E) (v : V) (e : E)
  (h : ¬(G.src e = v ∨ G.dst e = v)) : XM G v e = 0 := by
 simp [XM, (not_or.mp h).1, (not_or.mp h).2]
theorem QkT (G : Qz V E) (v : V) (e : E)
  (h : G.src e = v ∨ G.dst e = v) : XM G v e ^ 2 = 1 := by
 rcases h with h | h
 ·simp [XM, h]
 ·by_cases hs : G.src e = v <;> simp [XM, hs, h]
theorem Qgc (N : Xh G) (e f : E)
  (hef : e ≠ f) (i : V) (he : G.src e = i ∨ G.dst e = i)
  (hf : G.src f = i ∨ G.dst f = i) : ZQ N e f = 0 := by
 have hadj : G.src e = G.src f ∨ G.src e = G.dst f ∨
   G.dst e = G.src f ∨ G.dst e = G.dst f := by
  rcases he with he | he <;> rcases hf with hf | hf <;> simp_all
 by_contra hn
 obtain ⟨x,hx⟩ := Qc5 N e f hn
 obtain ⟨_,_,hxe,hxf⟩ := Finset.mem_filter.mp hx
 exact Set.disjoint_left.mp (N.Qi7 e f hef hadj) hxe hxf
theorem QjA [Fintype V] (N : Xh G)
  (O : W8 N) (e f : E) (hef : e ≠ f) (i : V)
  (he : G.src e = i ∨ G.dst e = i) (hf : G.src f = i ∨ G.dst f = i) :
  ZM O e f = (1 / 2 : ℝ) *
   (XM G i e * XM G i f * Zl O i e f) := by
 have hs : (∑ v, XM G v e * XM G v f * Zl O v e f) =
   XM G i e * XM G i f * Zl O i e f := by
  apply Finset.sum_eq_single i
  ·intro v _ hvi
   by_cases hev : G.src e = v ∨ G.dst e = v
   ·by_cases hfv : G.src f = v ∨ G.dst f = v
    ·exact False.elim (hvi (G.Qk6 e f hef i v he hf hev hfv))
    ·rw [Qig G v f hfv]
     ring
   ·rw [Qig G v e hev]
    ring
  ·simp
 simp only [ZM, hs, Qgc N e f hef i he hf,
  zero_add]
def Wm {n : ℕ} (i : Fin n) (p : {j : Fin n // j ≠ i}) :
  (completeGraph n).QbZ i :=
 if h : i < p.val then ⟨⟨(i,p.val),h⟩,Or.inl rfl⟩
 else ⟨⟨(p.val,i),lt_of_le_of_ne (le_of_not_gt h) p.property⟩,Or.inr rfl⟩
theorem QiD {n : ℕ} (i : Fin n) (p : {j : Fin n // j ≠ i}) :
  (if (Wm i p).val.val.1 = i then
   (Wm i p).val.val.2 else (Wm i p).val.val.1) = p.val := by
 by_cases h : i < p.val <;> simp [Wm, h, p.property]
theorem Qes {n : ℕ} (i : Fin n) :
  Function.Injective (Wm i) := by
 intro p q hpq
 apply Subtype.ext
 have h := congrArg (fun e : (completeGraph n).QbZ i =>
  if e.val.val.1 = i then e.val.val.2 else e.val.val.1) hpq
 simpa only [QiD] using h
theorem Qfj {n : ℕ} (i : Fin n) (p : {j : Fin n // j ≠ i}) :
  Zz i p.val =
   XM (completeGraph n) i (Wm i p).val •
    Pi.single (Wm i p).val 1 := by
 by_cases h : i < p.val
 ·simpa [Wm, h, XM, completeGraph] using
   Qaj (⟨(i,p.val),h⟩ : CompleteEdge n)
 ·have hp : p.val < i := lt_of_le_of_ne (le_of_not_gt h) p.property
  have he := Qca p.val i
  rw [show Zz p.val i = Pi.single (⟨(p.val,i),hp⟩ : CompleteEdge n) 1 from
   Qaj ⟨(p.val,i),hp⟩] at he
  simpa [Wm, h, XM, completeGraph, p.property] using he
theorem Qlm [Fintype E] (J : E → E → ℝ) (a b : ℝ) (z z' : E → ℝ) :
  Xk J (a • z) (b • z') = (a*b) * Xk J z z' := by
 simp only [Xk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro e _
 apply Finset.sum_congr rfl
 intro f _
 ring
theorem QmU {ι : Type} (order : LinearOrder ι) (p : ι) :
  QhK order p p = 0 := by
 let _ : LinearOrder ι := order
 simp [QhK]
theorem Qln {n : ℕ} (N : Xh (completeGraph n))
  (O : W8 N) :
  ∃ orders : ∀ i : Fin n, LinearOrder {j : Fin n // j ≠ i},
   ∀ i (p q : {j : Fin n // j ≠ i}),
    Xy O i p.val i q.val = QhK (orders i) p q := by
 let orders (i : Fin n) : LinearOrder {j : Fin n // j ≠ i} :=
  @LinearOrder.lift' _ _ (O.order i) (Wm i) (Qes i)
 refine ⟨orders,?_⟩
 intro i p q
 by_cases hpq : p = q
 ·subst q
  have hh := (Qie N O).2.2.2.2 i p.val i p.val
  have hz : Xy O i p.val i p.val = 0 := by linarith
  rw [hz]
  exact (QmU (orders i) p).symm
 ·let e := Wm i p
  let f := Wm i q
  have hef : e.val ≠ f.val := fun h =>
   hpq (Qes i (Subtype.ext h))
  rw [Xy, Qfj, Qfj,
   Qlm]
  have hsingle : Xk (ZM O) (Pi.single e.val 1) (Pi.single f.val 1) =
    ZM O e.val f.val := by
   simp [Xk, Pi.single_apply, ite_mul, mul_ite]
  change (XM (completeGraph n) i e.val * XM (completeGraph n) i f.val) *
   Xk (ZM O) (Pi.single e.val 1) (Pi.single f.val 1) = _
  rw [hsingle, QjA N O e.val f.val hef i e.property f.property]
  calc
   _ = (1/2 : ℝ) * (XM (completeGraph n) i e.val ^ 2) *
     (XM (completeGraph n) i f.val ^ 2) * Zl O i e.val f.val := by ring
   _ = (1/2 : ℝ) * Zl O i e.val f.val := by
    rw [QkT _ _ _ e.property, QkT _ _ _ f.property]
    ring
   _ = QhK (orders i) p q := by
    unfold Zl
    rw [dif_pos e.property, dif_pos f.property]
    change (1/2 : ℝ) *
     (if @LT.lt _ (O.order i).toLT e f then 1
      else if @LT.lt _ (O.order i).toLT f e then -1 else 0) =
     (if @LT.lt _ (O.order i).toLT e f then 1/2
      else if @LT.lt _ (O.order i).toLT f e then -(1/2) else 0)
    split_ifs <;> ring
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
variable {V E A : Type} [Fintype E] [Fintype A]
theorem Qmc (G : Qz V E) (w : A → E → ℝ) (v : V) :
  boundary G (fun e => ∑ a, w a e) v = ∑ a, boundary G (w a) v := by
 simp only [boundary,Finset.sum_mul]
 exact Finset.sum_comm
theorem Qne (G : Qz V E) (c : ℝ) (w : E → ℝ) (v : V) :
  boundary G (fun e => c*w e) v = c*boundary G w v := by
 simp only [boundary,Finset.mul_sum,mul_assoc]
theorem Qih (J : E → E → ℝ) (w : A → E → ℝ) (z : E → ℝ) :
  Xk J (fun e => ∑ a, w a e) z = ∑ a, Xk J (w a) z := by
 simp only [Xk,Finset.sum_mul]
 simp_rw [Finset.sum_comm (f := fun f a => w a _ * z f * J _ f)]
 exact Finset.sum_comm
theorem QhM (J : E → E → ℝ) (z : E → ℝ) (w : A → E → ℝ) :
  Xk J z (fun e => ∑ a, w a e) = ∑ a, Xk J z (w a) := by
 simp only [Xk,Finset.mul_sum,Finset.sum_mul]
 simp_rw [Finset.sum_comm (f := fun f a => z _ * w a f * J _ f)]
 exact Finset.sum_comm
theorem Qfs (J : E → E → ℝ) (c : ℝ) (z w : E → ℝ) :
  Xk J (fun e => c*z e) w = c*Xk J z w := by
 simp only [Xk,Finset.mul_sum,mul_assoc]
theorem Qe1 (J : E → E → ℝ) (c : ℝ) (z w : E → ℝ) :
  Xk J z (fun e => c*w e) = c*Xk J z w := by
 simp only [Xk,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro e _
 apply Finset.sum_congr rfl
 intro f _
 ring
omit [Fintype E] [Fintype A] in
theorem Qjf {n : ℕ} (i p v : Fin n) :
  boundary (completeGraph n) (Zz i p) v =
   (if p=v then 1 else 0) - (if i=v then 1 else 0) := by
 rcases lt_trichotomy i p with hip | rfl | hpi
 ·let e : CompleteEdge n := ⟨(i,p),hip⟩
  have hs := Qaj e
  change Zz i p = Pi.single e 1 at hs
  rw [hs]
  simp [boundary,Pi.single_apply,completeGraph,e]
  exact congrArg₂ (fun x y : ℝ => x-y)
   (ite_cond_congr rfl) (ite_cond_congr rfl)
 ·rw [Qeg]
  simp [boundary]
 ·let e : CompleteEdge n := ⟨(p,i),hpi⟩
  have hs := Qaj e
  change Zz p i = Pi.single e 1 at hs
  rw [Qca,hs]
  simp [boundary,Pi.single_apply,completeGraph,e]
  exact congrArg₂ (fun x y : ℝ => x-y)
   (ite_cond_congr rfl) (ite_cond_congr rfl)
def QeB {n : ℕ} (z : Fin n → Fin n → ℝ) : CompleteEdge n → ℝ :=
 fun e => ∑ i, ∑ p, z i p * Zz i p e
omit [Fintype E] [Fintype A] in
theorem Qii {n : ℕ} (z : Fin n → Fin n → ℝ) (v : Fin n) :
  boundary (completeGraph n) (QeB z) v = Qhn z v := by
 unfold QeB
 rw [Qmc]
 simp_rw [Qmc,Qne,Qjf,mul_sub]
 simp [Qhn,Finset.sum_sub_distrib]
omit [Fintype E] [Fintype A] in
theorem Qg5 {n : ℕ} {N : Xh (completeGraph n)}
  (O : W8 N) (z z' : Fin n → Fin n → ℝ) :
  Qke (Xy O) z z' =
   Xk (ZM O) (QeB z) (QeB z') := by
 unfold QeB
 simp_rw [Qih,QhM,Qfs,Qe1]
 unfold Qke Xy
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro p _
 apply Finset.sum_congr rfl
 intro k _
 apply Finset.sum_congr rfl
 intro q _
 ring
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
variable {V E : Type} [Fintype E]
theorem QlN (J : E → E → ℝ) (x y z : E → ℝ) :
  Xk J (x+y) z = Xk J x z + Xk J y z := by
 simp [Xk,add_mul,Finset.sum_add_distrib]
theorem Qlp (J : E → E → ℝ) (x y z : E → ℝ) :
  Xk J x (y+z) = Xk J x y + Xk J x z := by
 simp [Xk,mul_add,add_mul,Finset.sum_add_distrib]
theorem Qlq (J : E → E → ℝ) (c : ℝ) (x y : E → ℝ) :
  Xk J (c•x) y = c*Xk J x y :=
 Qfs J c x y
theorem Qk7 (J : E → E → ℝ) (c : ℝ) (x y : E → ℝ) :
  Xk J x (c•y) = c*Xk J x y :=
 Qe1 J c x y
theorem Qgo [Fintype V] (G : Qz V E)
  (J : E → E → ℝ)
  (hcycles : ∀ C C' : Xm G, Xk J C.ZO C'.ZO = 0)
  (z z' : E → ℝ) (hz : ∀ v, boundary G z v = 0) (hz' : ∀ v, boundary G z' v = 0) :
  Xk J z z' = 0 := by
 have hy := (Qi9 G z').mp hz'
 have hright (C : Xm G) : Xk J C.ZO z' = 0 := by
  clear hz'
  induction hy using Submodule.span_induction with
  | mem y hy =>
   obtain ⟨C',rfl⟩ := hy
   exact hcycles C C'
  | zero => simp [Xk]
  | add x y _ _ hx hy => rw [Qlp,hx,hy,add_zero]
  | smul c x _ hx => rw [Qk7,hx,mul_zero]
 have hx := (Qi9 G z).mp hz
 clear hz
 induction hx using Submodule.span_induction with
 | mem x hx =>
  obtain ⟨C,rfl⟩ := hx
  exact hright C
 | zero => simp [Xk]
 | add x y _ _ hx hy => rw [QlN,hx,hy,add_zero]
 | smul c x _ hx => rw [Qlq,hx,mul_zero]
end Qc
end
end
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
open Qd
variable {V E : Type} {G : Qz V E}
namespace Xm
theorem QmV (C : Xm G) (i : Fin C.length) : C.QaF i = C.dart i := by
 exact congrArg C.dart (Fin.ext (Nat.mod_eq_of_lt i.isLt))
theorem QhN (C : Xm G) :
  C.ZO = fun e => ∑ i, WA (C.dart i) * (Pi.single (C.edge i) (1 : ℝ) : E → ℝ) e := by
 funext e
 unfold ZO
 apply Finset.sum_congr rfl
 intro i _
 by_cases h : C.edge i = e
 ·subst e
  simp [Qnq]
 ·simp [h]
end Xm
variable [Fintype E]
theorem QjV (J : E → E → ℝ) (e f : E) (a b : ℝ) :
  Xk J (Pi.single e a) (Pi.single f b) = a*b*J e f := by
 simp [Xk,Pi.single_apply]
theorem QjW (J : E → E → ℝ) (C C' : Xm G) :
  Xk J C.ZO C'.ZO =
   ∑ i, ∑ j, WA (C.dart i) * WA (C'.dart j) * J (C.edge i) (C'.edge j) := by
 rw [C.QhN,C'.QhN]
 simp_rw [Qih,QhM,Qfs,
  Qe1,QjV]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring
theorem QhX (J : E → E → ℝ) (C C' : Xm G) :
  Xk J C.ZO C'.ZO =
   ∑ i ∈ Finset.range C.length, ∑ j ∈ Finset.range C'.length,
    WA (C.QaF i) * WA (C'.QaF j) *
     J (C.QaF i).edge (C'.QaF j).edge := by
 rw [QjW]
 rw [← Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro i _
 rw [← Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro j _
 simp only [Xm.QmV,Xm.Qm3]
end Qc
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qy (t : ℝ) : Plane := ((1-t^2)/(1+t^2), 2*t/(1+t^2))
theorem Zq (t : ℝ) : 0 < 1+t^2 := by nlinarith [sq_nonneg t]
theorem Qdl (t : ℝ) : (Qy t).1^2+(Qy t).2^2 = 1 := by
 have h := ne_of_gt (Zq t)
 dsimp [Qy]
 field_simp
 ring
theorem QhO (t : ℝ) : (Qy t).2/(1+(Qy t).1) = t := by
 have h := ne_of_gt (Zq t)
 have hden : 1+(Qy t).1 = 2/(1+t^2) := by
  dsimp [Qy]
  field_simp
  ring
 rw [hden]
 dsimp [Qy]
 field_simp
theorem QhP : Function.Injective Qy := by
 intro a b hab
 have hh := congrArg (fun z : Plane => z.2/(1+z.1)) hab
 simpa only [QhO] using hh
theorem Qlr (a b c : ℝ) :
  Xd (Qy a) (Qy b) (Qy c) =
   4*(b-a)*(c-a)*(c-b)/((1+a^2)*(1+b^2)*(1+c^2)) := by
 have ha := ne_of_gt (Zq a)
 have hb := ne_of_gt (Zq b)
 have hc := ne_of_gt (Zq c)
 dsimp [Xd,QG,Qy]
 field_simp
 ring
theorem Qbm (a b c : ℝ) (hab : a<b) (hbc : b<c) :
  0 < Xd (Qy a) (Qy b) (Qy c) := by
 rw [Qlr]
 exact div_pos
  (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab))
   (sub_pos.mpr (hab.trans hbc))) (sub_pos.mpr hbc))
  (mul_pos (mul_pos (Zq a) (Zq b)) (Zq c))
theorem Qm7 (a b c : Plane) : Xd b c a = Xd a b c := by
 dsimp [Xd,QG]
 ring
theorem QeT (a b c : Plane) : Xd a c b = -Xd a b c := by
 exact Qce (b-a) (c-a)
theorem Qdy (a c b d : ℝ) (hac : a<c) (hcb : c<b) (hbd : b<d) :
  Qt (Qy a) (Qy b) (Qy c) (Qy d) = 1 := by
 apply Qgb
 ·rw [QeT]
  exact neg_neg_of_pos (Qbm a c b hac hcb)
 ·exact Qbm a b d (hac.trans hcb) hbd
 ·rw [Qm7]
  exact Qbm a c d hac (hcb.trans hbd)
 ·rw [QeT]
  exact neg_neg_of_pos (Qbm c b d hcb hbd)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def ZP (a b : ℝ) : ℝ := if a < b then 1 else if b < a then -1 else 0
def Xt (a b c d : ℝ) : ℝ :=
 (ZP a c-ZP a d-ZP b c+ZP b d)/2
theorem Qg6 (a b c d : ℝ) :
  Xt b a c d = -Xt a b c d := by
 unfold Xt
 ring
theorem QgN (a b c d : ℝ) (hab : a<b) (hbc : b<c) (hcd : c<d) :
  Qt (Qy a) (Qy b) (Qy c) (Qy d) = 0 := by
 have hh := QcQ (Qy a) (Qy b) (Qy c) (Qy d)
  (Or.inl ⟨Qbm a b c hab hbc,Qbm a b d hab (hbc.trans hcd)⟩)
 simp [Qt,hh]
theorem Qij (a c d b : ℝ) (hac : a<c) (hcd : c<d) (hdb : d<b) :
  Qt (Qy a) (Qy b) (Qy c) (Qy d) = 0 := by
 have hc : Xd (Qy a) (Qy b) (Qy c) < 0 := by
  rw [QeT]
  exact neg_neg_of_pos (Qbm a c b hac (hcd.trans hdb))
 have hd : Xd (Qy a) (Qy b) (Qy d) < 0 := by
  rw [QeT]
  exact neg_neg_of_pos (Qbm a d b (hac.trans hcd) hdb)
 have hh := QcQ _ _ _ _ (Or.inr ⟨hc,hd⟩)
 simp [Qt,hh]
theorem Qe2 (a b c d : ℝ) (hab : a<b) (hcd : c<d)
  (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
  Qt (Qy a) (Qy b) (Qy c) (Qy d) =
   Xt a b c d := by
 by_cases hac' : a<c
 ·by_cases hbc' : b<c
  ·rw [QgN a b c d hab hbc' hcd]
   unfold Xt ZP
   split_ifs <;> norm_num <;> linarith
  ·have hcb : c<b := lt_of_le_of_ne (le_of_not_gt hbc') (Ne.symm hbc)
   by_cases hbd' : b<d
   ·rw [Qdy a c b d hac' hcb hbd']
    unfold Xt ZP
    split_ifs <;> norm_num <;> linarith
   ·have hdb : d<b := lt_of_le_of_ne (le_of_not_gt hbd') (Ne.symm hbd)
    rw [Qij a c d b hac' hcd hdb]
    unfold Xt ZP
    split_ifs <;> norm_num <;> linarith
 ·have hca : c<a := lt_of_le_of_ne (le_of_not_gt hac') (Ne.symm hac)
  by_cases hda : d<a
  ·rw [WB, QgN c d a b hcd hda hab]
   unfold Xt ZP
   split_ifs <;> norm_num <;> linarith
  ·have had' : a<d := lt_of_le_of_ne (le_of_not_gt hda) had
   by_cases hdb : d<b
   ·rw [WB, Qdy c a d b hca had' hdb]
    unfold Xt ZP
    split_ifs <;> norm_num <;> linarith
   ·have hbd' : b<d := lt_of_le_of_ne (le_of_not_gt hdb) hbd
    rw [WB, Qij c a b d hca hab hbd']
    unfold Xt ZP
    split_ifs <;> norm_num <;> linarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qg7 (a b c d : Plane) :
  Qt a b d c = -Qt a b c d := by
 rw [WB d c a b,Wq c d a b,
  neg_neg,WB a b c d]
theorem QgS (a b c d : ℝ) :
  Xt a b d c = -Xt a b c d := by
 unfold Xt
 ring
theorem Qdz (a b c d : ℝ) (hab : a<b) (hcd : c ≠ d)
  (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
  Qt (Qy a) (Qy b) (Qy c) (Qy d) =
   Xt a b c d := by
 rcases lt_or_gt_of_ne hcd with hcd | hdc
 ·exact Qe2 a b c d hab hcd hac had hbc hbd
 ·have hh := Qe2 a b d c hab hdc had hac hbd hbc
  rw [Qg7, QgS] at hh
  exact neg_injective hh
theorem Qik (a b c d : ℝ) (hab : a ≠ b) (hcd : c ≠ d)
  (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
  Qt (Qy a) (Qy b) (Qy c) (Qy d) =
   (ZP a c-ZP a d-ZP b c+ZP b d)/2 := by
 change _ = Xt a b c d
 rcases lt_or_gt_of_ne hab with hab | hba
 ·exact Qdz a b c d hab hcd hac had hbc hbd
 ·have hh := Qdz b a c d hba hcd hbc hbd hac had
  rw [Wq, Qg6] at hh
  exact neg_injective hh
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qr
variable {a b : Plane} {γ : Path a b}
def QlO (P : Qr γ) (i : Fin P.pieces) : Set Plane :=
 segment ℝ (γ (P.knot i.castSucc)) (γ (P.knot i.succ))
theorem QlP (P : Qr γ) (i : Fin P.pieces)
  (x : Plane) (hx : x ∈ P.QlO i) :
  ∃ t : unitInterval, γ (QY (P.knot i.castSucc) (P.knot i.succ) t)=x := by
 rw [QlO,← Path.range_segment] at hx
 obtain ⟨t,ht⟩ := hx
 refine ⟨t,(P.affine i t).trans ?_⟩
 simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
theorem Qkx (P : Qr γ) (i : Fin P.pieces) :
  P.QlO i ⊆ Set.range γ := by
 intro x hx
 obtain ⟨t,ht⟩ := P.QlP i x hx
 exact ⟨QY (P.knot i.castSucc) (P.knot i.succ) t,ht⟩
end Zarankiewicz.Qr
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Qeh {a b : Plane} (γ δ : Path a b)
  (hγ : Function.Injective γ) (hsub : Set.range δ ⊆ Set.range γ) :
  Set.range δ=Set.range γ := by
 apply Set.Subset.antisymm hsub
 rintro x ⟨t,rfl⟩
 have hc : IsPreconnected (γ ⁻¹' Set.range δ) :=
  (isPreconnected_range δ.continuous).preimage_of_isClosedMap hγ γ.continuous.isClosedMap hsub
 have h0 : (0 : unitInterval) ∈ γ ⁻¹' Set.range δ := ⟨0,δ.source.trans γ.source.symm⟩
 have h1 : (1 : unitInterval) ∈ γ ⁻¹' Set.range δ := ⟨1,δ.target.trans γ.target.symm⟩
 exact hc.Icc_subset h0 h1 t.property
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qr.QmW {a b : Plane} {γ : Path a b}
  (P : Qr γ) : Qe (Set.range γ) a b where
 pieces := P.pieces
 vertices := P.vertices
 first := P.Qbj
 last := P.QbD
 QaR := ⟨0,γ.source⟩
 inside := by
  intro i hi
  let j : Fin P.pieces := ⟨i,hi⟩
  have h0 : P.vertices i=γ (P.knot j.castSucc) := P.QdM j.castSucc
  have h1 : P.vertices (i+1)=γ (P.knot j.succ) := P.QdM j.succ
  rw [h0,h1]
  exact P.Qkx j
theorem Qe.Qkf {O : Set Plane} {a b : Plane}
  (P : Qe O a b) (hab : a ≠ b) : 0 < P.pieces := by
 by_contra hh
 have hz : P.pieces=0 := by omega
 exact hab (P.first.symm.trans (hz ▸ P.last))
theorem QiE {a b : Plane} (γ : Path a b)
  (hinj : Function.Injective γ) (hpoly : Qcx γ) :
  ∃ P : Qe (Set.range γ) a b,
   Set.range P.path=Set.range γ ∧ Function.Injective P.path ∧ 0 < P.pieces ∧
   (∀ i, i < P.pieces → P.vertices (i+1)-P.vertices i ≠ 0) ∧
   (∀ i, i+2 ≤ P.pieces →
    QG (P.vertices (i+1)-P.vertices i) (P.vertices (i+2)-P.vertices (i+1)) ≠ 0) ∧
   (∀ Q : Qe (Set.range γ) a b, P.pieces ≤ Q.pieces) := by
 have hab : a ≠ b := by
  intro h
  exact zero_ne_one (hinj (γ.source.trans (h.trans γ.target.symm)))
 obtain ⟨Q⟩ := hpoly.Qg3
 obtain ⟨P,hmin⟩ := QiA ⟨Q.QmW⟩
 exact ⟨P,Qeh γ P.path hinj P.Qdx,
  P.Qc6 hab hmin,P.Qkf hab,
  P.Qau hmin,P.Qcy hmin,hmin⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Zj (o u v x : Plane) : Plane :=
 (QG (x-o) v/QG u v,QG u (x-o)/QG u v)
def Zp (o u v s : Plane) : Plane := o+s.1 • u+s.2 • v
theorem Qhu (o u v : Plane) (h : QG u v ≠ 0) (x : Plane) :
  Zp o u v (Zj o u v x)=x := by
 have hc := mul_inv_cancel₀ h
 apply Prod.ext
 ·dsimp [Zp,Zj,QG] at *
  simp only [div_eq_mul_inv]
  linear_combination (x.1-o.1)*hc
 ·dsimp [Zp,Zj,QG] at *
  simp only [div_eq_mul_inv]
  linear_combination (x.2-o.2)*hc
theorem Qa3 (o u v : Plane) (h : QG u v ≠ 0) (s : Plane) :
  Zj o u v (Zp o u v s)=s := by
 have hc := mul_inv_cancel₀ h
 apply Prod.ext
 ·dsimp [Zp,Zj,QG] at *
  simp only [div_eq_mul_inv]
  linear_combination s.1*hc
 ·dsimp [Zp,Zj,QG] at *
  simp only [div_eq_mul_inv]
  linear_combination s.2*hc
theorem Qet (o u v : Plane) : Continuous (Zj o u v) := by
 unfold Zj QG
 fun_prop
theorem Qgp (o u v : Plane) : Continuous (Zp o u v) := by
 unfold Zp
 fun_prop
def Qky (o u v : Plane) (h : QG u v ≠ 0)
  (U : Set Plane) (hU : IsOpen U) : OpenPartialHomeomorph Plane Plane where
 toFun := Zj o u v
 invFun := Zp o u v
 source := Zj o u v ⁻¹' U
 target := U
 map_source' := fun {_} hx => hx
 map_target' := fun {s} hs => by
  change Zj o u v (Zp o u v s) ∈ U
  rw [Qa3 o u v h]
  exact hs
 left_inv' := fun {x} _ => Qhu o u v h x
 right_inv' := fun {s} _ => Qa3 o u v h s
 continuousOn_toFun := (Qet o u v).continuousOn
 continuousOn_invFun := (Qgp o u v).continuousOn
 open_source := hU.preimage (Qet o u v)
 open_target := hU
@[simp] theorem QfM (o u v : Plane) : Zj o u v o=(0,0) := by
 simp [Zj]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Qhv (a b c d o : Plane) (t s : ℝ)
  (ho : o=Qk a b t) :
  Zp o (b-a) (d-c) (s-t,0)=Qk a b s := by
 rw [ho]
 apply Prod.ext <;> dsimp [Zp,Qk] <;> ring
theorem Qg8 (a b c d o : Plane) (t s : ℝ)
  (ho : o=Qk c d t) :
  Zp o (b-a) (d-c) (0,s-t)=Qk c d s := by
 rw [ho]
 apply Prod.ext <;> dsimp [Zp,Qk] <;> ring
theorem QdN (a b c d o : Plane) (t s : ℝ)
  (hd : QG (b-a) (d-c) ≠ 0) (ho : o=Qk a b t) :
  Zj o (b-a) (d-c) (Qk a b s)=(s-t,0) := by
 rw [← Qhv a b c d o t s ho]
 exact Qa3 o (b-a) (d-c) hd _
theorem QdA (a b c d o : Plane) (t s : ℝ)
  (hd : QG (b-a) (d-c) ≠ 0) (ho : o=Qk c d t) :
  Zj o (b-a) (d-c) (Qk c d s)=(0,s-t) := by
 rw [← Qg8 a b c d o t s ho]
 exact Qa3 o (b-a) (d-c) hd _
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def QbU (a b : ℕ → Plane) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) : (n : ℕ) → Path (a 0) (b n)
 | 0 => p 0
 | n+1 => ((QbU a b p q n).trans (q n)).trans (p (n+1))
theorem Qbq (a b : ℕ → Plane) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) : (n : ℕ) → ∀ x,
  x ∈ Set.range (QbU a b p q n) ↔
   (∃ i, i ≤ n ∧ x ∈ Set.range (p i)) ∨ (∃ i, i < n ∧ x ∈ Set.range (q i))
 | 0, x => by
  constructor
  ·intro h
   exact Or.inl ⟨0,le_rfl,h⟩
  ·rintro (⟨i,hi,h⟩ | ⟨i,hi,h⟩)
   ·have he : i=0 := by omega
    subst i
    exact h
   ·omega
 | n+1, x => by
  rw [QbU,Path.trans_range,Path.trans_range,Set.mem_union,Set.mem_union,
   Qbq a b p q n]
  constructor
  ·intro hx
   rcases hx with hx | hx
   ·rcases hx with hx | hx
    ·rcases hx with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
     ·exact Or.inl ⟨i,by omega,h⟩
     ·exact Or.inr ⟨i,by omega,h⟩
    ·exact Or.inr ⟨n,by omega,hx⟩
   ·exact Or.inl ⟨n+1,le_rfl,hx⟩
  ·rintro (⟨i,hi,h⟩ | ⟨i,hi,h⟩)
   ·by_cases he : i=n+1
    ·subst i
     exact Or.inr h
    ·exact Or.inl (Or.inl (Or.inl ⟨i,by omega,h⟩))
   ·by_cases he : i=n
    ·subst i
     exact Or.inl (Or.inr h)
    ·exact Or.inl (Or.inl (Or.inr ⟨i,by omega,h⟩))
theorem QdF (a b : ℕ → Plane) (p : ∀ i, Path (a i) (b i))
  (q : ∀ i, Path (b i) (a (i+1))) : (n : ℕ) →
  (∀ i, i ≤ n → Function.Injective (p i)) → (∀ i, i < n → Function.Injective (q i)) →
  (∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (Set.range (p i)) (Set.range (p j))) →
  (∀ i j, i < n → j < n → i ≠ j → Disjoint (Set.range (q i)) (Set.range (q j))) →
  (∀ i j, i ≤ n → j < n → ∀ x, x ∈ Set.range (p i) → x ∈ Set.range (q j) →
   (i=j ∧ x=b j) ∨ (i=j+1 ∧ x=a (j+1))) →
  Function.Injective (QbU a b p q n)
 | 0, hp, _, _, _, _ => hp 0 le_rfl
 | n+1, hp, hq, hpp, hqq, hpq => by
  have hprev : Function.Injective (QbU a b p q n) :=
   QdF a b p q n (fun i hi => hp i (by omega))
    (fun i hi => hq i (by omega)) (fun i j hi hj => hpp i j (by omega) (by omega))
    (fun i j hi hj => hqq i j (by omega) (by omega))
    (fun i j hi hj => hpq i j (by omega) (by omega))
  have hfirst : Function.Injective ((QbU a b p q n).trans (q n)) := by
   apply Qba _ _ hprev (hq n (by omega))
   intro x hx hy
   rcases (Qbq a b p q n x).mp hx with ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩
   ·rcases hpq i n (by omega) (by omega) x hh hy with ⟨he,hx⟩ | ⟨he,hx⟩
    ·exact hx
    ·omega
   ·exact False.elim (Set.disjoint_left.mp (hqq i n (by omega) (by omega) (by omega)) hh hy)
  apply Qba _ _ hfirst (hp (n+1) le_rfl)
  intro x hx hy
  rw [Path.trans_range] at hx
  rcases hx with hx | hx
  ·rcases (Qbq a b p q n x).mp hx with ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩
   ·exact False.elim (Set.disjoint_left.mp (hpp i (n+1) (by omega) le_rfl (by omega)) hh hy)
   ·rcases hpq (n+1) i le_rfl (by omega) x hy hh with ⟨he,hx⟩ | ⟨he,hx⟩ <;> omega
  ·rcases hpq (n+1) n le_rfl (by omega) x hy hx with ⟨he,hx⟩ | ⟨he,hx⟩
   ·omega
   ·exact hx
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Classical Topology
def QZ (z : Plane) (r : ℝ) : Set Plane := {x | Qa (x-z) ≤ r^2}
theorem Qcz (z x : Plane) (r : ℝ) (hr : 0 ≤ r)
  (hx : x ∈ QZ z r) : dist x z ≤ r := by
 change (x.1-z.1)^2+(x.2-z.2)^2 ≤ r^2 at hx
 rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
 have h₁ := sq_nonneg (x.1-z.1)
 have h₂ := sq_nonneg (x.2-z.2)
 constructor <;> constructor <;> nlinarith
theorem Qjg {ι : Type*} [Fintype ι]
  (z : ι → Plane) (K : ι → Set Plane) (hK : ∀ i, IsCompact (K i))
  (hz : ∀ i, z i ∉ K i) :
  ∃ r : ℝ, 0 < r ∧ ∀ i, Disjoint (QZ (z i) r) (K i) := by
 have hex (i : ι) : ∃ ε : ℝ, 0 < ε ∧ Metric.ball (z i) ε ⊆ (K i)ᶜ :=
  Metric.mem_nhds_iff.mp ((hK i).isClosed.isOpen_compl.mem_nhds (hz i))
 choose radius hpos hclear using hex
 obtain ⟨r,hr,hbound⟩ := Xx Finset.univ radius (fun i _ => hpos i)
 refine ⟨r,hr,?_⟩
 intro i
 apply Set.disjoint_left.mpr
 intro x hx hmem
 have hd := Qcz (z i) x r hr.le hx
 exact hclear i (hd.trans_lt (hbound i (Finset.mem_univ _))) hmem
theorem Qjh {ι : Type*} [Fintype ι] [DecidableEq ι]
  (z : ι → Plane) (hz : Function.Injective z) :
  ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → Disjoint (QZ (z i) r) (QZ (z j) r) := by
 obtain ⟨δ,hδ,hgap⟩ := Xx
  (Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2)) (fun ij => dist (z ij.1) (z ij.2)) (by
   intro ij hij
   exact dist_pos.mpr (hz.ne (Finset.mem_filter.mp hij).2))
 refine ⟨δ/3,by positivity,?_⟩
 intro i j hij
 apply Set.disjoint_left.mpr
 intro x hx hy
 have h₁ := Qcz (z i) x (δ/3) (by positivity) hx
 have h₂ := Qcz (z j) x (δ/3) (by positivity) hy
 have htri := dist_triangle (z i) x (z j)
 rw [dist_comm (z i) x] at htri
 have hg := hgap (i,j) (by simpa using hij)
 linarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QbH (z : Plane) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
  QZ z r ⊆ QZ z s := by
 intro x hx
 change Qa (x-z) ≤ r^2 at hx
 change Qa (x-z) ≤ s^2
 nlinarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
abbrev XP (D : Qg m n) := ↥(WC D)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
structure Qc8 {a b : Plane} (γ : Path a b) (z : Plane) (r : ℝ) (τ : unitInterval) where
 enter : unitInterval
 leave : unitInterval
 Qm8 : enter ≤ τ
 Qm9 : τ ≤ leave
 QnF : γ enter ∈ QZ z r
 QnG : γ leave ∈ QZ z r
 QnE : ∀ t, γ t ∈ QZ z r → enter ≤ t ∧ t ≤ leave
 Qls : 0 < enter → Qa (γ enter-z)=r^2
 Qlu : leave < 1 → Qa (γ leave-z)=r^2
 Qmd : 0 < τ → enter < τ
 Qme : τ < 1 → τ < leave
namespace Qc8
variable {a b z : Plane} {γ : Path a b} {r : ℝ} {τ : unitInterval}
theorem QgC (P : Qc8 γ z r τ) : P.enter < P.leave := by
 by_cases ht : τ=0
 ·exact P.Qm8.trans_lt (P.Qme (by rw [ht]; exact zero_lt_one))
 ·exact (P.Qmd (lt_of_le_of_ne (show 0 ≤ τ from τ.property.1) (Ne.symm ht))).trans_le P.Qm9
end Qc8
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qlv {a b : Plane} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (r : ℝ)
  (P : ∀ i, Qc8 γ (γ (τ i)) r (τ i)) (i : Fin k) :
  Path (γ (P i.castSucc).leave) (γ (P i.succ).enter) :=
 QmL γ (P i.castSucc).leave (P i.succ).enter
theorem Qhw {a b : Plane} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (r : ℝ) (P : ∀ i, Qc8 γ (γ (τ i)) r (τ i))
  (hsep : ∀ i j, i < j → (P i).leave < (P j).enter) :
  StrictMono (fun i => (P i).enter) := by
 intro i j hij
 exact (P i).QgC.trans (hsep i j hij)
theorem Qf7 {a b : Plane} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (hτ : StrictMono τ) (h0 : τ 0=0)
  (h1 : τ (Fin.last k)=1) (r : ℝ) (P : ∀ i, Qc8 γ (γ (τ i)) r (τ i))
  (i : Fin k) (t : unitInterval)
  (ht : t ∈ Set.Icc (P i.castSucc).leave (P i.succ).enter) : t ∉ Set.range τ := by
 rintro ⟨j,hj⟩
 have hleft : τ i.castSucc < 1 := by
  rw [← h1]
  exact hτ (show i.castSucc < Fin.last k from i.isLt)
 have hright : 0 < τ i.succ := by
  rw [← h0]
  exact hτ (show (0 : Fin (k+1)) < i.succ by change 0 < i.val+1; omega)
 by_cases hji : j ≤ i.castSucc
 ·have hh := (hτ.monotone hji).trans_lt ((P i.castSucc).Qme hleft)
  exact hh.not_ge (ht.1.trans_eq hj.symm)
 ·have hij : i.succ ≤ j := by
   change i.val+1 ≤ j.val
   have hh : ¬ j.val ≤ i.val := hji
   omega
  have hh := ((P i.succ).Qmd hright).trans_le (hτ.monotone hij)
  exact hh.not_ge (hj.trans_le ht.2)
theorem Qbh {a b : Plane} (γ : Path a b) {k : ℕ}
  (τ : Fin (k+1) → unitInterval) (r : ℝ) (P : ∀ i, Qc8 γ (γ (τ i)) r (τ i))
  (hsep : ∀ i j, i < j → (P i).leave < (P j).enter)
  (i j : Fin k) (hij : i < j) :
  Disjoint (Set.Icc (P i.castSucc).leave (P i.succ).enter)
   (Set.Icc (P j.castSucc).leave (P j.succ).enter) := by
 have hi : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
 have hgap := ((Qhw γ τ r P hsep).monotone hi).trans_lt (P j.castSucc).QgC
 apply Set.disjoint_left.mpr
 intro t ht hu
 exact hgap.not_ge (hu.1.trans ht.2)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
structure Qb (D : Qg m n) where
 radius : ℝ
 radius_pos : 0 < radius
 ZV : ∀ x y : XP D, x ≠ y →
  Disjoint (QZ x.val radius) (QZ y.val radius)
 count : Xb m n → ℕ
 count_pos : ∀ e, 0 < count e
 node : ∀ e, Fin (count e+1) → unitInterval
 increasing : ∀ e, StrictMono (node e)
 first : ∀ e, node e 0=0
 last : ∀ e, node e (Fin.last (count e))=1
 Qil : ∀ e, Set.range (node e)=(D.edge e) ⁻¹' WC D
 ZH : ∀ e i, Qc8 (D.edge e) (D.edge e (node e i)) radius (node e i)
 separated : ∀ e i j, i < j → (ZH e i).leave < (ZH e j).enter
 QlQ : ∀ e (x : XP D) t,
  D.edge e t ∈ QZ x.val radius → ∃ u, D.edge e u=x.val
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QeC (u v : Plane) (t : ℝ) :
  Qa (u+t • v)=Qa u+2*t*Qbx u v+t^2*Qa v := by
 dsimp [Qa,Qbx]
 ring
theorem Qhx (a b z : Plane) (t : ℝ) :
  Qa (Qk a b t-z)=
   Qa (a-z)+2*t*Qbx (a-z) (b-a)+t^2*Qa (b-a) := by
 dsimp [Qa,Qbx,Qk]
 ring
theorem Qkz (z a b : Plane) (r : ℝ)
  (ha : r^2 < Qa (a-z)) (hd : 0 ≤ Qbx (a-z) (b-a)) :
  segment ℝ a b ⊆ {x | r^2 < Qa (x-z)} := by
 intro x hx
 rw [← Path.range_segment] at hx
 obtain ⟨t,rfl⟩ := hx
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 change r^2 < Qa (Qk a b t.val-z)
 rw [Qhx]
 have h₁ : 0 ≤ 2*t.val*Qbx (a-z) (b-a) := mul_nonneg (mul_nonneg (by norm_num) t.property.1) hd
 have h₂ : 0 ≤ t.val^2*Qa (b-a) := by dsimp [Qa]; positivity
 linarith
theorem QlR (z x : Plane) (r α : ℝ)
  (hx : Qa (x-z)=r^2) (hr : 0 < r) (hα : 0 < α) :
  segment ℝ x (x+α • (x-z)) ⊆ insert x {y | r^2 < Qa (y-z)} := by
 intro y hy
 rw [← Path.range_segment] at hy
 obtain ⟨t,rfl⟩ := hy
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 by_cases ht : t.val=0
 ·left
  change Qk x (x+α • (x-z)) t.val=x
  rw [ht,Qbl]
 ·right
  have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
  change r^2 < Qa (Qk x (x+α • (x-z)) t.val-z)
  have he : Qa (Qk x (x+α • (x-z)) t.val-z)=
    (1+t.val*α)^2*Qa (x-z) := by
   dsimp [Qa,Qk]
   ring
  rw [he,hx]
  have hp := mul_pos htpos hα
  nlinarith [sq_pos_of_pos hr,mul_pos hp (sq_pos_of_pos hr)]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qmf {ι : Type*} (z : ι → Plane) (r : ℝ) : Set Plane :=
 {x | ∀ i, r^2 < Qa (x-z i)}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
abbrev Xz (C : Qb D) := (e : Xb m n) × Fin (C.count e)
theorem Qgq (C : Qb D) (e : Xb m n) (i : Fin (C.count e+1)) :
  D.edge e (C.node e i) ∈ WC D := by
 change C.node e i ∈ (D.edge e) ⁻¹' WC D
 rw [← C.Qil e]
 exact ⟨i,rfl⟩
def QdU (C : Qb D) (i : C.Xz) : XP D :=
 ⟨D.edge i.1 (C.node i.1 i.2.castSucc),C.Qgq i.1 i.2.castSucc⟩
def Qft (C : Qb D) (i : C.Xz) : XP D :=
 ⟨D.edge i.1 (C.node i.1 i.2.succ),C.Qgq i.1 i.2.succ⟩
def WE (C : Qb D) (i : C.Xz) : Plane :=
 D.edge i.1 (C.ZH i.1 i.2.castSucc).leave
def QaG (C : Qb D) (i : C.Xz) : Plane :=
 D.edge i.1 (C.ZH i.1 i.2.succ).enter
def arc (C : Qb D) (i : C.Xz) : Path (C.WE i) (C.QaG i) :=
 Qlv (D.edge i.1) (C.node i.1) C.radius (C.ZH i.1) i.2
theorem QgD (C : Qb D) (i : C.Xz) :
  (C.ZH i.1 i.2.castSucc).leave < (C.ZH i.1 i.2.succ).enter :=
 C.separated i.1 i.2.castSucc i.2.succ (by change i.2.val < i.2.val+1; omega)
theorem QdV (C : Qb D) (i : C.Xz) : C.WE i ≠ C.QaG i := by
 intro he
 exact (C.QgD i).ne (D.edge_injective i.1 he)
theorem Qji (C : Qb D) (i : C.Xz) :
  Set.range (C.arc i)=D.edge i.1 '' Set.Icc (C.ZH i.1 i.2.castSucc).leave (C.ZH i.1 i.2.succ).enter :=
 Qj9 (D.edge i.1) _ _ (C.QgD i)
theorem Qhy (C : Qb D) (i : C.Xz) (x : Plane)
  (hx : x ∈ Set.range (C.arc i)) : x ∉ WC D := by
 rw [C.Qji] at hx
 obtain ⟨t,ht,rfl⟩ := hx
 intro hh
 have hp : t ∈ Set.range (C.node i.1) := by rw [C.Qil]; exact hh
 exact Qf7 (D.edge i.1) (C.node i.1) (C.increasing i.1)
  (C.first i.1) (C.last i.1) C.radius (C.ZH i.1) i.2 t ht hp
theorem QfY (C : Qb D) (i : C.Xz) :
  Qa (C.WE i-(C.QdU i).val)=C.radius^2 := by
 exact (C.ZH i.1 i.2.castSucc).Qlu
  ((C.QgD i).trans_le (show (C.ZH i.1 i.2.succ).enter ≤ 1 from (C.ZH i.1 i.2.succ).enter.property.2))
theorem QgT (C : Qb D) (i : C.Xz) :
  Qa (C.QaG i-(C.Qft i).val)=C.radius^2 := by
 exact (C.ZH i.1 i.2.succ).Qls
  ((show 0 ≤ (C.ZH i.1 i.2.castSucc).leave from (C.ZH i.1 i.2.castSucc).leave.property.1).trans_lt (C.QgD i))
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
theorem QeD (C : Qb D) (p q : C.Xz) (hpq : p ≠ q) :
  Disjoint (Set.range (C.arc p)) (Set.range (C.arc q)) := by
 apply Set.disjoint_left.mpr
 intro x hx hy
 have hxm := C.Qhy p x hx
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 rw [C.Qji] at hx hy
 obtain ⟨s,hs,hsx⟩ := hx
 obtain ⟨t,ht,htx⟩ := hy
 have hef : e=f := Qcq D e f s t (hsx.trans htx.symm)
  (hsx.symm ▸ hxm)
 subst f
 have hst : s=t := D.edge_injective e (hsx.trans htx.symm)
 rw [← hst] at ht
 have hij : i ≠ j := by
  intro he
  subst j
  exact hpq rfl
 rcases lt_or_gt_of_ne hij with hij | hji
 ·exact Set.disjoint_left.mp
   (Qbh (D.edge e) (C.node e) C.radius (C.ZH e) (C.separated e) i j hij) hs ht
 ·exact Set.disjoint_left.mp
   (Qbh (D.edge e) (C.node e) C.radius (C.ZH e) (C.separated e) j i hji) ht hs
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
abbrev Port (C : Qb D) := C.Xz × Bool
def Qw (C : Qb D) (p : C.Port) : Plane :=
 if p.2 then C.QaG p.1 else C.WE p.1
def Qbb (C : Qb D) (p : C.Port) : XP D :=
 if p.2 then C.Qft p.1 else C.QdU p.1
theorem QdB (C : Qb D) (p : C.Port) :
  C.Qw p ∈ Set.range (C.arc p.1) := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact ⟨0,(C.arc i).source⟩
 ·exact ⟨1,(C.arc i).target⟩
theorem Xq (C : Qb D) : Function.Injective C.Qw := by
 rintro ⟨i,s⟩ ⟨j,t⟩ he
 have hij : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (C.QeD i j h)
   (C.QdB (i,s)) (he.symm ▸ C.QdB (j,t))
 subst j
 have hst : s=t := by
  cases s <;> cases t
  ·rfl
  ·exact False.elim (C.QdV i he)
  ·exact False.elim (C.QdV i he.symm)
  ·rfl
 subst t
 rfl
theorem WR (C : Qb D) (p : C.Port) :
  Qa (C.Qw p-(C.Qbb p).val)=C.radius^2 := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact C.QfY i
 ·exact C.QgT i
abbrev XQ (C : Qb D) (x : XP D) := {p : C.Port // C.Qbb p=x}
theorem QaV (C : Qb D) (x : XP D) (p : C.XQ x) :
  Qa (C.Qw p.val-x.val)=C.radius^2 := by
 simpa only [p.property] using C.WR p.val
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qd9 (a b c d : Plane)
  (ha : Xd c d a ≠ 0) (hb : Xd c d b ≠ 0)
  (hc : Xd a b c ≠ 0) (hd : Xd a b d ≠ 0) :
  Q8 a b c d := by
 intro t ht u hu he
 have hdet : QG (b-a) (d-c) ≠ 0 := by
  intro hz
  have hdiff := Qgh a b c d
  have heq : Xd a b c=Xd a b d := by linarith
  have hh := congrArg (Xd a b) he
  rw [Qab,Qh5,← heq] at hh
  apply hc
  nlinarith
 have ht0 : t ≠ 0 := by
  intro h
  subst t
  rw [Qbl] at he
  exact ha (by rw [he,Qab])
 have ht1 : t ≠ 1 := by
  intro h
  subst t
  rw [Qcd] at he
  exact hb (by rw [he,Qab])
 have hu0 : u ≠ 0 := by
  intro h
  subst u
  rw [Qbl] at he
  exact hc (by rw [← he,Qab])
 have hu1 : u ≠ 1 := by
  intro h
  subst u
  rw [Qcd] at he
  exact hd (by rw [← he,Qab])
 exact ⟨hdet,⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 ht1⟩,
  ⟨lt_of_le_of_ne hu.1 hu0.symm,lt_of_le_of_ne hu.2 hu1⟩⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QiX (z a b c : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (hc : Qa (c-z)=r^2) (hab : a ≠ b)
  (hd : QG (b-a) (c-a)=0) : c=a ∨ c=b := by
 have hlen := ZG (b-a) (sub_ne_zero.mpr (Ne.symm hab))
 let t := Qbx (b-a) (c-a)/Qa (b-a)
 have hp : c-a=t • (b-a) := ZR (b-a) (c-a)
  (sub_ne_zero.mpr (Ne.symm hab)) hd
 have hba : (a-z)+(b-a)=b-z := by abel
 have hca : c-z=(a-z)+t • (b-a) := by rw [← hp]; abel
 have h₁ := QeC (a-z) (b-a) 1
 simp only [one_smul,hba,ha,hb,one_pow,one_mul] at h₁
 rw [hca,QeC,ha] at hc
 have hh : t*(t-1)*Qa (b-a)=0 := by linear_combination hc+t*h₁
 have ht := (mul_eq_zero.mp hh).resolve_right (ne_of_gt hlen)
 rcases mul_eq_zero.mp ht with ht | ht
 ·left
  rw [ht,zero_smul] at hp
  exact sub_eq_zero.mp hp
 ·right
  have ht1 : t=1 := sub_eq_zero.mp ht
  rw [ht1,one_smul] at hp
  exact sub_left_injective hp
theorem QbV (z a b c : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (hc : Qa (c-z)=r^2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
  Xd a b c ≠ 0 := by
 intro hd
 exact (QiX z a b c r ha hb hc hab hd).elim
  (fun h => hac h.symm) (fun h => hbc h.symm)
theorem QcA (z a b c d : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (hc : Qa (c-z)=r^2) (hd : Qa (d-z)=r^2)
  (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
  Q8 a b c d := by
 exact Qd9 a b c d
  (QbV z c d a r hc hd ha hcd hac.symm had.symm)
  (QbV z c d b r hc hd hb hcd hbc.symm hbd.symm)
  (QbV z a b c r ha hb hc hab hac hbc)
  (QbV z a b d r ha hb hd hab had hbd)
theorem QdW (z a b : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (hab : a ≠ b) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
  Qa (Qk a b t-z) < r^2 := by
 have he : Qa (Qk a b t-z)=
   (1-t)*Qa (a-z)+t*Qa (b-z)-t*(1-t)*Qa (b-a) := by
  dsimp [Qa,Qk]
  ring
 have hp := mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
  (ZG (b-a) (sub_ne_zero.mpr hab.symm))
 rw [he,ha,hb]
 linarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
abbrev QC (C : Qb D) :=
 (e : Xb m n) × {i : Fin (C.count e+1) // 0 < i.val ∧ i.val < C.count e}
def QS (C : Qb D) (p : C.QC) : XP D :=
 ⟨D.edge p.1 (C.node p.1 p.2.val),C.Qgq p.1 p.2.val⟩
def Qae (C : Qb D) (p : C.QC) : C.Xz :=
 ⟨p.1,⟨p.2.val.val-1,by have h := p.2.property; omega⟩⟩
def Qb4 (C : Qb D) (p : C.QC) : C.Xz :=
 ⟨p.1,⟨p.2.val.val,p.2.property.2⟩⟩
def XH (C : Qb D) (p : C.QC) : C.Port := (C.Qae p,true)
def XL (C : Qb D) (p : C.QC) : C.Port := (C.Qb4 p,false)
theorem QfN (C : Qb D) (p : C.QC) :
  (C.Qae p).2.succ=p.2.val := by
 apply Fin.ext
 change p.2.val.val-1+1=p.2.val.val
 have h := p.2.property.1
 omega
theorem QdC (C : Qb D) (p : C.QC) :
  C.Qbb (C.XH p)=C.QS p := by
 apply Subtype.ext
 change D.edge p.1 (C.node p.1 (C.Qae p).2.succ)=D.edge p.1 (C.node p.1 p.2.val)
 rw [C.QfN]
theorem QdD (C : Qb D) (p : C.QC) :
  C.Qbb (C.XL p)=C.QS p := rfl
theorem Qgr (C : Qb D) (p : C.QC) :
  C.Qw (C.XH p)=D.edge p.1 (C.ZH p.1 p.2.val).enter := by
 change D.edge p.1 (C.ZH p.1 (C.Qae p).2.succ).enter=_
 rw [C.QfN]
theorem Qgs (C : Qb D) (p : C.QC) :
  C.Qw (C.XL p)=D.edge p.1 (C.ZH p.1 p.2.val).leave := rfl
theorem WH (C : Qb D) (p : C.QC) :
  C.node p.1 p.2.val ∈ Set.Ioo (0 : unitInterval) 1 := by
 constructor
 ·rw [← C.first p.1]
  exact C.increasing p.1 (show (0 : Fin (C.count p.1+1)) < p.2.val from p.2.property.1)
 ·rw [← C.last p.1]
  exact C.increasing p.1 (show p.2.val < Fin.last (C.count p.1) from p.2.property.2)
theorem QaZ (C : Qb D) (p : C.QC) :
  (C.QS p).val ∈ crossingPoints D.toContinuousDrawing := by
 have hm := (C.QS p).property
 rcases hm with ⟨v,hv⟩ | hcross
 ·exact False.elim (D.interior_avoids_vertices p.1 (C.node p.1 p.2.val)
   (C.WH p) v hv.symm)
 ·exact hcross
def QX (C : Qb D) (p : C.QC) :
  Path (C.Qw (C.XH p)) (C.Qw (C.XL p)) :=
 Path.segment _ _
theorem Qei (C : Qb D) (p : C.QC) :
  Function.Injective (C.QX p) := by
 apply Path.segment_injective_of_ne
 intro he
 rw [C.Qgr,C.Qgs] at he
 exact (C.ZH p.1 p.2.val).QgC.ne (D.edge_injective p.1 he)
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
theorem XT (C : Qb D) (p q : C.QC)
  (he : p.1=q.1) (hm : C.QS p=C.QS q) : p=q := by
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 change e=f at he
 subst f
 congr 1
 apply Subtype.ext
 exact (C.increasing e).injective (D.edge_injective e (congrArg Subtype.val hm))
theorem QeE (C : Qb D) : Function.Injective C.XH := by
 intro p q he
 apply C.XT p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qbb he
 simpa only [C.QdC] using hh
theorem QeF (C : Qb D) : Function.Injective C.XL := by
 intro p q he
 apply C.XT p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qbb he
 simpa only [C.QdD] using hh
theorem ZE (C : Qb D) (p q : C.QC) :
  C.XH p ≠ C.XL q := by
 intro he
 have hh : true=false := congrArg Prod.snd he
 cases hh
theorem ZW (C : Qb D) (p : C.QC) :
  Qa (C.Qw (C.XH p)-(C.QS p).val)=C.radius^2 := by
 simpa only [C.QdC] using C.WR (C.XH p)
theorem Z1 (C : Qb D) (p : C.QC) :
  Qa (C.Qw (C.XL p)-(C.QS p).val)=C.radius^2 := by
 simpa only [C.QdD] using C.WR (C.XL p)
theorem Qaa (C : Qb D) (p q : C.QC)
  (hpq : p ≠ q) (hm : C.QS p=C.QS q) :
  Q8 (C.Qw (C.XH p)) (C.Qw (C.XL p))
   (C.Qw (C.XH q)) (C.Qw (C.XL q)) := by
 apply QcA (C.QS p).val _ _ _ _ C.radius
 ·exact C.ZW p
 ·exact C.Z1 p
 ·simpa only [hm] using C.ZW q
 ·simpa only [hm] using C.Z1 q
 ·exact C.Xq.ne (C.ZE p p)
 ·exact C.Xq.ne (C.ZE q q)
 ·exact C.Xq.ne (C.QeE.ne hpq)
 ·exact C.Xq.ne (C.ZE p q)
 ·exact C.Xq.ne (Ne.symm (C.ZE q p))
 ·exact C.Xq.ne (C.QeF.ne hpq)
theorem QcB (C : Qb D) (p q r : C.QC)
  (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
  (hpqM : C.QS p=C.QS q) (hprM : C.QS p=C.QS r) : False := by
 have heq : p.1 ≠ q.1 := fun he => hpq (C.XT p q he hpqM)
 have her : p.1 ≠ r.1 := fun he => hpr (C.XT p r he hprM)
 have hqrM : C.QS q=C.QS r := hpqM.symm.trans hprM
 have hfr : q.1 ≠ r.1 := fun he => hqr (C.XT q r he hqrM)
 have hp : (C.QS p).val ∈ edgeInterior D.toContinuousDrawing p.1 :=
  ⟨C.node p.1 p.2.val,C.WH p,rfl⟩
 have hq : (C.QS p).val ∈ edgeInterior D.toContinuousDrawing q.1 := by
  rw [hpqM]
  exact ⟨C.node q.1 q.2.val,C.WH q,rfl⟩
 have hr : (C.QS p).val ∈ edgeInterior D.toContinuousDrawing r.1 := by
  rw [hprM]
  exact ⟨C.node r.1 r.2.val,C.WH r,rfl⟩
 have hmem : (C.QS p).val ∈ edgeInterior D.toContinuousDrawing p.1 ∩
   edgeInterior D.toContinuousDrawing q.1 ∩ edgeInterior D.toContinuousDrawing r.1 := ⟨⟨hp,hq⟩,hr⟩
 rw [D.no_triples p.1 q.1 r.1 heq her hfr] at hmem
 exact hmem
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QfO (v a b : Plane) (hd : QG (a-v) (b-v) ≠ 0)
  {x : Plane} (ha : x ∈ segment ℝ v a) (hb : x ∈ segment ℝ v b) : x=v := by
 rw [← Path.range_segment] at ha hb
 obtain ⟨s,hs⟩ := ha
 obtain ⟨t,ht⟩ := hb
 have hs' : Qk v a s.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs
 have ht' : Qk v b t.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
 have hp := Wb v a v b hd s.val t.val 0 0
  (hs'.trans ht'.symm) (by simp)
 rw [hp.1,Qbl] at hs'
 exact hs'.symm
theorem Qjj (z v a : Plane) (r : ℝ)
  (hv : Qa (v-z) < r^2) (ha : Qa (a-z)=r^2)
  (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
  Qa (Qk v a t-z) < r^2 := by
 have he : Qa (Qk v a t-z)=
   (1-t)*Qa (v-z)+t*Qa (a-z)-t*(1-t)*Qa (a-v) := by
  dsimp [Qa,Qk]
  ring
 have hpos := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hv)
 have hnon : 0 ≤ t*(1-t)*Qa (a-v) := by
  apply mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le))
  dsimp [Qa]
  positivity
 rw [he,ha]
 nlinarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
def Q7 (_C : Qb D) (v : QV m n) : XP D :=
 ⟨D.vertex v,Or.inl ⟨v,rfl⟩⟩
theorem QcC (C : Qb D) : Function.Injective C.Q7 := by
 intro v w he
 exact D.vertex_injective (congrArg Subtype.val he)
theorem Qb5 (C : Qb D) (v : QV m n → Plane)
  (hv : ∀ i, Qa (v i-D.vertex i) < C.radius^2)
  (i : QV m n) (p : C.XQ (C.Q7 i)) :
  Function.Injective (Path.segment (v i) (C.Qw p.val)) := by
 apply Path.segment_injective_of_ne
 intro he
 have h := hv i
 have hp : Qa (C.Qw p.val-D.vertex i)=C.radius^2 := C.QaV (C.Q7 i) p
 rw [he,hp] at h
 exact lt_irrefl _ h
theorem Qcg (C : Qb D) (v : QV m n → Plane)
  (hv : ∀ i, Qa (v i-D.vertex i) < C.radius^2)
  (i : QV m n) (p : C.XQ (C.Q7 i)) (t : unitInterval)
  (ht : t < 1) : Qa ((Path.segment (v i) (C.Qw p.val)) t-D.vertex i) < C.radius^2 := by
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact Qjj (D.vertex i) (v i) (C.Qw p.val) C.radius (hv i)
  (C.QaV (C.Q7 i) p) t.val ⟨t.property.1,ht⟩
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QfZ (z a b : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
  Qa (Qk a b t-z) ≤ r^2 := by
 have he : Qa (Qk a b t-z)=
   (1-t)*Qa (a-z)+t*Qa (b-z)-t*(1-t)*Qa (b-a) := by
  dsimp [Qa,Qk]
  ring
 have hnon : 0 ≤ t*(1-t)*Qa (b-a) := by
  apply mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  dsimp [Qa]
  positivity
 rw [he,ha,hb]
 linarith
namespace Qb
variable {m n : ℕ} {D : Qg m n}
theorem Zr (C : Qb D) (p : C.QC) :
  Set.range (C.QX p) ⊆ QZ (C.QS p).val C.radius := by
 rintro x ⟨t,rfl⟩
 change Qa ((Path.segment _ _) t-(C.QS p).val) ≤ C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact QfZ _ _ _ _ (C.ZW p) (C.Z1 p) t.val t.property
theorem QaH (C : Qb D) (p : C.QC)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
  Qa (C.QX p t-(C.QS p).val) < C.radius^2 := by
 change Qa ((Path.segment _ _) t-(C.QS p).val) < C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact QdW _ _ _ _ (C.ZW p) (C.Z1 p)
  (C.Xq.ne (C.ZE p p)) t.val ht
theorem W7 (C : Qb D) (p q : C.QC)
  (hm : C.QS p ≠ C.QS q) :
  Disjoint (Set.range (C.QX p)) (Set.range (C.QX q)) :=
 (C.ZV _ _ hm).mono (C.Zr p) (C.Zr q)
theorem QcW (C : Qb D) (p : C.Port) (x : XP D)
  (hx : C.Qbb p ≠ x) : C.radius^2 < Qa (C.Qw p-x.val) := by
 apply lt_of_not_ge
 intro hh
 have hp : C.Qw p ∈ QZ (C.Qbb p).val C.radius := (C.WR p).le
 exact Set.disjoint_left.mp (C.ZV _ _ hx) hp hh
theorem Qa0 (C : Qb D) (p : C.Port) (x : XP D) :
  C.radius^2 ≤ Qa (C.Qw p-x.val) := by
 by_cases he : C.Qbb p=x
 ·have hp := C.WR p
  rw [he] at hp
  exact hp.ge
 ·exact (C.QcW p x he).le
theorem Wh (C : Qb D) (p : C.QC)
  (v : QV m n) :
  Disjoint (Set.range (C.QX p)) (QZ (D.vertex v) C.radius) := by
 have hn : C.QS p ≠ C.Q7 v := by
  intro he
  exact QcR D (C.QS p).val (C.QaZ p) v (congrArg Subtype.val he)
 exact (C.ZV _ _ hn).mono (C.Zr p) Set.Subset.rfl
end Qb
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D : Qg m n}
structure Qj (C : Qb D) where
 chain : ∀ i : C.Xz, Qe Set.univ (C.WE i) (C.QaG i)
 injective : ∀ i, Function.Injective (chain i).path
 outside : ∀ i t, t ∈ Set.Ioo (0 : unitInterval) 1 →
  (chain i).path t ∈ Qmf (fun x : XP D => x.val) C.radius
 disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (chain i).path) (Set.range (chain j).path)
namespace Qj
variable {C : Qb D}
theorem QaI (E : Qj C) (i : C.Xz) (t : unitInterval)
  (x : XP D) : C.radius^2 ≤ Qa ((E.chain i).path t-x.val) := by
 by_cases ht0 : t=0
 ·subst t
  rw [(E.chain i).path.source]
  exact C.Qa0 (i,false) x
 by_cases ht1 : t=1
 ·subst t
  rw [(E.chain i).path.target]
  exact C.Qa0 (i,true) x
 exact (E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩ x).le
theorem Qf0 (E : Qj C) (v : QV m n → Plane)
  (hv : ∀ i, Qa (v i-D.vertex i) < C.radius^2)
  (i : C.Xz) (t : unitInterval) (j : QV m n) : (E.chain i).path t ≠ v j := by
 intro he
 have h := E.QaI i t (C.Q7 j)
 rw [he] at h
 exact (hv j).not_ge h
theorem QaJ (E : Qj C) (i : C.Xz)
  (t : unitInterval) (x : XP D)
  (ht : (E.chain i).path t ∈ QZ x.val C.radius) : t=0 ∨ t=1 := by
 by_cases h0 : t=0
 ·exact Or.inl h0
 by_cases h1 : t=1
 ·exact Or.inr h1
 have h := E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm h0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) h1⟩ x
 exact False.elim (h.not_ge ht)
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem QdX (E : Qj C) (i : C.Xz) (p : C.QC)
  (s t : unitInterval) (he : (E.chain i).path s=C.QX p t) : t=0 ∨ t=1 := by
 by_cases ht0 : t=0
 ·exact Or.inl ht0
 by_cases ht1 : t=1
 ·exact Or.inr ht1
 have h := C.QaH p t
  ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
 have hx := E.QaI i s (C.QS p)
 rw [he] at hx
 exact False.elim (h.not_ge hx)
theorem Qaf (E : Qj C) (i : C.Xz) (p : C.QC)
  (s t : unitInterval) (he : (E.chain i).path s=C.QX p t) :
  (i=C.Qae p ∧ s=1 ∧ t=0) ∨ (i=C.Qb4 p ∧ s=0 ∧ t=1) := by
 have hs := E.QaJ i s (C.QS p) (by
  rw [he]
  exact C.Zr p ⟨t,rfl⟩)
 have ht := E.QdX i p s t he
 rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
 ·simp only [Path.source] at he
  have hp : (i,false)=C.XH p := C.Xq he
  have hh : false=true := congrArg Prod.snd hp
  cases hh
 ·simp only [Path.source,Path.target] at he
  have hp : (i,false)=C.XL p := C.Xq he
  exact Or.inr ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.source,Path.target] at he
  have hp : (i,true)=C.XH p := C.Xq he
  exact Or.inl ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.target] at he
  have hp : (i,true)=C.XL p := C.Xq he
  have hh : true=false := congrArg Prod.snd hp
  cases hh
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
def QcX (C : Qb D) (e : Xb m n) : C.Xz :=
 ⟨e,⟨0,C.count_pos e⟩⟩
def Qch (C : Qb D) (e : Xb m n) : C.Xz :=
 ⟨e,⟨C.count e-1,by have h := C.count_pos e; omega⟩⟩
theorem Qkg (C : Qb D) (e : Xb m n) :
  (C.Qch e).2.succ=Fin.last (C.count e) := by
 apply Fin.ext
 have h := C.count_pos e
 change C.count e-1+1=C.count e
 omega
theorem QjB (C : Qb D) (e : Xb m n) :
  C.QdU (C.QcX e)=C.Q7 (.inl e.1) := by
 apply Subtype.ext
 change D.edge e (C.node e 0)=D.vertex (.inl e.1)
 rw [C.first,Path.source]
theorem Qkh (C : Qb D) (e : Xb m n) :
  C.Qft (C.Qch e)=C.Q7 (.inr e.2) := by
 apply Subtype.ext
 change D.edge e (C.node e (C.Qch e).2.succ)=D.vertex (.inr e.2)
 rw [C.Qkg,C.last,Path.target]
def QaM (C : Qb D) (e : Xb m n) : C.XQ (C.Q7 (.inl e.1)) :=
 ⟨(C.QcX e,false),C.QjB e⟩
def Qa4 (C : Qb D) (e : Xb m n) : C.XQ (C.Q7 (.inr e.2)) :=
 ⟨(C.Qch e,true),C.Qkh e⟩
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
def Xn (C : Qb D) (e : Xb m n) (i : ℕ) : C.Xz :=
 ⟨e,⟨min i (C.count e-1),by have h := C.count_pos e; omega⟩⟩
theorem Qe3 (C : Qb D) (e : Xb m n) (i : ℕ)
  (hi : i < C.count e) : (C.Xn e i).2.val=i := by
 change min i (C.count e-1)=i
 omega
theorem QcY (C : Qb D) (e : Xb m n) (i j : ℕ)
  (hi : i < C.count e) (hj : j < C.count e)
  (h : C.Xn e i=C.Xn e j) : i=j := by
 have hh := congrArg (fun p : C.Xz => p.2.val) h
 simpa only [C.Qe3 e i hi,C.Qe3 e j hj] using hh
theorem Qhz (C : Qb D) (e : Xb m n) :
  C.Xn e 0=C.QcX e := by
 simp [Xn,QcX]
theorem Qim (C : Qb D) (e : Xb m n) :
  C.Xn e (C.count e-1)=C.Qch e := by
 simp [Xn,Qch]
def XR (C : Qb D) (e : Xb m n) (j : ℕ)
  (hj : j+1 < C.count e) : C.QC :=
 ⟨e,⟨⟨j+1,by omega⟩,⟨Nat.succ_pos j,hj⟩⟩⟩
theorem Qci (C : Qb D) (e : Xb m n)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.Qae (C.XR e j hj)=C.Xn e j := by
 unfold Qae XR Xn
 congr 1
 apply Fin.ext
 change j+1-1=min j (C.count e-1)
 omega
theorem Qcj (C : Qb D) (e : Xb m n)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.Qb4 (C.XR e j hj)=C.Xn e (j+1) := by
 unfold Qb4 XR Xn
 congr 1
 apply Fin.ext
 change j+1=min (j+1) (C.count e-1)
 omega
theorem QhA (C : Qb D) (e : Xb m n) (i j : ℕ)
  (hi : i+1 < C.count e) (hj : j+1 < C.count e)
  (h : C.XR e i hi=C.XR e j hj) : i=j := by
 have hh : i+1=j+1 := congrArg (fun p : C.QC => p.2.val.val) h
 omega
end Qb
namespace Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
def QeG (E : Qj C) (e : Xb m n) (i : ℕ) :
  Path (C.WE (C.Xn e i)) (C.QaG (C.Xn e i)) :=
 (E.chain (C.Xn e i)).path
def Qdm (C : Qb D) (e : Xb m n) (i : ℕ) :
  Path (C.QaG (C.Xn e i)) (C.WE (C.Xn e (i+1))) := Path.segment _ _
theorem Qbp (e : Xb m n) (j : ℕ) (hj : j+1 < C.count e)
  (t : unitInterval) :
  Qdm C e j t=C.QX (C.XR e j hj) t := by
 change (Path.segment _ _ : Path _ _) t=(Path.segment _ _ : Path _ _) t
 have ha : C.Qw (C.XH (C.XR e j hj))=C.QaG (C.Xn e j) := by
  change C.QaG (C.Qae (C.XR e j hj))=_
  rw [C.Qci]
 have hb : C.Qw (C.XL (C.XR e j hj))=C.WE (C.Xn e (j+1)) := by
  change C.WE (C.Qb4 (C.XR e j hj))=_
  rw [C.Qcj]
 simp only [Path.segment_apply,ha,hb]
theorem Qar (e : Xb m n) (j : ℕ) (hj : j+1 < C.count e) :
  Set.range (Qdm C e j)=Set.range (C.QX (C.XR e j hj)) := by
 congr 1
 funext t
 exact Qbp e j hj t
def Wn (E : Qj C) (e : Xb m n) :
  Path (C.WE (C.Xn e 0)) (C.QaG (C.Xn e (C.count e-1))) :=
 QbU (fun i => C.WE (C.Xn e i))
  (fun i => C.QaG (C.Xn e i)) (E.QeG e) (Qdm C e) (C.count e-1)
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem Qfu (E : Qj C) (e : Xb m n) :
  Function.Injective (E.Wn e) := by
 have hc := C.count_pos e
 apply QdF
 ·intro i hi
  exact E.injective _
 ·intro j hj
  have h := C.Qei (C.XR e j (by omega))
  intro s t he
  apply h
  simpa only [Qbp (C:=C) e j (by omega)] using he
 ·intro i j hi hj hij
  exact E.disjoint _ _ (fun he => hij (C.QcY e i j (by omega) (by omega) he))
 ·intro i j hi hj hij
  rw [Qar e i (by omega),Qar e j (by omega)]
  apply C.W7
  intro he
  apply hij
  apply C.QhA e i j
  exact C.XT _ _ rfl he
 ·intro i j hi hj x hx hy
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  have hbridge := Qbp (C:=C) e j (by omega) t
  have hm := E.Qaf (C.Xn e i)
   (C.XR e j (by omega)) s t (hs.trans (ht.symm.trans hbridge))
  rcases hm with ⟨he,rfl,rfl⟩ | ⟨he,rfl,rfl⟩
  ·rw [C.Qci] at he
   have hij := C.QcY e i j (by omega) (by omega) he
   refine Or.inl ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QeG e j).target
  ·rw [C.Qcj] at he
   have hij := C.QcY e i (j+1) (by omega) (by omega) he
   refine Or.inr ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QeG e (j+1)).source
theorem ZI (E : Qj C) (e : Xb m n) (x : Plane) :
  x ∈ Set.range (E.Wn e) ↔
   (∃ i : C.Xz, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
   (∃ p : C.QC, p.1=e ∧ x ∈ Set.range (C.QX p)) := by
 have hc := C.count_pos e
 rw [Wn,Qbq]
 constructor
 ·rintro (⟨i,hi,hx⟩ | ⟨j,hj,hx⟩)
  ·exact Or.inl ⟨C.Xn e i,rfl,hx⟩
  ·exact Or.inr ⟨C.XR e j (by omega),rfl,
    by simpa only [Qar (C:=C) e j (by omega)] using hx⟩
 ·rintro (⟨⟨f,i⟩,he,hx⟩ | ⟨⟨f,⟨j,hj⟩⟩,he,hx⟩)
  ·change f=e at he
   subst f
   refine Or.inl ⟨i.val,by omega,?_⟩
   have heq : C.Xn e i.val=⟨e,i⟩ := by
    unfold Qb.Xn
    congr 1
    apply Fin.ext
    change min i.val (C.count e-1)=i.val
    omega
   change x ∈ Set.range (E.chain (C.Xn e i.val)).path
   rw [heq]
   exact hx
  ·change f=e at he
   subst f
   refine Or.inr ⟨j.val-1,by omega,?_⟩
   rw [Qar e (j.val-1) (by omega)]
   have heq : C.XR e (j.val-1) (by omega)=⟨e,⟨j,hj⟩⟩ := by
    unfold Qb.XR
    congr 1
    apply Subtype.ext
    apply Fin.ext
    change j.val-1+1=j.val
    omega
   rw [heq]
   exact hx
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem Qag (E : Qj C)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (i : C.Xz) (j : QV m n) (p : C.XQ (C.Q7 j))
  (s t : unitInterval) (he : (E.chain i).path s=(Path.segment (v j) (C.Qw p.val)) t) :
  t=1 ∧ ((s=0 ∧ (i,false)=p.val) ∨ (s=1 ∧ (i,true)=p.val)) := by
 have ht : t=1 := by
  apply le_antisymm (show t ≤ 1 from t.property.2)
  apply le_of_not_gt
  intro ht1
  have hinside := C.Qcg v hv j p t ht1
  have hout := E.QaI i s (C.Q7 j)
  rw [he] at hout
  exact hinside.not_ge hout
 subst t
 rw [Path.target] at he
 have hs := E.QaJ i s (C.Q7 j) (by
  rw [he]
  exact (C.QaV (C.Q7 j) p).le)
 refine ⟨rfl,?_⟩
 rcases hs with rfl | rfl
 ·rw [Path.source] at he
  exact Or.inl ⟨rfl,C.Xq he⟩
 ·rw [Path.target] at he
  exact Or.inr ⟨rfl,C.Xq he⟩
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
theorem Zb (C : Qb D)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (j : QV m n) (p : C.XQ (C.Q7 j)) :
  Set.range (Path.segment (v j) (C.Qw p.val)) ⊆ QZ (D.vertex j) C.radius := by
 rintro x ⟨t,rfl⟩
 by_cases ht : t=1
 ·subst t
  rw [Path.target]
  exact (C.QaV (C.Q7 j) p).le
 ·exact (C.Qcg v hv j p t
   (lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht)).le
theorem WZ (C : Qb D)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (j k : QV m n) (hjk : j ≠ k)
  (p : C.XQ (C.Q7 j)) (q : C.XQ (C.Q7 k)) :
  Disjoint (Set.range (Path.segment (v j) (C.Qw p.val)))
   (Set.range (Path.segment (v k) (C.Qw q.val))) :=
 (C.ZV _ _ (C.QcC.ne hjk)).mono
  (C.Zb v hv j p) (C.Zb v hv k q)
end Qb
namespace Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem QcD (E : Qj C)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (e : Xb m n) (j : QV m n) (p : C.XQ (C.Q7 j))
  (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : x=C.Qw p.val := by
 rcases (E.ZI e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have he := E.Qag v hv i j p s t (hs.trans ht.symm)
  rw [he.1,Path.target] at ht
  exact ht.symm
 ·exact False.elim (Set.disjoint_left.mp (C.Wh q j)
   hx (C.Zb v hv j p hy))
def QbI (E : Qj C) (e : Xb m n) :
  Path (C.WE (C.QcX e)) (C.QaG (C.Qch e)) :=
 (E.Wn e).cast (congrArg C.WE (C.Qhz e).symm)
  (congrArg C.QaG (C.Qim e).symm)
theorem Qfv (E : Qj C) (e : Xb m n) :
  Set.range (E.QbI e)=Set.range (E.Wn e) := rfl
theorem QdY (E : Qj C) (e : Xb m n) :
  Function.Injective (E.QbI e) := E.Qfu e
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
def QdG (C : Qb D) (v : QV m n → Plane) (e : Xb m n) :
  Path (v (.inl e.1)) (C.WE (C.QcX e)) := Path.segment _ _
def Qfw (C : Qb D) (v : QV m n → Plane) (e : Xb m n) :
  Path (C.QaG (C.Qch e)) (v (.inr e.2)) := (Path.segment _ _).symm
def XC (E : Qj C) (v : QV m n → Plane)
  (e : Xb m n) : Path (v (.inl e.1)) (v (.inr e.2)) :=
 ((QdG C v e).trans (E.QbI e)).trans (Qfw C v e)
theorem Qfx (v : QV m n → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Xb m n) :
  Function.Injective (QdG C v e) := C.Qb5 v hv _ (C.QaM e)
theorem Qa1 (v : QV m n → Plane) (e : Xb m n) :
  Set.range (Qfw C v e)=Set.range (Path.segment (v (.inr e.2)) (C.Qw (C.Qa4 e).val)) := by
 exact Path.symm_range _
theorem Qgt (v : QV m n → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Xb m n) :
  Function.Injective (Qfw C v e) := by
 intro s t he
 have hh := C.Qb5 v hv _ (C.Qa4 e) he
 have hval := congrArg Subtype.val hh
 apply Subtype.ext
 change 1-s.val=1-t.val at hval
 linarith
theorem Qaz (E : Qj C) (v : QV m n → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Xb m n) :
  Function.Injective (E.XC v e) := by
 have hfirst : Function.Injective ((QdG C v e).trans (E.QbI e)) := by
  apply Qba _ _ (Qfx v hv e) (E.QdY e)
  intro x hx hy
  exact E.QcD v hv e _ (C.QaM e) x hy hx
 apply Qba _ _ hfirst (Qgt v hv e)
 intro x hx hy
 rw [Path.trans_range] at hx
 rw [Qa1] at hy
 rcases hx with hx | hx
 ·have hd := C.WZ v hv (.inl e.1) (.inr e.2)
   (by simp) (C.QaM e) (C.Qa4 e)
  exact False.elim (Set.disjoint_left.mp hd hx hy)
 ·exact E.QcD v hv e _ (C.Qa4 e) x hx hy
theorem QbM (E : Qj C) (v : QV m n → Plane)
  (e : Xb m n) (x : Plane) :
  x ∈ Set.range (E.XC v e) ↔
   (x ∈ Set.range (QdG C v e) ∨
    (∃ i : C.Xz, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
    (∃ p : C.QC, p.1=e ∧ x ∈ Set.range (C.QX p))) ∨
   x ∈ Set.range (Qfw C v e) := by
 simp only [XC,Path.trans_range,Set.mem_union,Qfv,E.ZI]
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
theorem Qb6 (C : Qb D)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (j k : QV m n) (p : C.XQ (C.Q7 j))
  (hk : v k ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : k=j := by
 by_contra hkj
 have hd := C.ZV _ _ (C.QcC.ne (Ne.symm hkj))
 exact Set.disjoint_left.mp hd (C.Zb v hv j p hk) (hv k).le
end Qb
namespace Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem Qdn (E : Qj C) (v : QV m n → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Xb m n)
  (j : QV m n) : v j ∉ Set.range (E.Wn e) := by
 intro hx
 rcases (E.ZI e (v j)).mp hx with ⟨i,hi,⟨t,ht⟩⟩ | ⟨p,hp,hx⟩
 ·exact E.Qf0 v hv i t j ht
 ·exact Set.disjoint_left.mp (C.Wh p j) hx (hv j).le
theorem Qej (E : Qj C) (v : QV m n → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Xb m n)
  (j : QV m n) (hj : v j ∈ Set.range (E.XC v e)) :
  j=.inl e.1 ∨ j=.inr e.2 := by
 rw [XC,Path.trans_range,Path.trans_range] at hj
 rcases hj with (hj | hj) | hj
 ·exact Or.inl (C.Qb6 v hv _ j (C.QaM e) hj)
 ·exact False.elim (E.Qdn v hv e j hj)
 ·rw [Qa1] at hj
  exact Or.inr (C.Qb6 v hv _ j (C.Qa4 e) hj)
theorem Zn (E : Qj C)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (e : Xb m n) (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
  (j : QV m n) : E.XC v e t ≠ v j := by
 intro he
 rcases E.Qej v hv e j ⟨t,he⟩ with rfl | rfl
 ·have hh := E.Qaz v hv e (he.trans (E.XC v e).source.symm)
  exact ht.1.ne hh.symm
 ·have hh := E.Qaz v hv e (he.trans (E.XC v e).target.symm)
  exact ht.2.ne hh
def Zm (E : Qj C) (v : QV m n → Plane)
  (hvinj : Function.Injective v) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) :
  ContinuousDrawing m n where
 vertex := v
 vertex_injective := hvinj
 edge := E.XC v
 edge_injective := E.Qaz v hv
 interior_avoids_vertices := E.Zn v hv
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem QbN (E : Qj C) (e : Xb m n)
  (i : C.Xz) (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (E.chain i).path) : e=i.1 := by
 rcases (E.ZI e x).mp hx with ⟨j,hj,hx⟩ | ⟨p,hp,hx⟩
 ·have he : j=i := by
   by_contra hji
   exact Set.disjoint_left.mp (E.disjoint j i hji) hx hy
  exact hj.symm.trans (congrArg Sigma.fst he)
 ·obtain ⟨s,hs⟩ := hy
  obtain ⟨t,ht⟩ := hx
  rcases E.Qaf i p s t (hs.trans ht.symm) with
   ⟨hi,_,_⟩ | ⟨hi,_,_⟩
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
theorem Qfy (E : Qj C)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (e : Xb m n) (j : QV m n) (p : C.XQ (C.Q7 j))
  (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : e=p.val.1.1 := by
 rcases (E.ZI e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have hm := E.Qag v hv i j p s t (hs.trans ht.symm)
  rcases hm.2 with ⟨_,he⟩ | ⟨_,he⟩
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
 ·exact False.elim (Set.disjoint_left.mp (C.Wh q j)
   hx (C.Zb v hv j p hy))
theorem QcZ (E : Qj C) (e f : Xb m n)
  (hef : e ≠ f) (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (E.Wn f)) :
  ∃ p q : C.QC, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q) := by
 have he : ∃ p : C.QC, p.1=e ∧ x ∈ Set.range (C.QX p) := by
  rcases (E.ZI e x).mp hx with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.QbN f i x hy hh).trans hi).symm)
  ·exact hh
 have hf : ∃ q : C.QC, q.1=f ∧ x ∈ Set.range (C.QX q) := by
  rcases (E.ZI f x).mp hy with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.QbN e i x hx hh).trans hi))
  ·exact hh
 obtain ⟨p,hp,hxp⟩ := he
 obtain ⟨q,hq,hxq⟩ := hf
 exact ⟨p,q,hp,hq,hxp,hxq⟩
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qb7 (a b c d : Plane)
  (h : Q8 a b c d) :
  (Set.range (Path.segment a b) ∩ Set.range (Path.segment c d)).Subsingleton := by
 intro x hx y hy
 obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hx
 obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hy
 have hxs : Qk a b s.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs
 have hxt : Qk c d t.val=x := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
 have hyu : Qk a b u.val=y := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hu
 have hyv : Qk c d v.val=y := by simpa [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hv
 have hdet := (h s.val s.property t.val t.property (hxs.trans hxt.symm)).1
 have he := Wb a b c d hdet s.val t.val u.val v.val
  (hxs.trans hxt.symm) (hyu.trans hyv.symm)
 exact hxs.symm.trans ((congrArg (Qk a b) he.1).trans hyu)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
theorem QbO (C : Qb D) (p q r : C.QC)
  (hpq : p ≠ q) (hpqM : C.QS p=C.QS q) (hprM : C.QS p=C.QS r) :
  r=p ∨ r=q := by
 by_cases hrp : r=p
 ·exact Or.inl hrp
 by_cases hrq : r=q
 ·exact Or.inr hrq
 exact False.elim (C.QcB p q r hpq (Ne.symm hrp) (Ne.symm hrq) hpqM hprM)
def Qbc (C : Qb D) (w : XP D) : Set Plane :=
 {x | ∃ p q : C.QC, p ≠ q ∧ C.QS p=w ∧ C.QS q=w ∧
  x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q)}
theorem QcL (C : Qb D) (w : XP D) :
  (C.Qbc w).Subsingleton := by
 rintro x ⟨p,q,hpq,hp,hq,hxp,hxq⟩ y ⟨r,s,hrs,hr,hs,hyr,hys⟩
 have hpm : C.QS p=C.QS q := hp.trans hq.symm
 have hrpair := C.QbO p q r hpq hpm (hp.trans hr.symm)
 have hspair := C.QbO p q s hpq hpm (hp.trans hs.symm)
 have hunique := Qb7 _ _ _ _
  (C.Qaa p q hpq hpm)
 rcases hrpair with rfl | rfl <;> rcases hspair with rfl | rfl
 ·exact False.elim (hrs rfl)
 ·exact hunique ⟨hxp,hxq⟩ ⟨hyr,hys⟩
 ·exact hunique ⟨hxp,hxq⟩ ⟨hys,hyr⟩
 ·exact False.elim (hrs rfl)
theorem Wi (C : Qb D) (p q : C.QC) {x : Plane}
  (hp : x ∈ Set.range (C.QX p)) (hq : x ∈ Set.range (C.QX q)) :
  C.QS p=C.QS q := by
 by_contra h
 exact Set.disjoint_left.mp (C.W7 p q h) hp hq
def Qak (C : Qb D) : Set Plane :=
 {x | ∃ p q : C.QC, p ≠ q ∧ x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q)}
theorem Zk (C : Qb D) {x : Plane} (hx : x ∈ C.Qak) :
  ∃ w : XP D, w.val ∈ crossingPoints D.toContinuousDrawing ∧ x ∈ C.Qbc w := by
 obtain ⟨p,q,hpq,hp,hq⟩ := hx
 refine ⟨C.QS p,C.QaZ p,p,q,hpq,rfl,?_,hp,hq⟩
 exact (C.Wi p q hp hq).symm
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
open scoped Classical
variable {m n : ℕ} {D : Qg m n}
def Qas (C : Qb D) (x : Plane) : Plane :=
 if hx : x ∈ C.Qak then (C.Zk hx).choose.val else 0
theorem Qdo (C : Qb D) :
  Set.MapsTo C.Qas C.Qak (crossingPoints D.toContinuousDrawing) := by
 intro x hx
 have hh := (C.Zk hx).choose_spec.1
 simpa only [Qas,dif_pos hx] using hh
theorem QdH (C : Qb D) :
  Set.InjOn C.Qas C.Qak := by
 intro x hx y hy he
 let w : XP D := (C.Zk hx).choose
 let v : XP D := (C.Zk hy).choose
 have hwx : x ∈ C.Qbc w := (C.Zk hx).choose_spec.2
 have hvy : y ∈ C.Qbc v := (C.Zk hy).choose_spec.2
 have hvw : w=v := by
  apply Subtype.ext
  simpa only [Qas,dif_pos hx,dif_pos hy] using he
 rw [← hvw] at hvy
 exact (C.QcL w) hwx hvy
theorem Qe4 (C : Qb D) : C.Qak.Finite :=
 Set.Finite.of_injOn C.Qdo C.QdH D.crossings_finite
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
theorem Qck (C : Qb D)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (j k : QV m n) (p : C.XQ (C.Q7 j)) (q : C.XQ (C.Q7 k))
  (hpq : p.val ≠ q.val) (x : Plane)
  (hx : x ∈ Set.range (Path.segment (v j) (C.Qw p.val)))
  (hy : x ∈ Set.range (Path.segment (v k) (C.Qw q.val))) : x=v j := by
 by_cases hjk : j=k
 ·subst k
  exact QfO _ _ _ (hdet j p q (fun he => hpq (congrArg Subtype.val he)))
   (by simpa only [Path.range_segment] using hx) (by simpa only [Path.range_segment] using hy)
 ·exact False.elim (Set.disjoint_left.mp (C.WZ v hv j k hjk p q) hx hy)
end Qb
namespace Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem QbP (E : Qj C)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e : Xb m n) (j : QV m n) (p : C.XQ (C.Q7 j))
  (hep : e ≠ p.val.1.1) (x : Plane) (hx : x ∈ Set.range (E.XC v e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : x=v j := by
 rw [XC,Path.trans_range,Path.trans_range] at hx
 rcases hx with (hx | hx) | hx
 ·exact C.Qck v hv hdet j _ p (C.QaM e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
 ·exact False.elim (hep (E.Qfy v hv e j p x hx hy))
 ·rw [Qa1] at hx
  exact C.Qck v hv hdet j _ p (C.Qa4 e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
theorem WI (E : Qj C)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e f : Xb m n) (hef : e ≠ f) (x : Plane)
  (havoid : ∀ j, x ≠ v j) (hx : x ∈ Set.range (E.XC v e))
  (hy : x ∈ Set.range (E.XC v f)) :
  ∃ p q : C.QC, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q) := by
 have hm (a b : Xb m n) (hab : a ≠ b)
   (ha : x ∈ Set.range (E.XC v a)) (hb : x ∈ Set.range (E.XC v b)) :
   x ∈ Set.range (E.Wn a) := by
  rw [XC,Path.trans_range,Path.trans_range] at ha
  rcases ha with (ha | ha) | ha
  ·exact False.elim (havoid _ (E.QbP v hv hdet b _ (C.QaM a)
    (Ne.symm hab) x hb ha))
  ·exact ha
  ·rw [Qa1] at ha
   exact False.elim (havoid _ (E.QbP v hv hdet b _ (C.Qa4 a)
    (Ne.symm hab) x hb ha))
 exact E.QcZ e f hef x (hm e f hef hx hy) (hm f e (Ne.symm hef) hy hx)
theorem Qdp (E : Qj C)
  (v : QV m n → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0) :
  crossingPoints (E.Zm v hvinj hv) ⊆ C.Qak := by
 rintro x ⟨e,f,hef,⟨s,hs,he⟩,⟨t,ht,hf⟩⟩
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.WI v hv hdet e f hef x
  (fun j heq => E.Zn v hv e s hs j (he.trans heq))
  ⟨s,he⟩ ⟨t,hf⟩
 exact ⟨p,q,(fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))),hxp,hxq⟩
theorem Qdq (E : Qj C)
  (v : QV m n → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0) :
  (crossingPoints (E.Zm v hvinj hv)).Finite :=
 C.Qe4.subset (E.Qdp v hvinj hv hdet)
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem Qfz (E : Qj C)
  (v : QV m n → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e f g : Xb m n) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
  edgeInterior (E.Zm v hvinj hv) e ∩
   edgeInterior (E.Zm v hvinj hv) f ∩
   edgeInterior (E.Zm v hvinj hv) g=∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro x ⟨⟨⟨s,hs,he⟩,⟨t,ht,hf⟩⟩,⟨u,hu,hg⟩⟩
 have ha : ∀ j, x ≠ v j := fun j heq =>
  E.Zn v hv e s hs j (he.trans heq)
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.WI v hv hdet e f hef x ha ⟨s,he⟩ ⟨t,hf⟩
 obtain ⟨r,z,hr,hz,hxr,hxz⟩ := E.WI v hv hdet e g heg x ha ⟨s,he⟩ ⟨u,hg⟩
 apply C.QcB p q z
 ·intro heq
  exact hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 ·intro heq
  exact heg (hp.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·intro heq
  exact hfg (hq.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·exact C.Wi p q hxp hxq
 ·exact C.Wi p z hxp hxz
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
def WJ (C : Qb D) (p : C.QC) : Set Plane :=
 {x | Qa (x-(C.QS p).val) < C.radius^2}
theorem Qf1 (C : Qb D) (p : C.QC) : IsOpen (C.WJ p) := by
 apply isOpen_lt _ continuous_const
 unfold Qa
 fun_prop
theorem Qbe (C : Qb D) (p : C.QC) :
  C.WJ p ⊆ QZ (C.QS p).val C.radius := by
 intro x hx
 exact (show Qa (x-(C.QS p).val) < C.radius^2 from hx).le
theorem Wj (C : Qb D) (p : C.QC)
  (j : QV m n) :
  Disjoint (C.WJ p) (QZ (D.vertex j) C.radius) := by
 have hn : C.QS p ≠ C.Q7 j := by
  intro he
  exact QcR D (C.QS p).val (C.QaZ p) j (congrArg Subtype.val he)
 exact (C.ZV _ _ hn).mono (C.Qbe p) Set.Subset.rfl
theorem Qdd (C : Qb D) (p : C.QC)
  (x : Plane) (hx : x ∈ C.WJ p) :
  x ∈ Set.range (C.QX p) ↔
   x ∈ QJ (C.Qw (C.XH p)) (C.Qw (C.XL p)) := by
 constructor
 ·rintro ⟨t,ht⟩
  have ht0 : t ≠ 0 := by
   intro he
   subst t
   rw [Path.source] at ht
   change Qa (x-(C.QS p).val) < C.radius^2 at hx
   rw [← ht,C.ZW] at hx
   exact lt_irrefl _ hx
  have ht1 : t ≠ 1 := by
   intro he
   subst t
   rw [Path.target] at ht
   change Qa (x-(C.QS p).val) < C.radius^2 at hx
   rw [← ht,C.Z1] at hx
   exact lt_irrefl _ hx
  refine ⟨t.val,⟨?_,?_⟩,?_⟩
  ·exact lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm))
  ·exact lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))
  ·simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
 ·rintro ⟨t,ht,he⟩
  refine ⟨⟨t,ht.1.le,ht.2.le⟩,?_⟩
  simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using he
end Qb
namespace Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem Qcr (E : Qj C)
  (v : QV m n → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (p : C.QC) (x : Plane) (hx : x ∈ C.WJ p) :
  x ∈ Set.range (E.XC v p.1) ↔ x ∈ Set.range (C.QX p) := by
 constructor
 ·intro he
  rcases (E.QbM v p.1 x).mp he with (he | ⟨i,hi,he⟩ | ⟨q,hq,he⟩) | he
  ·exact False.elim (Set.disjoint_left.mp (C.Wj p _)
    hx (C.Zb v hv _ (C.QaM p.1) he))
  ·obtain ⟨t,rfl⟩ := he
   exact False.elim (hx.not_ge (E.QaI i t (C.QS p)))
  ·have hm : C.QS q=C.QS p := by
    by_contra hn
    exact Set.disjoint_left.mp (C.ZV _ _ hn)
     (C.Zr q he) (C.Qbe p hx)
   have hqp := C.XT q p hq hm
   exact hqp ▸ he
  ·rw [Qa1] at he
   exact False.elim (Set.disjoint_left.mp (C.Wj p _)
    hx (C.Zb v hv _ (C.Qa4 p.1) he))
 ·intro he
  apply (E.QbM v p.1 x).mpr
  exact Or.inl (Or.inr (Or.inr ⟨p,rfl,he⟩))
theorem Qaw (E : Qj C)
  (v : QV m n → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (p : C.QC) (x : Plane) (hx : x ∈ C.WJ p) :
  x ∈ edgeInterior (E.Zm v hvinj hv) p.1 ↔
   x ∈ QJ (C.Qw (C.XH p)) (C.Qw (C.XL p)) := by
 have havoid : ∀ j, x ≠ v j := by
  intro j he
  exact Set.disjoint_left.mp (C.Wj p j) hx (he.symm ▸ (hv j).le)
 rw [← C.Qdd p x hx,← E.Qcr v hv p x hx]
 constructor
 ·rintro ⟨t,ht,he⟩
  exact ⟨t,he⟩
 ·rintro ⟨t,he⟩
  have ht0 : t ≠ 0 := by
   intro ht
   subst t
   rw [Path.source] at he
   exact havoid _ he.symm
  have ht1 : t ≠ 1 := by
   intro ht
   subst t
   rw [Path.target] at he
   exact havoid _ he.symm
  exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,he⟩
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QaP (v : ℕ → Plane) :
  (k : ℕ) → ∀ i, i < k → segment ℝ (v i) (v (i+1)) ⊆ Set.range (Zt v k)
 | 0, i, hi => by omega
 | 1, i, hi => by
  have he : i=0 := by omega
  subst i
  rw [Zt,Path.range_segment]
 | k+2, i, hi => by
  rw [Zt,Path.trans_range]
  by_cases hin : i < k+1
  ·exact (QaP v (k+1) i hin).trans Set.subset_union_left
  ·have he : i=k+1 := by omega
   subst i
   rw [Path.range_segment]
   exact Set.subset_union_right
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qfk (a b c d x : Plane) (hd : QG (b-a) (d-c) ≠ 0)
  (hx : x ∈ QJ a b) (hy : x ∈ QJ c d) :
  ProperCrossing (QJ a b) (QJ c d) x := by
 obtain ⟨t,ht,hxt⟩ := hx
 obtain ⟨u,hu,hxu⟩ := hy
 let U : Set Plane := Set.Ioo (-t) (1-t) ×ˢ Set.Ioo (-u) (1-u)
 have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
 let chart := Qky x (b-a) (d-c) hd U hU
 have hzero : (0,0) ∈ U := ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
  ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
 have hsource : x ∈ chart.source := by
  change Zj x (b-a) (d-c) x ∈ U
  rw [QfM]
  exact hzero
 refine ⟨chart,hsource,QfM x (b-a) (d-c),?_,?_⟩
 ·apply Set.Subset.antisymm
  ·rintro y ⟨z,hz,rfl⟩
   refine ⟨chart.map_source hz.1,?_⟩
   obtain ⟨s,hs,he⟩ := hz.2
   rw [← he]
   change (Zj x (b-a) (d-c) (Qk a b s)).2=0
   rw [QdN a b c d x t s hd hxt.symm]
  ·rintro y ⟨hy,hy0⟩
   have hs : t+y.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
   have he : chart (Qk a b (t+y.1))=y := by
    change Zj x (b-a) (d-c) (Qk a b (t+y.1))=y
    rw [QdN a b c d x t (t+y.1) hd hxt.symm]
    apply Prod.ext
    ·dsimp
     ring
    ·exact hy0.symm
   refine ⟨Qk a b (t+y.1),⟨?_,⟨t+y.1,hs,rfl⟩⟩,he⟩
   change chart (Qk a b (t+y.1)) ∈ U
   rw [he]
   exact hy
 ·apply Set.Subset.antisymm
  ·rintro y ⟨z,hz,rfl⟩
   refine ⟨chart.map_source hz.1,?_⟩
   obtain ⟨s,hs,he⟩ := hz.2
   rw [← he]
   change (Zj x (b-a) (d-c) (Qk c d s)).1=0
   rw [QdA a b c d x u s hd hxu.symm]
  ·rintro y ⟨hy,hy0⟩
   have hs : u+y.2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
   have he : chart (Qk c d (u+y.2))=y := by
    change Zj x (b-a) (d-c) (Qk c d (u+y.2))=y
    rw [QdA a b c d x u (u+y.2) hd hxu.symm]
    apply Prod.ext
    ·exact hy0.symm
    ·dsimp
     ring
   refine ⟨Qk c d (u+y.2),⟨?_,⟨u+y.2,hs,rfl⟩⟩,he⟩
   change chart (Qk c d (u+y.2)) ∈ U
   rw [he]
   exact hy
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qd8 (e : OpenPartialHomeomorph Plane Plane) (A L : Set Plane)
  (h : e '' (e.source ∩ A)=e.target ∩ L) (x : Plane) (hx : x ∈ e.source) :
  x ∈ A ↔ e x ∈ L := by
 constructor
 ·intro ha
  have hh : e x ∈ e '' (e.source ∩ A) := ⟨x,⟨hx,ha⟩,rfl⟩
  rw [h] at hh
  exact hh.2
 ·intro hl
  have hh : e x ∈ e '' (e.source ∩ A) := h.symm ▸ ⟨e.map_source hx,hl⟩
  obtain ⟨y,hy,he⟩ := hh
  have hyx : y=x := e.injOn hy.1 hx he
  exact hyx ▸ hy.2
theorem QeO (e : OpenPartialHomeomorph Plane Plane)
  (A A' L U : Set Plane) (hU : IsOpen U) (hA : ∀ x ∈ U, x ∈ A ↔ x ∈ A')
  (h : e '' (e.source ∩ A)=e.target ∩ L) :
  (e.restrOpen U hU) '' ((e.restrOpen U hU).source ∩ A')=(e.restrOpen U hU).target ∩ L := by
 let f := e.restrOpen U hU
 apply Set.Subset.antisymm
 ·rintro y ⟨x,hx,rfl⟩
  have hs : x ∈ e.source ∩ U := hx.1
  exact ⟨f.map_source hx.1,(Qd8 e A L h x hs.1).mp ((hA x hs.2).mpr hx.2)⟩
 ·rintro y ⟨hy,hl⟩
  have hs : f.symm y ∈ f.source := f.map_target hy
  have hs' : f.symm y ∈ e.source ∩ U := hs
  have he : e (f.symm y)=y := f.right_inv hy
  have ha : f.symm y ∈ A := (Qd8 e A L h _ hs'.1).mpr (he.symm ▸ hl)
  exact ⟨f.symm y,⟨hs,(hA _ hs'.2).mp ha⟩,f.right_inv hy⟩
theorem QfP (A B A' B' : Set Plane) (x : Plane)
  (h : ProperCrossing A B x) (U : Set Plane) (hU : IsOpen U) (hx : x ∈ U)
  (hA : ∀ z ∈ U, z ∈ A ↔ z ∈ A') (hB : ∀ z ∈ U, z ∈ B ↔ z ∈ B') :
  ProperCrossing A' B' x := by
 obtain ⟨e,hs,he,hEA,hEB⟩ := h
 refine ⟨e.restrOpen U hU,⟨hs,hx⟩,he,?_,?_⟩
 ·exact QeO e A A' {y | y.2=0} U hU hA hEA
 ·exact QeO e B B' {y | y.1=0} U hU hB hEB
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : Qg m n}
theorem Qc0 (C : Qb D) (p q : C.QC)
  (hpq : p ≠ q) (x : Plane) (hxp : x ∈ Set.range (C.QX p))
  (hxq : x ∈ Set.range (C.QX q)) :
  x ∈ C.WJ p ∧
   ProperCrossing
    (QJ (C.Qw (C.XH p)) (C.Qw (C.XL p)))
    (QJ (C.Qw (C.XH q)) (C.Qw (C.XL q))) x := by
 have hm := C.Wi p q hxp hxq
 obtain ⟨s,hs⟩ := hxp
 obtain ⟨t,ht⟩ := hxq
 have hst : Qk (C.Qw (C.XH p)) (C.Qw (C.XL p)) s.val =
   Qk (C.Qw (C.XH q)) (C.Qw (C.XL q)) t.val := by
  simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs.trans ht.symm
 obtain ⟨hd,hsi,hti⟩ := C.Qaa p q hpq hm s.val s.property t.val t.property hst
 refine ⟨?_,?_⟩
 ·rw [← hs]
  exact C.QaH p s hsi
 ·apply Qfk _ _ _ _ x hd
  ·exact ⟨s.val,hsi,by simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs⟩
  ·exact ⟨t.val,hti,by simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht⟩
end Qb
namespace Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
theorem Qdr (E : Qj C)
  (v : QV m n → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e f : Xb m n) (hef : e ≠ f) (x : Plane)
  (hx : x ∈ edgeInterior (E.Zm v hvinj hv) e)
  (hy : x ∈ edgeInterior (E.Zm v hvinj hv) f) :
  ProperCrossing (edgeInterior (E.Zm v hvinj hv) e)
   (edgeInterior (E.Zm v hvinj hv) f) x := by
 obtain ⟨s,hs,he⟩ := hx
 obtain ⟨t,ht,hf⟩ := hy
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.WI v hv hdet e f hef x
  (fun j heq => E.Zn v hv e s hs j (he.trans heq)) ⟨s,he⟩ ⟨t,hf⟩
 have hpq : p ≠ q := fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 have hm := C.Wi p q hxp hxq
 obtain ⟨hxin,hproper⟩ := C.Qc0 p q hpq x hxp hxq
 apply QfP _ _ _ _ x hproper (C.WJ p) (C.Qf1 p) hxin
 ·intro z hz
  simpa only [hp] using (E.Qaw v hvinj hv p z hz).symm
 ·intro z hz
  have hzq : z ∈ C.WJ q := by
   change Qa (z-(C.QS q).val) < C.radius^2
   rw [← hm]
   exact hz
  simpa only [hq] using (E.Qaw v hvinj hv q z hzq).symm
def Wd (E : Qj C)
  (v : QV m n → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0) : AdmissibleDrawing m n where
 toContinuousDrawing := E.Zm v hvinj hv
 crossings_finite := E.Qdq v hvinj hv hdet
 crossings_proper := E.Qdr v hvinj hv hdet
 no_triples := E.Qfz v hvinj hv hdet
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
namespace Qj
variable {m n : ℕ} {D : Qg m n} {C : Qb D}
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
namespace Qj
variable {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Qb
namespace Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qr.QaK {a b : Plane} {γ : Path a b}
  (P : Qr γ) : 0 < P.pieces := by
 by_contra hn
 have hp : P.pieces=0 := by omega
 have hi : (0 : Fin (P.pieces+1))=Fin.last P.pieces := by
  apply Fin.ext
  exact hp.symm
 have he := P.first.symm.trans ((congrArg P.knot hi).trans P.last)
 exact zero_ne_one he
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Ql4 {k : ℕ} (hk : 0 < k) (t : Fin (k+1) → unitInterval)
  (ht : StrictMono t) (h0 : t 0=0) (h1 : t (Fin.last k)=1) (u : unitInterval) :
  ∃ i : Fin k, t i.castSucc ≤ u ∧ u ≤ t i.succ := by
 classical
 let S := Finset.univ.filter (fun i : Fin (k+1) => t i ≤ u)
 have hS : S.Nonempty := ⟨0,by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,h0]; exact u.property.1⟩
 let j := S.max' hS
 have hj : t j ≤ u := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
 by_cases hjlast : j.val=k
 ·let i : Fin k := ⟨k-1,by omega⟩
  have hjl : j=Fin.last k := Fin.ext hjlast
  have hi : i.succ=Fin.last k := by apply Fin.ext; change k-1+1=k; omega
  have hu : u=1 := le_antisymm u.property.2 (by simpa only [hjl,h1] using hj)
  refine ⟨i,?_,?_⟩
  ·rw [hu, ← h1]
   exact (ht (Fin.castSucc_lt_last i)).le
  ·rw [hi,h1,hu]
 ·have hjk : j.val < k := by have hh := j.isLt; omega
  let i : Fin k := ⟨j.val,hjk⟩
  have hij : i.castSucc=j := Fin.ext rfl
  refine ⟨i,by rw [hij]; exact hj,?_⟩
  by_contra hu
  have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lt_of_not_ge hu).le⟩
  have hh : i.succ ≤ j := Finset.le_max' S i.succ hmem
  change j.val+1 ≤ j.val at hh
  omega
theorem Qr.Qno {a b : Plane} {γ : Path a b}
  (P : Qr γ) (u : unitInterval) :
  ∃ i : Fin P.pieces, P.knot i.castSucc ≤ u ∧ u ≤ P.knot i.succ :=
 Ql4 P.QaK P.knot P.increasing P.first P.last u
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qr
variable {a b : Plane} {γ : Path a b}
end Zarankiewicz.Qr
namespace Zarankiewicz
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
namespace WS
variable {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q r : C.QC}
end WS
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
namespace WS
variable {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {r : C.QC}
end WS
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qe.QfQ {O : Set Plane} {a b : Plane}
  (P : Qe O a b) (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (i k : ℕ) (hi : i < P.pieces) (hk : k ≤ P.pieces)
  (hx : P.vertices k ∈ segment ℝ (P.vertices i) (P.vertices (i+1))) : k=i ∨ k=i+1 := by
 have hlow : i ≤ k := by
  by_contra h
  have hki : k < i := by omega
  have hseg : segment ℝ (P.vertices k) (P.vertices (i+1)) ⊆ O :=
   ((convex_segment (𝕜 := ℝ) _ _).segment_subset hx (right_mem_segment ℝ _ _)).trans (P.inside i hi)
  have hh := P.Qb3 hmin k (i+1) (by omega) (by omega)
   (Qe.single O _ _ (P.vertex_mem k hk) hseg)
  change i+1-k ≤ 1 at hh
  omega
 have hhigh : k ≤ i+1 := by
  by_contra h
  have hik : i+1 < k := by omega
  have hseg : segment ℝ (P.vertices i) (P.vertices k) ⊆ O :=
   ((convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) hx).trans (P.inside i hi)
  have hh := P.Qb3 hmin i k (by omega) hk
   (Qe.single O _ _ (P.vertex_mem i (by omega)) hseg)
  change k-i ≤ 1 at hh
  omega
 omega
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qe.QkA {O : Set Plane} {a b : Plane}
  (P : Qe O a b) (i : ℕ) (hi : i < P.pieces) :
  segment ℝ (P.vertices i) (P.vertices (i+1)) ⊆ Set.range P.path := by
 exact QaP P.vertices P.pieces i hi
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qjk {ι : Type*} [Fintype ι] (ρ : ℝ) (hρ : 0 < ρ)
  (L : ι → ℝ) (hL : ∀ i, 0 < L i) :
  ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ i, r^2 < L i := by
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ (fun i => min 1 (L i))
  (fun i _ => lt_min (by norm_num) (hL i))
 refine ⟨min ρ δ,lt_min hρ hδ,min_le_left _ _,?_⟩
 intro i
 have hh := (min_le_right ρ δ).trans_lt (hbound i (Finset.mem_univ _))
 have h1 := hh.trans_le (min_le_left 1 (L i))
 have hlen := hh.trans_le (min_le_right 1 (L i))
 have hpos := lt_min hρ hδ
 have hm := mul_pos hpos (sub_pos.mpr h1)
 nlinarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def Qc9 (a b : Plane) (r : ℝ) : Plane :=
 a+(r/Real.sqrt (Qa (b-a))) • (b-a)
theorem Qjl (v : Plane) (t : ℝ) : Qa (t • v)=t^2*Qa v := by
 dsimp [Qa]
 ring
theorem Qc1 (a b : Plane) (r : ℝ) :
  Qc9 a b r-a=(r/Real.sqrt (Qa (b-a))) • (b-a) := by
 simp only [Qc9,add_sub_cancel_left]
theorem QdI (a b : Plane) (hab : a ≠ b) (r : ℝ) :
  Qa (Qc9 a b r-a)=r^2 := by
 have hL := ZG (b-a) (sub_ne_zero.mpr hab.symm)
 have hs : Real.sqrt (Qa (b-a)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
 rw [Qc1,Qjl,div_pow,Real.sq_sqrt hL.le]
 exact div_mul_cancel₀ _ (ne_of_gt hL)
theorem QlS (a b : Plane) (r : ℝ) :
  Qc9 a b r=Qk a b (r/Real.sqrt (Qa (b-a))) := by
 apply Prod.ext <;> dsimp [Qc9,Qk] <;> ring
theorem Qc2 (a b : Plane) (r : ℝ) (hr : 0 < r)
  (hshort : r^2 < Qa (b-a)) :
  r/Real.sqrt (Qa (b-a)) ∈ Set.Ioo (0 : ℝ) 1 := by
 have hL : 0 < Qa (b-a) := (sq_nonneg r).trans_lt hshort
 have hs := Real.sqrt_pos.mpr hL
 have hs2 := Real.sq_sqrt hL.le
 exact ⟨div_pos hr hs,(div_lt_one hs).mpr (by nlinarith)⟩
theorem W9 (a b : Plane) (r : ℝ) (hr : 0 < r)
  (hshort : r^2 < Qa (b-a)) : Qc9 a b r ∈ QJ a b := by
 exact ⟨r/Real.sqrt (Qa (b-a)),Qc2 a b r hr hshort,
  (QlS a b r).symm⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def QI (o u x : Plane) : Plane :=
 o+(u.1*x.1-u.2*x.2,u.2*x.1+u.1*x.2)
theorem QdJ (o u : Plane) (hu : u ≠ 0) : Function.Injective (QI o u) := by
 intro x y he
 have h₁ := congrArg Prod.fst he
 have h₂ := congrArg Prod.snd he
 dsimp [QI] at h₁ h₂
 have hs := ne_of_gt (ZG u hu)
 have hx : Qa u*(x.1-y.1)=0 := by
  dsimp [Qa]
  linear_combination u.1*h₁+u.2*h₂
 have hy : Qa u*(x.2-y.2)=0 := by
  dsimp [Qa]
  linear_combination -u.2*h₁+u.1*h₂
 exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hs))
  (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hs))
theorem QgO (o u a b : Plane) (t : ℝ) :
  QI o u (Qk a b t) =
   Qk (QI o u a) (QI o u b) t := by
 apply Prod.ext <;> dsimp [QI,Qk] <;> ring
theorem QiR (o u a b c d : Plane) :
  QG (QI o u b-QI o u a)
   (QI o u d-QI o u c) = Qa u*QG (b-a) (d-c) := by
 dsimp [QI,Qa,QG]
 ring
theorem QhB (o u a b c d : Plane) (hu : u ≠ 0) :
  Xl (QI o u a) (QI o u b)
   (QI o u c) (QI o u d) ↔ Xl a b c d := by
 have hs := ne_of_gt (ZG u hu)
 unfold Xl
 rw [QiR,mul_ne_zero_iff]
 simp only [← QgO,(QdJ o u hu).eq_iff]
 exact ⟨fun hh => ⟨hh.1.2,hh.2⟩,fun hh => ⟨⟨hs,hh.1⟩,hh.2⟩⟩
theorem Qin (o u a b c d : Plane) (hu : u ≠ 0) :
  Qt (QI o u a) (QI o u b)
   (QI o u c) (QI o u d) = Qt a b c d := by
 unfold Qt
 rw [QhB o u a b c d hu]
 simp only [QiR,mul_pos_iff_of_pos_left (ZG u hu)]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem QhQ (t : ℝ) : 1+(Qy t).1 = 2/(1+t^2) := by
 have h := ne_of_gt (Zq t)
 dsimp [Qy]
 field_simp
 ring
theorem Qk8 (t : ℝ) : (Qy t).1 ≠ -1 := by
 have hh : 0 < 1+(Qy t).1 := by
  rw [QhQ]
  exact div_pos (by norm_num) (Zq t)
 linarith
theorem Qec (z : Plane) (hz : z.1^2+z.2^2 = 1) (hcut : z.1 ≠ -1) :
  Qy (z.2/(1+z.1)) = z := by
 have hx : 0 < 1+z.1 := by
  have hy := sq_nonneg z.2
  have hnonneg : 0 ≤ 1+z.1 := by nlinarith
  rcases hnonneg.eq_or_lt with he | he
  ·exfalso
   apply hcut
   linarith
  ·exact he
 have hxn := ne_of_gt hx
 have hden : 1+(z.2/(1+z.1))^2 = 2/(1+z.1) := by
  field_simp
  nlinarith
 apply Prod.ext
 ·change (1-(z.2/(1+z.1))^2)/(1+(z.2/(1+z.1))^2) = z.1
  rw [hden]
  field_simp
  nlinarith [congrArg (fun t : ℝ => (1+z.1)*t) hz]
 ·change (2*(z.2/(1+z.1)))/(1+(z.2/(1+z.1))^2) = z.2
  rw [hden]
  field_simp
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped Classical
namespace Qc
def Xo (a : Plane) : ℂ := ⟨a.1, a.2⟩
lemma QeH : Function.Injective Xo := by
 intro a b h
 exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
@[simp] lemma Qnt : Xo 0 = 0 := rfl
@[simp] lemma QeU (r : ℝ) (a : Plane) :
  Xo (r • a) = (r : ℂ) * Xo a := by
 apply Complex.ext <;> simp [Xo]
lemma QfA {a : Plane} (ha : a ≠ 0) : Xo a ≠ 0 := by
 exact fun h => ha (QeH h)
lemma QmX (cut : ℝ) (a : Plane) (ha : a ≠ 0) :
  (Qa8 cut a : Real.Angle) = (Complex.arg (Xo a) : Real.Angle) - cut := by
 change (Complex.arg (Complex.exp (-(cut : ℂ) * Complex.I) * Xo a) : Real.Angle) = _
 rw [Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) (QfA ha)]
 simp [Complex.arg_exp, sub_eq_add_neg, add_comm]
lemma QmF {ι : Type*} [Fintype ι] (a : ι → Plane) (ha : ∀ i, a i ≠ 0) :
  ∃ cut : ℝ, ∀ i, Qa8 cut (a i) ≠ Real.pi := by
 have hreal (t : ℝ) : (Real.arctan t : Real.Angle).toReal = Real.arctan t := by
  apply Real.Angle.toReal_coe_eq_self_iff.mpr
  rcases Real.arctan_mem_Ioo t with ⟨hl, hu⟩
  constructor <;> linarith [Real.pi_pos]
 have hinj : Function.Injective (fun t : ℝ => (Real.arctan t : Real.Angle)) := by
  intro t u h
  apply Real.arctan_injective
  simpa only [hreal] using congrArg Real.Angle.toReal h
 let := Infinite.of_injective _ hinj
 let bad : ι → Real.Angle := fun i => (Complex.arg (Xo (a i)) : Real.Angle) - Real.pi
 obtain ⟨θ, hθ⟩ := (Set.finite_range bad).exists_notMem
 refine ⟨θ.toReal, ?_⟩
 intro i hi
 have h := QmX θ.toReal (a i) (ha i)
 rw [hi, Real.Angle.coe_toReal] at h
 apply hθ
 refine ⟨i, ?_⟩
 apply sub_eq_iff_eq_add.mpr
 simpa [add_comm] using (eq_sub_iff_add_eq.mp h).symm
lemma Qmg (cut : ℝ) (a b : Plane) (ha : a ≠ 0) (hb : b ≠ 0)
  (h : Qa8 cut a = Qa8 cut b) : ∃ r : ℝ, 0 < r ∧ r • a = b := by
 let q := Complex.exp (-(cut : ℂ) * Complex.I)
 have hq : q ≠ 0 := Complex.exp_ne_zero _
 have ha' : q * Xo a ≠ 0 := mul_ne_zero hq (QfA ha)
 have hb' : q * Xo b ≠ 0 := mul_ne_zero hq (QfA hb)
 let r : ℝ := ‖q * Xo b‖ / ‖q * Xo a‖
 have hr : 0 < r := div_pos (norm_pos_iff.mpr hb') (norm_pos_iff.mpr ha')
 refine ⟨r, hr, QeH ?_⟩
 rw [QeU]
 apply mul_left_cancel₀ hq
 have heq := (Complex.arg_eq_arg_iff ha' hb').mp h
 rw [← Complex.ofReal_div] at heq
 change ((r : ℂ) * (q * Xo a)) = q * Xo b at heq
 calc
  q * ((r : ℂ) * Xo a) = (r : ℂ) * (q * Xo a) := by ring
  _ = q * Xo b := heq
end Qc
end
end
section
noncomputable section
namespace Qc
lemma QkU (cut r : ℝ) (hr : 0 < r) (a : Plane) :
  Qa8 cut (r • a) = Qa8 cut a := by
 change Complex.arg (Complex.exp (-(cut : ℂ) * Complex.I) * Xo (r • a)) = _
 rw [QeU, mul_left_comm, Complex.arg_real_mul _ hr]
 rfl
end Qc
end
end
section
noncomputable section
open scoped Classical
namespace Qc
lemma Ql5 (t : ℝ) :
  Xo (Zarankiewicz.Qy t) =
   (Real.cos (2 * Real.arctan t) : ℂ) + (Real.sin (2 * Real.arctan t) : ℂ) * Complex.I := by
 have hden := Zarankiewicz.Zq t
 have hsqrt := Real.sq_sqrt hden.le
 have hsqrt0 : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden)
 apply Complex.ext
 ·simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
   Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  dsimp [Xo, Zarankiewicz.Qy]
  field_simp
  ring
 ·simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
   Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  dsimp [Xo, Zarankiewicz.Qy]
  field_simp
  rw [hsqrt]
lemma QkV (t : ℝ) :
  Complex.arg (Xo (Zarankiewicz.Qy t)) = 2 * Real.arctan t := by
 rw [Ql5]
 rw [Complex.ofReal_cos, Complex.ofReal_sin]
 apply Complex.arg_cos_add_sin_mul_I
 rcases Real.arctan_mem_Ioo t with ⟨hl, hu⟩
 constructor <;> linarith
lemma Qmh (a b : ℝ) :
  Complex.arg (Xo (Zarankiewicz.Qy a)) <
   Complex.arg (Xo (Zarankiewicz.Qy b)) ↔ a < b := by
 rw [QkV, QkV, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
 exact Real.arctan_strictMono.lt_iff_lt
def Qbf (cut : ℝ) (a : Plane) : Plane :=
 Zarankiewicz.QI 0
  ((Complex.exp (-(cut : ℂ) * Complex.I)).re, (Complex.exp (-(cut : ℂ) * Complex.I)).im) a
lemma Qdi (cut : ℝ) (a : Plane) :
  Xo (Qbf cut a) =
   Complex.exp (-(cut : ℂ) * Complex.I) * Xo a := by
 apply Complex.ext <;> simp [Xo, Qbf, Zarankiewicz.QI, add_comm]
lemma Qmi (cut : ℝ) (a : Plane) (ha : Qa a = 1) :
  Qa (Qbf cut a) = 1 := by
 have he : Complex.normSq (Complex.exp (-(cut : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.sq_norm]
  simp [Complex.norm_exp]
 have hform (p : Plane) : Complex.normSq (Xo p) = Qa p := by
  simp [Complex.normSq_apply, Xo, Qa, pow_two]
 have h : Complex.normSq (Xo a) = 1 := by rw [hform, ha]
 rw [← hform]
 rw [Qdi, map_mul, he, h, mul_one]
lemma QkB (cut : ℝ) (a : Plane) (ha : Qa a = 1)
  (hc : Qa8 cut a ≠ Real.pi) :
  ∃ t, Zarankiewicz.Qy t = Qbf cut a := by
 have hu := Qmi cut a ha
 have hx : (Qbf cut a).1 ≠ -1 := by
  intro h
  have hy : (Qbf cut a).2 = 0 := by
   dsimp [Qa] at hu
   rw [h] at hu
   nlinarith [sq_nonneg (Qbf cut a).2]
  apply hc
  change Complex.arg (Complex.exp (-(cut : ℂ) * Complex.I) * Xo a) = _
  rw [← Qdi]
  exact Complex.arg_eq_pi_iff.mpr ⟨by simpa only [Xo, h] using (by norm_num : (-1:ℝ)<0), hy⟩
 exact ⟨(Qbf cut a).2 / (1 + (Qbf cut a).1),
  Zarankiewicz.Qec _ hu hx⟩
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
variable {V E : Type} {G : Qz V E}
lemma QfB (N : Xh G) (v : V) (e : E) :
  Wz N v e ≠ 0 := by
 unfold Wz
 split_ifs
 ·exact (N.QE e).Qav (N.edge_injective e) 0 (N.QE e).positive
 ·have h := (N.QE e).Qav (N.edge_injective e)
   ((N.QE e).pieces - 1) (by have := (N.QE e).positive; omega)
  have hi : (N.QE e).pieces - 1 + 1 = (N.QE e).pieces := by
   have := (N.QE e).positive
   omega
  rw [hi] at h
  exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h))
lemma QhR (N : Xh G) (v : V) (e : G.QbZ v)
  (t : ℝ) (ht : 0 < t ∧ t < 1) :
  N.vertex v + t • Wz N v e.val ∈ edgeInterior N.toContinuousDrawing e.val := by
 by_cases hs : G.src e.val = v
 ·have h := (N.QE e.val).QbF N.toContinuousDrawing e.val
   ⟨0, (N.QE e.val).positive⟩ t ht
  have hp : (N.QE e.val).vertices 0 = N.vertex v := by
   simpa [hs] using (N.QE e.val).Qbj
  convert h using 1
  rw [Wz, if_pos hs, hp]
  simp only [Qk]
  module
 ·have hd : G.dst e.val = v := e.property.resolve_left hs
  have hi : (N.QE e.val).pieces - 1 + 1 = (N.QE e.val).pieces := by
   have := (N.QE e.val).positive
   omega
  have h := (N.QE e.val).QbF N.toContinuousDrawing e.val
   ⟨(N.QE e.val).pieces - 1, by have := (N.QE e.val).positive; omega⟩
   (1-t) ⟨by linarith, by linarith⟩
  have hp : (N.QE e.val).vertices (N.QE e.val).pieces = N.vertex v := by
   simpa [hd] using (N.QE e.val).QbD
  simp only [hi, hp] at h
  convert h using 1
  rw [Wz, if_neg hs, hp]
  simp only [Qk]
  module
lemma QlT (N : Xh G) (v : V) (cut : ℝ) :
  Function.Injective (fun e : G.QbZ v => Qa8 cut (Wz N v e.val)) := by
 intro e f h
 by_contra hne
 have hef : e.val ≠ f.val := fun h => hne (Subtype.ext h)
 have hadj : G.src e.val = G.src f.val ∨ G.src e.val = G.dst f.val ∨
   G.dst e.val = G.src f.val ∨ G.dst e.val = G.dst f.val := by
  rcases e.property with he | he <;> rcases f.property with hf | hf <;> grind
 obtain ⟨r, hr, heq⟩ := Qmg cut (Wz N v e.val)
  (Wz N v f.val) (QfB N v e.val) (QfB N v f.val) h
 have hden : 0 < 1+r := by linarith
 have ht : 0 < 1/(1+r) ∧ 1/(1+r) < 1 := by
  constructor
  ·exact div_pos zero_lt_one hden
  ·exact (div_lt_one hden).mpr (by linarith)
 have hu : 0 < r/(1+r) ∧ r/(1+r) < 1 := by
  constructor
  ·exact div_pos hr hden
  ·exact (div_lt_one hden).mpr (by linarith)
 have hx := QhR N v e (r/(1+r)) hu
 have hy := QhR N v f (1/(1+r)) ht
 have hxy : N.vertex v + (1/(1+r)) • Wz N v f.val =
   N.vertex v + (r/(1+r)) • Wz N v e.val := by
  rw [← heq, smul_smul]
  congr 2
  ring
 rw [hxy] at hy
 exact Set.disjoint_left.mp (N.Qi7 e.val f.val hef hadj) hx hy
theorem Qmj [Fintype V] [Fintype E] (G : Qz V E)
  (N : Xh G) : Nonempty (W8 N) := by
 have hc (v : V) : ∃ cut : ℝ, ∀ e : G.QbZ v,
   Qa8 cut (Wz N v e.val) ≠ Real.pi :=
  QmF _ (fun e => QfB N v e.val)
 choose cut hcut using hc
 exact ⟨{
  cut := cut
  order := fun v => LinearOrder.lift' _ (QlT N v (cut v))
  QmJ := hcut
  compatible := fun _ _ _ => Iff.rfl
 }⟩
end Qc
end
end
section
noncomputable section
open Zarankiewicz
namespace Qc
theorem QkC (o u x : Plane) :
  Xo (QI o u x)=Xo o+Xo u*Xo x := by
 apply Complex.ext <;> simp [Xo,QI,add_comm]
def Qbd (cut radius : ℝ) : Plane :=
 radius • (((Complex.exp (-(cut:ℂ)*Complex.I))⁻¹).re,
  ((Complex.exp (-(cut:ℂ)*Complex.I))⁻¹).im)
theorem QdO (cut radius : ℝ) :
  Xo (Qbd cut radius)=
   (radius:ℂ)*(Complex.exp (-(cut:ℂ)*Complex.I))⁻¹ := by
 rw [Qbd,QeU]
 rfl
theorem Qfl (cut radius : ℝ) :
  Qa (Qbd cut radius)=radius^2 := by
 have hq : Complex.normSq (Complex.exp (-(cut:ℂ)*Complex.I))=1 := by
  rw [← Complex.sq_norm]
  simp [Complex.norm_exp]
 have hnorm (p : Plane) : Qa p=Complex.normSq (Xo p) := by
  simp [Xo,Qa,Complex.normSq_apply,pow_two]
 rw [hnorm,QdO,map_mul,map_inv₀,hq,inv_one,mul_one]
 simp [Complex.normSq_apply,pow_two]
theorem QiY (cut radius : ℝ) (hr : 0<radius) :
  Qbd cut radius≠0 := by
 intro he
 have hl := Qfl cut radius
 rw [he] at hl
 have hz : Qa (0:Plane)=0 := by norm_num [Qa]
 rw [hz] at hl
 nlinarith
theorem QjC (cut radius : ℝ) (hr : 0<radius) (o x : Plane) :
  QI o (Qbd cut radius)
   (Qbf cut (radius⁻¹ • (x-o)))=x := by
 apply QeH
 rw [QkC,QdO,Qdi,
  QeU]
 have hsub : Xo (x-o)=Xo x-Xo o := rfl
 rw [hsub]
 have hr' : (radius:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
 have hq : Complex.exp (-(cut:ℂ)*Complex.I)≠0 := Complex.exp_ne_zero _
 rw [Complex.ofReal_inv]
 field_simp
 ring
end Qc
end
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
open scoped Topology
theorem Qg9 {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
  (h : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, P i t) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i, P i t := by
 have hex (i : ι) : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → P i t := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (h i)
  exact ⟨r,hr,fun t ht => hh (by simpa [Real.dist_eq] using ht)⟩
 choose radius hpos hprop using hex
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun i _ => hpos i)
 exact ⟨δ,hδ,fun t ht i => hprop i t (ht.trans (hbound i (Finset.mem_univ _)))⟩
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
theorem Qcs (a b d : Plane) (U : Set Plane)
  (hU : IsOpen U) (hb : b ∈ U)
  (hline : ∀ z ∈ U, z ∈ segment ℝ b a → QG d (z-b)=0) :
  QG d (a-b)=0 := by
 have hc : Continuous (fun t : ℝ => Qk b a t) := by dsimp [Qk]; fun_prop
 have hh : ∀ᶠ t : ℝ in 𝓝 0, Qk b a t ∈ U := by
  exact hc.continuousAt.eventually (by simpa using hU.mem_nhds hb)
 obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp hh
 let t : ℝ := min (r/2) (1/2)
 have ht : 0 < t := lt_min (by linarith) (by norm_num)
 have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
 have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
 have hm : Qk b a t ∈ U := hs (by simpa [Real.dist_eq,abs_of_pos ht] using htr)
 have hseg : Qk b a t ∈ segment ℝ b a := by
  rw [← Path.range_segment]
  exact ⟨⟨t,⟨ht.le,ht1⟩⟩,by simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk]⟩
 have he := hline _ hm hseg
 have heq : Qk b a t-b=t • (a-b) := by
  apply Prod.ext <;> dsimp [Qk] <;> ring
 rw [heq,Zy] at he
 exact (mul_eq_zero.mp he).resolve_left (ne_of_gt ht)
theorem Qjm (a b c d : Plane) (hd : d ≠ 0)
  (U : Set Plane) (hU : IsOpen U) (hb : b ∈ U)
  (hline : ∀ z ∈ U, z ∈ segment ℝ a b ∪ segment ℝ b c → QG d (z-b)=0) :
  QG (b-a) (c-b)=0 := by
 have ha := Qcs a b d U hU hb (by
  intro z hz hs
  exact hline z hz (Or.inl (by simpa only [segment_symm ℝ b a] using hs)))
 have hc := Qcs c b d U hU hb (fun z hz hs => hline z hz (Or.inr hs))
 have hba : b-a=-(a-b) := by abel
 rw [hba,ZR d (a-b) hd ha,
  ZR d (c-b) hd hc,Qhm,
  QdQ,Zy,Qgn]
 ring
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qcc (a b x d : Plane)
  (hx : x ∈ QJ a b) (U : Set Plane) (hU : IsOpen U) (hxU : x ∈ U)
  (hline : ∀ z ∈ U, z ∈ segment ℝ a b → QG d (z-x)=0) :
  QG d (b-a)=0 := by
 obtain ⟨t,ht,he⟩ := hx
 have hxseg : x ∈ segment ℝ a b := by
  rw [← Path.range_segment]
  exact ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,by simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using he⟩
 have hsub := (convex_segment (𝕜 := ℝ) a b).segment_subset hxseg (right_mem_segment ℝ a b)
 have hh := Qcs b x d U hU hxU (fun z hz hs => hline z hz (hsub hs))
 have heq : b-x=(1-t) • (b-a) := by
  rw [← he]
  apply Prod.ext <;> dsimp [Qk] <;> ring
 rw [heq,Zy] at hh
 exact (mul_eq_zero.mp hh).resolve_left (by linarith [ht.2])
theorem QhC (d e u v : Plane)
  (hde : QG d e ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
  (hdu : QG d u=0) (hev : QG e v=0) : QG u v ≠ 0 := by
 have hd : d ≠ 0 := by intro h; subst d; simp at hde
 have he : e ≠ 0 := by intro h; subst e; simp at hde
 have hU := ZR d u hd hdu
 have hV := ZR e v he hev
 have hα : Qbx d u/Qa d ≠ 0 := by
  intro h
  rw [h,zero_smul] at hU
  exact hu hU
 have hβ : Qbx e v/Qa e ≠ 0 := by
  intro h
  rw [h,zero_smul] at hV
  exact hv hV
 conv_lhs => rw [hU,hV,QdQ,Zy]
 exact mul_ne_zero hα (mul_ne_zero hβ hde)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Qa6 (a b : Plane) (t : ℝ) :
  Qk a b t = a+t • (b-a) := by
 apply Prod.ext <;> dsimp [Qk] <;> ring
theorem QhS (a b : Plane) (t : ℝ) :
  Qk a b t = b-(1-t) • (b-a) := by
 apply Prod.ext <;> dsimp [Qk] <;> ring
end Zarankiewicz
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
structure Xp (D : Qc.AdmissibleDrawing graph) : Prop where
 eq_empty : ∀ e f : Edge, e≠f →
  (graph.src e=graph.src f ∨ graph.src e=graph.dst f ∨
   graph.dst e=graph.src f ∨ graph.dst e=graph.dst f) →
  Qc.edgeInterior D.toContinuousDrawing e ∩
   Qc.edgeInterior D.toContinuousDrawing f = ∅
structure Qbn (D : Qc.ContinuousDrawing graph) (e : Edge) (x : Plane) : Prop where
 exists_line : ∃a b : Plane, a≠b ∧ x∈QJ a b ∧
  ∃U : Set Plane, IsOpen U ∧ x∈U ∧
   ∀z∈U, z∈Qc.edgeInterior D e ↔ z∈QJ a b
structure Xr (D : Qc.AdmissibleDrawing graph) : Prop where
 Qha : ∀e f : Edge, e≠f → ∀x,
  x∈Qc.edgeInterior D.toContinuousDrawing e →
  x∈Qc.edgeInterior D.toContinuousDrawing f →
   Qbn D.toContinuousDrawing e x ∧ Qbn D.toContinuousDrawing f x
structure Xw (D : Qc.AdmissibleDrawing graph) : Prop where
 Qha : ∀e f : Edge, e≠f → ∀x,
  x∈Qc.edgeInterior D.toContinuousDrawing e →
  x∈Qc.edgeInterior D.toContinuousDrawing f →
   ∃a b c d : Plane, QG (b-a) (d-c)≠0 ∧
    x∈QJ a b ∧ x∈QJ c d ∧
    ∃U : Set Plane, IsOpen U ∧ x∈U ∧
     (∀z∈U, z∈Qc.edgeInterior D.toContinuousDrawing e ↔ z∈QJ a b) ∧
     (∀z∈U, z∈Qc.edgeInterior D.toContinuousDrawing f ↔ z∈QJ c d)
theorem Qcl (N : Qc.Xh graph) :
  Xp N.toAdmissibleDrawing :=
 ⟨fun e f hef hadj => Set.disjoint_iff_inter_eq_empty.mp (N.Qi7 e f hef hadj)⟩
end Qd
end
end
section
noncomputable section
open Set Zarankiewicz
namespace Qd
theorem QeP {a b : Qc.Plane} {γ : Path a b}
  (P : Qc.Qr γ) (t : unitInterval)
  (ht : t ∈ Ioo (0 : unitInterval) 1) (hne : ∀i, t ≠ P.knot i) :
  ∃i : Fin P.pieces, P.knot i.castSucc < t ∧ t < P.knot i.succ := by
 classical
 have hex : ∃i, t < P.knot i := ⟨Fin.last P.pieces, by simpa only [P.last] using ht.2⟩
 let j := Fin.find (fun i => t < P.knot i) hex
 have hj : t < P.knot j := Fin.find_spec hex
 have hj0 : j ≠ 0 := by
  intro he
  rw [he, P.first] at hj
  exact (lt_asymm ht.1 hj)
 obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hj0
 refine ⟨i, ?_, by simpa only [hi] using hj⟩
 have hm : ¬t < P.knot i.castSucc := Fin.find_min hex (by change i.castSucc < j; rw [← hi]; exact Fin.castSucc_lt_succ)
 exact lt_of_le_of_ne (le_of_not_gt hm) (hne i.castSucc).symm
theorem Qds {a b : Qc.Plane} {γ : Path a b}
  (P : Qc.Qr γ) (i : Fin P.pieces) :
  γ '' Ioo (P.knot i.castSucc) (P.knot i.succ) =
   QJ (P.vertices i.val) (P.vertices (i.val+1)) := by
 have hab := P.increasing (Fin.castSucc_lt_succ (i := i))
 ext x
 constructor
 ·rintro ⟨t, ht, rfl⟩
  obtain ⟨u, hu⟩ := Ww _ _ hab t ⟨ht.1.le, ht.2.le⟩
  have hu0 : 0 < (u : ℝ) := by
   by_contra hn
   have hue : u = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) u.property.1)
   have he : P.knot i.castSucc = t := by simpa [hue, QY] using hu
   exact ht.1.ne he
  have hu1 : (u : ℝ) < 1 := by
   by_contra hn
   have hue : u = 1 := Subtype.ext (le_antisymm u.property.2 (le_of_not_gt hn))
   have he : P.knot i.succ = t := by simpa [hue, QY] using hu
   exact ht.2.ne he.symm
  refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
  exact ((Qc.toZarankiewiczParametrization P).Qdh i u).symm.trans
   (congrArg γ hu)
 ·rintro ⟨s, hs, rfl⟩
  let u : unitInterval := ⟨s, hs.1.le, hs.2.le⟩
  refine ⟨QY (P.knot i.castSucc) (P.knot i.succ) u,
   Qcw _ _ u hab hs, ?_⟩
  exact (Qc.toZarankiewiczParametrization P).Qdh i u
theorem QiF {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
  (D : Qc.ContinuousDrawing graph) (e : Edge)
  (P : Qc.Qr (D.edge e)) (t : unitInterval)
  (ht : t ∈ Ioo (0 : unitInterval) 1) (hne : ∀i, t ≠ P.knot i) :
  Qbn D e (D.edge e t) := by
 obtain ⟨i, hti⟩ := QeP P t ht hne
 have hem := (D.edge e).continuous.isClosedEmbedding (D.edge_injective e)
 obtain ⟨U, hU, heq⟩ := hem.isInducing.isOpen_iff.mp
  (isOpen_Ioo : IsOpen (Ioo (P.knot i.castSucc) (P.knot i.succ)))
 have hpiece := Qds P i
 have hsub : Ioo (P.knot i.castSucc) (P.knot i.succ) ⊆ Ioo (0 : unitInterval) 1 := by
  intro s hs
  exact ⟨lt_of_le_of_lt (P.knot i.castSucc).property.1 hs.1,
   lt_of_lt_of_le hs.2 (P.knot i.succ).property.2⟩
 refine ⟨P.vertices i.val, P.vertices (i.val+1), ?_, ?_, U, hU, ?_, ?_⟩
 ·exact fun he => P.Qav (D.edge_injective e) i.val i.isLt (sub_eq_zero.mpr he.symm)
 ·rw [← hpiece]
  exact ⟨t, hti, rfl⟩
 ·change t ∈ (D.edge e) ⁻¹' U
  rw [heq]
  exact hti
 ·intro z hz
  rw [← hpiece]
  constructor
  ·rintro ⟨s, _, rfl⟩
   refine ⟨s, ?_, rfl⟩
   rw [← heq]
   exact hz
  ·rintro ⟨s, hs, rfl⟩
   exact ⟨s, hsub hs, rfl⟩
theorem QaD {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
  (N : Qc.Xh graph) : Xr N.toAdmissibleDrawing := by
 refine ⟨?_⟩
 intro e f hef x hxe hxf
 have hx : x ∈ Qc.crossingPoints N.toContinuousDrawing := ⟨e, f, hef, hxe, hxf⟩
 have hlocal (g : Edge) (hg : x ∈ Qc.edgeInterior N.toContinuousDrawing g) :
   Qbn N.toContinuousDrawing g x := by
  obtain ⟨t, ht, rfl⟩ := hg
  apply QiF N.toContinuousDrawing g (N.QE g) t ht
  intro i he
  exact N.QfW g i (he ▸ hx)
 exact ⟨hlocal e hxe, hlocal f hxf⟩
end Qd
end
end
section
noncomputable section
open Set Zarankiewicz
open scoped Topology
namespace Qd
theorem QiG (A B : Set Qc.Plane) (x : Qc.Plane)
  (h : Qc.ProperCrossing A B x) :
  ∃U : Set Qc.Plane, IsOpen U ∧ x ∈ U ∧
   ∀y ∈ U, y ∈ A → y ∈ B → y = x := by
 obtain ⟨chart, hx, hz, hA, hB⟩ := h.chart_exists
 refine ⟨chart.source, chart.open_source, hx, ?_⟩
 intro y hy hyA hyB
 have hyA' := (Qd8 chart A {z | z.2=0} hA y hy).mp hyA
 have hyB' := (Qd8 chart B {z | z.1=0} hB y hy).mp hyB
 apply chart.injOn hy hx
 rw [hz]
 exact Prod.ext hyB' hyA'
theorem QhD (a b c d x : Plane)
  (hab : a ≠ b) (hcd : c ≠ d)
  (hxab : x ∈ QJ a b) (hxcd : x ∈ QJ c d)
  (U : Set Plane) (hU : IsOpen U) (hxU : x ∈ U)
  (hunique : ∀y ∈ U, y ∈ QJ a b → y ∈ QJ c d → y=x) :
  QG (b-a) (d-c) ≠ 0 := by
 intro hdet
 obtain ⟨s, hs, hsx⟩ := hxab
 obtain ⟨t, ht, htx⟩ := hxcd
 let k := Qbx (b-a) (d-c) / Qa (b-a)
 have hparallel : d-c = k • (b-a) := ZR _ _ (sub_ne_zero.mpr hab.symm) hdet
 let f : ℝ → Plane := fun r => x + r • (d-c)
 have hf : Continuous f := by dsimp [f]; fun_prop
 have hf0 : f 0 = x := by simp [f]
 have hevent : ∀ᶠr : ℝ in 𝓝 0,
   f r ∈ U ∧ s+r*k ∈ Ioo (0:ℝ) 1 ∧ t+r ∈ Ioo (0:ℝ) 1 := by
  have h₁ := hf.continuousAt.eventually (show U ∈ 𝓝 (f 0) by simpa only [hf0] using hU.mem_nhds hxU)
  have h₂ : ∀ᶠr : ℝ in 𝓝 0, s+r*k ∈ Ioo (0:ℝ) 1 := by
   have hc : Continuous (fun r : ℝ => s+r*k) := by fun_prop
   apply hc.continuousAt.eventually
   change Ioo (0:ℝ) 1 ∈ 𝓝 (s+0*k)
   simpa only [zero_mul, add_zero] using (isOpen_Ioo.mem_nhds hs)
  have h₃ : ∀ᶠr : ℝ in 𝓝 0, t+r ∈ Ioo (0:ℝ) 1 := by
   have hc : Continuous (fun r : ℝ => t+r) := by fun_prop
   apply hc.continuousAt.eventually
   change Ioo (0:ℝ) 1 ∈ 𝓝 (t+0)
   simpa only [add_zero] using (isOpen_Ioo.mem_nhds ht)
  filter_upwards [h₁, h₂, h₃] with r h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
 obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hevent
 have he : dist (ε/2) (0:ℝ) < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
 obtain ⟨hfU, hs', ht'⟩ := hsmall he
 have habf : Qk a b (s+(ε/2)*k) = f (ε/2) := by
  dsimp [f]
  rw [Qa6, show x = a+s • (b-a) from hsx.symm.trans (Qa6 a b s)]
  rw [hparallel, smul_smul, add_smul]
  abel
 have hcdf : Qk c d (t+ε/2) = f (ε/2) := by
  dsimp [f]
  rw [Qa6, show x = c+t • (d-c) from htx.symm.trans (Qa6 c d t)]
  rw [add_smul]
  abel
 have hfx : f (ε/2) = x := hunique _ hfU ⟨_,hs',habf⟩ ⟨_,ht',hcdf⟩
 have hzero : (ε/2) • (d-c) = 0 := by simpa only [f, add_eq_left] using hfx
 exact (smul_eq_zero.mp hzero).elim (ne_of_gt (by positivity)) (sub_ne_zero.mpr hcd.symm)
theorem Qgu {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
  (D : Qc.AdmissibleDrawing graph) (h : Xr D) :
  Xw D := by
 refine ⟨?_⟩
 intro e f hef x hxe hxf
 obtain ⟨he,hf⟩ := h.Qha e f hef x hxe hxf
 obtain ⟨a,b,hab,hxab,U,hU,hxU,hAU⟩ := he.exists_line
 obtain ⟨c,d,hcd,hxcd,V,hV,hxV,hBV⟩ := hf.exists_line
 obtain ⟨W,hW,hxW,hunique⟩ := QiG _ _ x (D.crossings_proper e f hef x hxe hxf)
 have hdet : QG (b-a) (d-c) ≠ 0 := by
  apply QhD a b c d x hab hcd hxab hxcd (U∩V∩W)
   ((hU.inter hV).inter hW) ⟨⟨hxU,hxV⟩,hxW⟩
  intro y hy hyA hyB
  exact hunique y hy.2 ((hAU y hy.1.1).mpr hyA) ((hBV y hy.1.2).mpr hyB)
 exact ⟨a,b,c,d,hdet,hxab,hxcd,U∩V,hU.inter hV,⟨hxU,hxV⟩,
  fun y hy => hAU y hy.1,fun y hy => hBV y hy.2⟩
theorem QiZ {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
  (N : Qc.Xh graph) : Xw N.toAdmissibleDrawing :=
 Qgu N.toAdmissibleDrawing (QaD N)
end Qd
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Zi (a b : Plane) : QJ a b ⊆ segment ℝ a b := by
 rintro x ⟨t,ht,he⟩
 rw [← Path.range_segment]
 exact ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,by simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using he⟩
theorem QiH (a b : Plane) (hab : a ≠ b)
  (x : Plane) (hx : x ∈ QJ a b) : x ≠ a ∧ x ≠ b := by
 obtain ⟨t,ht,he⟩ := hx
 let u : unitInterval := ⟨t,⟨ht.1.le,ht.2.le⟩⟩
 have hu : (Path.segment a b) u=x := by
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using he
 constructor
 ·intro h
  have hh := Path.segment_injective_of_ne hab (hu.trans (h.trans (Path.segment a b).source.symm))
  have ht0 : t=0 := congrArg Subtype.val hh
  exact ht.1.ne ht0.symm
 ·intro h
  have hh := Path.segment_injective_of_ne hab (hu.trans (h.trans (Path.segment a b).target.symm))
  have ht1 : t=1 := congrArg Subtype.val hh
  exact ht.2.ne ht1
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qc3 (a b x : Plane) (hx : x ∈ QJ a b) :
  x ∈ QJ b a := by
 obtain ⟨t,ht,he⟩ := hx
 exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,(Qfo a b t).trans he⟩
theorem Qb8 (a b : Plane) : Qa (a-b)=Qa (b-a) := by
 dsimp [Qa]
 ring
def Qe.Zu {O : Set Plane} {a b : Plane} (P : Qe O a b) (r : ℝ) : Plane :=
 Qc9 (P.vertices 0) (P.vertices 1) r
def Qe.ZF {O : Set Plane} {a b : Plane} (P : Qe O a b) (r : ℝ) : Plane :=
 Qc9 (P.vertices P.pieces) (P.vertices (P.pieces-1)) r
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators Classical
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
def Qv (j : QV m n) :=
 {e : Xb m n // j=Sum.inl e.1 ∨ j=Sum.inr e.2}
instance QlU (j : QV m n) : Fintype (Qv j) := by
 classical
 unfold Qv
 infer_instance
def XE (D : ContinuousDrawing m n)
  (P : ∀ e : Xb m n, Qe (Set.range (D.edge e))
   (D.vertex (.inl e.1)) (D.vertex (.inr e.2)))
  (r : ℝ) (j : QV m n) (e : Qv j) : Plane :=
 if j=Sum.inl e.val.1 then (P e.val).Zu r else (P e.val).ZF r
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QfR (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i < P.pieces) (j : Vertex)
  (hx : D.vertex j ∈ segment ℝ (P.vertices i) (P.vertices (i+1))) :
  (j=(graph.src e) ∧ i=0) ∨ (j=(graph.dst e) ∧ i+1=P.pieces) := by
 obtain ⟨t,ht⟩ := P.inside i hi hx
 rcases Qix D e t j ht with ⟨_,he⟩ | ⟨_,he⟩
 ·have hx0 : P.vertices 0 ∈ segment ℝ (P.vertices i) (P.vertices (i+1)) := by
   simpa only [P.first,he] using hx
  have hh := P.QfQ hmin i 0 hi (by omega) hx0
  exact Or.inl ⟨he,by omega⟩
 ·have hxN : P.vertices P.pieces ∈ segment ℝ (P.vertices i) (P.vertices (i+1)) := by
   simpa only [P.last,he] using hx
  have hh := P.QfQ hmin i P.pieces hi (by omega) hxN
  exact Or.inr ⟨he,by omega⟩
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qda (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e)))) :
  Set.range P.path=Set.range (D.edge e) :=
 Qeh (D.edge e) P.path (D.edge_injective e) P.Qdx
theorem ZK (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e)))) :
  0 < P.pieces := by
 apply P.Qkf
 intro h
 exact graph.loopless e (D.vertex_injective h)
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QcE (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i < P.pieces) :
  QJ (P.vertices i) (P.vertices (i+1)) ⊆ Qc.edgeInterior D e := by
 intro x hx
 have hseg := Zi _ _ hx
 have hne := QiH _ _
  (P.QaS hmin i (i+1) (by omega) (by omega)) x hx
 apply WK D e x (P.inside i hi hseg)
 intro j hj
 have hvertex : D.vertex j ∈ segment ℝ (P.vertices i) (P.vertices (i+1)) := hj ▸ hseg
 rcases QfR D e P hmin i hi j hvertex with ⟨he,hii⟩ | ⟨he,hii⟩
 ·apply hne.1
  calc
   x = D.vertex j := hj
   _ = D.vertex ((graph.src e)) := congrArg D.vertex he
   _ = P.vertices i := by simpa only [hii] using P.first.symm
 ·apply hne.2
  calc
   x = D.vertex j := hj
   _ = D.vertex ((graph.dst e)) := congrArg D.vertex he
   _ = P.vertices (i+1) := by simpa only [hii] using P.last.symm
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QiI [Fintype Vertex] [Fintype Edge] (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces) :
  ∃ r : ℝ, 0 < r ∧
   (∀ j k, j ≠ k → Disjoint (QZ (D.vertex j) r) (QZ (D.vertex k) r)) ∧
   (∀ j e (i : Fin (P e).pieces),
    ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
    Disjoint (QZ (D.vertex j) r)
     (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1)))) := by
 classical
 let Bad := Σ j : Vertex, Σ e : Edge,
  {i : Fin (P e).pieces // ¬ ((j=(graph.src e) ∧ i.val=0) ∨
   (j=(graph.dst e) ∧ i.val+1=(P e).pieces))}
 let K : Bad → Set Plane := fun t =>
  segment ℝ ((P t.2.1).vertices t.2.2.val.val) ((P t.2.1).vertices (t.2.2.val.val+1))
 have hK (t : Bad) : IsCompact (K t) := by
  dsimp [K]
  rw [← Path.range_segment]
  exact isCompact_range (Path.segment _ _).continuous
 have hnot (t : Bad) : D.vertex t.1 ∉ K t := by
  intro hx
  exact t.2.2.property (QfR D t.2.1 (P t.2.1)
   (hmin t.2.1) t.2.2.val.val t.2.2.val.isLt t.1 hx)
 obtain ⟨ρ,hρ,hclear⟩ := Qjg (fun t : Bad => D.vertex t.1) K hK hnot
 obtain ⟨σ,hσ,hdis⟩ := Qjh D.vertex D.vertex_injective
 refine ⟨min ρ σ,lt_min hρ hσ,?_,?_⟩
 ·intro j k hjk
  exact (hdis j k hjk).mono
   (QbH _ (le_of_lt (lt_min hρ hσ)) (min_le_right _ _))
   (QbH _ (le_of_lt (lt_min hρ hσ)) (min_le_right _ _))
 ·intro j e i hi
  exact (hclear ⟨j,e,⟨i,hi⟩⟩).mono_left
   (QbH _ (le_of_lt (lt_min hρ hσ)) (min_le_left _ _))
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QdZ (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r) (hshort : r^2 < Qa (P.vertices 1-P.vertices 0)) :
  P.Zu r ∈ Qc.edgeInterior D e := by
 exact QcE D e P hmin 0 (ZK D e P)
  (W9 _ _ r hr hshort)
theorem Qeu (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1))) :
  P.ZF r ∈ Qc.edgeInterior D e := by
 have hp := ZK D e P
 have hs : r^2 < Qa (P.vertices (P.pieces-1)-P.vertices P.pieces) := by
  rwa [Qb8]
 have hx := Qc3 _ _ _ (W9 _ _ r hr hs)
 apply QcE D e P hmin (P.pieces-1) (by omega)
 simpa only [Qe.ZF,show P.pieces-1+1=P.pieces by omega] using hx
theorem QcF (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces) (r : ℝ) :
  Qa (P.Zu r-D.vertex ((graph.src e)))=r^2 := by
 have hp := ZK D e P
 have h := QdI (P.vertices 0) (P.vertices 1)
  (P.QaS hmin 0 1 (by omega) hp) r
 simpa only [Qe.Zu,P.first] using h
theorem Qc4 (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces) (r : ℝ) :
  Qa (P.ZF r-D.vertex ((graph.dst e)))=r^2 := by
 have hp := ZK D e P
 have h := QdI (P.vertices P.pieces) (P.vertices (P.pieces-1))
  (Ne.symm (P.QaS hmin (P.pieces-1) P.pieces (by omega) (by omega))) r
 simpa only [Qe.ZF,P.last] using h
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
def Qv (graph : Qc.Qz Vertex Edge) (j : Vertex) :=
 {e : Edge // j=(graph.src e) ∨ j=(graph.dst e)}
instance QlU [Fintype Edge] (j : Vertex) : Fintype (Qv graph j) := by
 classical
 unfold Qv
 infer_instance
theorem QgP (j : Vertex) (e f : Qv graph j) :
  graph.src e.val=graph.src f.val ∨ graph.src e.val=graph.dst f.val ∨
   graph.dst e.val=graph.src f.val ∨ graph.dst e.val=graph.dst f.val := by
 rcases e.property with he | he <;> rcases f.property with hf | hf
 ·exact Or.inl (he.symm.trans hf)
 ·exact Or.inr (Or.inl (he.symm.trans hf))
 ·exact Or.inr (Or.inr (Or.inl (he.symm.trans hf)))
 ·exact Or.inr (Or.inr (Or.inr (he.symm.trans hf)))
def XE (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (r : ℝ) (j : Vertex) (e : Qv graph j) : Plane :=
 if j=graph.src e.val then (P e.val).Zu r else (P e.val).ZF r
theorem QdK (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : ∀ e, r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
  (j : Vertex) (e : Qv graph j) :
  XE D P r j e ∈ Qc.edgeInterior D e.val := by
 unfold XE
 split_ifs
 ·exact QdZ D e.val (P e.val) (hmin e.val) r hr (hshort e.val).1
 ·exact Qeu D e.val (P e.val) (hmin e.val) r hr (hshort e.val).2
theorem QkD (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (j : Vertex) (e : Qv graph j) :
  Qa (XE D P r j e-D.vertex j)=r^2 := by
 unfold XE
 split_ifs with h
 ·simpa only [h] using QcF D e.val (P e.val) (hmin e.val) r
 ·have he := e.property.resolve_left h
  simpa only [he] using Qc4 D e.val (P e.val) (hmin e.val) r
theorem QjD (D : Qc.AdmissibleDrawing graph) (hnorm : Xp D)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : ∀ e, r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
  (j : Vertex) : Function.Injective (XE D.toContinuousDrawing P r j) := by
 intro e f heq
 by_contra hne
 have hef : e.val ≠ f.val := fun h => hne (Subtype.ext h)
 have hp := QdK D.toContinuousDrawing P hmin r hr hshort j e
 have hq := QdK D.toContinuousDrawing P hmin r hr hshort j f
 rw [← heq] at hq
 have hh : XE D.toContinuousDrawing P r j e ∈
   Qc.edgeInterior D.toContinuousDrawing e.val ∩ Qc.edgeInterior D.toContinuousDrawing f.val := ⟨hp,hq⟩
 rw [hnorm.eq_empty e.val f.val hef (QgP j e f)] at hh
 exact hh
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QjX [Fintype Edge] (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (ρ : ℝ) (hρ : 0 < ρ) :
  ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ e,
   r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)) := by
 let L : Edge → ℝ := fun e =>
  min (Qa ((P e).vertices 1-(P e).vertices 0))
   (Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
 have hL (e : Edge) : 0 < L e := by
  have hp := ZK D e (P e)
  have hlast := (P e).Qau (hmin e) ((P e).pieces-1) (by omega)
  rw [show (P e).pieces-1+1=(P e).pieces by omega] at hlast
  exact lt_min (ZG _ ((P e).Qau (hmin e) 0 hp))
   (ZG _ hlast)
 obtain ⟨r,hr,hrρ,hbound⟩ := Qjk ρ hρ L hL
 exact ⟨r,hr,hrρ,fun e => ⟨(hbound e).trans_le (min_le_left _ _),
  (hbound e).trans_le (min_le_right _ _)⟩⟩
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QjE [Fintype Edge] (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (ρ : ℝ) (hρ : 0 < ρ) :
  ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ e,
   4*r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   4*r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)) := by
 obtain ⟨s,hs,hsρ,hbound⟩ := QjX D P hmin ρ hρ
 refine ⟨s/2,by positivity,by linarith,?_⟩
 intro e
 obtain ⟨hfirst,hlast⟩ := hbound e
 constructor <;> nlinarith
end Qd
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qr.QlV {a b : Plane} {γ : Path a b}
  (P : Qr γ) : Qcx γ := by
 classical
 let f : Fin P.pieces → unitInterval × unitInterval := fun i => (P.knot i.castSucc,P.knot i.succ)
 refine ⟨Finset.univ.image f,?_,?_,?_⟩
 ·intro ab hab
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hab
  exact P.increasing (by change i.val < i.val+1; omega)
 ·intro t
  obtain ⟨i,hi,hj⟩ := P.Qno t
  exact ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi,hj⟩
 ·intro ab hab t
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hab
  exact P.affine i t
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
namespace Qj
variable {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
theorem Qdt (a b x z : Plane)
  (hx : x ∈ QJ a b) (hz : z ∈ QJ a b) :
  QG (b-a) (z-x)=0 := by
 obtain ⟨t,ht,rfl⟩ := hx
 obtain ⟨u,hu,rfl⟩ := hz
 dsimp [QG,Qk]
 ring
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qb
variable {m n : ℕ} {D : AdmissibleDrawing m n}
end Zarankiewicz.Qb
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.ContinuousDrawing
variable {m n : ℕ}
end Zarankiewicz.ContinuousDrawing
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
namespace Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Qj
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.WS
variable {m n : ℕ} {D D' : AdmissibleDrawing m n}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {r : C.QC}
end Zarankiewicz.WS
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
 (E : Qj C) (v : QV m n → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
 (E : Qj C) (v : QV m n → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
 (E : Qj C) (v : QV m n → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.ContinuousDrawing
variable {m n : ℕ}
end Zarankiewicz.ContinuousDrawing
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
 (E : Qj C) (v : QV m n → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
 (E : Qj C) (v : QV m n → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
 (E : Qj C) (v : QV m n → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 {p q : C.QC}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
 (E : Qj C) (v : QV m n → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qj
variable {m n : ℕ} {D : AdmissibleDrawing m n} {C : Qb D.toQg}
end Zarankiewicz.Qj
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QaQ (a b : Plane) (r : ℝ) (hr : 0 < r)
  (hshort : 4*r^2 < Qa (b-a)) :
  0 < r/Real.sqrt (Qa (b-a)) ∧ r/Real.sqrt (Qa (b-a)) < 1/2 := by
 have hL : 0 < Qa (b-a) := by nlinarith [sq_nonneg r]
 have hs := Real.sqrt_pos.mpr hL
 have hs2 := Real.sq_sqrt hL.le
 exact ⟨div_pos hr hs,(div_lt_iff₀ hs).mpr (by nlinarith)⟩
namespace Qe
variable {O : Set Plane} {a b : Plane}
def QcI (P : Qe O a b) (r : ℝ) : ℝ :=
 r/Real.sqrt (Qa (P.vertices 1-P.vertices 0))
def Qdb (P : Qe O a b) (r : ℝ) : ℝ :=
 r/Real.sqrt (Qa (P.vertices P.pieces-P.vertices (P.pieces-1)))
def QO (P : Qe O a b) (r : ℝ) (i : ℕ) : Plane :=
 if i=0 then P.Zu r else if i=P.pieces then P.ZF r else P.vertices i
theorem Qlw (P : Qe O a b) (r : ℝ) :
  P.Zu r=P.vertices 0+P.QcI r • (P.vertices 1-P.vertices 0) := rfl
theorem Qf2 (P : Qe O a b) (r : ℝ) :
  P.ZF r=P.vertices P.pieces-P.Qdb r • (P.vertices P.pieces-P.vertices (P.pieces-1)) := by
 unfold ZF Qc9 Qdb
 rw [Qb8 (P.vertices (P.pieces-1)) (P.vertices P.pieces)]
 apply Prod.ext <;> dsimp <;> ring
theorem QaA (P : Qe O a b) (r : ℝ) :
  P.QO r 0=P.Zu r := by simp [QO]
theorem QaN (P : Qe O a b) (hp : 0 < P.pieces) (r : ℝ) :
  P.QO r P.pieces=P.ZF r := by simp [QO,ne_of_gt hp]
theorem Wk (P : Qe O a b) (r : ℝ) (hr : 0 < r)
  (hfirst : r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1)))
  (i : ℕ) (hi : i < P.pieces) :
  segment ℝ (P.QO r i) (P.QO r (i+1)) ⊆
   segment ℝ (P.vertices i) (P.vertices (i+1)) := by
 apply (convex_segment (𝕜 := ℝ) _ _).segment_subset
 ·by_cases h0 : i=0
  ·subst i
   rw [QaA]
   exact Zi _ _ (W9 _ _ r hr hfirst)
  ·simp only [QO,if_neg h0,if_neg (show i ≠ P.pieces by omega)]
   exact left_mem_segment ℝ _ _
 ·by_cases hn : i+1=P.pieces
  ·rw [show P.QO r (i+1)=P.ZF r by rw [hn]; exact P.QaN (by omega) r]
   have hh : i=P.pieces-1 := by omega
   have hs : r^2 < Qa (P.vertices (P.pieces-1)-P.vertices P.pieces) := by
    rwa [Qb8]
   have hx := Qc3 _ _ _ (W9 _ _ r hr hs)
   have hseg := Zi _ _ hx
   simpa only [ZF,hh,show P.pieces-1+1=P.pieces by omega] using hseg
  ·simp only [QO,if_neg (show i+1 ≠ 0 by omega),if_neg hn]
   exact right_mem_segment ℝ _ _
end Qe
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O : Set Plane} {a b : Plane}
def QbJ (P : Qe O a b) (r : ℝ) (i : ℕ) : ℝ :=
 1-(if i=0 then P.QcI r else 0)-(if i+1=P.pieces then P.Qdb r else 0)
theorem QkE (P : Qe O a b) (r : ℝ) (i : ℕ) (hi : i < P.pieces) :
  P.QO r i=P.vertices i+(if i=0 then P.QcI r else 0) • QN P.vertices i := by
 by_cases h : i=0
 ·subst i
  rw [QaA,Qlw]
  rfl
 ·simp only [QO,if_neg h,if_neg (show i ≠ P.pieces by omega),zero_smul,add_zero]
theorem Qlx (P : Qe O a b) (r : ℝ) (i : ℕ) (_hi : i < P.pieces) :
  P.QO r (i+1)=P.vertices (i+1)-(if i+1=P.pieces then P.Qdb r else 0) •
   QN P.vertices i := by
 by_cases h : i+1=P.pieces
 ·have hh : i=P.pieces-1 := by omega
  rw [h,QaN P (by omega) r,Qf2,if_pos rfl]
  simp only [QN,hh,show P.pieces-1+1=P.pieces by omega]
 ·simp only [QO,if_neg (show i+1 ≠ 0 by omega),if_neg h,zero_smul,sub_zero]
theorem WT (P : Qe O a b) (r : ℝ) (i : ℕ) (hi : i < P.pieces) :
  QN (P.QO r) i=P.QbJ r i • QN P.vertices i := by
 change P.QO r (i+1)-P.QO r i=_
 rw [Qlx P r i hi,QkE P r i hi]
 apply Prod.ext <;> dsimp [QN,QbJ] <;> ring
theorem Qah (P : Qe O a b) (r : ℝ) (hr : 0 < r)
  (hfirst : 4*r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : 4*r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1))) (i : ℕ) :
  0 < P.QbJ r i := by
 have hs := QaQ (P.vertices 0) (P.vertices 1) r hr hfirst
 have he := QaQ (P.vertices (P.pieces-1)) (P.vertices P.pieces) r hr hlast
 change 0 < P.QcI r ∧ P.QcI r < 1/2 at hs
 change 0 < P.Qdb r ∧ P.Qdb r < 1/2 at he
 unfold QbJ
 split_ifs <;> linarith
theorem Qfm (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hfirst : 4*r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : 4*r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1)))
  (i : ℕ) (hi : i < P.pieces) : QN (P.QO r) i ≠ 0 := by
 rw [P.WT r i hi]
 exact smul_ne_zero (ne_of_gt (P.Qah r hr hfirst hlast i)) (P.Qau hmin i hi)
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qbu (a b c d : Plane) :
  Xg a b c d ↔ (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
 constructor
 ·rintro ⟨s,hs,t,ht,he⟩
  refine ⟨Qk a b s,?_,?_⟩
  ·rw [← Path.range_segment]
   exact ⟨⟨s,hs⟩,by simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk]⟩
  ·rw [← Path.range_segment]
   exact ⟨⟨t,ht⟩,by simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using he.symm⟩
 ·rintro ⟨x,hx,hy⟩
  rw [← Path.range_segment] at hx hy
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  refine ⟨s.val,s.property,t.val,t.property,?_⟩
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs.trans ht.symm
theorem QdE (a b c d : Plane)
  (h : Disjoint (segment ℝ a b) (segment ℝ c d)) : ¬ Xg a b c d := by
 intro hh
 obtain ⟨x,hx,hy⟩ := (Qbu a b c d).mp hh
 exact Set.disjoint_left.mp h hx hy
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qio (u v q : Plane) (ε : ℝ) (hε : ε ≠ 0)
  (hu : QG u q=ε) (hv : QG v q=ε)
  (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) : q-α • u-β • v ≠ 0 := by
 intro he
 have h₁ := congrArg (QG u) he
 have h₂ := congrArg (QG v) he
 simp only [QiV,Zy,Qgn,QkR,hu,hv,
  mul_zero,sub_zero] at h₁ h₂
 rw [Qce u v] at h₂
 have hprod : (α+β)*QG u v=0 := by nlinarith
 rcases mul_eq_zero.mp hprod with hz | hz
 ·have hα0 : α=0 := by linarith
  rw [hα0,zero_mul,sub_zero] at h₂
  exact hε h₂
 ·rw [hz,mul_zero,sub_zero] at h₁
  exact hε h₁
theorem QgU (a b c qb qc : Plane) (ε r : ℝ)
  (hε : ε ≠ 0) (hr : 0 < r)
  (hu : QG (b-a) qb=1) (hv : QG (c-b) qb=1)
  (hdir : (c+ε • qc)-(b+ε • qb)=r • (c-b))
  (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
  Qk a b s ≠ Qk (b+ε • qb) (c+ε • qc) t := by
 intro he
 rw [QhS a b s,Qa6,hdir,smul_smul] at he
 have hno := Qk2 (b-a) (c-b) (ε • qb) ε hε
  (by rw [Zy,hu,mul_one]) (by rw [Zy,hv,mul_one])
  (t*r) (1-s) (mul_nonneg ht.1 hr.le) (by linarith [hs.2])
 apply hno
 calc
  ε • qb+(t*r) • (c-b)+(1-s) • (b-a) =
    ((b+ε • qb)+(t*r) • (c-b))-(b-(1-s) • (b-a)) := by abel
  _ = 0 := sub_eq_zero.mpr he.symm
theorem QgV (a b c qa qb : Plane) (ε r : ℝ)
  (hε : ε ≠ 0) (hr : 0 < r)
  (hu : QG (b-a) qb=1) (hv : QG (c-b) qb=1)
  (hdir : (b+ε • qb)-(a+ε • qa)=r • (b-a))
  (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
  Qk b c s ≠ Qk (a+ε • qa) (b+ε • qb) t := by
 intro he
 rw [Qa6 b c s,QhS,hdir,smul_smul] at he
 have hno := Qio (b-a) (c-b) (ε • qb) ε hε
  (by rw [Zy,hu,mul_one]) (by rw [Zy,hv,mul_one])
  ((1-t)*r) s (mul_nonneg (by linarith [ht.2]) hr.le) hs.1
 apply hno
 calc
  ε • qb-((1-t)*r) • (b-a)-s • (c-b) =
    ((b+ε • qb)-((1-t)*r) • (b-a))-(b+s • (c-b)) := by abel
  _ = 0 := sub_eq_zero.mpr he.symm
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
theorem Qf8 (c d qc qd : Plane) :
  Filter.Tendsto (fun t : ℝ => (c+t • qc,d+t • qd)) (𝓝 0) (𝓝 (c,d)) := by
 have hh : Continuous (fun t : ℝ => (c+t • qc,d+t • qd)) := by fun_prop
 simpa [ContinuousAt] using hh.continuousAt (x := 0)
theorem QhY (a b c d qc qd : Plane)
  (h : Q8 a b c d) :
  ∀ᶠ t : ℝ in 𝓝 0,
   Q8 a b (c+t • qc) (d+t • qd) ∧
   Qt a b (c+t • qc) (d+t • qd)=Qt a b c d := by
 have hs := QaC a b c d h
 have he := (Qf8 c d qc qd).eventually
  ((QdS c d a b hs).and (Qer c d a b hs))
 filter_upwards [he] with t ht
 refine ⟨QaC _ _ _ _ ht.1,?_⟩
 have hsign := ht.2
 rw [WB a b _ _,WB a b c d] at hsign
 exact neg_injective hsign
theorem QcN (a b c d : Plane) : Xg a b c d ↔ Xg c d a b := by
 constructor <;> rintro ⟨t,ht,u,hu,he⟩ <;> exact ⟨u,hu,t,ht,he.symm⟩
theorem Qgv (a b c d qc qd : Plane)
  (h : ¬ Xg a b c d) :
  ∀ᶠ t : ℝ in 𝓝 0, ¬ Xg a b (c+t • qc) (d+t • qd) := by
 have hn : (c,d) ∈ {ab : Plane × Plane | Xg ab.1 ab.2 a b}ᶜ := by
  intro hx
  exact h ((QcN c d a b).mp hx)
 have he := (Qf8 c d qc qd).eventually
  ((QbT a b).isOpen_compl.mem_nhds hn)
 filter_upwards [he] with t ht
 intro hx
 exact ht ((QcN a b _ _).mp hx)
theorem QgE {ι : Type*} [Fintype ι]
  (a b c d qc qd : ι → Plane) (h : ∀ i, Q8 (a i) (b i) (c i) (d i)) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ i,
   Q8 (a i) (b i) (c i+t • qc i) (d i+t • qd i) ∧
   Qt (a i) (b i) (c i+t • qc i) (d i+t • qd i)=
    Qt (a i) (b i) (c i) (d i) := by
 exact Qg9 _ (fun i => QhY _ _ _ _ _ _ (h i))
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology Classical
theorem Qgw (v : ℕ → Plane) (n : ℕ)
  (hv : ∀ i, i < n → QN v i ≠ 0)
  (hb : ∀ i, 0 < i → i < n → QG (QN v (i-1)) (QN v i) ≠ 0)
  (hfar : ∀ i j : Fin n, i.val+1 < j.val ∨ j.val+1 < i.val →
   ¬ Xg (v i.val) (v (i.val+1)) (v j.val) (v (j.val+1))) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ i j : Fin n,
   ¬ Xg (v i.val) (v (i.val+1))
    (Xj v n t j.val) (Xj v n t (j.val+1)) := by
 have hevent (ij : Fin n × Fin n) : ∀ᶠ t : ℝ in 𝓝 0,
   (ij.1.val+1 < ij.2.val ∨ ij.2.val+1 < ij.1.val) →
   ¬ Xg (v ij.1.val) (v (ij.1.val+1))
    (Xj v n t ij.2.val) (Xj v n t (ij.2.val+1)) := by
  by_cases hh : ij.1.val+1 < ij.2.val ∨ ij.2.val+1 < ij.1.val
  ·exact (Qgv _ _ _ _ _ _ (hfar ij.1 ij.2 hh)).mono (fun _ h _ => h)
  ·exact Filter.Eventually.of_forall (fun _ h => False.elim (hh h))
 obtain ⟨δ₀,hδ₀,hstable⟩ := Qg9 _ hevent
 obtain ⟨δ₁,hδ₁,hforward⟩ := Qdw v n hv hb
 refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
 intro t ht hsmall i j
 have hdir := hforward t (hsmall.trans_le (min_le_right _ _))
 by_cases hij : i=j
 ·subst j
  rintro ⟨s,hs,r,hr,he⟩
  exact QhW v n hv hb i.val i.isLt t ht s r he
 ·by_cases hnext : j.val=i.val+1
  ·obtain ⟨r,hr,heq⟩ := hdir j
   have hu := (W3 v n hv hb i.val i.isLt).2
   have hv' := (W3 v n hv hb j.val j.isLt).1
   rw [hnext] at hv'
   have hd : (v (i.val+1+1)+t • Wg v n (i.val+1+1))-
     (v (i.val+1)+t • Wg v n (i.val+1))=r • (v (i.val+1+1)-v (i.val+1)) := by
    simpa only [Xj,QN,hnext] using heq
   rintro ⟨s,hs,u,hu',he⟩
   apply QgU (v i.val) (v (i.val+1)) (v (i.val+1+1))
    (Wg v n (i.val+1)) (Wg v n (i.val+1+1)) t r ht hr hu hv' hd s u hs hu'
   simpa only [Xj,hnext] using he
  ·by_cases hprev : i.val=j.val+1
   ·obtain ⟨r,hr,heq⟩ := hdir j
    have hu := (W3 v n hv hb j.val j.isLt).2
    have hv' := (W3 v n hv hb i.val i.isLt).1
    rw [hprev] at hv'
    rintro ⟨s,hs,u,hu',he⟩
    apply QgV (v j.val) (v (j.val+1)) (v (j.val+1+1))
     (Wg v n j.val) (Wg v n (j.val+1)) t r ht hr hu hv' heq s u hs hu'
    simpa only [Xj,hprev] using he
   ·have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    exact hstable t (hsmall.trans_le (min_le_left _ _)) (i,j) (by change i.val+1 < j.val ∨ j.val+1 < i.val; omega)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O : Set Plane} {a b : Plane}
theorem Qhb (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hfirst : 4*r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : 4*r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1)))
  (i : ℕ) (hi : 0 < i) (hi' : i < P.pieces) :
  QG (QN (P.QO r) (i-1)) (QN (P.QO r) i) ≠ 0 := by
 rw [P.WT r (i-1) (by omega),P.WT r i hi',QdQ,Zy]
 apply mul_ne_zero (ne_of_gt (P.Qah r hr hfirst hlast (i-1)))
 apply mul_ne_zero (ne_of_gt (P.Qah r hr hfirst hlast i))
 have h := P.Qcy hmin (i-1) (by omega)
 simpa only [QN,show i-1+1=i by omega,show i-1+2=i+1 by omega] using h
theorem QjF (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hfirst : 4*r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : 4*r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1))) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ i j : Fin P.pieces,
   ¬ Xg (P.QO r i.val) (P.QO r (i.val+1))
    (Xj (P.QO r) P.pieces t j.val)
    (Xj (P.QO r) P.pieces t (j.val+1)) := by
 apply Qgw (P.QO r) P.pieces
  (P.Qfm hmin r hr hfirst hlast)
  (P.Qhb hmin r hr hfirst hlast)
 intro i j hij
 have hdis : Disjoint (segment ℝ (P.vertices i.val) (P.vertices (i.val+1)))
   (segment ℝ (P.vertices j.val) (P.vertices (j.val+1))) := by
  rcases hij with h | h
  ·exact P.QbE hmin i.val j.val h j.isLt
  ·exact (P.QbE hmin j.val i.val h i.isLt).symm
 have hfst : r^2 < Qa (P.vertices 1-P.vertices 0) := by nlinarith [sq_nonneg r]
 have hlst : r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1)) := by nlinarith [sq_nonneg r]
 exact QdE _ _ _ _ (hdis.mono
  (P.Wk r hr hfst hlst i.val i.isLt)
  (P.Wk r hr hfst hlst j.val j.isLt))
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O : Set Plane} {a b : Plane}
def truncated (P : Qe O a b) (hp : 0 < P.pieces) (r : ℝ) (hr : 0 < r)
  (hfirst : r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1))) :
  Qe O (P.Zu r) (P.ZF r) where
 pieces := P.pieces
 vertices := P.QO r
 first := P.QaA r
 last := P.QaN hp r
 QaR := P.inside 0 hp (Zi _ _ (W9 _ _ r hr hfirst))
 inside := fun i hi => (P.Wk r hr hfirst hlast i hi).trans (P.inside i hi)
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qev (o p q v : Plane) (r α β : ℝ)
  (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
  (hp : p-o=α • v) (hq : q-p=β • v) (hc : Qa (p-o)=r^2) :
  segment ℝ p q ⊆ insert p {x | r^2 < Qa (x-o)} := by
 have he : q=p+(β/α) • (p-o) := by
  rw [hp,smul_smul,div_mul_cancel₀ _ (ne_of_gt hα)]
  rw [← hq]
  abel
 rw [he]
 exact QlR o p r (β/α) hc hr (div_pos hβ hα)
namespace Qe
variable {O : Set Plane} {a b : Plane}
theorem Qki (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces) (hp : 0 < P.pieces)
  (r : ℝ) (hr : 0 < r)
  (hfirst : 4*r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : 4*r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1))) :
  segment ℝ (P.QO r 0) (P.QO r 1) ⊆
   insert (P.Zu r) {x | r^2 < Qa (x-P.vertices 0)} := by
 have hα := (QaQ (P.vertices 0) (P.vertices 1) r hr hfirst).1
 have hβ := P.Qah r hr hfirst hlast 0
 rw [P.QaA]
 apply Qev (P.vertices 0) (P.Zu r) (P.QO r 1)
  (QN P.vertices 0) r (P.QcI r) (P.QbJ r 0) hr hα hβ
 ·exact Qc1 (P.vertices 0) (P.vertices 1) r
 ·simpa only [QN,P.QaA] using P.WT r 0 hp
 ·exact QdI (P.vertices 0) (P.vertices 1)
   (P.QaS hmin 0 1 (by omega) hp) r
theorem QkF (P : Qe O a b)
  (hmin : ∀ Q : Qe O a b, P.pieces ≤ Q.pieces) (hp : 0 < P.pieces)
  (r : ℝ) (hr : 0 < r)
  (hfirst : 4*r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : 4*r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1))) :
  segment ℝ (P.QO r (P.pieces-1)) (P.QO r P.pieces) ⊆
   insert (P.ZF r) {x | r^2 < Qa (x-P.vertices P.pieces)} := by
 have hi : P.pieces-1 < P.pieces := by omega
 have hα := (QaQ (P.vertices (P.pieces-1)) (P.vertices P.pieces) r hr hlast).1
 have hβ := P.Qah r hr hfirst hlast (P.pieces-1)
 rw [P.QaN hp,segment_symm]
 apply Qev (P.vertices P.pieces) (P.ZF r)
  (P.QO r (P.pieces-1)) (-(QN P.vertices (P.pieces-1)))
  r (P.Qdb r) (P.QbJ r (P.pieces-1)) hr hα hβ
 ·rw [P.Qf2]
  simp only [QN,show P.pieces-1+1=P.pieces by omega,smul_neg]
  abel
 ·have h := P.WT r (P.pieces-1) hi
  simp only [QN,show P.pieces-1+1=P.pieces by omega,P.QaN hp] at h ⊢
  rw [smul_neg,← h]
  abel
 ·have hn := Ne.symm (P.QaS hmin (P.pieces-1) P.pieces hi (by omega))
  exact QdI (P.vertices P.pieces) (P.vertices (P.pieces-1)) hn r
end Qe
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qhc (o p : Plane) (r : ℝ) (hp : Qa (p-o)=r^2) :
  segment ℝ o p ⊆ QZ o r := by
 intro x hx
 rw [← Path.range_segment] at hx
 obtain ⟨t,ht⟩ := hx
 have he : Qa (Qk o p t.val-o)=t.val^2*Qa (p-o) := by
  dsimp [Qk,Qa]
  ring
 have ht2 : t.val^2 ≤ 1 := by nlinarith [t.property.1,t.property.2]
 have hh := mul_le_mul_of_nonneg_right ht2 (sq_nonneg r)
 change Qa (x-o) ≤ r^2
 have ht' : Qk o p t.val=x := by
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
 rw [← ht',he,hp]
 simpa only [one_mul] using hh
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QaO (a b x : Plane) (S : Set Plane)
  (hx : x ∈ S) (ha : a ∉ S) (hb : b ∉ S) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
  (he : Qk a b t=x) : t ∈ Set.Ioo (0 : ℝ) 1 := by
 have ht0 : t ≠ 0 := by
  intro h
  rw [h,Qbl] at he
  exact ha (he.symm ▸ hx)
 have ht1 : t ≠ 1 := by
  intro h
  rw [h,Qcd] at he
  exact hb (he.symm ▸ hx)
 exact ⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 ht1⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
structure Qn (D : ContinuousDrawing m n) where
 chain : ∀ e : Xb m n, Qe (Set.range (D.edge e))
  (D.vertex (.inl e.1)) (D.vertex (.inr e.2))
 minimal : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
  (D.vertex (.inl e.1)) (D.vertex (.inr e.2)), (chain e).pieces ≤ Q.pieces
 radius : ℝ
 radius_pos : 0 < radius
 short : ∀ e, 4*radius^2 < Qa ((chain e).vertices 1-(chain e).vertices 0) ∧
  4*radius^2 < Qa ((chain e).vertices (chain e).pieces-(chain e).vertices ((chain e).pieces-1))
 ZV : ∀ j k, j ≠ k →
  Disjoint (QZ (D.vertex j) radius) (QZ (D.vertex k) radius)
 Qbr : ∀ j e (i : Fin (chain e).pieces),
  ¬ ((j=Sum.inl e.1 ∧ i.val=0) ∨ (j=Sum.inr e.2 ∧ i.val+1=(chain e).pieces)) →
  Disjoint (QZ (D.vertex j) radius)
   (segment ℝ ((chain e).vertices i.val) ((chain e).vertices (i.val+1)))
namespace Qn
variable {D : ContinuousDrawing m n} (V : Qn D)
end Qn
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qn
variable {m n : ℕ}
end Zarankiewicz.Qn
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qbn.Qmu (D : Qc.ContinuousDrawing graph)
  (e : Edge) (x : Plane) (hx : x ∈ Qc.edgeInterior D e)
  (h : Qbn D e x) :
  ∃ d : Plane, d ≠ 0 ∧ ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
   ∀ z ∈ U, z ∈ Set.range (D.edge e) → QG d (z-x)=0 := by
 obtain ⟨a,b,hab,hxab,U,hU,hxU,htrace⟩ := h.exists_line
 let V : Set Plane := Set.range D.vertex
 have hV : IsClosed V := (Set.finite_range D.vertex).isClosed
 have hxV : x ∉ V := by
  rintro ⟨j,hj⟩
  exact Qax D e x hx j hj.symm
 refine ⟨b-a,sub_ne_zero.mpr (Ne.symm hab),U ∩ Vᶜ,hU.inter hV.isOpen_compl,⟨hxU,hxV⟩,?_⟩
 intro z hz hze
 have hzi : z ∈ Qc.edgeInterior D e := WK D e z hze (by
  intro j hj
  exact hz.2 ⟨j,hj.symm⟩)
 exact Qdt a b x z hxab ((htrace z hz.1).mp hzi)
theorem QhE (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) (hx : P.vertices (i+1) ∈ Qc.edgeInterior D e) :
  ¬ Qbn D e (P.vertices (i+1)) := by
 intro h
 obtain ⟨d,hd,U,hU,hxU,hh⟩ := Qbn.Qmu D e _ hx h
 apply P.Qcy hmin i hi
 apply Qjm _ _ _ d hd U hU hxU
 intro z hz hseg
 apply hh z hz
 rcases hseg with hseg | hseg
 ·exact P.inside i (by omega) hseg
 ·exact P.inside (i+1) (by omega) hseg
theorem QjY (D : Qc.AdmissibleDrawing graph)
  (hstraight : Xr D) (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i+2 ≤ P.pieces) : P.vertices (i+1) ∉ Qc.crossingPoints D.toContinuousDrawing := by
 rintro ⟨f,g,hfg,hf,hg⟩
 have hx : P.vertices (i+1) ∈ Qc.edgeInterior D.toContinuousDrawing e :=
  WK D.toContinuousDrawing e _ (P.vertex_mem (i+1) (by omega))
   (Qax D.toContinuousDrawing f _ hf)
 apply QhE D.toContinuousDrawing e P hmin i hi hx
 by_cases hef : e=f
 ·subst f
  exact (hstraight.Qha e g hfg _ hx hg).1
 ·exact (hstraight.Qha e f hef _ hx hf).1
theorem Qbw (D : Qc.AdmissibleDrawing graph)
  (hstraight : Xr D) (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i ≤ P.pieces) : P.vertices i ∉ Qc.crossingPoints D.toContinuousDrawing := by
 by_cases h0 : i=0
 ·subst i
  rw [P.first]
  rintro ⟨f,g,hfg,hf,hg⟩
  exact Qax D.toContinuousDrawing f _ hf ((graph.src e)) rfl
 by_cases hn : i=P.pieces
 ·subst i
  rw [P.last]
  rintro ⟨f,g,hfg,hf,hg⟩
  exact Qax D.toContinuousDrawing f _ hf ((graph.dst e)) rfl
 have h := QjY D hstraight e P hmin (i-1) (by omega)
 simpa only [show i-1+1=i by omega] using h
theorem Qde (D : Qc.AdmissibleDrawing graph)
  (hstraight : Xr D) (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ Q : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ Q.pieces)
  (i : ℕ) (hi : i < P.pieces) (x : Plane) (hx : x ∈ Qc.crossingPoints D.toContinuousDrawing)
  (hseg : x ∈ segment ℝ (P.vertices i) (P.vertices (i+1))) :
  x ∈ QJ (P.vertices i) (P.vertices (i+1)) := by
 rw [← Path.range_segment] at hseg
 obtain ⟨t,ht⟩ := hseg
 have ht0 : t ≠ 0 := by
  intro h
  subst t
  simp only [Path.source] at ht
  exact Qbw D hstraight e P hmin i (by omega) (ht.symm ▸ hx)
 have ht1 : t ≠ 1 := by
  intro h
  subst t
  simp only [Path.target] at ht
  exact Qbw D hstraight e P hmin (i+1) (by omega) (ht.symm ▸ hx)
 refine ⟨t.val,⟨?_,?_⟩,?_⟩
 ·exact lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm))
 ·exact lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))
 ·simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qhd (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : ∀ e, 4*r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   4*r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
  (hclear : ∀ j e (i : Fin (P e).pieces),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
   Disjoint (QZ (D.vertex j) r) (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1))))
  (j : Vertex) (e : Edge) (i : Fin (P e).pieces) (x : Plane)
  (hx : x ∈ segment ℝ ((P e).QO r i.val) ((P e).QO r (i.val+1))) :
  (j=(graph.src e) ∧ x=(P e).Zu r) ∨
   (j=(graph.dst e) ∧ x=(P e).ZF r) ∨ r^2 < Qa (x-D.vertex j) := by
 have hp := ZK D e (P e)
 by_cases hfirst : j=(graph.src e) ∧ i.val=0
 ·have hh := (P e).Qki (hmin e) hp r hr (hshort e).1 (hshort e).2
   (by simpa only [hfirst.2] using hx)
  rcases Set.mem_insert_iff.mp hh with he | he
  ·exact Or.inl ⟨hfirst.1,he⟩
  ·right; right
   simpa only [Set.mem_ofPred_eq,(P e).first,hfirst.1] using he
 by_cases hlast : j=(graph.dst e) ∧ i.val+1=(P e).pieces
 ·have hi : i.val=(P e).pieces-1 := by omega
  have hh := (P e).QkF (hmin e) hp r hr (hshort e).1 (hshort e).2
   (by simpa only [hi,show (P e).pieces-1+1=(P e).pieces by omega] using hx)
  rcases Set.mem_insert_iff.mp hh with he | he
  ·exact Or.inr (Or.inl ⟨hlast.1,he⟩)
  ·right; right
   simpa only [Set.mem_ofPred_eq,(P e).last,hlast.1] using he
 ·right; right
  have hs : r^2 < Qa ((P e).vertices 1-(P e).vertices 0) := by nlinarith [(hshort e).1,sq_nonneg r]
  have ht : r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)) := by
   nlinarith [(hshort e).2,sq_nonneg r]
  have hxi := (P e).Wk r hr hs ht i.val i.isLt hx
  by_contra h
  exact Set.disjoint_left.mp (hclear j e i (fun h => h.elim hfirst hlast)) (le_of_not_gt h) hxi
theorem Qd0 (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : ∀ e, 4*r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   4*r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
  (hclear : ∀ j e (i : Fin (P e).pieces),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
   Disjoint (QZ (D.vertex j) r) (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1))))
  (j : Vertex) (e : Edge) (x : Plane)
  (hx : x ∈ Set.range (Zt ((P e).QO r) (P e).pieces)) :
  (j=(graph.src e) ∧ x=(P e).Zu r) ∨
   (j=(graph.dst e) ∧ x=(P e).ZF r) ∨ r^2 < Qa (x-D.vertex j) := by
 obtain ⟨i,hi,hxi⟩ := QaY ((P e).QO r) (P e).pieces
  (ZK D e (P e)) x hx
 exact Qhd D P hmin r hr hshort hclear j e ⟨i,hi⟩ x hxi
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Xw.Qmk (D : Qc.AdmissibleDrawing graph)
  (h : Xw D) (e f : Edge) (hef : e ≠ f)
  (x : Plane) (hxe : x ∈ Qc.edgeInterior D.toContinuousDrawing e)
  (hxf : x ∈ Qc.edgeInterior D.toContinuousDrawing f) :
  ∃ d k : Plane, QG d k ≠ 0 ∧ ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
   (∀ z ∈ U, z ∈ Set.range (D.edge e) → QG d (z-x)=0) ∧
   (∀ z ∈ U, z ∈ Set.range (D.edge f) → QG k (z-x)=0) := by
 obtain ⟨a,b,c,d,hdet,hxab,hxcd,U,hU,hxU,htraceE,htraceF⟩ := h.Qha e f hef x hxe hxf
 let V : Set Plane := Set.range D.vertex
 have hV : IsClosed V := (Set.finite_range D.vertex).isClosed
 have hxV : x ∉ V := by
  rintro ⟨j,hj⟩
  exact Qax D.toContinuousDrawing e x hxe j hj.symm
 refine ⟨b-a,d-c,hdet,U ∩ Vᶜ,hU.inter hV.isOpen_compl,⟨hxU,hxV⟩,?_,?_⟩
 ·intro z hz hze
  have hzi := WK D.toContinuousDrawing e z hze (by
   intro j hj
   exact hz.2 ⟨j,hj.symm⟩)
  exact Qdt a b x z hxab ((htraceE z hz.1).mp hzi)
 ·intro z hz hzf
  have hzi := WK D.toContinuousDrawing f z hzf (by
   intro j hj
   exact hz.2 ⟨j,hj.symm⟩)
  exact Qdt c d x z hxcd ((htraceF z hz.1).mp hzi)
theorem QiJ (D : Qc.AdmissibleDrawing graph)
  (hstraight : Xr D) (htrans : Xw D)
  (e f : Edge) (hef : e ≠ f)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (Q : Qe (Set.range (D.edge f)) (D.vertex ((graph.src f))) (D.vertex ((graph.dst f))))
  (hP : ∀ R : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e)))
   (D.vertex ((graph.dst e))), P.pieces ≤ R.pieces)
  (hQ : ∀ R : Qe (Set.range (D.edge f)) (D.vertex ((graph.src f)))
   (D.vertex ((graph.dst f))), Q.pieces ≤ R.pieces)
  (i j : ℕ) (hi : i < P.pieces) (hj : j < Q.pieces) (x : Plane)
  (hxe : x ∈ Qc.edgeInterior D.toContinuousDrawing e) (hxf : x ∈ Qc.edgeInterior D.toContinuousDrawing f)
  (hxp : x ∈ segment ℝ (P.vertices i) (P.vertices (i+1)))
  (hxq : x ∈ segment ℝ (Q.vertices j) (Q.vertices (j+1))) :
  QG (P.vertices (i+1)-P.vertices i) (Q.vertices (j+1)-Q.vertices j) ≠ 0 := by
 have hx : x ∈ Qc.crossingPoints D.toContinuousDrawing := ⟨e,f,hef,hxe,hxf⟩
 have hpo := Qde D hstraight e P hP i hi x hx hxp
 have hqo := Qde D hstraight f Q hQ j hj x hx hxq
 obtain ⟨d,k,hdk,U,hU,hxU,hlineP,hlineQ⟩ :=
  Xw.Qmk D htrans e f hef x hxe hxf
 have hd := Qcc _ _ x d hpo U hU hxU
  (fun z hz hs => hlineP z hz (P.inside i hi hs))
 have hk := Qcc _ _ x k hqo U hU hxU
  (fun z hz hs => hlineQ z hz (Q.inside j hj hs))
 exact QhC d k _ _ hdk
  (P.Qau hP i hi) (Q.Qau hQ j hj) hd hk
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QhF (D : Qc.ContinuousDrawing graph)
  (e : Edge)
  (P : Qe (Set.range (D.edge e)) (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (r : ℝ) (hr : 0 < r)
  (hfirst : r^2 < Qa (P.vertices 1-P.vertices 0))
  (hlast : r^2 < Qa (P.vertices P.pieces-P.vertices (P.pieces-1))) :
  Set.range (D.edge e)=
   segment ℝ (D.vertex ((graph.src e))) (P.Zu r) ∪
    Set.range (Zt (P.QO r) P.pieces) ∪
    segment ℝ (P.ZF r) (D.vertex ((graph.dst e))) := by
 have hp := ZK D e P
 have hs : segment ℝ (D.vertex ((graph.src e))) (P.Zu r) ⊆ Set.range (D.edge e) := by
  have hx := Zi _ _ (W9 (P.vertices 0) (P.vertices 1) r hr hfirst)
  have hh := ((convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) hx).trans (P.inside 0 hp)
  simpa only [Qe.Zu,P.first] using hh
 have ht : segment ℝ (P.ZF r) (D.vertex ((graph.dst e))) ⊆ Set.range (D.edge e) := by
  have hlen : r^2 < Qa (P.vertices (P.pieces-1)-P.vertices P.pieces) := by
   rwa [Qb8]
  have hx := Zi _ _
   (Qc3 _ _ _ (W9 _ _ r hr hlen))
  have hinside := P.inside (P.pieces-1) (by omega)
  rw [show P.pieces-1+1=P.pieces by omega] at hinside
  have hh := ((convex_segment (𝕜 := ℝ) _ _).segment_subset hx (right_mem_segment ℝ _ _)).trans hinside
  simpa only [Qe.ZF,P.last] using hh
 let T := P.truncated hp r hr hfirst hlast
 let G := ((Path.segment (D.vertex ((graph.src e))) (P.Zu r)).trans T.path).trans
  (Path.segment (P.ZF r) (D.vertex ((graph.dst e))))
 have hG : Set.range G ⊆ Set.range (D.edge e) := by
  dsimp [G]
  rw [Path.trans_range,Path.trans_range,Path.range_segment,Path.range_segment]
  exact Set.union_subset (Set.union_subset hs T.Qdx) ht
 have he := Qeh (D.edge e) G (D.edge_injective e) hG
 calc
  Set.range (D.edge e) = Set.range G := he.symm
  _ = _ := by
   dsimp [G]
   rw [Path.trans_range,Path.trans_range,Path.range_segment,Path.range_segment]
   rfl
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qbg (D : Qc.AdmissibleDrawing graph) (hnorm : Xp D)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (r : ℝ)
  (hclear : ∀ j e (i : Fin (P e).pieces),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
   Disjoint (QZ (D.vertex j) r) (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1))))
  (j : Vertex) :
  Disjoint (QZ (D.vertex j) r) (Qc.crossingPoints D.toContinuousDrawing) := by
 apply Set.disjoint_left.mpr
 rintro x hxd ⟨e,f,hef,hxe,hxf⟩
 have hincident (g : Edge) (hxg : x ∈ Qc.edgeInterior D.toContinuousDrawing g) :
   j=(graph.src g) ∨ j=(graph.dst g) := by
  have hx := Qf4 D.toContinuousDrawing g hxg
  rw [← Qda D.toContinuousDrawing g (P g)] at hx
  obtain ⟨i,hi,hxi⟩ := QaY (P g).vertices (P g).pieces
   (ZK D.toContinuousDrawing g (P g)) x hx
  by_contra h
  have hbad : ¬ ((j=(graph.src g) ∧ i=0) ∨ (j=(graph.dst g) ∧ i+1=(P g).pieces)) :=
   fun hh => h (hh.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1))
  exact Set.disjoint_left.mp (hclear j g ⟨i,hi⟩ hbad) hxd hxi
 have hadj := QgP j ⟨e,hincident e hxe⟩ ⟨f,hincident f hxf⟩
 have hh : x ∈ Qc.edgeInterior D.toContinuousDrawing e ∩ Qc.edgeInterior D.toContinuousDrawing f := ⟨hxe,hxf⟩
 rw [hnorm.eq_empty e f hef hadj] at hh
 exact hh
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qjn (D : Qc.AdmissibleDrawing graph) (hnorm : Xp D)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : ∀ e, r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
  (hclear : ∀ j e (i : Fin (P e).pieces),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
   Disjoint (QZ (D.vertex j) r) (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1))))
  (e : Edge) (x : Plane) (hx : x ∈ Qc.crossingPoints D.toContinuousDrawing)
  (hxe : x ∈ Qc.edgeInterior D.toContinuousDrawing e) :
  x ∈ Set.range (Zt ((P e).QO r) (P e).pieces) := by
 have hh := Qf4 D.toContinuousDrawing e hxe
 rw [QhF D.toContinuousDrawing e (P e) r hr (hshort e).1 (hshort e).2] at hh
 rcases hh with (hs | hm) | ht
 ·have hmem := Qhc (D.vertex ((graph.src e))) ((P e).Zu r) r
   (QcF D.toContinuousDrawing e (P e) (hmin e) r) hs
  exact False.elim (Set.disjoint_left.mp (Qbg D hnorm P r hclear ((graph.src e))) hmem hx)
 ·exact hm
 ·have ht' : x ∈ segment ℝ (D.vertex ((graph.dst e))) ((P e).ZF r) := by
   simpa only [segment_symm ℝ ((P e).ZF r) (D.vertex ((graph.dst e)))] using ht
  have hmem := Qhc (D.vertex ((graph.dst e))) ((P e).ZF r) r
   (Qc4 D.toContinuousDrawing e (P e) (hmin e) r) ht'
  exact False.elim (Set.disjoint_left.mp (Qbg D hnorm P r hclear ((graph.dst e))) hmem hx)
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QbK (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : ∀ e, 4*r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   4*r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
  (hclear : ∀ j e (i : Fin (P e).pieces),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
   Disjoint (QZ (D.vertex j) r) (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1))))
  (e : Edge) :
  Set.range (Zt ((P e).QO r) (P e).pieces) ⊆ Qc.edgeInterior D e := by
 intro x hx
 have hs : r^2 < Qa ((P e).vertices 1-(P e).vertices 0) := by nlinarith [(hshort e).1,sq_nonneg r]
 have ht : r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)) := by
  nlinarith [(hshort e).2,sq_nonneg r]
 apply WK D e x
 ·exact ((P e).truncated (ZK D e (P e)) r hr hs ht).Qdx hx
 ·intro j he
  rcases Qd0 D P hmin r hr hshort hclear j e x hx with ⟨hj,hp⟩ | ⟨hj,hp⟩ | hout
  ·have hpi := QdZ D e (P e) (hmin e) r hr hs
   exact Qax D e _ hpi j (hp.symm.trans he)
  ·have hpi := Qeu D e (P e) (hmin e) r hr ht
   exact Qax D e _ hpi j (hp.symm.trans he)
  ·rw [he,sub_self] at hout
   have hz : Qa (0 : Plane)=0 := by simp [Qa]
   rw [hz] at hout
   exact (sq_nonneg r).not_gt hout
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qed (D : Qc.AdmissibleDrawing graph)
  (hnorm : Xp D) (hstraight : Xr D)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ)
  (hclear : ∀ j e (i : Fin (P e).pieces),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
   Disjoint (QZ (D.vertex j) r) (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1))))
  (e : Edge) (i : ℕ) (hi : i ≤ (P e).pieces) :
  (P e).QO r i ∉ Qc.crossingPoints D.toContinuousDrawing := by
 by_cases h0 : i=0
 ·subst i
  rw [(P e).QaA]
  intro hx
  have hc := (QcF D.toContinuousDrawing e (P e) (hmin e) r).le
  exact Set.disjoint_left.mp (Qbg D hnorm P r hclear ((graph.src e))) hc hx
 by_cases hn : i=(P e).pieces
 ·subst i
  rw [(P e).QaN (ZK D.toContinuousDrawing e (P e))]
  intro hx
  have hc := (Qc4 D.toContinuousDrawing e (P e) (hmin e) r).le
  exact Set.disjoint_left.mp (Qbg D hnorm P r hclear ((graph.dst e))) hc hx
 ·simp only [Qe.QO,if_neg h0,if_neg hn]
  exact Qbw D hstraight e (P e) (hmin e) i hi
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qhe (D : Qc.AdmissibleDrawing graph)
  (hnorm : Xp D) (hstraight : Xr D)
  (htrans : Xw D)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (hmin : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (P e).pieces ≤ Q.pieces)
  (r : ℝ) (hr : 0 < r)
  (hshort : ∀ e, 4*r^2 < Qa ((P e).vertices 1-(P e).vertices 0) ∧
   4*r^2 < Qa ((P e).vertices (P e).pieces-(P e).vertices ((P e).pieces-1)))
  (hclear : ∀ j e (i : Fin (P e).pieces),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(P e).pieces)) →
   Disjoint (QZ (D.vertex j) r) (segment ℝ ((P e).vertices i.val) ((P e).vertices (i.val+1))))
  (e f : Edge) (hef : e ≠ f) (i : Fin (P e).pieces) (j : Fin (P f).pieces) :
  Q8 ((P e).QO r i.val) ((P e).QO r (i.val+1))
   ((P f).QO r j.val) ((P f).QO r (j.val+1)) := by
 intro s hs t ht he
 let x := Qk ((P e).QO r i.val) ((P e).QO r (i.val+1)) s
 have hxe : x ∈ segment ℝ ((P e).QO r i.val) ((P e).QO r (i.val+1)) := by
  rw [← Path.range_segment]
  exact ⟨⟨s,hs⟩,by simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk,x]⟩
 have hxf : x ∈ segment ℝ ((P f).QO r j.val) ((P f).QO r (j.val+1)) := by
  rw [← Path.range_segment]
  refine ⟨⟨t,ht⟩,?_⟩
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,x,Qk] using he.symm
 have hie := QbK D.toContinuousDrawing P hmin r hr hshort hclear e
  (QaP _ _ i.val i.isLt hxe)
 have hif := QbK D.toContinuousDrawing P hmin r hr hshort hclear f
  (QaP _ _ j.val j.isLt hxf)
 have hcross : x ∈ Qc.crossingPoints D.toContinuousDrawing := ⟨e,f,hef,hie,hif⟩
 have hcorner := Qed D hnorm hstraight P hmin r hclear
 have hsi := QaO _ _ x _ hcross
  (hcorner e i.val (by omega)) (hcorner e (i.val+1) (by omega)) s hs rfl
 have hti := QaO _ _ x _ hcross
  (hcorner f j.val (by omega)) (hcorner f (j.val+1) (by omega)) t ht he.symm
 refine ⟨?_,hsi,hti⟩
 have hweak (g : Edge) :
   r^2 < Qa ((P g).vertices 1-(P g).vertices 0) ∧
   r^2 < Qa ((P g).vertices (P g).pieces-(P g).vertices ((P g).pieces-1)) := by
  constructor <;> nlinarith [(hshort g).1,(hshort g).2,sq_nonneg r]
 have hde := QiJ D hstraight htrans e f hef (P e) (P f) (hmin e) (hmin f)
  i.val j.val i.isLt j.isLt x hie hif
  ((P e).Wk r hr (hweak e).1 (hweak e).2 i.val i.isLt hxe)
  ((P f).Wk r hr (hweak f).1 (hweak f).2 j.val j.isLt hxf)
 change QG (QN ((P e).QO r) i.val) (QN ((P f).QO r) j.val) ≠ 0
 rw [(P e).WT r i.val i.isLt,(P f).WT r j.val j.isLt,
  QdQ,Zy]
 exact mul_ne_zero (ne_of_gt ((P e).Qah r hr (hshort e).1 (hshort e).2 i.val))
  (mul_ne_zero (ne_of_gt ((P f).Qah r hr (hshort f).1 (hshort f).2 j.val)) hde)
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
structure Qn (D : Qc.ContinuousDrawing graph) where
 chain : ∀ e : Edge, Qe (Set.range (D.edge e))
  (D.vertex ((graph.src e))) (D.vertex ((graph.dst e)))
 minimal : ∀ e, ∀ Q : Qe (Set.range (D.edge e))
  (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))), (chain e).pieces ≤ Q.pieces
 radius : ℝ
 radius_pos : 0 < radius
 short : ∀ e, 4*radius^2 < Qa ((chain e).vertices 1-(chain e).vertices 0) ∧
  4*radius^2 < Qa ((chain e).vertices (chain e).pieces-(chain e).vertices ((chain e).pieces-1))
 ZV : ∀ j k, j ≠ k →
  Disjoint (QZ (D.vertex j) radius) (QZ (D.vertex k) radius)
 Qbr : ∀ j e (i : Fin (chain e).pieces),
  ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=(chain e).pieces)) →
  Disjoint (QZ (D.vertex j) radius)
   (segment ℝ ((chain e).vertices i.val) ((chain e).vertices (i.val+1)))
theorem QjZ [Fintype Vertex] [Fintype Edge] (D : Qc.ContinuousDrawing graph)
  (hpoly : ∀ e, Qcx (D.edge e)) : Nonempty (Qn D) := by
 classical
 have hex (e : Edge) := QiE (D.edge e) (D.edge_injective e) (hpoly e)
 choose P htrace hinj hpos hdir hbend hmin using hex
 obtain ⟨ρ,hρ,hdis,hclear⟩ := QiI D P hmin
 obtain ⟨r,hr,hrρ,hshort⟩ := QjE D P hmin ρ hρ
 refine ⟨⟨P,hmin,r,hr,hshort,?_,?_⟩⟩
 ·intro j k hjk
  exact (hdis j k hjk).mono (QbH _ hr.le hrρ) (QbH _ hr.le hrρ)
 ·intro j e i hi
  exact (hclear j e i hi).mono_left (QbH _ hr.le hrρ)
namespace Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
def pieces (e : Edge) : ℕ := (V.chain e).pieces
def vertices (e : Edge) : ℕ → Plane := (V.chain e).QO V.radius
def Zu (e : Edge) : Plane := (V.chain e).Zu V.radius
def ZF (e : Edge) : Plane := (V.chain e).ZF V.radius
theorem QaK (e : Edge) : 0 < V.pieces e := ZK D e (V.chain e)
theorem Qad (e : Edge) :
  V.radius^2 < Qa ((V.chain e).vertices 1-(V.chain e).vertices 0) ∧
  V.radius^2 < Qa ((V.chain e).vertices (V.chain e).pieces-(V.chain e).vertices ((V.chain e).pieces-1)) := by
 constructor <;> nlinarith [(V.short e).1,(V.short e).2,sq_nonneg V.radius]
def path (e : Edge) : Path (V.Zu e) (V.ZF e) :=
 ((V.chain e).truncated (V.QaK e) V.radius V.radius_pos (V.Qad e).1 (V.Qad e).2).path
theorem Qbs (e : Edge) : Set.range (V.path e) ⊆ Qc.edgeInterior D e :=
 QbK D V.chain V.minimal V.radius V.radius_pos V.short V.Qbr e
theorem Qav (e : Edge) (i : ℕ) (hi : i < V.pieces e) :
  QN (V.vertices e) i ≠ 0 :=
 (V.chain e).Qfm (V.minimal e) V.radius V.radius_pos (V.short e).1 (V.short e).2 i hi
end Qn
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
theorem QmG {D : Qc.ContinuousDrawing graph} (V : Qn D) (e : Edge) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ i j : Fin (V.pieces e),
   ¬ Xg (V.vertices e i.val) (V.vertices e (i.val+1))
    (Xj (V.vertices e) (V.pieces e) t j.val)
    (Xj (V.vertices e) (V.pieces e) t (j.val+1)) :=
 (V.chain e).QjF (V.minimal e) V.radius V.radius_pos (V.short e).1 (V.short e).2
theorem QmN [Fintype Vertex] {D : Qc.AdmissibleDrawing graph} (V : Qn D.toContinuousDrawing)
  (hnorm : Xp D) (hstraight : Xr D) (htrans : Xw D)
  (e f : Edge) (hef : e ≠ f) (i : Fin (V.pieces e)) (j : Fin (V.pieces f)) :
  Q8 (V.vertices e i.val) (V.vertices e (i.val+1))
   (V.vertices f j.val) (V.vertices f (j.val+1)) :=
 Qhe D hnorm hstraight htrans V.chain V.minimal V.radius V.radius_pos
  V.short V.Qbr e f hef i j
theorem Ql6 {D : Qc.AdmissibleDrawing graph} (V : Qn D.toContinuousDrawing)
  (hnorm : Xp D) (j : Vertex) :
  Disjoint (QZ (D.vertex j) V.radius) (Qc.crossingPoints D.toContinuousDrawing) :=
 Qbg D hnorm V.chain V.radius V.Qbr j
theorem QhT [Fintype Vertex] {D : Qc.AdmissibleDrawing graph} (V : Qn D.toContinuousDrawing)
  (hnorm : Xp D) (hstraight : Xr D)
  (e : Edge) (i : ℕ) (hi : i ≤ V.pieces e) : V.vertices e i ∉ Qc.crossingPoints D.toContinuousDrawing :=
 Qed D hnorm hstraight V.chain V.minimal V.radius V.Qbr e i hi
theorem Qmv {D : Qc.ContinuousDrawing graph} (V : Qn D)
  (j : Vertex) (e : Edge) (x : Plane) (hx : x ∈ Set.range (V.path e)) :
  (j=(graph.src e) ∧ x=V.Zu e) ∨ (j=(graph.dst e) ∧ x=V.ZF e) ∨
   V.radius^2 < Qa (x-D.vertex j) :=
 Qd0 D V.chain V.minimal V.radius V.radius_pos V.short V.Qbr j e x hx
end Qd.Qn
namespace Qd
theorem Qjo [Fintype Vertex] [Fintype Edge]
  (N : Qc.Xh graph) : Nonempty (Qn N.toContinuousDrawing) :=
 QjZ N.toContinuousDrawing (fun e =>
  (Qc.toZarankiewiczParametrization (N.QE e)).QlV)
end Qd
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def XD (u : Plane) (δ : ℝ) : Plane := Real.sqrt (1-δ^2) • u+δ • Xv u
theorem Qhf (u : Plane) (hu : Qa u=1) (δ : ℝ) (hδ : |δ|≤1) :
  Qa (XD u δ)=1 := by
 have hnon : 0 ≤ 1-δ^2 := by
  have h := abs_le.mp hδ
  nlinarith
 have hs := Real.sq_sqrt hnon
 have he : Qa (XD u δ)=
   ((Real.sqrt (1-δ^2))^2+δ^2)*Qa u := by
  dsimp [Qa,XD,Xv]
  ring
 rw [he,hu,hs]
 ring
theorem Qmw (u : Plane) (hu : Qa u=1) (δ : ℝ) :
  QG u (XD u δ)=δ := by
 dsimp [XD,QG,Xv,Qa] at *
 linear_combination δ*hu
@[simp] theorem QeV (u : Plane) : XD u 0=u := by
 simp [XD]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Qml (a b : ℝ) :
  QG (Qy a) (Qy b) =
   2*(b-a)*(1+a*b)/((1+a^2)*(1+b^2)) := by
 have ha := ne_of_gt (Zq a)
 have hb := ne_of_gt (Zq b)
 dsimp [QG,Qy]
 field_simp
 ring
theorem Qjp (a b : ℝ) (h : 0<1+a*b) :
  0<QG (Qy a) (Qy b) ↔ a<b := by
 rw [Qml,div_pos_iff_of_pos_right (mul_pos (Zq a) (Zq b)),
  mul_pos_iff_of_pos_right h,mul_pos_iff_of_pos_left (show (0 : ℝ)<2 by norm_num),sub_pos]
theorem Qmm (a b : ℝ) (h : 0<1+a*b) :
  QG (Qy a) (Qy b)<0 ↔ b<a := by
 have hh : 0<1+b*a := by nlinarith
 have he := Qjp b a hh
 rw [Qce,neg_pos] at he
 exact he
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
def ZU (a δ : ℝ) : ℝ :=
 (XD (Qy a) δ).2/(1+(XD (Qy a) δ).1)
theorem Qek (u : Plane) : Continuous (XD u) := by
 change Continuous (fun δ : ℝ => Real.sqrt (1-δ^2) • u+δ • Xv u)
 fun_prop
@[simp] theorem Qip (a : ℝ) : ZU a 0=a := by
 simp only [ZU,QeV,QhO]
theorem Qhg (a : ℝ) : ContinuousAt (ZU a) 0 := by
 apply ContinuousAt.div
 ·exact (Qek (Qy a)).continuousAt.snd
 ·exact continuousAt_const.add (Qek (Qy a)).continuousAt.fst
 ·rw [QeV,QhQ]
  exact div_ne_zero (by norm_num) (ne_of_gt (Zq a))
theorem Qgd (a ε : ℝ) (hε : 0<ε) :
  ∃ ρ : ℝ, 0<ρ ∧ ∀ δ : ℝ, |δ|<ρ →
   Qy (ZU a δ)=XD (Qy a) δ ∧
   |ZU a δ-a|<ε ∧
   (0<δ → a<ZU a δ) ∧ (δ<0 → ZU a δ<a) := by
 have hp := Qhg a
 have hnear : ∀ᶠ δ : ℝ in 𝓝 0, ZU a δ ∈ Set.Ioo (a-ε) (a+ε) :=
  hp.eventually (isOpen_Ioo.mem_nhds (by rw [Qip]; constructor <;> linarith))
 have hsmall : ∀ᶠ δ : ℝ in 𝓝 0, |δ|<1 := by
  apply Metric.eventually_nhds_iff.mpr
  exact ⟨1,by norm_num,by intro delta; simp [Real.dist_eq]⟩
 have hcut : ∀ᶠ δ : ℝ in 𝓝 0, (XD (Qy a) δ).1 ≠ -1 :=
  (Qek (Qy a)).continuousAt.fst.eventually_ne
   (by simpa using Qk8 a)
 have hprodcont : ContinuousAt (fun δ : ℝ => 1+a*ZU a δ) 0 :=
  continuousAt_const.add (continuousAt_const.mul hp)
 have hprod : ∀ᶠ δ : ℝ in 𝓝 0, 0<1+a*ZU a δ :=
  continuousAt_const.eventually_lt hprodcont (by rw [Qip]; nlinarith [sq_nonneg a])
 have hevent : ∀ᶠ δ : ℝ in 𝓝 0,
   Qy (ZU a δ)=XD (Qy a) δ ∧
   |ZU a δ-a|<ε ∧
   (0<δ → a<ZU a δ) ∧ (δ<0 → ZU a δ<a) := by
  filter_upwards [hnear,hsmall,hcut,hprod] with δ hnear hsmall hcut hprod
  have hunit : Qa (Qy a)=1 := Qdl a
  have he := Qec (XD (Qy a) δ)
   (Qhf _ hunit δ hsmall.le) hcut
  change Qy (ZU a δ)=XD (Qy a) δ at he
  have hdet : QG (Qy a) (Qy (ZU a δ))=δ := by
   rw [he]
   exact Qmw _ hunit δ
  refine ⟨he,?_,?_,?_⟩
  ·exact abs_lt.mpr ⟨by linarith [hnear.1],by linarith [hnear.2]⟩
  ·intro hδ
   apply (Qjp a _ hprod).mp
   rwa [hdet]
  ·intro hδ
   apply (Qmm a _ hprod).mp
   rwa [hdet]
 obtain ⟨ρ,hρ,hh⟩ := Metric.eventually_nhds_iff.mp hevent
 exact ⟨ρ,hρ,fun δ hδ => hh (by simpa [Real.dist_eq] using hδ)⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qjq (a b z ε : ℝ) (hgap : ε < |a-b|) (hz : |z-b| < ε) :
  ZP a z = ZP a b := by
 have ha : a ≠ b := by intro h; subst a; simp at hgap; have := abs_nonneg (z-b); linarith
 have hzb := abs_lt.mp hz
 rcases lt_or_gt_of_ne ha with hab | hba
 ·have hgz : a < z := by rw [abs_of_neg (sub_neg.mpr hab)] at hgap; linarith
  simp [ZP,hab,hgz]
 ·have hgz : z < a := by rw [abs_of_pos (sub_pos.mpr hba)] at hgap; linarith
  simp [ZP,not_lt.mpr hba.le,not_lt.mpr hgz.le,hba,hgz]
theorem Qi0 (a b p q ε : ℝ)
  (hgap : a ≠ b → ε < |a-b|) (hp : |p-b| < ε) (hq : |q-b| < ε)
  (hstraddle : (p<b ∧ b<q) ∨ (q<b ∧ b<p)) :
  (ZP a p+ZP a q)/2 = ZP a b := by
 by_cases hab : a=b
 ·subst a
  rcases hstraddle with ⟨hp,hq⟩ | ⟨hq,hp⟩
  ·simp [ZP,hp,hq,not_lt.mpr hp.le]
  ·simp [ZP,hp,hq,not_lt.mpr hq.le]
 ·rw [Qjq a b p ε (hgap hab) hp,Qjq a b q ε (hgap hab) hq]
  ring
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {ι : Type*}
theorem Qe5 (node f : ι → ℝ)
  (ε : ℝ) (hgap : ∀ i j, i ≠ j → 2*ε < |node i-node j|)
  (hf : ∀ i, |f i-node i| < ε) : Function.Injective f := by
 intro i j hij
 by_contra hne
 have h₀ := hf i
 have h₁ := hf j
 have hh := abs_sub_le (node i) (f i) (node j)
 rw [abs_sub_comm (node i) (f i),hij] at hh
 have hg := hgap i j hne
 rw [hij] at h₀
 linarith
theorem Qd1 (node f : ι → ℝ)
  (ε : ℝ) (hε : 0<ε) (hgap : ∀ i j, i ≠ j → 2*ε < |node i-node j|)
  (hf : ∀ i, |f i-node i| < ε) (hself : ∀ i, node i ≠ f i) (i j : ι) : node i ≠ f j := by
 by_cases hij : i=j
 ·subst j
  exact hself i
 ·intro he
  have hg := hgap i j hij
  have hh := hf j
  rw [← he] at hh
  linarith
theorem Qiq (node plus minus : ι → ℝ) (hn : Function.Injective node)
  (ε : ℝ) (hε : 0<ε) (hgap : ∀ i j, i ≠ j → 2*ε < |node i-node j|)
  (hp : ∀ i, |plus i-node i| < ε) (hm : ∀ i, |minus i-node i| < ε)
  (hs : ∀ i, (plus i<node i ∧ node i< minus i) ∨ (minus i<node i ∧ node i<plus i))
  (a b c d : ι) (hab : a ≠ b) (hcd : c ≠ d) :
  (Qt (Qy (node a)) (Qy (node b))
    (Qy (plus c)) (Qy (plus d)) +
   Qt (Qy (node a)) (Qy (node b))
    (Qy (minus c)) (Qy (minus d))) / 2 =
   Xt (node a) (node b) (node c) (node d) := by
 have hpne (i : ι) : node i ≠ plus i := by
  rcases hs i with h | h
  ·exact ne_of_gt h.1
  ·exact ne_of_lt h.2
 have hmne (i : ι) : node i ≠ minus i := by
  rcases hs i with h | h
  ·exact ne_of_lt h.2
  ·exact ne_of_gt h.1
 have hpall := Qd1 node plus ε hε hgap hp hpne
 have hmall := Qd1 node minus ε hε hgap hm hmne
 have hpinj := Qe5 node plus ε hgap hp
 have hminj := Qe5 node minus ε hgap hm
 rw [Qik _ _ _ _ (hn.ne hab) (hpinj.ne hcd) (hpall a c) (hpall a d) (hpall b c) (hpall b d),
  Qik _ _ _ _ (hn.ne hab) (hminj.ne hcd) (hmall a c) (hmall a d) (hmall b c) (hmall b d)]
 have hav (i j : ι) : (ZP (node i) (plus j)+ZP (node i) (minus j))/2 = ZP (node i) (node j) := by
  apply Qi0 _ _ _ _ ε _ (hp j) (hm j) (hs j)
  intro hne
  have hg := hgap i j (fun he => hne (congrArg node he))
  linarith
 have h₁ := hav a c
 have h₂ := hav a d
 have h₃ := hav b c
 have h₄ := hav b d
 unfold Xt
 linarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
theorem Qir {ι : Type*} [Fintype ι] (a r : ι → ℝ) (hr : ∀ i, 0<r i) :
  ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, |t|<δ → ∀ i, |a i*t|<r i := by
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ
  (fun i => r i/(|a i|+1)) (fun i _ => div_pos (hr i) (by positivity))
 refine ⟨δ,hδ,?_⟩
 intro t ht i
 have hd : 0 < |a i|+1 := by positivity
 have hb : δ*(|a i|+1)<r i := (lt_div_iff₀ hd).mp (hbound i (Finset.mem_univ _))
 calc
  |a i*t| = |t| *|a i| := by rw [abs_mul,mul_comm]
  _ ≤ |t| *(|a i|+1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
  _ < δ*(|a i|+1) := mul_lt_mul_of_pos_right ht hd
  _ < r i := hb
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem QiK (node scale : ι → ℝ) (hn : Function.Injective node)
  (hs : ∀ i, scale i ≠ 0) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ a b c d : ι, a ≠ b → c ≠ d →
   (Qt (Qy (node a)) (Qy (node b))
     (XD (Qy (node c)) (scale c*t))
     (XD (Qy (node d)) (scale d*t)) +
    Qt (Qy (node a)) (Qy (node b))
     (XD (Qy (node c)) (scale c*(-t)))
     (XD (Qy (node d)) (scale d*(-t)))) / 2 =
    Xt (node a) (node b) (node c) (node d) := by
 obtain ⟨γ,hγ,hgap⟩ := Qk0 node hn
 let ε := γ/3
 have hε : 0 < ε := by dsimp [ε]; positivity
 have hsep (i j : ι) (hij : i ≠ j) : 2*ε < |node i-node j| := by
  have hh := hgap i j hij
  dsimp [ε]
  linarith
 have hex (i : ι) := Qgd (node i) ε hε
 choose radius hpos hprop using hex
 obtain ⟨δ,hδ,hbound⟩ := Qir scale radius hpos
 refine ⟨δ,hδ,?_⟩
 intro t ht htδ a b c d hab hcd
 have hbt : |t| < δ := by simpa [abs_of_pos ht] using htδ
 have hbmt : |-t| < δ := by simpa [abs_neg] using hbt
 let plus : ι → ℝ := fun i => ZU (node i) (scale i*t)
 let minus : ι → ℝ := fun i => ZU (node i) (scale i*(-t))
 have hp (i : ι) := hprop i (scale i*t) (hbound t hbt i)
 have hm (i : ι) := hprop i (scale i*(-t)) (hbound (-t) hbmt i)
 have hpnear (i : ι) : |plus i-node i| < ε := (hp i).2.1
 have hmnear (i : ι) : |minus i-node i| < ε := (hm i).2.1
 have hstraddle (i : ι) : (plus i<node i ∧ node i< minus i) ∨
   (minus i<node i ∧ node i<plus i) := by
  have hne : scale i*t ≠ 0 := mul_ne_zero (hs i) (ne_of_gt ht)
  rcases lt_or_gt_of_ne hne with hi | hi
  ·exact Or.inl ⟨(hp i).2.2.2 hi,(hm i).2.2.1 (by nlinarith)⟩
  ·exact Or.inr ⟨(hm i).2.2.2 (by nlinarith),(hp i).2.2.1 hi⟩
 have havg := Qiq node plus minus hn ε hε hsep hpnear hmnear hstraddle a b c d hab hcd
 have hpe (i : ι) : Qy (plus i)=XD (Qy (node i)) (scale i*t) := (hp i).1
 have hme (i : ι) : Qy (minus i)=XD (Qy (node i)) (scale i*(-t)) := (hm i).1
 simpa only [hpe,hme] using havg
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qgx {ι : Type*} [Fintype ι] [DecidableEq ι]
  (o u : Plane) (hu : u ≠ 0) (node scale : ι → ℝ)
  (hn : Function.Injective node) (hs : ∀ i, scale i ≠ 0) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ a b c d : ι, a ≠ b → c ≠ d →
   (Qt
     (QI o u (Qy (node a))) (QI o u (Qy (node b)))
     (QI o u (XD (Qy (node c)) (scale c*t)))
     (QI o u (XD (Qy (node d)) (scale d*t))) +
    Qt
     (QI o u (Qy (node a))) (QI o u (Qy (node b)))
     (QI o u (XD (Qy (node c)) (scale c*(-t))))
     (QI o u (XD (Qy (node d)) (scale d*(-t))))) / 2 =
    Xt (node a) (node b) (node c) (node d) := by
 obtain ⟨δ,hδ,hh⟩ := QiK node scale hn hs
 refine ⟨δ,hδ,?_⟩
 intro t ht hsmall a b c d hab hcd
 simpa only [Qin o u _ _ _ _ hu] using hh t ht hsmall a b c d hab hcd
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QkG (o u v : Plane) (δ : ℝ) :
  QI o u (XD v δ)-o =
   Real.sqrt (1-δ^2) • (QI o u v-o) +
    δ • Xv (QI o u v-o) := by
 apply Prod.ext <;> dsimp [QI,XD,Xv] <;> ring
theorem Qe6 (d w : Plane) (hd : d ≠ 0) (hw : w ≠ 0)
  (hpar : QG d w=0) : QG d (Xv w) ≠ 0 := by
 have hp := ZR d w hd hpar
 have hc : Qbx d w/Qa d ≠ 0 := by
  intro h
  rw [h,zero_smul] at hp
  exact hw hp
 have he : QG d (Xv w)=(Qbx d w/Qa d)*Qa d := by
  conv_lhs => rw [hp]
  dsimp [QG,Xv,Qa]
  ring
 rw [he]
 exact mul_ne_zero hc (ne_of_gt (ZG d hd))
def Qby (d w : Plane) : ℝ := (QG d (Xv w))⁻¹
theorem Qkj (d w : Plane) (hd : d ≠ 0) (hw : w ≠ 0)
  (hpar : QG d w=0) : Qby d w ≠ 0 :=
 inv_ne_zero (Qe6 d w hd hw hpar)
theorem Qkk (o u v d : Plane) (hd : d ≠ 0)
  (hw : QI o u v-o ≠ 0)
  (hpar : QG d (QI o u v-o)=0) (ε : ℝ) :
  QG d (QI o u (XD v (Qby d (QI o u v-o)*ε))-
   QI o u v)=ε := by
 let w := QI o u v-o
 let δ := Qby d w*ε
 have he : QI o u (XD v δ)-QI o u v =
   (Real.sqrt (1-δ^2)-1) • w+δ • Xv w := by
  have hh := QkG o u v δ
  calc
   _ = (QI o u (XD v δ)-o)-(QI o u v-o) := by abel
   _ = Real.sqrt (1-δ^2) • w+δ • Xv w-w := by rw [hh]
   _ = _ := by rw [sub_smul,one_smul]; abel
 change QG d (QI o u (XD v δ)-QI o u v)=ε
 rw [he,Qlg,Zy,Zy,hpar,mul_zero,zero_add]
 have hn := Qe6 d w hd hw hpar
 dsimp [δ,Qby]
 field_simp
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
theorem Qkl (C D : ℝ → Plane) (c d : Plane)
  (hC : ContinuousAt C 0) (hD : ContinuousAt D 0) (hC0 : C 0=c) (hD0 : D 0=d) :
  Filter.Tendsto (fun t : ℝ => (C t,D t)) (𝓝 0) (𝓝 (c,d)) := by
 simpa [ContinuousAt,hC0,hD0] using hC.prodMk hD
theorem QgF (a b c d : Plane) (C D : ℝ → Plane)
  (hC : ContinuousAt C 0) (hD : ContinuousAt D 0) (hC0 : C 0=c) (hD0 : D 0=d)
  (h : ¬ Xg a b c d) :
  ∀ᶠ t : ℝ in 𝓝 0, ¬ Xg a b (C t) (D t) := by
 have hn : (c,d) ∈ {ab : Plane × Plane | Xg ab.1 ab.2 a b}ᶜ := by
  intro hx
  exact h ((QcN c d a b).mp hx)
 have he := (Qkl C D c d hC hD hC0 hD0).eventually
  ((QbT a b).isOpen_compl.mem_nhds hn)
 filter_upwards [he] with t ht
 intro hx
 exact ht ((QcN a b _ _).mp hx)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
theorem QhZ {ι : Type*} [Fintype ι]
  (point : ι → ℝ → Plane) (hc : ∀ i, Continuous (point i))
  (hinj : Function.Injective (fun i => point i 0)) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, |ε|<δ → ∀ i j : ι, i ≠ j →
   point i 0 ≠ point j ε ∧ point i ε ≠ point j ε := by
 classical
 let Pair := {ij : ι × ι // ij.1 ≠ ij.2}
 have hevent (p : Pair) : ∀ᶠ ε : ℝ in 𝓝 0,
   point p.val.1 0 ≠ point p.val.2 ε ∧ point p.val.1 ε ≠ point p.val.2 ε := by
  have hne := hinj.ne p.property
  have h₁ := (hc p.val.2).continuousAt.eventually_ne hne.symm
  have hd : Continuous (fun ε : ℝ => point p.val.1 ε-point p.val.2 ε) := (hc _).sub (hc _)
  have h₂ := hd.continuousAt.eventually_ne (sub_ne_zero.mpr hne)
  filter_upwards [h₁,h₂] with ε h₁ h₂
  exact ⟨h₁.symm,sub_ne_zero.mp h₂⟩
 have hex (p : Pair) := Metric.eventually_nhds_iff.mp (hevent p)
 choose radius hpos hprop using hex
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun p _ => hpos p)
 refine ⟨δ,hδ,?_⟩
 intro ε hε i j hij
 exact hprop ⟨(i,j),hij⟩ (by
  simpa [Real.dist_eq] using hε.trans (hbound ⟨(i,j),hij⟩ (Finset.mem_univ _)))
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
def QaT (u : Plane) (δ : ℝ) : Plane := u+δ • Xv u
theorem QlW (u : Plane) (hu : Qa u=1) (a b : ℝ) :
  Qa (a • u+b • Xv u)=a^2+b^2 := by
 have he : Qa (a • u+b • Xv u)=(a^2+b^2)*Qa u := by
  dsimp [Qa,Xv]
  ring
 rw [he,hu,mul_one]
theorem QhG (u : Plane) (δ t : ℝ) :
  Qk (XD u δ) (QaT u δ) t =
   ((1-t)*Real.sqrt (1-δ^2)+t) • u+δ • Xv u := by
 apply Prod.ext <;> dsimp [Qk,XD,QaT,Xv] <;> ring
theorem QhH (u : Plane) (hu : Qa u=1)
  (δ : ℝ) (hδ : |δ|<1) (hne : δ ≠ 0) (t : ℝ) (ht : 0<t) :
  1 < Qa (Qk (XD u δ) (QaT u δ) t) := by
 have hnon : 0 ≤ 1-δ^2 := by have hh := abs_lt.mp hδ; nlinarith
 have hs := Real.sq_sqrt hnon
 have hs0 := Real.sqrt_nonneg (1-δ^2)
 have hs1 : Real.sqrt (1-δ^2) < 1 := by nlinarith [sq_pos_of_ne_zero hne]
 have hA : Real.sqrt (1-δ^2) < (1-t)*Real.sqrt (1-δ^2)+t := by
  have hmul := mul_pos ht (sub_pos.mpr hs1)
  nlinarith
 rw [QhG,QlW u hu]
 nlinarith
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QkH (d : Plane) : QG d (Xv d)=Qa d := by
 dsimp [QG,Xv,Qa]
 ring
theorem Qh0 (d w : Plane) (hd : d ≠ 0) (hw : w ≠ 0)
  (hpar : QG d w=0) : WQ d=Qby d w • Xv w := by
 let c := Qbx d w/Qa d
 have hp : w=c • d := ZR d w hd hpar
 have hc : c ≠ 0 := by
  intro h
  rw [h,zero_smul] at hp
  exact hw hp
 have hrot : Xv w=c • Xv d := by
  rw [hp]
  apply Prod.ext
  ·dsimp [Xv]
   ring
  ·rfl
 have hL := ne_of_gt (ZG d hd)
 unfold WQ Qby
 rw [hrot,Zy,QkH,smul_smul]
 congr 1
 field_simp
theorem Qis (o u v : Plane) (δ : ℝ) :
  QI o u (QaT v δ)=
   QI o u v+δ • Xv (QI o u v-o) := by
 apply Prod.ext <;> dsimp [QI,QaT,Xv] <;> ring
theorem Qi1 (o u v d : Plane) (hd : d ≠ 0)
  (hw : QI o u v-o ≠ 0) (hpar : QG d (QI o u v-o)=0)
  (ε : ℝ) :
  QI o u (QaT v (Qby d (QI o u v-o)*ε))=
   QI o u v+ε • WQ d := by
 rw [Qis,Qh0 d _ hd hw hpar,smul_smul]
 congr 2
 ring
theorem QeQ (o u x : Plane) :
  Qa (QI o u x-o)=Qa u*Qa x := by
 dsimp [QI,Qa]
 ring
theorem Qfd (o u v : Plane) (hu : u ≠ 0)
  (hv : Qa v=1) (δ : ℝ) (hδ : |δ|<1) (hne : δ ≠ 0)
  (t : ℝ) (ht : 0<t) :
  Qa u < Qa
   (Qk (QI o u (XD v δ))
    (QI o u (QaT v δ)) t-o) := by
 rw [← QgO,QeQ]
 have hh := QhH v hv δ hδ hne t ht
 nlinarith [ZG u hu]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
def Qcm (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (j : Vertex) (e : Qv graph j) : Plane :=
 if j=(graph.src e.val) then QN (P e.val).vertices 0
  else QN (P e.val).vertices ((P e.val).pieces-1)
theorem QgG (D : Qc.ContinuousDrawing graph)
  (P : ∀ e : Edge, Qe (Set.range (D.edge e))
   (D.vertex ((graph.src e))) (D.vertex ((graph.dst e))))
  (r : ℝ) (j : Vertex) (e : Qv graph j)
  (hpos : 0 < (P e.val).pieces) :
  QG (Qcm D P j e) (XE D P r j e-D.vertex j)=0 := by
 unfold Qcm XE
 split_ifs with h
 ·have hc : D.vertex j=(P e.val).vertices 0 := (congrArg D.vertex h).trans (P e.val).first.symm
  rw [hc]
  change QG ((P e.val).vertices 1-(P e.val).vertices 0)
   (Qc9 ((P e.val).vertices 0) ((P e.val).vertices 1) r-(P e.val).vertices 0)=0
  rw [Qc1,Zy,Qgn,mul_zero]
 ·have he := e.property.resolve_left h
  have hc : D.vertex j=(P e.val).vertices (P e.val).pieces :=
   (congrArg D.vertex he).trans (P e.val).last.symm
  rw [hc]
  simp only [QN,Qe.ZF,
   show (P e.val).pieces-1+1=(P e.val).pieces by omega,Qc1,Zy]
  have hn : (P e.val).vertices ((P e.val).pieces-1)-(P e.val).vertices (P e.val).pieces =
    -((P e.val).vertices (P e.val).pieces-(P e.val).vertices ((P e.val).pieces-1)) := by abel
  rw [hn,QmS,Qgn,neg_zero,mul_zero]
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
def QW (j : Vertex) (e : Qv graph j) : Plane :=
 XE D V.chain V.radius j e
def Wv (j : Vertex) (e : Qv graph j) : ℕ :=
 if j=(graph.src e.val) then 0 else V.pieces e.val-1
def Wt (j : Vertex) (e : Qv graph j) : Plane :=
 QN (V.vertices e.val) (V.Wv j e)
theorem Ql1 (j : Vertex) (e : Qv graph j) :
  V.Wv j e < V.pieces e.val := by
 have hp := V.QaK e.val
 unfold Wv
 split_ifs <;> omega
theorem Qdc (j : Vertex) (e : Qv graph j) :
  V.Wt j e ≠ 0 := V.Qav e.val _ (V.Ql1 j e)
theorem QkI (j : Vertex) (e : Qv graph j) :
  V.Wt j e =
   (V.chain e.val).QbJ V.radius (V.Wv j e) •
    Qcm D V.chain j e := by
 change QN ((V.chain e.val).QO V.radius) (V.Wv j e)=_
 rw [(V.chain e.val).WT V.radius _ (V.Ql1 j e)]
 congr 1
 unfold Wv Qcm
 split_ifs <;> rfl
theorem ZJ (j : Vertex) (e : Qv graph j) :
  Qa (V.QW j e-D.vertex j)=V.radius^2 :=
 QkD D V.chain V.minimal V.radius j e
theorem Qf3 (j : Vertex) (e : Qv graph j) :
  V.QW j e-D.vertex j ≠ 0 := by
 intro h
 have hc := V.ZJ j e
 rw [h] at hc
 have hz : Qa (0 : Plane)=0 := by simp [Qa]
 rw [hz] at hc
 nlinarith [V.radius_pos]
theorem QbQ (j : Vertex) (e : Qv graph j) :
  QG (V.Wt j e) (V.QW j e-D.vertex j)=0 := by
 rw [V.QkI,QdQ]
 have hp := QgG D V.chain V.radius j e (V.QaK e.val)
 change QG (Qcm D V.chain j e) (V.QW j e-D.vertex j)=0 at hp
 rw [hp,mul_zero]
def Qat (j : Vertex) (e : Qv graph j) : ℝ :=
 Qby (V.Wt j e) (V.QW j e-D.vertex j)
theorem Qjr (j : Vertex) (e : Qv graph j) :
  V.Qat j e ≠ 0 :=
 Qkj _ _ (V.Qdc j e)
  (V.Qf3 j e) (V.QbQ j e)
theorem Ql7 {A : Qc.AdmissibleDrawing graph}
  (V : Qn A.toContinuousDrawing) (hnorm : Xp A)
  (j : Vertex) : Function.Injective (V.QW j) :=
 QjD A hnorm V.chain V.minimal V.radius V.radius_pos V.Qad j
end Qd.Qn
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
variable {D : Qc.AdmissibleDrawing graph}
theorem Qhh [Fintype Vertex] [Fintype Edge] (V : Qn D.toContinuousDrawing)
  (hnorm : Xp D) (hstraight : Xr D) (htrans : Xw D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ e f : Edge, e ≠ f →
   ∀ i : Fin (V.pieces e), ∀ j : Fin (V.pieces f),
    Q8 (V.vertices e i.val) (V.vertices e (i.val+1))
     (Xj (V.vertices f) (V.pieces f) t j.val)
     (Xj (V.vertices f) (V.pieces f) t (j.val+1)) ∧
    Qt (V.vertices e i.val) (V.vertices e (i.val+1))
     (Xj (V.vertices f) (V.pieces f) t j.val)
     (Xj (V.vertices f) (V.pieces f) t (j.val+1)) =
     Qt (V.vertices e i.val) (V.vertices e (i.val+1))
      (V.vertices f j.val) (V.vertices f (j.val+1)) := by
 classical
 let Pair := Σ e : Edge, Σ f : {f : Edge // e ≠ f},
  Fin (V.pieces e) × Fin (V.pieces f.val)
 let a : Pair → Plane := fun k => V.vertices k.1 k.2.2.1.val
 let b : Pair → Plane := fun k => V.vertices k.1 (k.2.2.1.val+1)
 let c : Pair → Plane := fun k => V.vertices k.2.1.val k.2.2.2.val
 let d : Pair → Plane := fun k => V.vertices k.2.1.val (k.2.2.2.val+1)
 let qc : Pair → Plane := fun k => Wg (V.vertices k.2.1.val) (V.pieces k.2.1.val) k.2.2.2.val
 let qd : Pair → Plane := fun k => Wg (V.vertices k.2.1.val) (V.pieces k.2.1.val) (k.2.2.2.val+1)
 have hh (k : Pair) : Q8 (a k) (b k) (c k) (d k) :=
  V.QmN hnorm hstraight htrans k.1 k.2.1.val k.2.1.property k.2.2.1 k.2.2.2
 obtain ⟨δ,hδ,hstable⟩ := QgE a b c d qc qd hh
 refine ⟨δ,hδ,?_⟩
 intro t ht e f hef i j
 exact hstable t ht ⟨e,⟨f,hef⟩,i,j⟩
end Qd.Qn
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable {D : Qc.ContinuousDrawing graph}
structure Ql (V : Qn D) where
 frame : Vertex → Plane
 Qen : ∀ j, frame j ≠ 0
 Qit : ∀ j, Qa (frame j)=V.radius^2
 node : ∀ j, Qv graph j → ℝ
 Qe7 : ∀ j, Function.Injective (node j)
 Qd2 : ∀ j e, QI (D.vertex j) (frame j) (Qy (node j e))=V.QW j e
namespace Ql
variable {V : Qn D} (C : Ql V)
def Xf (j : Vertex) (e : Qv graph j) (ε : ℝ) : Plane :=
 QI (D.vertex j) (C.frame j)
  (XD (Qy (C.node j e)) (V.Qat j e*ε))
def ZS (_C : Ql V) (j : Vertex) (e : Qv graph j) (ε : ℝ) : Plane :=
 V.QW j e+ε • WQ (V.Wt j e)
theorem QmY (j : Vertex) (e : Qv graph j) (ε : ℝ) :
  C.ZS j e ε = QI (D.vertex j) (C.frame j)
   (QaT (Qy (C.node j e)) (V.Qat j e*ε)) := by
 have hh := Qi1 (D.vertex j) (C.frame j) (Qy (C.node j e))
  (V.Wt j e) (V.Qdc j e)
  (by simpa only [C.Qd2] using V.Qf3 j e)
  (by simpa only [C.Qd2] using V.QbQ j e) ε
 simpa only [C.Qd2,Qn.Qat,ZS] using hh.symm
theorem QjK (j : Vertex) (e : Qv graph j) (ε : ℝ) :
  QG (V.Wt j e) (C.Xf j e ε-V.QW j e)=ε := by
 have hh := Qkk (D.vertex j) (C.frame j) (Qy (C.node j e))
  (V.Wt j e) (V.Qdc j e)
  (by simpa only [C.Qd2] using V.Qf3 j e)
  (by simpa only [C.Qd2] using V.QbQ j e) ε
 simpa only [C.Qd2,Qn.Qat,Xf] using hh
theorem Qbz (j : Vertex) (e : Qv graph j) (ε : ℝ)
  (hε : |V.Qat j e*ε| ≤ 1) :
  Qa (C.Xf j e ε-D.vertex j)=V.radius^2 := by
 unfold Xf
 rw [QeQ,Qhf _ (Qdl _) _ hε,
  mul_one,C.Qit]
theorem QjG (j : Vertex) (e : Qv graph j) (ε : ℝ)
  (hε : |V.Qat j e*ε| < 1) (hne : ε ≠ 0) (t : ℝ) (ht : 0<t) :
  V.radius^2 < Qa (Qk (C.Xf j e ε) (C.ZS j e ε) t-D.vertex j) := by
 rw [C.QmY]
 have hh := Qfd (D.vertex j) (C.frame j)
  (Qy (C.node j e)) (C.Qen j) (Qdl _)
  (V.Qat j e*ε) hε (mul_ne_zero (V.Qjr j e) hne) t ht
 simpa only [C.Qit,Xf] using hh
theorem Qi2 [Fintype Edge] (j : Vertex) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ a b c d : Qv graph j,
   a ≠ b → c ≠ d →
   (Qt (V.QW j a) (V.QW j b) (C.Xf j c t) (C.Xf j d t)+
    Qt (V.QW j a) (V.QW j b) (C.Xf j c (-t)) (C.Xf j d (-t)))/2 =
   Xt (C.node j a) (C.node j b) (C.node j c) (C.node j d) := by
 classical
 obtain ⟨δ,hδ,hh⟩ := Qgx (D.vertex j) (C.frame j) (C.Qen j)
  (C.node j) (V.Qat j) (C.Qe7 j) (V.Qjr j)
 refine ⟨δ,hδ,?_⟩
 intro t ht hsmall a b c d hab hcd
 simpa only [C.Qd2,Xf] using hh t ht hsmall a b c d hab hcd
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
open scoped BigOperators
variable {D : Qc.AdmissibleDrawing graph}
theorem Qe8 [Fintype Vertex] [Fintype Edge] (V : Qn D.toContinuousDrawing)
  (hnorm : Xp D) (hstraight : Xr D) (htrans : Xw D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ e f : Edge,
   ∀ i : Fin (V.pieces e), ∀ j : Fin (V.pieces f),
    Q8 (V.vertices e i.val) (V.vertices e (i.val+1))
     (Xj (V.vertices f) (V.pieces f) t j.val)
     (Xj (V.vertices f) (V.pieces f) t (j.val+1)) ∧
    Qt (V.vertices e i.val) (V.vertices e (i.val+1))
     (Xj (V.vertices f) (V.pieces f) t j.val)
     (Xj (V.vertices f) (V.pieces f) t (j.val+1)) =
     if e=f then 0 else Qt (V.vertices e i.val) (V.vertices e (i.val+1))
      (V.vertices f j.val) (V.vertices f (j.val+1)) := by
 classical
 obtain ⟨δ₀,hδ₀,hother⟩ := V.Qhh hnorm hstraight htrans
 choose radius hpos hself using V.QmG
 obtain ⟨δ₁,hδ₁,hbound⟩ := Xx Finset.univ radius (fun e _ => hpos e)
 refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
 intro t ht hsmall e f i j
 by_cases hef : e=f
 ·subst f
  have hno := hself e t ht ((hsmall.trans_le (min_le_right _ _)).trans (hbound e (Finset.mem_univ _))) i j
  refine ⟨?_,?_⟩
  ·intro s hs u hu he
   exact False.elim (hno ⟨s,hs,u,hu,he⟩)
  ·have hp : ¬ Xl (V.vertices e i.val) (V.vertices e (i.val+1))
     (Xj (V.vertices e) (V.pieces e) t j.val)
     (Xj (V.vertices e) (V.pieces e) t (j.val+1)) :=
    fun h => hno (QcU _ _ _ _ h)
   simp [Qt,hp]
 ·obtain ⟨hT,hS⟩ := hother t (hsmall.trans_le (min_le_left _ _)) e f hef i j
  exact ⟨hT,by simpa only [if_neg hef] using hS⟩
theorem QgW [Fintype Vertex] [Fintype Edge] (V : Qn D.toContinuousDrawing)
  (hnorm : Xp D) (hstraight : Xr D) (htrans : Xw D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ e f : Edge,
   Qm (V.vertices e) (Xj (V.vertices f) (V.pieces f) t) (V.pieces e) (V.pieces f) =
    if e=f then 0 else Qm (V.vertices e) (V.vertices f) (V.pieces e) (V.pieces f) := by
 classical
 obtain ⟨δ,hδ,hh⟩ := V.Qe8 hnorm hstraight htrans
 refine ⟨δ,hδ,?_⟩
 intro t ht hsmall e f
 by_cases hef : e=f
 ·rw [if_pos hef]
  unfold Qm
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simpa only [if_pos hef] using
   (hh t ht hsmall e f ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩).2
 ·rw [if_neg hef]
  unfold Qm
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [if_neg hef] using
   (hh t ht hsmall e f ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩).2
end Qd.Qn
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
def Qa2 (_V : Qn D) (e : Edge) : Qv graph ((graph.src e)) := ⟨e,Or.inl rfl⟩
def QaE (_V : Qn D) (e : Edge) : Qv graph ((graph.dst e)) := ⟨e,Or.inr rfl⟩
theorem Qbj (e : Edge) : V.vertices e 0=V.Zu e :=
 (V.chain e).QaA V.radius
theorem QbD (e : Edge) : V.vertices e (V.pieces e)=V.ZF e :=
 (V.chain e).QaN (V.QaK e) V.radius
theorem QmZ (e : Edge) :
  V.QW ((graph.src e)) (V.Qa2 e)=V.Zu e := by
 simp [QW,XE,Qa2,Zu]
theorem QmO (e : Edge) :
  V.QW ((graph.dst e)) (V.QaE e)=V.ZF e := by
 simp [QW,XE,QaE,ZF,(graph.loopless e).symm]
theorem Qmn (C : Ql V) (e : Edge) (ε : ℝ) :
  Xj (V.vertices e) (V.pieces e) ε 0=
   C.ZS ((graph.src e)) (V.Qa2 e) ε := by
 simp [Xj,Wg,Ql.ZS,Wt,
  Wv,Qa2,V.Qbj,QW,XE,Zu]
theorem Qmx (C : Ql V) (e : Edge) (ε : ℝ) :
  Xj (V.vertices e) (V.pieces e) ε (V.pieces e)=
   C.ZS ((graph.dst e)) (V.QaE e) ε := by
 have hn : V.pieces e ≠ 0 := ne_of_gt (V.QaK e)
 simp [Xj,Wg,hn,Ql.ZS,Wt,
  Wv,QaE,V.QbD,QW,XE,ZF,(graph.loopless e).symm]
end Qd.Qn
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
theorem QeI (j : Vertex) (e : Qv graph j) :
  Continuous (C.Xf j e) := by
 change Continuous (fun ε : ℝ => QI (D.vertex j) (C.frame j)
  (XD (Qy (C.node j e)) (V.Qat j e*ε)))
 dsimp [QI,XD,Xv]
 fun_prop
theorem QhI (j : Vertex) (e : Qv graph j) :
  C.Xf j e 0=V.QW j e := by
 simp only [Xf,mul_zero,QeV,C.Qd2]
theorem QkJ (j : Vertex) (e : Qv graph j)
  (ε : ℝ) (hε : ε ≠ 0) : C.Xf j e ε ≠ V.QW j e := by
 intro he
 have hh := C.QjK j e ε
 rw [he,sub_self] at hh
 have hz : QG (V.Wt j e) (0 : Plane)=0 := by simp [QG]
 rw [hz] at hh
 exact hε hh.symm
theorem Qhi [Fintype Edge] (j : Vertex) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε|<δ →
   (∀ e f : Qv graph j, V.QW j e ≠ C.Xf j f ε) ∧
   Function.Injective (fun e : Qv graph j => C.Xf j e ε) := by
 have hinj : Function.Injective (fun e : Qv graph j => C.Xf j e 0) := by
  intro e f he
  have hh : Qy (C.node j e)=Qy (C.node j f) := by
   apply QdJ (D.vertex j) (C.frame j) (C.Qen j)
   simpa only [Xf,mul_zero,QeV] using he
  exact C.Qe7 j (QhP hh)
 obtain ⟨δ,hδ,hh⟩ := QhZ (C.Xf j)
  (C.QeI j) hinj
 refine ⟨δ,hδ,?_⟩
 intro ε hε hsmall
 constructor
 ·intro e f
  by_cases hef : e=f
  ·subst f
   exact (C.QkJ j e ε hε).symm
  ·simpa only [C.QhI] using (hh ε hsmall e f hef).1
 ·intro e f he
  by_contra hef
  exact (hh ε hsmall e f hef).2 he
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
open scoped BigOperators
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
theorem Qcn (e : Edge) (i : ℕ) (hi : i<V.pieces e) :
  segment ℝ (V.vertices e i) (V.vertices e (i+1)) ⊆ Set.range (V.path e) := by
 exact ((V.chain e).truncated (V.QaK e) V.radius V.radius_pos
  (V.Qad e).1 (V.Qad e).2).QkA i hi
def ZD (e f : Edge) : ℝ :=
 if e=f then 0 else Qm (V.vertices e) (V.vertices f) (V.pieces e) (V.pieces f)
theorem QkK (e : Edge) : V.ZD e e=0 := by
 simp [ZD]
end Qd.Qn
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
theorem Qmo {D : Qc.ContinuousDrawing graph} (V : Qn D)
  (j : Vertex) (f : Qv graph j) : V.QW j f ∈ Qc.edgeInterior D f.val :=
 QdK D V.chain V.minimal V.radius V.radius_pos V.Qad j f
theorem Qk9 {D : Qc.AdmissibleDrawing graph} (V : Qn D.toContinuousDrawing)
  (hnorm : Xp D) (j : Vertex) (f : Qv graph j)
  (e : Edge) (i : Fin (V.pieces e))
  (hx : V.QW j f ∈ segment ℝ (V.vertices e i.val) (V.vertices e (i.val+1))) :
  e=f.val ∧ i.val=V.Wv j f := by
 have hcircle : V.QW j f ∈ QZ (D.vertex j) V.radius := by
  change Qa (V.QW j f-D.vertex j) ≤ V.radius^2
  rw [V.ZJ]
 have he : e=f.val := by
  by_contra hef
  have hcross : V.QW j f ∈ Qc.crossingPoints D.toContinuousDrawing :=
   ⟨e,f.val,hef,V.Qbs e (V.Qcn e i.val i.isLt hx),V.Qmo j f⟩
  exact Set.disjoint_left.mp (V.Ql6 hnorm j) hcircle hcross
 have hcase : (j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=V.pieces e) := by
  by_contra hh
  have hold := (V.chain e).Wk V.radius V.radius_pos
   (V.Qad e).1 (V.Qad e).2 i.val i.isLt hx
  exact Set.disjoint_left.mp (V.Qbr j e i hh) hcircle hold
 refine ⟨he,?_⟩
 unfold Wv
 split_ifs with hj
 ·rcases hcase with hh | hh
  ·exact hh.2
  ·have hbad : graph.src f.val = graph.dst e := hj.symm.trans hh.1
   exact False.elim ((graph.loopless e) ((congrArg graph.src he).trans hbad))
 ·rcases hcase with hh | hh
  ·exact False.elim (hj (hh.1.trans (congrArg (fun g : Edge => (graph.src g)) he)))
  ·have hn : V.pieces e=V.pieces f.val := congrArg V.pieces he
   omega
end Qd.Qn
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O : Set Plane} {a b c : Plane}
def reverse (P : Qe O a b) : Qe O b a where
 pieces := P.pieces
 vertices := QcV P.vertices P.pieces
 first := by simpa only [QcV,Nat.sub_zero] using P.last
 last := by simpa only [QcV,Nat.sub_self] using P.first
 QaR := P.Qdx ⟨1,P.path.target⟩
 inside := by
  intro i hi
  have h₀ : P.pieces-i=P.pieces-1-i+1 := by omega
  have h₁ : P.pieces-(i+1)=P.pieces-1-i := by omega
  simp only [QcV,h₀,h₁]
  rw [segment_symm]
  exact P.inside (P.pieces-1-i) (by omega)
theorem Qhj (P : Qe O a b) (Q : Qe O b c)
  (w : ℕ → Plane) (k : ℕ) :
  Qm (P.join Q).vertices w (P.join Q).pieces k=
   Qm P.vertices w P.pieces k+Qm Q.vertices w Q.pieces k :=
 QeL _ _ _ _ _ _ (P.last.trans Q.first.symm)
theorem QcO (P : Qe O a b) (Q : Qe O b c)
  (w : ℕ → Plane) (k : ℕ) :
  Qm w (P.join Q).vertices k (P.join Q).pieces=
   Qm w P.vertices k P.pieces+Qm w Q.vertices k Q.pieces :=
 Qh9 _ _ _ _ _ _ (P.last.trans Q.first.symm)
theorem Qcp (P : Qe O a b) (w : ℕ → Plane) (k : ℕ) :
  Qm P.reverse.vertices w P.reverse.pieces k = -Qm P.vertices w P.pieces k :=
 Qht _ _ _ _
theorem Qcb (P : Qe O a b) (w : ℕ → Plane) (k : ℕ) :
  Qm w P.reverse.vertices k P.reverse.pieces = -Qm w P.vertices k P.pieces := by
 rw [Wf,P.Qcp,Wf]
 ring
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O T : Set Plane} {a b c d e : Plane}
def XB (P : Qe O a b) (Q : Qe T d e) : Prop :=
 ∀ i : Fin P.pieces, ∀ j : Fin Q.pieces,
  Q8 (P.vertices i.val) (P.vertices (i.val+1))
   (Q.vertices j.val) (Q.vertices (j.val+1))
theorem QbW (P : Qe O a b) (Q : Qe T d e)
  (h : P.XB Q) : Q.XB P :=
 fun j i => QaC _ _ _ _ (h i j)
theorem QfC (P : Qe O a b) (Q : Qe O b c)
  (R : Qe T d e) (hP : P.XB R) (hQ : Q.XB R) :
  (P.join Q).XB R := by
 intro i j
 change Q8 (W5 P.vertices Q.vertices P.pieces i.val)
  (W5 P.vertices Q.vertices P.pieces (i.val+1)) _ _
 have hi : i.val<P.pieces+Q.pieces := i.isLt
 by_cases hip : i.val<P.pieces
 ·rw [Qbo _ _ _ (P.last.trans Q.first.symm) i.val hip.le,
   Qbo _ _ _ (P.last.trans Q.first.symm) (i.val+1) (by omega)]
  exact hP ⟨i.val,hip⟩ j
 ·have he : i.val=P.pieces+(i.val-P.pieces) := by omega
  have he' : i.val+1=P.pieces+(i.val-P.pieces+1) := by omega
  have h₀ : W5 P.vertices Q.vertices P.pieces i.val=Q.vertices (i.val-P.pieces) := by
   conv_lhs => rw [he]
   exact Qa9 _ _ _ _
  have h₁ : W5 P.vertices Q.vertices P.pieces (i.val+1)=Q.vertices (i.val-P.pieces+1) := by
   rw [he',Qa9]
  rw [h₀,h₁]
  exact hQ ⟨i.val-P.pieces,by omega⟩ j
theorem Qbv (P : Qe O a b) (Q : Qe O b c)
  (R : Qe T d e) (hP : R.XB P) (hQ : R.XB Q) :
  R.XB (P.join Q) :=
 (P.join Q).QbW R (P.QfC Q R (R.QbW P hP) (R.QbW Q hQ))
theorem Qkm (P : Qe O a a) (Q : Qe T d d)
  (h : P.XB Q) : Qm P.vertices Q.vertices P.pieces Q.pieces=0 :=
 Qhr _ _ _ _ (P.last.trans P.first.symm) (Q.last.trans Q.first.symm) h
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qai (a b c d : Plane) (h : ¬ Xg a b c d) :
  Q8 a b c d := by
 intro s hs t ht he
 exact False.elim (h ⟨s,hs,t,ht,he⟩)
theorem Qan (a b c d : Plane) (h : ¬ Xg a b c d) :
  Qt a b c d=0 := by
 have hn : ¬ Xl a b c d := fun hh => h (QcU _ _ _ _ hh)
 simp [Qt,hn]
theorem QgX (a b c d : Plane) (h : Q8 a b c d) :
  Q8 b a c d := by
 intro s hs t ht he
 have hs' : 1-s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
 have he' : Qk a b (1-s)=Qk c d t := (Qfo b a s).trans he
 obtain ⟨hdet,hsp,htp⟩ := h (1-s) hs' t ht he'
 refine ⟨?_,⟨by linarith [hsp.2],by linarith [hsp.1]⟩,htp⟩
 have hab : a-b=-(b-a) := by abel
 rw [hab,Qhm]
 exact neg_ne_zero.mpr hdet
namespace Qe
variable {O T : Set Plane} {a b c d : Plane}
theorem QcP (P : Qe O a b) (Q : Qe T c d)
  (h : P.XB Q) : P.reverse.XB Q := by
 intro i j
 have hi : i.val<P.pieces := i.isLt
 have h₀ : P.pieces-i.val=P.pieces-1-i.val+1 := by omega
 have h₁ : P.pieces-(i.val+1)=P.pieces-1-i.val := by omega
 change Q8 (P.vertices (P.pieces-i.val)) (P.vertices (P.pieces-(i.val+1))) _ _
 rw [h₀,h₁]
 exact QgX _ _ _ _ (h ⟨P.pieces-1-i.val,by omega⟩ j)
theorem QbA (P : Qe O a b) (Q : Qe T c d)
  (h : P.XB Q) : P.XB Q.reverse :=
 Q.reverse.QbW P (Q.QcP P (P.QbW Q h))
end Qe
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
def XS (O : Set Plane) (v : ℕ → Plane) (h0 : v 0 ∈ O)
  (P : ∀ i, Qe O (v i) (v (i+1))) : (n : ℕ) → Qe O (v 0) (v n)
 | 0 => Qe.point O (v 0) h0
 | n+1 => (XS O v h0 P n).join (P n)
theorem QcS (O : Set Plane) (v : ℕ → Plane) (h0 : v 0 ∈ O)
  (P : ∀ i, Qe O (v i) (v (i+1))) (w : ℕ → Plane) (k n : ℕ) :
  Qm (XS O v h0 P n).vertices w (XS O v h0 P n).pieces k=
   ∑ i ∈ Finset.range n, Qm (P i).vertices w (P i).pieces k := by
 induction n with
 | zero => simp [XS,Qe.point,Qm]
 | succ n ih =>
  change Qm ((XS O v h0 P n).join (P n)).vertices w
   ((XS O v h0 P n).join (P n)).pieces k=_
  rw [Qe.Qhj,ih,Finset.sum_range_succ]
theorem QfS (O : Set Plane) (v : ℕ → Plane) (h0 : v 0 ∈ O)
  (P : ∀ i, Qe O (v i) (v (i+1))) (w : ℕ → Plane) (k n : ℕ) :
  Qm w (XS O v h0 P n).vertices k (XS O v h0 P n).pieces=
   ∑ i ∈ Finset.range n, Qm w (P i).vertices k (P i).pieces := by
 rw [Wf,QcS]
 rw [← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 exact (Wf _ _ _ _).symm
theorem Qdf {O T : Set Plane} (v : ℕ → Plane) (h0 : v 0 ∈ O)
  (P : ∀ i, Qe O (v i) (v (i+1))) {a b : Plane} (Q : Qe T a b)
  (n : ℕ) (h : ∀ i, i<n → (P i).XB Q) : (XS O v h0 P n).XB Q := by
 induction n with
 | zero => intro i; exact Fin.elim0 i
 | succ n ih =>
  exact (XS O v h0 P n).QfC (P n) Q
   (ih (fun i hi => h i (by omega))) (h n (by omega))
theorem Qge {O T : Set Plane} (v : ℕ → Plane) (h0 : v 0 ∈ O)
  (P : ∀ i, Qe O (v i) (v (i+1))) {a b : Plane} (Q : Qe T a b)
  (n : ℕ) (h : ∀ i, i<n → Q.XB (P i)) : Q.XB (XS O v h0 P n) :=
 (XS O v h0 P n).QbW Q
  (Qdf v h0 P Q n (fun i hi => Q.QbW (P i) (h i hi)))
theorem QfD {O T : Set Plane}
  (v w : ℕ → Plane) (hv : v 0 ∈ O) (hw : w 0 ∈ T)
  (P : ∀ i, Qe O (v i) (v (i+1))) (Q : ∀ j, Qe T (w j) (w (j+1)))
  (n k : ℕ) :
  Qm (XS O v hv P n).vertices (XS T w hw Q k).vertices
   (XS O v hv P n).pieces (XS T w hw Q k).pieces =
   ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range k, Qm (P i).vertices (Q j).vertices (P i).pieces (Q j).pieces := by
 rw [QcS]
 apply Finset.sum_congr rfl
 intro i hi
 exact QfS _ _ _ _ _ _ _
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
variable {O : Set Plane} {a b a' b' : Plane}
def QcJ (P : Qe O a b) (ha : a'=a) (hb : b'=b) : Qe O a' b' where
 pieces := P.pieces
 vertices := P.vertices
 first := P.first.trans ha.symm
 last := P.last.trans hb.symm
 QaR := ha.symm ▸ P.QaR
 inside := P.inside
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
section
noncomputable section
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
instance [Fintype Edge] : Fintype (QD graph) :=
 Fintype.ofEquiv (Edge × Bool)
  {toFun := fun p => ⟨p.1,p.2⟩
   invFun := fun d => (d.edge,d.forward)
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
def WM (d : QD graph) : Qv graph d.fst :=
 ⟨d.edge,QlD d⟩
def Zd (d : QD graph) : Qv graph d.snd :=
 ⟨d.edge,QlE d⟩
@[simp] theorem QD.QnH (d : QD graph) : d.symm.edge = d.edge := rfl
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
namespace Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
def Zv (e : Edge) : Qe Set.univ (V.Zu e) (V.ZF e) where
 pieces := V.pieces e
 vertices := V.vertices e
 first := V.Qbj e
 last := V.QbD e
 QaR := Set.mem_univ _
 inside := fun _ _ => Set.subset_univ _
def Zw (j : Vertex) (a b : Qv graph j) :
  Qe Set.univ (V.QW j a) (V.QW j b) :=
 Qe.single Set.univ _ _ (Set.mem_univ _) (Set.subset_univ _)
end Qn
namespace Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
def QcG (e : Edge) (ε : ℝ) :
  Qe Set.univ (C.ZS ((graph.src e)) (V.Qa2 e) ε)
   (C.ZS ((graph.dst e)) (V.QaE e) ε) where
 pieces := V.pieces e
 vertices := Xj (V.vertices e) (V.pieces e) ε
 first := V.Qmn C e ε
 last := V.Qmx C e ε
 QaR := Set.mem_univ _
 inside := fun _ _ => Set.subset_univ _
def Qal (j : Vertex) (e : Qv graph j) (ε : ℝ) :
  Qe Set.univ (C.Xf j e ε) (C.ZS j e ε) :=
 Qe.single Set.univ _ _ (Set.mem_univ _) (Set.subset_univ _)
def XF (e : Edge) (ε : ℝ) :
  Qe Set.univ (C.Xf ((graph.src e)) (V.Qa2 e) ε)
   (C.Xf ((graph.dst e)) (V.QaE e) ε) :=
 ((C.Qal ((graph.src e)) (V.Qa2 e) ε).join (C.QcG e ε)).join
  (C.Qal ((graph.dst e)) (V.QaE e) ε).reverse
def XG (j : Vertex) (a b : Qv graph j) (ε : ℝ) :
  Qe Set.univ (C.Xf j a ε) (C.Xf j b ε) :=
 Qe.single Set.univ _ _ (Set.mem_univ _) (Set.subset_univ _)
theorem Qdj (e : Edge) (ε : ℝ)
  (w : ℕ → Plane) (k : ℕ) :
  Qm w (C.XF e ε).vertices k (C.XF e ε).pieces =
   Qm w (C.Qal ((graph.src e)) (V.Qa2 e) ε).vertices k 1 +
   Qm w (Xj (V.vertices e) (V.pieces e) ε) k (V.pieces e) -
   Qm w (C.Qal ((graph.dst e)) (V.QaE e) ε).vertices k 1 := by
 unfold XF
 rw [Qe.QcO,Qe.QcO,
  Qe.Qcb]
 rfl
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
def WX (d : QD graph) :
  Qe Set.univ (V.QW d.fst (WM d))
   (V.QW d.snd (Zd d)) := by
 rcases d with ⟨e,b⟩
 cases b
 ·exact (V.Zv e).reverse.QcJ
   (by simp [QW,XE,WM,QD.fst,
    ZF,(graph.loopless e).symm])
   (by simp [QW,XE,Zd,QD.snd,Zu])
 ·exact (V.Zv e).QcJ
   (by simp [QW,XE,WM,QD.fst,Zu])
   (by simp [QW,XE,Zd,QD.snd,
    ZF,(graph.loopless e).symm])
end Qn
namespace Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
def Wr (d : QD graph) (ε : ℝ) :
  Qe Set.univ (C.Xf d.fst (WM d) ε)
   (C.Xf d.snd (Zd d) ε) := by
 rcases d with ⟨e,b⟩
 cases b
 ·exact (C.XF e ε).reverse.QcJ rfl rfl
 ·exact (C.XF e ε).QcJ rfl rfl
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
def Qb9 {j k : Vertex} (h : j=k) (e : Qv graph j) : Qv graph k :=
 ⟨e.val,by simpa only [← h] using e.property⟩
def Ws (d : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (i : ℕ) : Qv graph (d i).snd :=
 Qb9 (hd i).symm (WM (d (i+1)))
theorem QgH (d : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (i : ℕ)
  (hne : QD.edge (d (i+1)) ≠ QD.edge (d i)) :
  Zd (d i) ≠ Ws d hd i := by
 intro he
 exact hne (congrArg Subtype.val he).symm
namespace Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
theorem Qm0 {j k : Vertex} (h : j=k) (e : Qv graph j) :
  V.QW k (Qb9 h e)=V.QW j e := by subst k; rfl
def Qdk (d : ℕ → QD graph) (i : ℕ) : Plane :=
 V.QW (d i).fst (WM (d i))
def QbL (d : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (i : ℕ) :
  Qe Set.univ (V.Qdk d i) (V.Qdk d (i+1)) :=
 ((V.WX (d i)).join
  (V.Zw (d i).snd (Zd (d i)) (Ws d hd i))).QcJ
   rfl (V.Qm0 (hd i).symm _).symm
def Qm1 (d : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (N : ℕ) (hN : d N=d 0) :
  Qe Set.univ (V.Qdk d 0) (V.Qdk d 0) :=
 (XS Set.univ (V.Qdk d) (Set.mem_univ _) (V.QbL d hd) N).QcJ
  rfl (congrArg (fun a : QD graph => V.QW a.fst (WM a)) hN.symm)
end Qn
namespace Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D} (C : Ql V)
theorem QmH {j k : Vertex} (h : j=k) (e : Qv graph j) (ε : ℝ) :
  C.Xf k (Qb9 h e) ε=C.Xf j e ε := by subst k; rfl
def Qco (d : ℕ → QD graph) (ε : ℝ) (i : ℕ) : Plane :=
 C.Xf (d i).fst (WM (d i)) ε
def QaW (d : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (ε : ℝ) (i : ℕ) :
  Qe Set.univ (C.Qco d ε i) (C.Qco d ε (i+1)) :=
 ((C.Wr (d i) ε).join
  (C.XG (d i).snd (Zd (d i)) (Ws d hd i) ε)).QcJ
   rfl (C.QmH (hd i).symm _ ε).symm
def Qmy (d : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (N : ℕ) (hN : d N=d 0) (ε : ℝ) :
  Qe Set.univ (C.Qco d ε 0) (C.Qco d ε 0) :=
 (XS Set.univ (C.Qco d ε) (Set.mem_univ _) (C.QaW d hd ε) N).QcJ
  rfl (congrArg (fun a : QD graph => C.Xf a.fst (WM a) ε) hN.symm)
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
def QbB (j k : Vertex) (a b : Qv graph j) (c d : Qv graph k) : ℝ :=
 if h : k=j then Xt (C.node j a) (C.node j b)
  (C.node j (Qb9 h c)) (C.node j (Qb9 h d)) else 0
def Qe9 (d f : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst)
  (i j : ℕ) : ℝ :=
 C.QbB (d i).snd (f j).snd (Zd (d i)) (Ws d hd i)
  (Zd (f j)) (Ws f hf j)
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
abbrev Qfa (graph : Qc.Qz Vertex Edge) := (j : Vertex) × Qv graph j
def ZL (d : QD graph) : Qfa graph :=
 ⟨d.fst,WM d⟩
def WL (d : QD graph) : Qfa graph :=
 ⟨d.snd,Zd d⟩
theorem QjL {j : Vertex} (e : Qv graph j) :
  Qb9 (rfl : j=j) e=e := Subtype.ext rfl
theorem Qmz {j k : Vertex} (h : j=k) (e : Qv graph j) :
  (⟨k,Qb9 h e⟩ : Qfa graph)=⟨j,e⟩ := by
 subst k
 rw [QjL]
theorem Qiu (d : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (i : ℕ) :
  (⟨(d i).snd,Ws d hd i⟩ : Qfa graph)=ZL (d (i+1)) :=
 Qmz (hd i).symm _
namespace Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
def Wa (a b : Qfa graph) : ℝ :=
 if h : b.1=a.1 then ZP (C.node a.1 a.2) (C.node a.1 (Qb9 h b.2))/2 else 0
theorem Qkn (j k : Vertex)
  (a b : Qv graph j) (c d : Qv graph k) :
  C.QbB j k a b c d=
   C.Wa ⟨j,a⟩ ⟨k,c⟩-C.Wa ⟨j,a⟩ ⟨k,d⟩-
    C.Wa ⟨j,b⟩ ⟨k,c⟩+C.Wa ⟨j,b⟩ ⟨k,d⟩ := by
 by_cases h : k=j
 ·subst k
  simp only [QbB,Wa,dif_pos rfl,QjL,Xt,dite_true]
  ring
 ·simp only [QbB,Wa,dif_neg h,sub_zero,add_zero]
theorem QlX (d f : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst) (i j : ℕ) :
  C.Qe9 d f hd hf i j=
   C.Wa (WL (d i)) (WL (f j))-
    C.Wa (WL (d i)) (ZL (f (j+1)))-
    C.Wa (ZL (d (i+1))) (WL (f j))+
    C.Wa (ZL (d (i+1))) (ZL (f (j+1))) := by
 rw [Qe9,C.Qkn,Qiu,Qiu]
 rfl
def QbY (e f : Edge) : ℝ :=
 C.Wa (WL (Qb0 graph e)) (WL (Qb0 graph f))-
  C.Wa (WL (Qb0 graph e)) (ZL (Qb0 graph f))-
  C.Wa (ZL (Qb0 graph e)) (WL (Qb0 graph f))+
  C.Wa (ZL (Qb0 graph e)) (ZL (Qb0 graph f))
theorem Qly (a b : QD graph) :
  C.Wa (WL a) (WL b)-
   C.Wa (WL a) (ZL b)-
   C.Wa (ZL a) (WL b)+
   C.Wa (ZL a) (ZL b)=
    WA a*WA b*C.QbY a.edge b.edge := by
 rcases a with ⟨e,a⟩
 rcases b with ⟨f,b⟩
 cases a <;> cases b <;>
  simp [WA,QbY,Qb0,ZL,WL,
   WM,Zd,QD.fst,QD.snd]
 all_goals ring
end Ql
end Qd
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped Topology
theorem QcT (a b : ℝ → Plane) (ha : Continuous a)
  (hb : Continuous b) (z : Plane) (r : ℝ)
  (hout : segment ℝ (a 0) (b 0) ⊆ {x | r^2 < Qa (x-z)}) :
  ∀ᶠ ε : ℝ in 𝓝 0, segment ℝ (a ε) (b ε) ⊆ {x | r^2 < Qa (x-z)} := by
 have hevent : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
   r^2 < Qa (Qk (a ε) (b ε) t-z) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hc : Continuous (fun p : ℝ × ℝ => Qa (Qk (a p.1) (b p.1) p.2-z)) := by
   dsimp [Qa,Qk]
   fun_prop
  apply continuousAt_const.eventually_lt hc.continuousAt
  apply hout
  rw [← Path.range_segment]
  refine ⟨⟨t,ht⟩,?_⟩
  simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk]
 filter_upwards [hevent] with ε hε
 intro x hx
 rw [← Path.range_segment] at hx
 obtain ⟨t,rfl⟩ := hx
 simpa only [Set.mem_ofPred_eq,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hε t.val t.property
theorem QgY (a b qa qb z : Plane) (r : ℝ)
  (hdis : Disjoint (QZ z r) (segment ℝ a b)) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε|<δ →
   segment ℝ (a+ε • qa) (b+ε • qb) ⊆ {x | r^2 < Qa (x-z)} := by
 have hout : segment ℝ a b ⊆ {x | r^2 < Qa (x-z)} := by
  intro x hx
  change r^2 < Qa (x-z)
  by_contra hh
  have hmem : x ∈ QZ z r := by
   change Qa (x-z) ≤ r^2
   exact not_lt.mp hh
  exact Set.disjoint_left.mp hdis hmem hx
 have he := QcT (fun ε : ℝ => a+ε • qa)
  (fun ε : ℝ => b+ε • qb) (by fun_prop) (by fun_prop) z r (by simpa using hout)
 obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
 exact ⟨δ,hδ,fun ε hε => hh (by simpa [Real.dist_eq] using hε)⟩
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem Qjs (w d : Plane) (hd : d ≠ 0) (hpar : QG d w=0) (ε : ℝ) :
  Qa (w+ε • WQ d)=Qa w+ε^2/Qa d := by
 have hL := ne_of_gt (ZG d hd)
 have hcross : Qbx w (Xv d)=0 := by
  dsimp [Qbx,Xv,QG] at *
  linarith
 have hrot : Qa (Xv d)=Qa d := by
  dsimp [Qa,Xv]
  ring
 unfold WQ
 rw [smul_smul,QeC,hrot,hcross]
 field_simp
 ring
theorem Qew (o p d q : Plane) (r ε ℓ : ℝ)
  (hd : d ≠ 0) (hp : Qa (p-o)=r^2)
  (hpar : QG d (p-o)=0) (hout : 0 ≤ ℓ*Qbx (p-o) d) (hε : ε ≠ 0)
  (hq : q-(p+ε • WQ d)=ℓ • d) :
  segment ℝ (p+ε • WQ d) q ⊆ {x | r^2 < Qa (x-o)} := by
 apply Qkz
 ·have he : p+ε • WQ d-o=(p-o)+ε • WQ d := by abel
  rw [he,Qjs _ d hd hpar,hp]
  exact lt_add_of_pos_right _ (div_pos (sq_pos_of_ne_zero hε) (ZG d hd))
 ·rw [hq]
  have he : Qbx (p+ε • WQ d-o) (ℓ • d)=ℓ*Qbx (p-o) d := by
   dsimp [Qbx,WQ,Xv]
   ring
  rwa [he]
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem Qko (v : Plane) (a b : ℝ) : Qbx (a • v) (b • v)=a*b*Qa v := by
 dsimp [Qbx,Qa]
 ring
namespace Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
theorem QlY (e : Edge) :
  0 < Qbx (V.Zu e-D.vertex ((graph.src e))) (QN (V.vertices e) 0) := by
 have hp := V.QaK e
 have hα := (QaQ ((V.chain e).vertices 0) ((V.chain e).vertices 1)
  V.radius V.radius_pos (V.short e).1).1
 have hβ := (V.chain e).Qah V.radius V.radius_pos (V.short e).1 (V.short e).2 0
 have he : V.Zu e-D.vertex ((graph.src e))=
   (V.chain e).QcI V.radius • QN (V.chain e).vertices 0 := by
  have hh := Qc1 ((V.chain e).vertices 0) ((V.chain e).vertices 1) V.radius
  change (V.chain e).Zu V.radius-(V.chain e).vertices 0=
   (V.chain e).QcI V.radius • QN (V.chain e).vertices 0 at hh
  simpa only [Zu,(V.chain e).first] using hh
 rw [he]
 change 0 < Qbx _ (QN ((V.chain e).QO V.radius) 0)
 rw [(V.chain e).WT V.radius 0 hp,Qko]
 exact mul_pos (mul_pos hα hβ)
  (ZG _ ((V.chain e).Qau (V.minimal e) 0 hp))
theorem Qmp (e : Edge) :
  Qbx (V.ZF e-D.vertex ((graph.dst e)))
   (QN (V.vertices e) (V.pieces e-1)) < 0 := by
 have hp := V.QaK e
 have hp' : 0 < (V.chain e).pieces := hp
 have hi : V.pieces e-1 < V.pieces e := by omega
 have hα := (QaQ ((V.chain e).vertices ((V.chain e).pieces-1))
  ((V.chain e).vertices (V.chain e).pieces) V.radius V.radius_pos (V.short e).2).1
 have hβ := (V.chain e).Qah V.radius V.radius_pos (V.short e).1 (V.short e).2 (V.pieces e-1)
 have he : V.ZF e-D.vertex ((graph.dst e))=
   (-(V.chain e).Qdb V.radius) • QN (V.chain e).vertices (V.pieces e-1) := by
  have hh : (V.chain e).ZF V.radius-(V.chain e).vertices (V.chain e).pieces=
    (-(V.chain e).Qdb V.radius) • QN (V.chain e).vertices (V.pieces e-1) := by
   rw [(V.chain e).Qf2]
   simp only [QN,pieces,show (V.chain e).pieces-1+1=(V.chain e).pieces by omega,neg_smul]
   abel
  simpa only [ZF,(V.chain e).last] using hh
 rw [he]
 change Qbx _ (QN ((V.chain e).QO V.radius) (V.pieces e-1)) < 0
 rw [(V.chain e).WT V.radius _ hi,Qko]
 exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) hβ)
  (ZG _ ((V.chain e).Qau (V.minimal e) _ hi))
theorem Qnf (e : Edge) (i : ℕ) (hi0 : 0 < i) (hin : i < V.pieces e) :
  QG (QN (V.vertices e) (i-1)) (QN (V.vertices e) i) ≠ 0 := by
 exact (V.chain e).Qhb (V.minimal e) V.radius V.radius_pos
  (V.short e).1 (V.short e).2 i hi0 hin
theorem Qlz (e : Edge) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, |ε|<δ → ∀ i : Fin (V.pieces e),
   ∃ ℓ : ℝ, 0<ℓ ∧ Xj (V.vertices e) (V.pieces e) ε (i.val+1)-
    Xj (V.vertices e) (V.pieces e) ε i.val=ℓ • QN (V.vertices e) i.val :=
 Qdw (V.vertices e) (V.pieces e) (V.Qav e) (V.Qnf e)
end Qn
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
theorem Qi3 (e : Edge) (ε ℓ : ℝ)
  (hε : ε ≠ 0) (hℓ : 0<ℓ)
  (hdir : Xj (V.vertices e) (V.pieces e) ε 1-
   Xj (V.vertices e) (V.pieces e) ε 0=ℓ • QN (V.vertices e) 0) :
  segment ℝ (Xj (V.vertices e) (V.pieces e) ε 0)
   (Xj (V.vertices e) (V.pieces e) ε 1) ⊆
   {x | V.radius^2 < Qa (x-D.vertex ((graph.src e)))} := by
 have hstart : Xj (V.vertices e) (V.pieces e) ε 0=
   V.Zu e+ε • WQ (QN (V.vertices e) 0) := by
  simp [Xj,Wg,V.Qbj]
 have hc : Qa (V.Zu e-D.vertex ((graph.src e)))=V.radius^2 := by
  simpa only [V.QmZ] using V.ZJ ((graph.src e)) (V.Qa2 e)
 have hp : QG (QN (V.vertices e) 0) (V.Zu e-D.vertex ((graph.src e)))=0 := by
  simpa [Wt,Wv,Qa2,QW,XE,Zu] using
   V.QbQ ((graph.src e)) (V.Qa2 e)
 rw [hstart] at hdir ⊢
 exact Qew _ _ _ _ _ ε ℓ (V.Qav e 0 (V.QaK e))
  hc hp (mul_nonneg hℓ.le (V.QlY e).le) hε hdir
theorem Qjt (e : Edge) (ε ℓ : ℝ)
  (hε : ε ≠ 0) (hℓ : 0<ℓ)
  (hdir : Xj (V.vertices e) (V.pieces e) ε (V.pieces e)-
   Xj (V.vertices e) (V.pieces e) ε (V.pieces e-1)=
    ℓ • QN (V.vertices e) (V.pieces e-1)) :
  segment ℝ (Xj (V.vertices e) (V.pieces e) ε (V.pieces e-1))
   (Xj (V.vertices e) (V.pieces e) ε (V.pieces e)) ⊆
   {x | V.radius^2 < Qa (x-D.vertex ((graph.dst e)))} := by
 have hn : V.pieces e ≠ 0 := ne_of_gt (V.QaK e)
 have hi : V.pieces e-1 < V.pieces e := by have hh := V.QaK e; omega
 have hend : Xj (V.vertices e) (V.pieces e) ε (V.pieces e)=
   V.ZF e+ε • WQ (QN (V.vertices e) (V.pieces e-1)) := by
  simp [Xj,Wg,hn,V.QbD]
 have hc : Qa (V.ZF e-D.vertex ((graph.dst e)))=V.radius^2 := by
  simpa only [V.QmO] using V.ZJ ((graph.dst e)) (V.QaE e)
 have hp : QG (QN (V.vertices e) (V.pieces e-1)) (V.ZF e-D.vertex ((graph.dst e)))=0 := by
  simpa [Wt,Wv,QaE,QW,XE,ZF,(graph.loopless e).symm] using
   V.QbQ ((graph.dst e)) (V.QaE e)
 have hrev : Xj (V.vertices e) (V.pieces e) ε (V.pieces e-1)-
   (V.ZF e+ε • WQ (QN (V.vertices e) (V.pieces e-1)))=
    (-ℓ) • QN (V.vertices e) (V.pieces e-1) := by
  rw [neg_smul,← hdir,hend]
  abel
 rw [segment_symm,hend]
 exact Qew _ _ _ _ _ ε (-ℓ) (V.Qav e _ hi)
  hc hp (mul_nonneg_of_nonpos_of_nonpos (by linarith) (V.Qmp e).le) hε hrev
end Qd.Qn
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QlA (d p a b : Plane) (t : ℝ) :
  QG d (Qk a b t-p)=(1-t)*QG d (a-p)+t*QG d (b-p) := by
 dsimp [QG,Qk]
 ring
theorem QkL (a b p : Plane) (hp : p=a ∨ p=b) (t : ℝ) :
  QG (b-a) (Qk a b t-p)=0 := by
 rcases hp with rfl | rfl <;> dsimp [QG,Qk] <;> ring
namespace Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
theorem Qju (j : Vertex) (e : Qv graph j) :
  V.QW j e=V.vertices e.val (V.Wv j e) ∨
   V.QW j e=V.vertices e.val (V.Wv j e+1) := by
 unfold QW XE Wv
 split_ifs
 ·exact Or.inl (V.Qbj e.val).symm
 ·right
  have hp := V.QaK e.val
  rw [show V.pieces e.val-1+1=V.pieces e.val by omega]
  exact (V.QbD e.val).symm
end Qn
namespace Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
theorem Qhk (j : Vertex) (e : Qv graph j) :
  Continuous (C.ZS j e) := by
 change Continuous (fun ε : ℝ => V.QW j e+ε • WQ (V.Wt j e))
 fun_prop
theorem Qkp (j : Vertex) (e : Qv graph j) :
  C.ZS j e 0=V.QW j e := by simp [ZS]
theorem QmA (j : Vertex) (e : Qv graph j) (ε : ℝ) :
  QG (V.Wt j e) (C.ZS j e ε-V.QW j e)=ε := by
 simp only [ZS,add_sub_cancel_left,Zy,
  Qhs _ (V.Qdc j e),mul_one]
theorem QmP (j : Vertex) (e : Qv graph j) (ε t : ℝ) :
  QG (V.Wt j e)
   (Qk (C.Xf j e ε) (C.ZS j e ε) t-V.QW j e)=ε := by
 rw [QlA,C.QjK,C.QmA]
 ring
theorem Qh1 (j : Vertex) (e : Qv graph j)
  (ε : ℝ) (hε : ε ≠ 0) :
  ¬ Xg (V.vertices e.val (V.Wv j e))
   (V.vertices e.val (V.Wv j e+1)) (C.Xf j e ε) (C.ZS j e ε) := by
 rintro ⟨s,hs,t,ht,he⟩
 have hzero := QkL (V.vertices e.val (V.Wv j e))
  (V.vertices e.val (V.Wv j e+1)) (V.QW j e) (V.Qju j e) s
 change QG (V.Wt j e)
  (Qk (V.vertices e.val (V.Wv j e)) (V.vertices e.val (V.Wv j e+1)) s-V.QW j e)=0 at hzero
 rw [he,C.QmP] at hzero
 exact hε hzero
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
theorem Qh2 [Fintype Vertex] [Fintype Edge] :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, |ε|<δ → ∀ j e (i : Fin (V.pieces e)),
   ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=V.pieces e)) →
   segment ℝ (Xj (V.vertices e) (V.pieces e) ε i.val)
    (Xj (V.vertices e) (V.pieces e) ε (i.val+1)) ⊆
     {x | V.radius^2 < Qa (x-D.vertex j)} := by
 classical
 let Bad := Σ j : Vertex, Σ e : Edge,
  {i : Fin (V.pieces e) // ¬ ((j=(graph.src e) ∧ i.val=0) ∨ (j=(graph.dst e) ∧ i.val+1=V.pieces e))}
 have hdis (b : Bad) : Disjoint (QZ (D.vertex b.1) V.radius)
   (segment ℝ (V.vertices b.2.1 b.2.2.val.val) (V.vertices b.2.1 (b.2.2.val.val+1))) := by
  exact (V.Qbr b.1 b.2.1 b.2.2.val b.2.2.property).mono_right
   ((V.chain b.2.1).Wk V.radius V.radius_pos
    (V.Qad b.2.1).1 (V.Qad b.2.1).2 _ b.2.2.val.isLt)
 have hex (b : Bad) := QgY
  (V.vertices b.2.1 b.2.2.val.val) (V.vertices b.2.1 (b.2.2.val.val+1))
  (Wg (V.vertices b.2.1) (V.pieces b.2.1) b.2.2.val.val)
  (Wg (V.vertices b.2.1) (V.pieces b.2.1) (b.2.2.val.val+1))
  (D.vertex b.1) V.radius (hdis b)
 choose radius hpos hprop using hex
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun b _ => hpos b)
 refine ⟨δ,hδ,?_⟩
 intro ε hε j e i hi
 exact hprop ⟨j,e,⟨i,hi⟩⟩ ε (hε.trans (hbound ⟨j,e,⟨i,hi⟩⟩ (Finset.mem_univ _)))
theorem QiL [Fintype Vertex] [Fintype Edge] :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε|<δ → ∀ j e (i : Fin (V.pieces e)),
   segment ℝ (Xj (V.vertices e) (V.pieces e) ε i.val)
    (Xj (V.vertices e) (V.pieces e) ε (i.val+1)) ⊆
     {x | V.radius^2 < Qa (x-D.vertex j)} := by
 classical
 obtain ⟨δ₀,hδ₀,hclear⟩ := V.Qh2
 choose radius hpos hforward using V.Qlz
 obtain ⟨δ₁,hδ₁,hbound⟩ := Xx Finset.univ radius (fun e _ => hpos e)
 refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
 intro ε hε hsmall j e i
 obtain ⟨ℓ,hℓ,hdir⟩ := hforward e ε
  (hsmall.trans_le (min_le_right _ _ ) |>.trans (hbound e (Finset.mem_univ _))) i
 by_cases hleft : j=(graph.src e) ∧ i.val=0
 ·rcases hleft with ⟨rfl,hi⟩
  simpa only [hi,zero_add] using V.Qi3 e ε ℓ hε hℓ (by simpa only [hi,zero_add] using hdir)
 ·by_cases hright : j=(graph.dst e) ∧ i.val+1=V.pieces e
  ·rcases hright with ⟨rfl,hi⟩
   have hi' : i.val=V.pieces e-1 := by omega
   have hn : V.pieces e-1+1=V.pieces e := by omega
   simpa only [hi',hn] using V.Qjt e ε ℓ hε hℓ (by simpa only [hi',hn] using hdir)
  ·exact hclear ε (hsmall.trans_le (min_le_left _ _)) j e i (not_or.mpr ⟨hleft,hright⟩)
end Qd.Qn
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
open scoped Topology
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
theorem QgI [Fintype Vertex] [Fintype Edge] :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, |ε|<δ → ∀ j k, j ≠ k → ∀ f : Qv graph j,
   segment ℝ (C.Xf j f ε) (C.ZS j f ε) ⊆
    {x | V.radius^2 < Qa (x-D.vertex k)} := by
 classical
 let Pair := Σ j : Vertex, Σ k : {k : Vertex // j ≠ k}, Qv graph j
 have hstart (b : Pair) : segment ℝ (C.Xf b.1 b.2.2 0) (C.ZS b.1 b.2.2 0) ⊆
   {x | V.radius^2 < Qa (x-D.vertex b.2.1.val)} := by
  rw [C.QhI,C.Qkp,segment_same]
  intro x hx
  have he : x=V.QW b.1 b.2.2 := hx
  subst x
  change V.radius^2 < Qa (V.QW b.1 b.2.2-D.vertex b.2.1.val)
  by_contra hh
  have hj : V.QW b.1 b.2.2 ∈ QZ (D.vertex b.1) V.radius := by
   change Qa (V.QW b.1 b.2.2-D.vertex b.1) ≤ V.radius^2
   rw [V.ZJ]
  have hk : V.QW b.1 b.2.2 ∈ QZ (D.vertex b.2.1.val) V.radius := not_lt.mp hh
  exact Set.disjoint_left.mp (V.ZV b.1 b.2.1.val b.2.1.property) hj hk
 have hevent (b : Pair) := QcT
  (C.Xf b.1 b.2.2) (C.ZS b.1 b.2.2)
  (C.QeI b.1 b.2.2) (C.Qhk b.1 b.2.2)
  (D.vertex b.2.1.val) V.radius (hstart b)
 have hex (b : Pair) := Metric.eventually_nhds_iff.mp (hevent b)
 choose radius hpos hprop using hex
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun b _ => hpos b)
 refine ⟨δ,hδ,?_⟩
 intro ε hε j k hjk f
 exact hprop ⟨j,⟨k,hjk⟩,f⟩ (by simpa [Real.dist_eq] using hε.trans (hbound ⟨j,⟨k,hjk⟩,f⟩ (Finset.mem_univ _)))
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
open scoped Topology
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem QgJ [Fintype Vertex] [Fintype Edge] (hnorm : Xp D) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, |ε|<δ → ∀ j (f : Qv graph j) e (i : Fin (V.pieces e)),
   ¬ (e=f.val ∧ i.val=V.Wv j f) →
   ¬ Xg (V.vertices e i.val) (V.vertices e (i.val+1))
    (C.Xf j f ε) (C.ZS j f ε) := by
 classical
 let Bad := Σ j : Vertex, Σ f : Qv graph j, Σ e : Edge,
  {i : Fin (V.pieces e) // ¬ (e=f.val ∧ i.val=V.Wv j f)}
 have hnot (b : Bad) : ¬ Xg
   (V.vertices b.2.2.1 b.2.2.2.val.val) (V.vertices b.2.2.1 (b.2.2.2.val.val+1))
   (V.QW b.1 b.2.1) (V.QW b.1 b.2.1) := by
  rintro ⟨s,hs,t,ht,he⟩
  have he0 : Qk (V.QW b.1 b.2.1) (V.QW b.1 b.2.1) t=V.QW b.1 b.2.1 := by
   unfold Qk
   rw [← add_smul]
   simp
  rw [he0] at he
  have hx : V.QW b.1 b.2.1 ∈
    segment ℝ (V.vertices b.2.2.1 b.2.2.2.val.val) (V.vertices b.2.2.1 (b.2.2.2.val.val+1)) := by
   rw [← Path.range_segment]
   refine ⟨⟨s,hs⟩,?_⟩
   simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using he
  exact b.2.2.2.property (V.Qk9 hnorm b.1 b.2.1 b.2.2.1 b.2.2.2.val hx)
 have hevent (b : Bad) := QgF
  (V.vertices b.2.2.1 b.2.2.2.val.val) (V.vertices b.2.2.1 (b.2.2.2.val.val+1))
  (V.QW b.1 b.2.1) (V.QW b.1 b.2.1) (C.Xf b.1 b.2.1) (C.ZS b.1 b.2.1)
  (C.QeI b.1 b.2.1).continuousAt (C.Qhk b.1 b.2.1).continuousAt
  (C.QhI b.1 b.2.1) (C.Qkp b.1 b.2.1) (hnot b)
 have hex (b : Bad) := Metric.eventually_nhds_iff.mp (hevent b)
 choose radius hpos hprop using hex
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun b _ => hpos b)
 refine ⟨δ,hδ,?_⟩
 intro ε hε j f e i hi
 exact hprop ⟨j,f,e,⟨i,hi⟩⟩ (by simpa [Real.dist_eq] using hε.trans (hbound ⟨j,f,e,⟨i,hi⟩⟩ (Finset.mem_univ _)))
theorem QdP [Fintype Vertex] [Fintype Edge] (hnorm : Xp D) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε|<δ → ∀ j (f : Qv graph j) e (i : Fin (V.pieces e)),
   ¬ Xg (V.vertices e i.val) (V.vertices e (i.val+1))
    (C.Xf j f ε) (C.ZS j f ε) := by
 obtain ⟨δ,hδ,hh⟩ := C.QgJ hnorm
 refine ⟨δ,hδ,?_⟩
 intro ε hε hsmall j f e i
 by_cases hi : e=f.val ∧ i.val=V.Wv j f
 ·rcases hi with ⟨rfl,hi⟩
  simpa only [hi] using C.Qh1 j f ε hε
 ·exact hh ε hsmall j f e i hi
end Qd.Ql
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
theorem QaL (z a b : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2) :
  segment ℝ a b ⊆ QZ z r := by
 intro x hx
 rw [← Path.range_segment] at hx
 obtain ⟨t,rfl⟩ := hx
 change Qa (Path.segment a b t-z) ≤ r^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 have he : Qa (Qk a b t.val-z)=
   (1-t.val)*Qa (a-z)+t.val*Qa (b-z)-
    t.val*(1-t.val)*Qa (b-a) := by
  dsimp [Qa,Qk]
  ring
 change Qa (Qk a b t.val-z) ≤ r^2
 rw [he,ha,hb]
 have hnon : 0 ≤ t.val*(1-t.val)*Qa (b-a) := by
  have ht0 := t.property.1
  have ht1 := sub_nonneg.mpr t.property.2
  dsimp [Qa]
  positivity
 linarith
theorem Qex (z a b x : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (hx : x ∈ segment ℝ a b) (hboundary : Qa (x-z)=r^2) : x=a ∨ x=b := by
 by_cases hab : a=b
 ·subst b
  exact Or.inl (by simpa only [segment_same,Set.mem_singleton_iff] using hx)
 ·rw [← Path.range_segment] at hx
  obtain ⟨t,rfl⟩ := hx
  by_cases ht0 : t.val=0
  ·left
   simp only [Path.segment_apply,AffineMap.lineMap_apply_module,ht0,sub_zero,one_smul,zero_smul,add_zero]
  ·by_cases ht1 : t.val=1
   ·right
    simp only [Path.segment_apply,AffineMap.lineMap_apply_module,ht1,sub_self,one_smul,zero_smul,zero_add]
   ·have hstrict := QdW z a b r ha hb hab t.val
     ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),lt_of_le_of_ne t.property.2 ht1⟩
    have hb' : Qa (Qk a b t.val-z)=r^2 := by
     simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hboundary
    rw [hb'] at hstrict
    exact False.elim (lt_irrefl _ hstrict)
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
theorem Qm2 (C : Ql V) (j : Vertex) : Function.Injective (V.QW j) := by
 intro e f he
 apply C.Qe7 j
 apply QhP
 apply QdJ (D.vertex j) (C.frame j) (C.Qen j)
 simpa only [C.Qd2] using he
theorem Qiv [Fintype Vertex] [Fintype Edge] :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε|<δ → ∀ j : Vertex,
   (∀ e f : Qv graph j, V.QW j e ≠ C.Xf j f ε) ∧
   Function.Injective (fun e : Qv graph j => C.Xf j e ε) := by
 classical
 choose radius hpos hprop using C.Qhi
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun j _ => hpos j)
 exact ⟨δ,hδ,fun ε hε hsmall j => hprop j ε hε (hsmall.trans (hbound j (Finset.mem_univ _)))⟩
theorem Qjv [Fintype Vertex] [Fintype Edge] (_C : Ql V) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, |ε|<δ → ∀ j (e : Qv graph j), |V.Qat j e*ε|<1 := by
 let Spoke := Σ j : Vertex, Qv graph j
 obtain ⟨δ,hδ,hbound⟩ := Qir
  (fun s : Spoke => V.Qat s.1 s.2) (fun _ => (1 : ℝ)) (by intro s; norm_num)
 exact ⟨δ,hδ,fun ε hε j e => hbound ε hε ⟨j,e⟩⟩
theorem QiM [Fintype Vertex] [Fintype Edge] :
  ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0<t → t<δ → ∀ j (a b c d : Qv graph j),
   a ≠ b → c ≠ d →
   (Qt (V.QW j a) (V.QW j b) (C.Xf j c t) (C.Xf j d t)+
    Qt (V.QW j a) (V.QW j b) (C.Xf j c (-t)) (C.Xf j d (-t)))/2 =
   Xt (C.node j a) (C.node j b) (C.node j c) (C.node j d) := by
 classical
 choose radius hpos hprop using C.Qi2
 obtain ⟨δ,hδ,hbound⟩ := Xx Finset.univ radius (fun j _ => hpos j)
 exact ⟨δ,hδ,fun t ht hsmall j => hprop j t ht (hsmall.trans (hbound j (Finset.mem_univ _)))⟩
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
theorem Qj0 (j : Vertex) (a b c d : Qv graph j)
  (ε : ℝ) (hsmall : ∀ e : Qv graph j, |V.Qat j e*ε|≤1)
  (hsep : ∀ e f : Qv graph j, V.QW j e ≠ C.Xf j f ε)
  (hinj : Function.Injective (fun e : Qv graph j => C.Xf j e ε))
  (hab : a ≠ b) (hcd : c ≠ d) :
  Q8 (V.QW j a) (V.QW j b) (C.Xf j c ε) (C.Xf j d ε) :=
 QcA (D.vertex j) _ _ _ _ V.radius
  (V.ZJ j a) (V.ZJ j b)
  (C.Qbz j c ε (hsmall c)) (C.Qbz j d ε (hsmall d))
  ((C.Qm2 j).ne hab) (hinj.ne hcd) (hsep a c) (hsep a d) (hsep b c) (hsep b d)
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
namespace Qn
variable {D : Qc.ContinuousDrawing graph} (V : Qn D)
theorem QlB (j : Vertex) (e : Edge) (x : Plane)
  (hx : x ∈ Set.range (V.path e)) (hmem : x ∈ QZ (D.vertex j) V.radius) :
  ∃ f : Qv graph j, x=V.QW j f := by
 rcases V.Qmv j e x hx with ⟨hj,he⟩ | ⟨hj,he⟩ | hout
 ·refine ⟨⟨e,Or.inl hj⟩,?_⟩
  simpa only [QW,XE,if_pos hj,Zu] using he
 ·have hnot : j ≠ (graph.src e) := by
   intro hh
   exact (graph.loopless e) (hh.symm.trans hj)
  refine ⟨⟨e,Or.inr hj⟩,?_⟩
  simpa only [QW,XE,if_neg hnot,ZF] using he
 ·exact False.elim (not_lt_of_ge hmem hout)
end Qn
namespace Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
theorem Qi4 (j : Vertex) (c d : Qv graph j)
  (ε : ℝ) (hc : |V.Qat j c*ε|≤1) (hd : |V.Qat j d*ε|≤1)
  (hsep : ∀ f g : Qv graph j, V.QW j f ≠ C.Xf j g ε)
  (e : Edge) (i : Fin (V.pieces e)) :
  ¬ Xg (V.vertices e i.val) (V.vertices e (i.val+1))
   (C.Xf j c ε) (C.Xf j d ε) := by
 intro hmeet
 obtain ⟨x,hx,hy⟩ := (Qbu _ _ _ _).mp hmeet
 have hcirclec := C.Qbz j c ε hc
 have hcircled := C.Qbz j d ε hd
 have hmem := QaL (D.vertex j) _ _ V.radius hcirclec hcircled hy
 obtain ⟨f,hf⟩ := V.QlB j e x (V.Qcn e i.val i.isLt hx) hmem
 have hboundary : Qa (x-D.vertex j)=V.radius^2 := by rw [hf,V.ZJ]
 rcases Qex (D.vertex j) _ _ x V.radius hcirclec hcircled hy hboundary with h | h
 ·exact hsep f c (hf.symm.trans h)
 ·exact hsep f d (hf.symm.trans h)
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QeR (z a b c d : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (hout : segment ℝ c d ⊆ {x | r^2 < Qa (x-z)}) : ¬ Xg a b c d := by
 intro hh
 obtain ⟨x,hx,hy⟩ := (Qbu _ _ _ _).mp hh
 have hle := QaL z a b r ha hb hx
 have hlt : r^2 < Qa (x-z) := hout hy
 change Qa (x-z) ≤ r^2 at hle
 exact not_lt_of_ge hle hlt
namespace Ql
variable {D : Qc.ContinuousDrawing graph} {V : Qn D}
 (C : Ql V)
theorem Qd3 (j k : Vertex) (hjk : j ≠ k)
  (a b : Qv graph j) (c d : Qv graph k) (ε : ℝ)
  (hc : |V.Qat k c*ε|≤1) (hd : |V.Qat k d*ε|≤1) :
  ¬ Xg (V.QW j a) (V.QW j b) (C.Xf k c ε) (C.Xf k d ε) := by
 apply QdE
 exact (V.ZV j k hjk).mono
  (QaL _ _ _ _ (V.ZJ j a) (V.ZJ j b))
  (QaL _ _ _ _ (C.Qbz k c ε hc) (C.Qbz k d ε hd))
theorem Qgf (j : Vertex) (a b f : Qv graph j)
  (ε : ℝ) (hne : ε ≠ 0) (hsmall : |V.Qat j f*ε|<1)
  (ha : V.QW j a ≠ C.Xf j f ε) (hb : V.QW j b ≠ C.Xf j f ε) :
  ¬ Xg (V.QW j a) (V.QW j b) (C.Xf j f ε) (C.ZS j f ε) := by
 rintro ⟨s,hs,t,ht,he⟩
 have hx : Qk (V.QW j a) (V.QW j b) s ∈ segment ℝ (V.QW j a) (V.QW j b) := by
  rw [← Path.range_segment]
  exact ⟨⟨s,hs⟩,by simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk]⟩
 have hinside := QaL (D.vertex j) _ _ V.radius
  (V.ZJ j a) (V.ZJ j b) hx
 by_cases htp : 0<t
 ·have hout := C.QjG j f ε hsmall hne t htp
  rw [← he] at hout
  exact not_lt_of_ge hinside hout
 ·have ht0 : t=0 := by linarith [ht.1]
  rw [ht0,Qbl] at he
  have hboundary : Qa (Qk (V.QW j a) (V.QW j b) s-D.vertex j)=V.radius^2 := by
   rw [he]
   exact C.Qbz j f ε hsmall.le
  rcases Qex (D.vertex j) _ _ _ V.radius
   (V.ZJ j a) (V.ZJ j b) hx hboundary with h | h
  ·exact ha (h.symm.trans he)
  ·exact hb (h.symm.trans he)
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem Qgy [Fintype Vertex] [Fintype Edge] (hnorm : Xp D) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε|<δ →
   (∀ j (f : Qv graph j) e (i : Fin (V.pieces e)),
    ¬ Xg (V.vertices e i.val) (V.vertices e (i.val+1))
     (C.Xf j f ε) (C.ZS j f ε)) ∧
   (∀ j (c d : Qv graph j) e (i : Fin (V.pieces e)),
    ¬ Xg (V.vertices e i.val) (V.vertices e (i.val+1))
     (C.Xf j c ε) (C.Xf j d ε)) ∧
   (∀ j (a b : Qv graph j) e (i : Fin (V.pieces e)),
    ¬ Xg (V.QW j a) (V.QW j b)
     (Xj (V.vertices e) (V.pieces e) ε i.val)
     (Xj (V.vertices e) (V.pieces e) ε (i.val+1))) ∧
   (∀ j k (a b : Qv graph j) (f : Qv graph k),
    ¬ Xg (V.QW j a) (V.QW j b)
     (C.Xf k f ε) (C.ZS k f ε)) ∧
   (∀ j k (a b : Qv graph j) (c d : Qv graph k), a ≠ b → c ≠ d →
    Q8 (V.QW j a) (V.QW j b) (C.Xf k c ε) (C.Xf k d ε)) ∧
   (∀ j k, j ≠ k → ∀ (a b : Qv graph j) (c d : Qv graph k),
    ¬ Xg (V.QW j a) (V.QW j b) (C.Xf k c ε) (C.Xf k d ε)) := by
 obtain ⟨δ₀,hδ₀,htracks⟩ := V.QiL
 obtain ⟨δ₁,hδ₁,hconnectors⟩ := C.QdP hnorm
 obtain ⟨δ₂,hδ₂,hother⟩ := C.QgI
 obtain ⟨δ₃,hδ₃,hseparate⟩ := C.Qiv
 obtain ⟨δ₄,hδ₄,hscale⟩ := C.Qjv
 let δ := min δ₀ (min δ₁ (min δ₂ (min δ₃ δ₄)))
 have hδ : 0<δ := lt_min hδ₀ (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)))
 have hb₀ : δ≤δ₀ := min_le_left _ _
 have hb₁ : δ≤δ₁ := (min_le_right _ _).trans (min_le_left _ _)
 have hb₂ : δ≤δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
 have hb₃ : δ≤δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
 have hb₄ : δ≤δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
 refine ⟨δ,hδ,?_⟩
 intro ε hε hsmall
 have hs := hscale ε (hsmall.trans_le hb₄)
 have hsep := hseparate ε hε (hsmall.trans_le hb₃)
 refine ⟨hconnectors ε hε (hsmall.trans_le hb₁),?_,?_,?_,?_,?_⟩
 ·intro j c d e i
  exact C.Qi4 j c d ε (hs j c).le (hs j d).le (hsep j).1 e i
 ·intro j a b e i
  exact QeR (D.vertex j) _ _ _ _ V.radius
   (V.ZJ j a) (V.ZJ j b) (htracks ε hε (hsmall.trans_le hb₀) j e i)
 ·intro j k a b f
  by_cases hjk : j=k
  ·subst k
   exact C.Qgf j a b f ε hε (hs j f) ((hsep j).1 a f) ((hsep j).1 b f)
  ·exact QeR (D.vertex j) _ _ _ _ V.radius
    (V.ZJ j a) (V.ZJ j b)
    (hother ε (hsmall.trans_le hb₂) k j (Ne.symm hjk) f)
 ·intro j k a b c d hab hcd
  by_cases hjk : j=k
  ·subst k
   exact C.Qj0 j a b c d ε (fun e => (hs j e).le) (hsep j).1 (hsep j).2 hab hcd
  ·exact Qai _ _ _ _
    (C.Qd3 j k hjk a b c d ε (hs k c).le (hs k d).le)
 ·intro j k hjk a b c d
  exact C.Qd3 j k hjk a b c d ε (hs k c).le (hs k d).le
end Qd.Ql
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open SimpleGraph
open scoped BigOperators
end Zarankiewicz
end
end Qo
end
section
namespace Qo
namespace Zarankiewicz
open scoped BigOperators
theorem Qiw {A : Type*} [AddCommGroup A] (f : ℕ → A) (N : ℕ)
  (hN : f N=f 0) : (∑ i ∈ Finset.range N, f (i+1))=∑ i ∈ Finset.range N, f i := by
 apply add_right_cancel (b := f 0)
 calc
  _ = ∑ i ∈ Finset.range (N+1), f i := (Finset.sum_range_succ' f N).symm
  _ = _ := by rw [Finset.sum_range_succ,hN]
theorem Qfb {A B : Type*} (d : ℕ → A) (f : ℕ → B)
  (N K : ℕ) (hK : f K=f 0) (H : A → B → ℝ) :
  (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, H (d i) (f (j+1)))=
   ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, H (d i) (f j) := by
 apply Finset.sum_congr rfl
 intro i hi
 exact Qiw (fun j => H (d i) (f j)) K (congrArg (H (d i)) hK)
theorem Qfn {A B : Type*} (d : ℕ → A) (f : ℕ → B)
  (N K : ℕ) (hN : d N=d 0) (H : A → B → ℝ) :
  (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, H (d (i+1)) (f j))=
   ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, H (d i) (f j) :=
 Qiw (fun i => ∑ j ∈ Finset.range K, H (d i) (f j)) N
  (congrArg (fun a => ∑ j ∈ Finset.range K, H a (f j)) hN)
end Zarankiewicz
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ}
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qn
variable {m n : ℕ} {D : ContinuousDrawing m n} (V : Qn D)
def QW (j : QV m n) (e : Qv j) : Plane :=
 XE D V.chain V.radius j e
end Zarankiewicz.Qn
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
variable {m n : ℕ} {D : ContinuousDrawing m n}
structure Ql (V : Qn D) where
 frame : QV m n → Plane
 Qen : ∀ j, frame j ≠ 0
 Qit : ∀ j, Qa (frame j)=V.radius^2
 node : ∀ j, Qv j → ℝ
 Qe7 : ∀ j, Function.Injective (node j)
 Qd2 : ∀ j e, QI (D.vertex j) (frame j) (Qy (node j e))=V.QW j e
namespace Ql
variable {V : Qn D} (C : Ql V)
end Ql
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qn
variable {m n : ℕ} {D : ContinuousDrawing m n} (V : Qn D)
end Zarankiewicz.Qn
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
namespace Qn
variable {m n : ℕ} {D : ContinuousDrawing m n} (V : Qn D)
end Qn
namespace Ql
variable {m n : ℕ} {D : ContinuousDrawing m n} {V : Qn D}
 (C : Ql V)
end Ql
end Zarankiewicz
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
open scoped BigOperators
variable {O T : Set Plane} {a b c d : Plane}
theorem Qj1 (P : Qe O a b) (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T) :
  Qm P.vertices (single T c d hc hcd).vertices P.pieces 1=
   ∑ i ∈ Finset.range P.pieces, Qt (P.vertices i) (P.vertices (i+1)) c d := by
 simp [Qm,single]
theorem Qkq (P : Qe O a b) (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T) :
  Qm (single T c d hc hcd).vertices P.vertices 1 P.pieces=
   ∑ i ∈ Finset.range P.pieces, Qt c d (P.vertices i) (P.vertices (i+1)) := by
 simp [Qm,single]
theorem Qel (P : Qe O a b) (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T)
  (h : ∀ i : Fin P.pieces, Q8 (P.vertices i.val) (P.vertices (i.val+1)) c d) :
  P.XB (single T c d hc hcd) := by
 intro i j
 have hj : j.val=0 := by have hj : j.val<1 := j.isLt; omega
 simpa [single,hj] using h i
theorem Qla (P : Qe O a b) (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T)
  (h : ∀ i : Fin P.pieces, Q8 c d (P.vertices i.val) (P.vertices (i.val+1))) :
  (single T c d hc hcd).XB P :=
 P.QbW _ (P.Qel hc hcd (fun i => QaC _ _ _ _ (h i)))
theorem Qey (P : Qe O a b) (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T)
  (h : ∀ i : Fin P.pieces, ¬ Xg (P.vertices i.val) (P.vertices (i.val+1)) c d) :
  Qm P.vertices (single T c d hc hcd).vertices P.pieces 1=0 := by
 rw [P.Qj1]
 apply Finset.sum_eq_zero
 intro i hi
 exact Qan _ _ _ _ (h ⟨i,Finset.mem_range.mp hi⟩)
theorem QfT (ha : a ∈ O) (hab : segment ℝ a b ⊆ O)
  (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T) :
  Qm (single O a b ha hab).vertices (single T c d hc hcd).vertices 1 1=
   Qt a b c d := by simp [Qm,single]
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz.Qe
open scoped BigOperators
variable {O T : Set Plane} {a b c d : Plane}
theorem Qgz (ha : a ∈ O) (hab : segment ℝ a b ⊆ O)
  (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T) (h : Q8 a b c d) :
  (single O a b ha hab).XB (single T c d hc hcd) := by
 intro i j
 have hi : i.val=0 := by have hh : i.val<1 := i.isLt; omega
 have hj : j.val=0 := by have hh : j.val<1 := j.isLt; omega
 simpa [single,hi,hj] using h
theorem QiN (P : Qe O a b) (hc : c ∈ T) (hcd : segment ℝ c d ⊆ T)
  (h : ∀ i : Fin P.pieces, ¬ Xg c d (P.vertices i.val) (P.vertices (i.val+1))) :
  Qm (single T c d hc hcd).vertices P.vertices 1 P.pieces=0 := by
 rw [P.Qkq]
 apply Finset.sum_eq_zero
 intro i hi
 exact Qan _ _ _ _ (h ⟨i,Finset.mem_range.mp hi⟩)
end Zarankiewicz.Qe
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem QfE [Fintype Vertex] [Fintype Edge] (hnorm : Xp D)
  (hstraight : Xr D) (htrans : Xw D) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε|<δ → ∀ e f : Edge,
   (V.Zv e).XB (C.XF f ε) ∧
   Qm (V.Zv e).vertices (C.XF f ε).vertices
    (V.Zv e).pieces (C.XF f ε).pieces=V.ZD e f := by
 obtain ⟨δ₀,hδ₀,hT⟩ := V.Qe8 hnorm hstraight htrans
 obtain ⟨δ₁,hδ₁,hI⟩ := V.QgW hnorm hstraight htrans
 obtain ⟨δ₂,hδ₂,hC⟩ := C.QdP hnorm
 let δ := min δ₀ (min δ₁ δ₂)
 have hδ : 0<δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
 have hb₀ : δ≤δ₀ := min_le_left _ _
 have hb₁ : δ≤δ₁ := (min_le_right _ _).trans (min_le_left _ _)
 have hb₂ : δ≤δ₂ := (min_le_right _ _).trans (min_le_right _ _)
 refine ⟨δ,hδ,?_⟩
 intro ε hε hsmall e f
 have hconn (j : Vertex) (g : Qv graph j) :
   (V.Zv e).XB (C.Qal j g ε) := by
  apply Qe.Qel
  intro i
  exact Qai _ _ _ _ (hC ε hε (hsmall.trans_le hb₂) j g e i)
 have hmid : (V.Zv e).XB (C.QcG f ε) := by
  intro i j
  exact (hT ε hε (hsmall.trans_le hb₀) e f i j).1
 have hzero (j : Vertex) (g : Qv graph j) :
   Qm (V.Zv e).vertices (C.Qal j g ε).vertices (V.Zv e).pieces 1=0 := by
  apply Qe.Qey
  intro i
  exact hC ε hε (hsmall.trans_le hb₂) j g e i
 constructor
 ·change (V.Zv e).XB
   (((C.Qal ((graph.src f)) (V.Qa2 f) ε).join (C.QcG f ε)).join
    (C.Qal ((graph.dst f)) (V.QaE f) ε).reverse)
  apply Qe.Qbv
  ·exact Qe.Qbv _ _ _ (hconn _ _) hmid
  ·exact (V.Zv e).QbA _ (hconn _ _)
 ·rw [C.Qdj,hzero,hzero,zero_add,sub_zero]
  exact hI ε hε (hsmall.trans_le hb₁) e f
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem Qkr [Fintype Vertex] [Fintype Edge] (hnorm : Xp D) :
  ∃ δ : ℝ, 0<δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε|<δ →
   (∀ j (a b : Qv graph j) e,
    (V.Zw j a b).XB (C.XF e ε) ∧
    Qm (V.Zw j a b).vertices (C.XF e ε).vertices
     (V.Zw j a b).pieces (C.XF e ε).pieces=0) ∧
   (∀ j (a b : Qv graph j) e,
    (V.Zv e).XB (C.XG j a b ε) ∧
    Qm (V.Zv e).vertices (C.XG j a b ε).vertices
     (V.Zv e).pieces (C.XG j a b ε).pieces=0) := by
 obtain ⟨δ,hδ,hh⟩ := C.Qgy hnorm
 refine ⟨δ,hδ,?_⟩
 intro ε hε hsmall
 obtain ⟨hTC,hTChord,hChordT,hChordC,hChordChord,hOther⟩ := hh ε hε hsmall
 constructor
 ·intro j a b e
  have hconn (k : Vertex) (f : Qv graph k) :
    (V.Zw j a b).XB (C.Qal k f ε) := by
   apply Qe.Qgz
   exact Qai _ _ _ _ (hChordC j k a b f)
  have hmid : (V.Zw j a b).XB (C.QcG e ε) := by
   apply Qe.Qla
   intro i
   exact Qai _ _ _ _ (hChordT j a b e i)
  have hzconn (k : Vertex) (f : Qv graph k) :
    Qm (V.Zw j a b).vertices (C.Qal k f ε).vertices 1 1=0 := by
   rw [Qn.Zw,Qal,Qe.QfT]
   exact Qan _ _ _ _ (hChordC j k a b f)
  have hzmid : Qm (V.Zw j a b).vertices
    (Xj (V.vertices e) (V.pieces e) ε) 1 (V.pieces e)=0 := by
   apply (C.QcG e ε).QiN
   intro i
   exact hChordT j a b e i
  constructor
  ·change (V.Zw j a b).XB
    (((C.Qal ((graph.src e)) (V.Qa2 e) ε).join (C.QcG e ε)).join
     (C.Qal ((graph.dst e)) (V.QaE e) ε).reverse)
   apply Qe.Qbv
   ·exact Qe.Qbv _ _ _ (hconn _ _) hmid
   ·exact (V.Zw j a b).QbA _ (hconn _ _)
  ·change Qm (V.Zw j a b).vertices (C.XF e ε).vertices 1 _=0
   rw [C.Qdj,hzconn,hzconn,hzmid]
   norm_num
 ·intro j a b e
  constructor
  ·apply Qe.Qel
   intro i
   exact Qai _ _ _ _ (hTChord j a b e i)
  ·apply Qe.Qey
   intro i
   exact hTChord j a b e i
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem Qem (j k : Vertex) (a b : Qv graph j)
  (c d : Qv graph k) (ε : ℝ) :
  Qm (V.Zw j a b).vertices (C.XG k c d ε).vertices 1 1=
   Qt (V.QW j a) (V.QW j b) (C.Xf k c ε) (C.Xf k d ε) := by
 rw [Qn.Zw,XG,Qe.QfT]
theorem Qd4 [Fintype Vertex] [Fintype Edge] (hnorm : Xp D) :
  ∃ δ : ℝ, 0<δ ∧
   (∀ ε : ℝ, ε ≠ 0 → |ε|<δ → ∀ j k (a b : Qv graph j) (c d : Qv graph k),
    a ≠ b → c ≠ d → (V.Zw j a b).XB (C.XG k c d ε)) ∧
   (∀ ε : ℝ, ε ≠ 0 → |ε|<δ → ∀ j k, j ≠ k → ∀ (a b : Qv graph j) (c d : Qv graph k),
    Qm (V.Zw j a b).vertices (C.XG k c d ε).vertices 1 1=0) ∧
   (∀ t : ℝ, 0<t → t<δ → ∀ j (a b c d : Qv graph j), a ≠ b → c ≠ d →
    (Qm (V.Zw j a b).vertices (C.XG j c d t).vertices 1 1+
     Qm (V.Zw j a b).vertices (C.XG j c d (-t)).vertices 1 1)/2=
      Xt (C.node j a) (C.node j b) (C.node j c) (C.node j d)) := by
 obtain ⟨δ₀,hδ₀,hgeo⟩ := C.Qgy hnorm
 obtain ⟨δ₁,hδ₁,havg⟩ := C.QiM
 refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_,?_,?_⟩
 ·intro ε hε hsmall j k a b c d hab hcd
  have hh := (hgeo ε hε (hsmall.trans_le (min_le_left _ _))).2.2.2.2.1 j k a b c d hab hcd
  exact Qe.Qgz _ _ _ _ hh
 ·intro ε hε hsmall j k hjk a b c d
  rw [C.Qem]
  exact Qan _ _ _ _
   ((hgeo ε hε (hsmall.trans_le (min_le_left _ _))).2.2.2.2.2 j k hjk a b c d)
 ·intro t ht hsmall j a b c d hab hcd
  rw [C.Qem,C.Qem]
  exact havg t ht (hsmall.trans_le (min_le_right _ _)) j a b c d hab hcd
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem Qlb {ε : ℝ} (a b : QD graph)
  (h : ∀ e f, (V.Zv e).XB (C.XF f ε) ∧
   Qm (V.Zv e).vertices (C.XF f ε).vertices
    (V.Zv e).pieces (C.XF f ε).pieces=V.ZD e f) :
  (V.WX a).XB (C.Wr b ε) ∧
   Qm (V.WX a).vertices (C.Wr b ε).vertices
    (V.WX a).pieces (C.Wr b ε).pieces=
     WA a*WA b*V.ZD (QD.edge a) (QD.edge b) := by
 rcases Qep a with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;>
  rcases Qep b with ⟨f,rfl⟩ | ⟨f,rfl⟩
 ·obtain ⟨hT,hI⟩ := h e f
  refine ⟨hT,?_⟩
  change Qm (V.Zv e).vertices (C.XF f ε).vertices
   (V.Zv e).pieces (C.XF f ε).pieces=1*1*V.ZD e f
  simpa only [one_mul] using hI
 ·obtain ⟨hT,hI⟩ := h e f
  refine ⟨(V.Zv e).QbA _ hT,?_⟩
  change Qm (V.Zv e).vertices (C.XF f ε).reverse.vertices
   (V.Zv e).pieces (C.XF f ε).reverse.pieces=1*(-1)*V.ZD e f
  rw [Qe.Qcb,hI]
  ring
 ·obtain ⟨hT,hI⟩ := h e f
  refine ⟨(V.Zv e).QcP _ hT,?_⟩
  change Qm (V.Zv e).reverse.vertices (C.XF f ε).vertices
   (V.Zv e).reverse.pieces (C.XF f ε).pieces=(-1)*1*V.ZD e f
  rw [Qe.Qcp,hI]
  ring
 ·obtain ⟨hT,hI⟩ := h e f
  refine ⟨(V.Zv e).reverse.QbA _
   ((V.Zv e).QcP _ hT),?_⟩
  change Qm (V.Zv e).reverse.vertices (C.XF f ε).reverse.vertices
   (V.Zv e).reverse.pieces (C.XF f ε).reverse.pieces=(-1)*(-1)*V.ZD e f
  rw [Qe.Qcp,Qe.Qcb,hI]
  ring
theorem QkM {ε : ℝ} (j : Vertex) (a b : Qv graph j)
  (d : QD graph)
  (h : ∀ e, (V.Zw j a b).XB (C.XF e ε) ∧
   Qm (V.Zw j a b).vertices (C.XF e ε).vertices
    (V.Zw j a b).pieces (C.XF e ε).pieces=0) :
  (V.Zw j a b).XB (C.Wr d ε) ∧
   Qm (V.Zw j a b).vertices (C.Wr d ε).vertices
    (V.Zw j a b).pieces (C.Wr d ε).pieces=0 := by
 rcases Qep d with ⟨e,rfl⟩ | ⟨e,rfl⟩
 ·exact h e
 ·obtain ⟨hT,hI⟩ := h e
  refine ⟨(V.Zw j a b).QbA _ hT,?_⟩
  change Qm (V.Zw j a b).vertices (C.XF e ε).reverse.vertices
   (V.Zw j a b).pieces (C.XF e ε).reverse.pieces=0
  rw [Qe.Qcb,hI,neg_zero]
theorem QkN {ε : ℝ} (j : Vertex) (a b : Qv graph j)
  (d : QD graph)
  (h : ∀ e, (V.Zv e).XB (C.XG j a b ε) ∧
   Qm (V.Zv e).vertices (C.XG j a b ε).vertices
    (V.Zv e).pieces (C.XG j a b ε).pieces=0) :
  (V.WX d).XB (C.XG j a b ε) ∧
   Qm (V.WX d).vertices (C.XG j a b ε).vertices
    (V.WX d).pieces (C.XG j a b ε).pieces=0 := by
 rcases Qep d with ⟨e,rfl⟩ | ⟨e,rfl⟩
 ·exact h e
 ·obtain ⟨hT,hI⟩ := h e
  refine ⟨(V.Zv e).QcP _ hT,?_⟩
  change Qm (V.Zv e).reverse.vertices (C.XG j a b ε).vertices
   (V.Zv e).reverse.pieces (C.XG j a b ε).pieces=0
  rw [Qe.Qcp,hI,neg_zero]
theorem Qh3 [Fintype Vertex] [Fintype Edge] (hnorm : Xp D)
  (hstraight : Xr D) (htrans : Xw D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
   (∀ a b : QD graph,
    (V.WX a).XB (C.Wr b ε) ∧
    Qm (V.WX a).vertices (C.Wr b ε).vertices
     (V.WX a).pieces (C.Wr b ε).pieces=
      WA a*WA b*V.ZD (QD.edge a) (QD.edge b)) ∧
   (∀ j (a b : Qv graph j) d,
    (V.Zw j a b).XB (C.Wr d ε) ∧
    Qm (V.Zw j a b).vertices (C.Wr d ε).vertices
     (V.Zw j a b).pieces (C.Wr d ε).pieces=0) ∧
   (∀ j (a b : Qv graph j) d,
    (V.WX d).XB (C.XG j a b ε) ∧
    Qm (V.WX d).vertices (C.XG j a b ε).vertices
     (V.WX d).pieces (C.XG j a b ε).pieces=0) := by
 obtain ⟨δ₀,hδ₀,h₀⟩ := C.QfE hnorm hstraight htrans
 obtain ⟨δ₁,hδ₁,h₁⟩ := C.Qkr hnorm
 refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
 intro ε hε hs
 have he := h₀ ε hε (hs.trans_le (min_le_left _ _))
 obtain ⟨hcd,hdc⟩ := h₁ ε hε (hs.trans_le (min_le_right _ _))
 exact ⟨fun a b => C.Qlb a b he,
  fun j a b d => C.QkM j a b d (hcd j a b),
  fun j a b d => C.QkN j a b d (hdc j a b)⟩
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
namespace Qe
variable {O T : Set Plane} {a b c d e f : Plane}
theorem Qlc (P : Qe O a b) (Q : Qe O b c)
  (R : Qe T d e) (S : Qe T e f) :
  Qm (P.join Q).vertices (R.join S).vertices (P.join Q).pieces (R.join S).pieces=
   Qm P.vertices R.vertices P.pieces R.pieces+
   Qm P.vertices S.vertices P.pieces S.pieces+
   Qm Q.vertices R.vertices Q.pieces R.pieces+
   Qm Q.vertices S.vertices Q.pieces S.pieces := by
 rw [Zarankiewicz.Qe.Qhj,
  Zarankiewicz.Qe.QcO,
  Zarankiewicz.Qe.QcO]
 ring
theorem QlZ (P : Qe O a b) (Q : Qe O b c)
  (R : Qe T d e) (S : Qe T e f)
  (hPR : P.XB R) (hPS : P.XB S) (hQR : Q.XB R) (hQS : Q.XB S) :
  (P.join Q).XB (R.join S) :=
 P.QfC Q (R.join S)
  (R.Qbv S P hPR hPS) (R.Qbv S Q hQR hQS)
end Qe
namespace Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
def QaU (d f : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst)
  (i j : ℕ) (ε : ℝ) : ℝ :=
 Qm (V.Zw (d i).snd (Zd (d i)) (Ws d hd i)).vertices
  (C.XG (f j).snd (Zd (f j)) (Ws f hf j) ε).vertices 1 1
theorem Qj2 [Fintype Vertex] [Fintype Edge] (hnorm : Xp D)
  (hstraight : Xr D) (htrans : Xw D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
   ∀ (d f : ℕ → QD graph)
    (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst) (i j : ℕ),
   QD.edge (d (i+1)) ≠ QD.edge (d i) →
   QD.edge (f (j+1)) ≠ QD.edge (f j) →
   (V.QbL d hd i).XB (C.QaW f hf ε j) ∧
   Qm (V.QbL d hd i).vertices (C.QaW f hf ε j).vertices
    (V.QbL d hd i).pieces (C.QaW f hf ε j).pieces=
     WA (d i)*WA (f j)*
      V.ZD (QD.edge (d i)) (QD.edge (f j))+
       C.QaU d f hd hf i j ε := by
 obtain ⟨δ₀,hδ₀,h₀⟩ := C.Qh3 hnorm hstraight htrans
 obtain ⟨δ₁,hδ₁,h₁,-,-⟩ := C.Qd4 hnorm
 refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
 intro ε hε hs d f hd hf i j hdi hfj
 obtain ⟨hdd,hcd,hdc⟩ := h₀ ε hε (hs.trans_le (min_le_left _ _))
 have hcc := h₁ ε hε (hs.trans_le (min_le_right _ _))
  (d i).snd (f j).snd (Zd (d i)) (Ws d hd i)
   (Zd (f j)) (Ws f hf j)
    (QgH d hd i hdi) (QgH f hf j hfj)
 obtain ⟨hDD,hDI⟩ := hdd (d i) (f j)
 obtain ⟨hCD,hCI⟩ := hcd (d i).snd (Zd (d i)) (Ws d hd i) (f j)
 obtain ⟨hDC,hIC⟩ := hdc (f j).snd (Zd (f j)) (Ws f hf j) (d i)
 constructor
 ·exact Qe.QlZ _ _ _ _ hDD hDC hCD hcc
 ·change Qm
   ((V.WX (d i)).join (V.Zw (d i).snd (Zd (d i)) (Ws d hd i))).vertices
   ((C.Wr (f j) ε).join (C.XG (f j).snd (Zd (f j)) (Ws f hf j) ε)).vertices
   ((V.WX (d i)).join (V.Zw (d i).snd (Zd (d i)) (Ws d hd i))).pieces
   ((C.Wr (f j) ε).join (C.XG (f j).snd (Zd (f j)) (Ws f hf j) ε)).pieces=_
  rw [Qe.Qlc,hDI,hIC,hCI,add_zero,add_zero]
  rfl
end Ql
end Qd
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
open scoped BigOperators
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem QfU [Fintype Vertex] [Fintype Edge] (hnorm : Xp D)
  (hstraight : Xr D) (htrans : Xw D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
   ∀ (d f : ℕ → QD graph)
    (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst)
    (N K : ℕ), d N=d 0 → f K=f 0 →
    (∀ i, i < N → QD.edge (d (i+1)) ≠ QD.edge (d i)) →
    (∀ j, j < K → QD.edge (f (j+1)) ≠ QD.edge (f j)) →
   ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K,
    (WA (d i)*WA (f j)*
     V.ZD (QD.edge (d i)) (QD.edge (f j))+
      C.QaU d f hd hf i j ε)=0 := by
 obtain ⟨δ,hδ,hh⟩ := C.Qj2 hnorm hstraight htrans
 refine ⟨δ,hδ,?_⟩
 intro ε hε hs d f hd hf N K hN hK hdi hfj
 let P := V.Qm1 d hd N hN
 let Q := C.Qmy f hf K hK ε
 have hblocks (i j : ℕ) (hi : i < N) (hj : j < K) :=
  hh ε hε hs d f hd hf i j (hdi i hi) (hfj j hj)
 have hT : P.XB Q := by
  change (XS Set.univ (V.Qdk d) (Set.mem_univ _) (V.QbL d hd) N).XB
   (XS Set.univ (C.Qco f ε) (Set.mem_univ _) (C.QaW f hf ε) K)
  apply Qdf
  intro i hi
  apply Qge
  intro j hj
  exact (hblocks i j hi hj).1
 have hzero := P.Qkm Q hT
 have hsplit : Qm P.vertices Q.vertices P.pieces Q.pieces=
   ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K,
    Qm (V.QbL d hd i).vertices (C.QaW f hf ε j).vertices
     (V.QbL d hd i).pieces (C.QaW f hf ε j).pieces :=
  QfD _ _ _ _ _ _ _ _
 rw [hsplit] at hzero
 calc
  _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K,
    Qm (V.QbL d hd i).vertices (C.QaW f hf ε j).vertices
     (V.QbL d hd i).pieces (C.QaW f hf ε j).pieces := by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   exact (hblocks i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).2.symm
  _ = 0 := hzero
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge] {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem Qi5 (hnorm : Xp D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
   ∀ j k (a b : Qv graph j) (c d : Qv graph k), a ≠ b → c ≠ d →
    (Qm (V.Zw j a b).vertices (C.XG k c d t).vertices 1 1+
     Qm (V.Zw j a b).vertices (C.XG k c d (-t)).vertices 1 1)/2=
      C.QbB j k a b c d := by
 obtain ⟨δ,hδ,-,hzero,havg⟩ := C.Qd4 hnorm
 refine ⟨δ,hδ,?_⟩
 intro t ht hs j k a b c d hab hcd
 by_cases h : k=j
 ·subst k
  have hc : Qb9 (rfl : j=j) c=c := Subtype.ext rfl
  have hd : Qb9 (rfl : j=j) d=d := Subtype.ext rfl
  rw [QbB,dif_pos rfl,hc,hd]
  exact havg t ht hs j a b c d hab hcd
 ·have hzplus := hzero t (ne_of_gt ht) (by simpa only [abs_of_pos ht] using hs) j k (Ne.symm h) a b c d
  have hzminus := hzero (-t) (neg_ne_zero.mpr (ne_of_gt ht)) (by simpa only [abs_neg,abs_of_pos ht] using hs)
   j k (Ne.symm h) a b c d
  rw [hzplus,hzminus,zero_add,zero_div]
  simp only [QbB,dif_neg h]
theorem QiO (hnorm : Xp D) :
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
   ∀ (d f : ℕ → QD graph)
    (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst) (i j : ℕ),
   QD.edge (d (i+1)) ≠ QD.edge (d i) →
   QD.edge (f (j+1)) ≠ QD.edge (f j) →
   (C.QaU d f hd hf i j t+C.QaU d f hd hf i j (-t))/2=
    C.Qe9 d f hd hf i j := by
 obtain ⟨δ,hδ,hh⟩ := C.Qi5 hnorm
 refine ⟨δ,hδ,?_⟩
 intro t ht hs d f hd hf i j hi hj
 exact hh t ht hs _ _ _ _ _ _ (QgH d hd i hi) (QgH f hf j hj)
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge] {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
open scoped BigOperators
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem Qj3 (hnorm : Xp D)
  (hstraight : Xr D) (htrans : Xw D)
  (d f : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst)
  (N K : ℕ) (hN : d N=d 0) (hK : f K=f 0)
  (hdi : ∀ i, i < N → QD.edge (d (i+1)) ≠ QD.edge (d i))
  (hfj : ∀ j, j < K → QD.edge (f (j+1)) ≠ QD.edge (f j)) :
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K,
   (WA (d i)*WA (f j)*
    V.ZD (QD.edge (d i)) (QD.edge (f j))+
     C.Qe9 d f hd hf i j)=0 := by
 obtain ⟨δ₀,hδ₀,hglobal⟩ := C.QfU hnorm hstraight htrans
 obtain ⟨δ₁,hδ₁,hlocal⟩ := C.QiO hnorm
 let t := min δ₀ δ₁/2
 have ht : 0 < t := half_pos (lt_min hδ₀ hδ₁)
 have htmin : t < min δ₀ δ₁ := half_lt_self (lt_min hδ₀ hδ₁)
 have ht₀ : t < δ₀ := htmin.trans_le (min_le_left _ _)
 have ht₁ : t < δ₁ := htmin.trans_le (min_le_right _ _)
 have hzplus := hglobal t (ne_of_gt ht) (by simpa only [abs_of_pos ht] using ht₀) d f hd hf N K hN hK hdi hfj
 have hzminus := hglobal (-t) (neg_ne_zero.mpr (ne_of_gt ht))
  (by simpa only [abs_neg,abs_of_pos ht] using ht₀) d f hd hf N K hN hK hdi hfj
 let E : ℕ → ℕ → ℝ := fun i j => WA (d i)*WA (f j)*
  V.ZD (QD.edge (d i)) (QD.edge (f j))
 calc
  _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K,
    ((E i j+C.QaU d f hd hf i j t)+
     (E i j+C.QaU d f hd hf i j (-t)))/2 := by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   rw [← hlocal t ht ht₁ d f hd hf i j (hdi i (Finset.mem_range.mp hi)) (hfj j (Finset.mem_range.mp hj))]
   dsimp only [E]
   ring
  _ = ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, (E i j+C.QaU d f hd hf i j t))+
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, (E i j+C.QaU d f hd hf i j (-t))))/2 := by
   simp only [div_eq_mul_inv,Finset.sum_add_distrib,Finset.sum_mul,add_mul]
  _ = 0 := by rw [hzplus,hzminus]; norm_num
end Qd.Ql
end
end
section
noncomputable section
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Ql
open scoped BigOperators
variable {D : Qc.AdmissibleDrawing graph} {V : Qn D.toContinuousDrawing}
 (C : Ql V)
theorem Qjw (d f : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst)
  (N K : ℕ) (hN : d N=d 0) (hK : f K=f 0) :
  (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K, C.Qe9 d f hd hf i j)=
   ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K,
    WA (d i)*WA (f j)*
     C.QbY (QD.edge (d i)) (QD.edge (f j)) := by
 have hTS := Qfb d f N K hK
  (fun a b => C.Wa (WL a) (ZL b))
 have hST := Qfn d f N K hN
  (fun a b => C.Wa (ZL a) (WL b))
 have hSS₀ := Qfb (fun i => d (i+1)) f N K hK
  (fun a b => C.Wa (ZL a) (ZL b))
 have hSS₁ := Qfn d f N K hN
  (fun a b => C.Wa (ZL a) (ZL b))
 simp_rw [C.QlX,← C.Qly]
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
 rw [hTS,hST,hSS₀,hSS₁]
def Qa7 : Edge → Edge → ℝ :=
 fun e f => V.ZD e f+C.QbY e f
theorem QkO [Fintype Vertex] [Fintype Edge] (hnorm : Xp D)
  (hstraight : Xr D) (htrans : Xw D)
  (d f : ℕ → QD graph)
  (hd : ∀ i, (d i).snd=(d (i+1)).fst) (hf : ∀ j, (f j).snd=(f (j+1)).fst)
  (N K : ℕ) (hN : d N=d 0) (hK : f K=f 0)
  (hdi : ∀ i, i < N → QD.edge (d (i+1)) ≠ QD.edge (d i))
  (hfj : ∀ j, j < K → QD.edge (f (j+1)) ≠ QD.edge (f j)) :
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range K,
   WA (d i)*WA (f j)*
    C.Qa7 (QD.edge (d i)) (QD.edge (f j))=0 := by
 have hh := C.Qj3 hnorm hstraight htrans d f hd hf N K hN hK hdi hfj
 simp only [Finset.sum_add_distrib] at hh
 rw [C.Qjw d f hd hf N K hN hK] at hh
 simpa only [Qa7,mul_add,Finset.sum_add_distrib] using hh
end Qd.Ql
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set Zarankiewicz
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
theorem Qd5 (N : Qc.Xh graph)
  (e : Edge) (x : Plane) (hx : x ∈ Qc.crossingPoints N.toContinuousDrawing)
  (hxe : x ∈ Qc.edgeInterior N.toContinuousDrawing e) :
  ∃!i : Fin (N.QE e).pieces,
   x ∈ QJ ((N.QE e).vertices i.val) ((N.QE e).vertices (i.val+1)) := by
 obtain ⟨t, ht, rfl⟩ := hxe
 have hn (i : Fin ((N.QE e).pieces+1)) : t ≠ (N.QE e).knot i := by
  intro he
  exact N.QfW e i (he ▸ hx)
 obtain ⟨i, hi⟩ := QeP (N.QE e) t ht hn
 have hmem : N.edge e t ∈ QJ ((N.QE e).vertices i.val)
   ((N.QE e).vertices (i.val+1)) := by
  rw [← Qds]
  exact ⟨t,hi,rfl⟩
 refine ⟨i,hmem,?_⟩
 intro j hj
 rw [← Qds] at hj
 obtain ⟨s,hs,he⟩ := hj
 have hst : s=t := N.edge_injective e he
 subst s
 apply le_antisymm
 ·by_contra h
  have hij : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact lt_of_not_ge h
  exact hi.2.not_ge (((N.QE e).increasing.monotone hij).trans hs.1.le)
 ·by_contra h
  have hji : j.succ ≤ i.castSucc := by change j.val+1 ≤ i.val; exact lt_of_not_ge h
  exact hs.2.not_ge (((N.QE e).increasing.monotone hji).trans hi.1.le)
theorem QfF (a b x : Plane) (S : Set Plane)
  (hx : x∈S) (ha : a∉S) (hb : b∉S) (hseg : x∈segment ℝ a b) :
  x∈QJ a b := by
 rw [← Path.range_segment] at hseg
 obtain ⟨t,ht⟩ := hseg
 have he : Qk a b t.val=x := by
  simpa only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
 exact ⟨t.val,QaO a b x S hx ha hb t.val t.property he,he⟩
theorem QiP [Fintype Vertex] (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (e : Edge) (x : Plane)
  (hx : x ∈ Qc.crossingPoints N.toContinuousDrawing)
  (i j : Fin (V.chain e).pieces)
  (hi : x∈segment ℝ ((V.chain e).vertices i.val) ((V.chain e).vertices (i.val+1)))
  (hj : x∈segment ℝ ((V.chain e).vertices j.val) ((V.chain e).vertices (j.val+1))) : i=j := by
 suffices hh : ∀ i j : Fin (V.chain e).pieces, i<j →
   x∈segment ℝ ((V.chain e).vertices i.val) ((V.chain e).vertices (i.val+1)) →
   x∈segment ℝ ((V.chain e).vertices j.val) ((V.chain e).vertices (j.val+1)) → False by
  rcases lt_trichotomy i j with h | h | h
  ·exact (hh i j h hi hj).elim
  ·exact h
  ·exact (hh j i h hj hi).elim
 intro i j hij hi hj
 by_cases he : j.val=i.val+1
 ·have hj' : x∈segment ℝ ((V.chain e).vertices (i.val+1)) ((V.chain e).vertices (i.val+2)) := by
   simpa only [he, Nat.add_assoc] using hj
  have hxv := (V.chain e).QeM (V.minimal e) i.val (by omega) hi hj'
  exact Qbw N.toAdmissibleDrawing (QaD N)
   e (V.chain e) (V.minimal e) (i.val+1) (by omega) (hxv ▸ hx)
 ·exact Set.disjoint_left.mp ((V.chain e).QbE (V.minimal e)
   i.val j.val (by change i.val<j.val at hij; omega) j.isLt) hi hj
theorem Qee [Fintype Vertex] (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (e : Edge) (x : Plane)
  (hx : x ∈ Qc.crossingPoints N.toContinuousDrawing)
  (hxe : x ∈ Qc.edgeInterior N.toContinuousDrawing e) :
  ∃!i : Fin (V.pieces e), x∈QJ (V.vertices e i.val) (V.vertices e (i.val+1)) := by
 have hxr := Qjn N.toAdmissibleDrawing (Qcl N)
  V.chain V.minimal V.radius V.radius_pos V.Qad V.Qbr e x hx hxe
 obtain ⟨i,hi,hxi⟩ := QaY (V.vertices e) (V.pieces e)
  (V.QaK e) x hxr
 have hm : x∈QJ (V.vertices e i) (V.vertices e (i+1)) :=
  QfF _ _ x (Qc.crossingPoints N.toContinuousDrawing) hx
   (V.QhT (Qcl N) (QaD N) e i (by omega))
   (V.QhT (Qcl N) (QaD N) e (i+1) (by omega)) hxi
 refine ⟨⟨i,hi⟩,hm,?_⟩
 intro j hj
 apply QiP N V e x hx
 ·exact (V.chain e).Wk V.radius V.radius_pos (V.Qad e).1
   (V.Qad e).2 j.val j.isLt (Zi _ _ hj)
 ·exact (V.chain e).Wk V.radius V.radius_pos (V.Qad e).1
   (V.Qad e).2 i hi hxi
theorem Qbi (v : ℕ → Plane) : ∀ n i, i<n →
  ∃a b : unitInterval, a<b ∧ ∀t : unitInterval,
   Zt v n (QY a b t)=Qk (v i) (v (i+1)) t.val
 | 0, i, hi => by omega
 | 1, i, hi => by
  have he : i=0 := by omega
  subst i
  refine ⟨0,1,by norm_num,?_⟩
  intro t
  simp only [Zt,Qgm,Path.segment_apply,
   AffineMap.lineMap_apply_module,Qk]
 | n+2, i, hi => by
  by_cases hprev : i<n+1
  ·obtain ⟨a,b,hab,hseg⟩ := Qbi v (n+1) i hprev
   refine ⟨Qb2 a,Qb2 b,Qku hab,?_⟩
   intro t
   rw [Zt,QlG,Qkv]
   exact hseg t
  ·have he : i=n+1 := by omega
   subst i
   refine ⟨QbC 0,QbC 1,Qka (by norm_num),?_⟩
   intro t
   rw [Zt,Qlf,Qkb,Qgm]
   simp only [Path.segment_apply,AffineMap.lineMap_apply_module,Qk]
end Qd
end
end
section
noncomputable section
open Set Zarankiewicz
namespace Qd
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
theorem Qdg (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (e : Edge)
  (i : Fin (V.pieces e)) (k : Fin (N.QE e).pieces) (x : Plane)
  (hx : x∈Qc.crossingPoints N.toContinuousDrawing)
  (hxi : x∈QJ (V.vertices e i.val) (V.vertices e (i.val+1)))
  (hxk : x∈QJ ((N.QE e).vertices k.val) ((N.QE e).vertices (k.val+1))) :
  ∃r : ℝ, 0<r ∧ V.vertices e (i.val+1)-V.vertices e i.val =
   r • ((N.QE e).vertices (k.val+1)-(N.QE e).vertices k.val) := by
 have hfull := (V.chain e).Wk V.radius V.radius_pos
  (V.Qad e).1 (V.Qad e).2 i.val i.isLt (Zi _ _ hxi)
 have hxfull := Qde N.toAdmissibleDrawing (QaD N)
  e (V.chain e) (V.minimal e) i.val i.isLt x hx hfull
 obtain ⟨a,b,hab,hseg⟩ := Qbi (V.chain e).vertices
  (V.chain e).pieces i.val i.isLt
 have hend : N.vertex (graph.src e) ≠ N.vertex (graph.dst e) :=
  fun he => graph.loopless e (N.vertex_injective he)
 have hγseg : ∀t : unitInterval,
   N.edge e (QY ((N.QE e).knot k.castSucc) ((N.QE e).knot k.succ) t) =
   Qc.Qk ((N.QE e).vertices k.val) ((N.QE e).vertices (k.val+1)) t.val :=
  (Qc.toZarankiewiczParametrization (N.QE e)).Qdh k
 have hηseg : ∀t : unitInterval, (V.chain e).path (QY a b t) =
   Qc.Qk ((V.chain e).vertices i.val) ((V.chain e).vertices (i.val+1)) t.val := hseg
 obtain ⟨r,hr,he⟩ := Qc.Qic (N.edge e) (V.chain e).path
  (N.edge_injective e) ((V.chain e).Qc6 hend (V.minimal e))
  (Qda N.toContinuousDrawing e (V.chain e)).symm
  ((N.QE e).knot k.castSucc) ((N.QE e).knot k.succ) a b
  ((N.QE e).increasing Fin.castSucc_lt_succ) hab
  ((N.QE e).vertices k.val) ((N.QE e).vertices (k.val+1))
  ((V.chain e).vertices i.val) ((V.chain e).vertices (i.val+1)) hγseg hηseg x hxk hxfull
 refine ⟨(V.chain e).QbJ V.radius i.val * r,
  mul_pos ((V.chain e).Qah V.radius V.radius_pos (V.short e).1 (V.short e).2 i.val) hr, ?_⟩
 change QN ((V.chain e).QO V.radius) i.val = _
 rw [(V.chain e).WT V.radius i.val i.isLt]
 change (V.chain e).QbJ V.radius i.val •
  ((V.chain e).vertices (i.val+1)-(V.chain e).vertices i.val) = _
 rw [he,smul_smul]
end Qd
end
end
section
noncomputable section
open Set Zarankiewicz
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
theorem QkP (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (e : Edge) :
  ∃r : ℝ, 0 < r ∧ (V.chain e).vertices 1 - (V.chain e).vertices 0 =
   r • ((N.QE e).vertices 1 - (N.QE e).vertices 0) := by
 let k : Fin (N.QE e).pieces := ⟨0, (N.QE e).positive⟩
 obtain ⟨a,b,hab,hseg⟩ := Qbi (V.chain e).vertices
  (V.chain e).pieces 0 (V.QaK e)
 have hend : N.vertex (graph.src e) ≠ N.vertex (graph.dst e) :=
  fun he => graph.loopless e (N.vertex_injective he)
 apply Qc.Qef (N.edge e) (V.chain e).path
  (N.edge_injective e) ((V.chain e).Qc6 hend (V.minimal e))
  (Qda N.toContinuousDrawing e (V.chain e)).symm
  ((N.QE e).knot k.castSucc) ((N.QE e).knot k.succ) a b
  ((N.QE e).increasing Fin.castSucc_lt_succ) hab
  ((N.QE e).vertices 0) ((N.QE e).vertices 1)
  ((V.chain e).vertices 0) ((V.chain e).vertices 1)
  ((Qc.toZarankiewiczParametrization (N.QE e)).Qdh k)
  hseg 0 0 (by norm_num) (by norm_num)
 simpa [Qc.Qk] using
  (N.QE e).Qbj.trans (V.chain e).first.symm
theorem Qld (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (e : Edge) :
  ∃r : ℝ, 0 < r ∧ (V.chain e).vertices ((V.chain e).pieces-1) -
    (V.chain e).vertices (V.chain e).pieces =
   r • ((N.QE e).vertices ((N.QE e).pieces-1) -
    (N.QE e).vertices (N.QE e).pieces) := by
 have hn : 0 < (N.QE e).pieces := (N.QE e).positive
 have hv : 0 < (V.chain e).pieces := V.QaK e
 let k : Fin (N.QE e).pieces := ⟨(N.QE e).pieces-1, by omega⟩
 obtain ⟨a,b,hab,hseg⟩ := Qbi (V.chain e).vertices
  (V.chain e).pieces ((V.chain e).pieces-1) (by omega)
 have hend : N.vertex (graph.src e) ≠ N.vertex (graph.dst e) :=
  fun he => graph.loopless e (N.vertex_injective he)
 have hnk : k.val+1 = (N.QE e).pieces := by dsimp [k]; omega
 have hvk : (V.chain e).pieces-1+1 = (V.chain e).pieces := by omega
 have hγseg := (Qc.toZarankiewiczParametrization (N.QE e)).Qdh k
 change ∀t, N.edge e (QY ((N.QE e).knot k.castSucc)
  ((N.QE e).knot k.succ) t) =
   Qc.Qk ((N.QE e).vertices k.val)
    ((N.QE e).vertices (k.val+1)) t.val at hγseg
 rw [hnk] at hγseg
 rw [hvk] at hseg
 exact Qc.QiB (N.edge e) (V.chain e).path
  (N.edge_injective e) ((V.chain e).Qc6 hend (V.minimal e))
  (Qda N.toContinuousDrawing e (V.chain e)).symm
  ((N.QE e).knot k.castSucc) ((N.QE e).knot k.succ) a b
  ((N.QE e).increasing Fin.castSucc_lt_succ) hab
  ((N.QE e).vertices k.val) ((N.QE e).vertices (N.QE e).pieces)
  ((V.chain e).vertices ((V.chain e).pieces-1)) ((V.chain e).vertices (V.chain e).pieces)
  hγseg hseg ((N.QE e).QbD.trans (V.chain e).last.symm)
theorem Qj4 (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (j : Vertex) (e : Qv graph j) :
  ∃r : ℝ, 0 < r ∧ V.QW j e - N.vertex j = r • Qc.Wz N j e.val := by
 by_cases hsrc : j = graph.src e.val
 ·obtain ⟨r,hr,he⟩ := QkP N V e.val
  have hp := Qc2 ((V.chain e.val).vertices 0)
   ((V.chain e.val).vertices 1) V.radius V.radius_pos (V.Qad e.val).1
  refine ⟨(V.radius / Real.sqrt (Qa
   ((V.chain e.val).vertices 1 - (V.chain e.val).vertices 0))) * r,
   mul_pos hp.1 hr, ?_⟩
  change XE N.toContinuousDrawing V.chain V.radius j e - N.vertex j = _
  rw [XE, if_pos hsrc, Qe.Zu]
  have hcenter : N.vertex j = (V.chain e.val).vertices 0 := by
   exact (congrArg N.vertex hsrc).trans (V.chain e.val).first.symm
  rw [hcenter, Qc1, he, smul_smul, Qc.Wz, if_pos hsrc.symm]
 ·have hdst : j = graph.dst e.val := e.property.resolve_left hsrc
  obtain ⟨r,hr,he⟩ := Qld N V e.val
  have hshort : V.radius^2 < Qa
    ((V.chain e.val).vertices ((V.chain e.val).pieces-1) -
     (V.chain e.val).vertices (V.chain e.val).pieces) := by
   rw [Qb8]
   exact (V.Qad e.val).2
  have hp := Qc2 ((V.chain e.val).vertices (V.chain e.val).pieces)
   ((V.chain e.val).vertices ((V.chain e.val).pieces-1)) V.radius V.radius_pos hshort
  refine ⟨(V.radius / Real.sqrt (Qa
   ((V.chain e.val).vertices ((V.chain e.val).pieces-1) -
    (V.chain e.val).vertices (V.chain e.val).pieces))) * r, mul_pos hp.1 hr, ?_⟩
  change XE N.toContinuousDrawing V.chain V.radius j e - N.vertex j = _
  rw [XE, if_neg hsrc, Qe.ZF]
  have hcenter : N.vertex j = (V.chain e.val).vertices (V.chain e.val).pieces := by
   exact (congrArg N.vertex hdst).trans (V.chain e.val).last.symm
  rw [hcenter, Qc1, he, smul_smul, Qc.Wz,
   if_neg (Ne.symm hsrc)]
end Qd
end
end
section
noncomputable section
open Set Zarankiewicz
namespace Qd
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
theorem QeS (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (O : Qc.W8 N) :
  ∃C : Ql V, ∀j (e f : Qv graph j),
   ZP (C.node j e) (C.node j f) = Qc.Zl O j e.val f.val := by
 classical
 let p (j : Vertex) (e : Qv graph j) : Plane :=
  V.radius⁻¹ • (V.QW j e-N.vertex j)
 have hinc (j : Vertex) (e : Qv graph j) :
   graph.src e.val=j ∨ graph.dst e.val=j := e.property.imp Eq.symm Eq.symm
 have hp (j : Vertex) (e : Qv graph j) : Qc.Qa (p j e)=1 := by
  change Qa (V.radius⁻¹ • (V.QW j e-N.vertex j))=1
  rw [Qjl,V.ZJ,inv_pow,
   inv_mul_cancel₀ (pow_ne_zero 2 V.radius_pos.ne')]
 have hangle (j : Vertex) (e : Qv graph j) :
   Qc.Qa8 (O.cut j) (p j e)=
    Qc.Qa8 (O.cut j) (Qc.Wz N j e.val) := by
  dsimp only [p]
  rw [Qc.QkU _ _ (inv_pos.mpr V.radius_pos)]
  obtain ⟨r,hr,he⟩ := Qj4 N V j e
  rw [he,Qc.QkU _ _ hr]
 have hex (j : Vertex) (e : Qv graph j) :
   ∃t : ℝ, Qy t=Qc.Qbf (O.cut j) (p j e) := by
  apply Qc.QkB _ _ (hp j e)
  rw [hangle]
  exact O.QmJ j ⟨e.val,hinc j e⟩
 choose node hnode using hex
 have hpoint (j : Vertex) (e : Qv graph j) :
   QI (N.vertex j) (Qc.Qbd (O.cut j) V.radius)
    (Qy (node j e))=V.QW j e := by
  rw [hnode]
  exact Qc.QjC _ _ V.radius_pos _ _
 let C : Ql V := {
  frame := fun j => Qc.Qbd (O.cut j) V.radius
  Qen := fun j => Qc.QiY _ _ V.radius_pos
  Qit := fun j => Qc.Qfl (O.cut j) V.radius
  node := node
  Qe7 := by
   intro j e f he
   apply V.Ql7 (Qcl N) j
   rw [← hpoint j e,← hpoint j f,he]
  Qd2 := hpoint }
 refine ⟨C,?_⟩
 have harg (j : Vertex) (e : Qv graph j) :
   Qc.Qa8 (O.cut j) (Qc.Wz N j e.val) =
    Complex.arg (Qc.Xo (Qy (node j e))) := by
  rw [hnode,Qc.Qdi]
  exact (hangle j e).symm
 have hlt (j : Vertex) (e f : Qv graph j) :
   @LT.lt _ (O.order j).toLT ⟨e.val,hinc j e⟩ ⟨f.val,hinc j f⟩ ↔ node j e < node j f := by
  rw [O.compatible,harg j e,harg j f,Qc.Qmh]
 intro j e f
 change ZP (node j e) (node j f)=_
 unfold Qc.Zl
 rw [dif_pos (hinc j e),dif_pos (hinc j f)]
 simp only [ZP,hlt]
end Qd
end
end
section
noncomputable section
open Set Zarankiewicz
open scoped BigOperators
namespace Qd
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
theorem QfV (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (e f : Edge) (hef : e≠f)
  (hmatch : ∀ (i : Fin (V.pieces e)) (j : Fin (V.pieces f))
   (k : Fin (N.QE e).pieces) (l : Fin (N.QE f).pieces) (x : Plane),
   x∈QJ (V.vertices e i.val) (V.vertices e (i.val+1)) →
   x∈QJ (V.vertices f j.val) (V.vertices f (j.val+1)) →
   x∈QJ ((N.QE e).vertices k.val) ((N.QE e).vertices (k.val+1)) →
   x∈QJ ((N.QE f).vertices l.val) ((N.QE f).vertices (l.val+1)) →
   Qt (V.vertices e i.val) (V.vertices e (i.val+1))
    (V.vertices f j.val) (V.vertices f (j.val+1)) =
   Qt ((N.QE e).vertices k.val) ((N.QE e).vertices (k.val+1))
    ((N.QE f).vertices l.val) ((N.QE f).vertices (l.val+1))) :
  V.ZD e f=Qc.ZQ N e f := by
 classical
 let A := Fin (V.pieces e) × Fin (V.pieces f)
 let B := Fin (N.QE e).pieces × Fin (N.QE f).pieces
 let F : A → ℝ := fun a => Qt
  (V.vertices e a.1.val) (V.vertices e (a.1.val+1))
  (V.vertices f a.2.val) (V.vertices f (a.2.val+1))
 let G : B → ℝ := fun b => Qt
  ((N.QE e).vertices b.1.val) ((N.QE e).vertices (b.1.val+1))
  ((N.QE f).vertices b.2.val) ((N.QE f).vertices (b.2.val+1))
 let R : A → B → Prop := fun a b => ∃x : Plane,
  x∈QJ (V.vertices e a.1.val) (V.vertices e (a.1.val+1)) ∧
  x∈QJ (V.vertices f a.2.val) (V.vertices f (a.2.val+1)) ∧
  x∈QJ ((N.QE e).vertices b.1.val) ((N.QE e).vertices (b.1.val+1)) ∧
  x∈QJ ((N.QE f).vertices b.2.val) ((N.QE f).vertices (b.2.val+1))
 have hsame (a : A) (b : B) (h : R a b) : F a=G b := by
  obtain ⟨x,hx₁,hx₂,hx₃,hx₄⟩ := h
  exact hmatch a.1 a.2 b.1 b.2 x hx₁ hx₂ hx₃ hx₄
 have hF : ∀a, F a≠0 → ∃!b, G b≠0 ∧ R a b := by
  intro a ha
  have hproper := (Qea _ _ _ _).mp ha
  obtain ⟨s,hs,t,ht,he⟩ := hproper.2
  let x := Qk (V.vertices e a.1.val) (V.vertices e (a.1.val+1)) s
  have hx₁ : x∈QJ (V.vertices e a.1.val) (V.vertices e (a.1.val+1)) := ⟨s,hs,rfl⟩
  have hx₂ : x∈QJ (V.vertices f a.2.val) (V.vertices f (a.2.val+1)) := ⟨t,ht,he.symm⟩
  have hxe := V.Qbs e (V.Qcn e a.1.val a.1.isLt
   (Zi _ _ hx₁))
  have hxf := V.Qbs f (V.Qcn f a.2.val a.2.isLt
   (Zi _ _ hx₂))
  have hx : x∈Qc.crossingPoints N.toContinuousDrawing := ⟨e,f,hef,hxe,hxf⟩
  obtain ⟨i,hi,hu⟩ := Qd5 N e x hx hxe
  obtain ⟨j,hj,hv⟩ := Qd5 N f x hx hxf
  have hR : R a (i,j) := ⟨x,hx₁,hx₂,hi,hj⟩
  refine ⟨(i,j),⟨?_,hR⟩,?_⟩
  ·rwa [← hsame a (i,j) hR]
  ·rintro b ⟨_,y,hy₁,hy₂,hy₃,hy₄⟩
   have hyx : y=x := Qeb _ _ _ _ hproper.1 ⟨hy₁,hy₂⟩ ⟨hx₁,hx₂⟩
   subst y
   exact Prod.ext (hu b.1 hy₃) (hv b.2 hy₄)
 have hG : ∀b, G b≠0 → ∃!a, F a≠0 ∧ R a b := by
  intro b hb
  have hproper := (Qea _ _ _ _).mp hb
  obtain ⟨s,hs,t,ht,he⟩ := hproper.2
  let x := Qk ((N.QE e).vertices b.1.val) ((N.QE e).vertices (b.1.val+1)) s
  have hx₃ : x∈QJ ((N.QE e).vertices b.1.val)
    ((N.QE e).vertices (b.1.val+1)) := ⟨s,hs,rfl⟩
  have hx₄ : x∈QJ ((N.QE f).vertices b.2.val)
    ((N.QE f).vertices (b.2.val+1)) := ⟨t,ht,he.symm⟩
  have hxe : x∈Qc.edgeInterior N.toContinuousDrawing e :=
   (N.QE e).QbF N.toContinuousDrawing e b.1 s hs
  have hxf : x∈Qc.edgeInterior N.toContinuousDrawing f := by
   rw [show x=Qk ((N.QE f).vertices b.2.val)
    ((N.QE f).vertices (b.2.val+1)) t from he]
   exact (N.QE f).QbF N.toContinuousDrawing f b.2 t ht
  have hx : x∈Qc.crossingPoints N.toContinuousDrawing := ⟨e,f,hef,hxe,hxf⟩
  obtain ⟨i,hi,hu⟩ := Qee N V e x hx hxe
  obtain ⟨j,hj,hv⟩ := Qee N V f x hx hxf
  have hR : R (i,j) b := ⟨x,hi,hj,hx₃,hx₄⟩
  refine ⟨(i,j),⟨?_,hR⟩,?_⟩
  ·rwa [hsame (i,j) b hR]
  ·rintro a ⟨_,y,hy₁,hy₂,hy₃,hy₄⟩
   have hyx : y=x := Qeb _ _ _ _ hproper.1 ⟨hy₃,hy₄⟩ ⟨hx₃,hx₄⟩
   subst y
   exact Prod.ext (hu a.1 hy₁) (hv a.2 hy₂)
 have hsum : ∑a, F a = ∑b, G b :=
  Qjz F G R hF hG (fun a b _ _ h => hsame a b h)
 rw [Qn.ZD,if_neg hef,Qc.ZQ,if_neg hef]
 dsimp only [A,B,F,G] at hsum
 simp only [Fintype.sum_prod_type] at hsum
 simp only [Qc.Qcf]
 change Qm (V.vertices e) (V.vertices f) (V.pieces e) (V.pieces f) =
  Qm (N.QE e).vertices (N.QE f).vertices
   (N.QE e).pieces (N.QE f).pieces
 simpa only [Qib] using hsum
end Qd
end
end
section
noncomputable section
open Set Zarankiewicz
namespace Qd.Qn
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
theorem Qfc (N : Qc.Xh graph)
  (V : Qn N.toContinuousDrawing) (e f : Edge) :
  V.ZD e f = Qc.ZQ N e f := by
 classical
 by_cases hef : e=f
 ·subst f
  rw [V.QkK]
  simp [Qc.ZQ]
 ·apply QfV N V e f hef
  intro i j k l x hxi hxj hxk hxl
  have hxe := V.Qbs e (V.Qcn e i.val i.isLt
   (Zi _ _ hxi))
  have hxf := V.Qbs f (V.Qcn f j.val j.isLt
   (Zi _ _ hxj))
  have hx : x∈Qc.crossingPoints N.toContinuousDrawing := ⟨e,f,hef,hxe,hxf⟩
  obtain ⟨r,hr,he⟩ := Qdg N V e i k x hx hxi hxk
  obtain ⟨s,hs,hf⟩ := Qdg N V f j l x hx hxj hxl
  exact Qfr _ _ _ _ _ _ _ _ x r s hr hs he hf hxi hxj hxk hxl
end Qd.Qn
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open scoped BigOperators Classical
namespace Qc
variable {Vertex Edge : Type} {graph : Qz Vertex Edge}
theorem Qez (v : Vertex) (e : Edge) :
  XM graph v e =
   (if graph.src e=v then 1 else 0) - (if graph.dst e=v then 1 else 0) := by
 by_cases hs : graph.src e=v
 ·have ht : graph.dst e≠v := fun h => graph.loopless e (hs.trans h.symm)
  simp [XM,hs,ht]
 ·by_cases ht : graph.dst e=v <;> simp [XM,hs,ht]
theorem QmI [Fintype Vertex] (e : Edge) (f : Vertex → ℝ) :
  (∑v, XM graph v e * f v) = f (graph.src e)-f (graph.dst e) := by
 simp [Qez,sub_mul,ite_mul,Finset.sum_sub_distrib]
end Qc
namespace Qd.Ql
open Zarankiewicz
variable {Vertex Edge : Type} [Fintype Vertex] {graph : Qc.Qz Vertex Edge}
 {N : Qc.Xh graph} {V : Qn N.toContinuousDrawing}
 (C : Ql V) (O : Qc.W8 N)
omit [Fintype Vertex] in
theorem Qbt
  (hnode : ∀v (e f : Qv graph v),
   ZP (C.node v e) (C.node v f) = Qc.Zl O v e.val f.val)
  (a b : Qfa graph) : C.Wa a b =
   if b.1=a.1 then Qc.Zl O a.1 a.2.val b.2.val / 2 else 0 := by
 unfold Wa
 split_ifs with h
 ·rw [hnode]
  rfl
 ·rfl
theorem Qhl
  (hnode : ∀v (e f : Qv graph v),
   ZP (C.node v e) (C.node v f) = Qc.Zl O v e.val f.val)
  (e f : Edge) : C.QbY e f =
   (1/2 : ℝ) * ∑v, Qc.XM graph v e * Qc.XM graph v f *
    Qc.Zl O v e f := by
 have hsum := Qc.QmI (graph := graph) e
  (fun v => Qc.XM graph v f * Qc.Zl O v e f)
 simp only [← mul_assoc] at hsum
 rw [hsum]
 unfold QbY
 rw [C.Qbt O hnode,C.Qbt O hnode,
  C.Qbt O hnode,C.Qbt O hnode]
 simp only [ZL,WL,WM,Zd,
  Qb0,QD.fst,QD.snd,Qc.Qez]
 split_ifs <;> ring
end Qd.Ql
end
end
section
noncomputable section
namespace Qd.Ql
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
 {graph : Qc.Qz Vertex Edge} {D : Qc.AdmissibleDrawing graph}
 {V : Qn D.toContinuousDrawing} (C : Ql V)
theorem Qks (hnorm : Xp D)
  (hstraight : Xr D) (htrans : Xw D)
  (z z' : Edge → ℝ) (hz : ∀v, Qc.boundary graph z v = 0)
  (hz' : ∀v, Qc.boundary graph z' v = 0) :
  Qc.Xk C.Qa7 z z' = 0 := by
 apply Qc.Qgo graph C.Qa7 ?_ z z' hz hz'
 intro P Q
 rw [Qc.QhX]
 exact C.QkO hnorm hstraight htrans P.QaF Q.QaF
  P.QkQ Q.QkQ P.length Q.length P.QjI Q.QjI
  (fun i _ => P.QgK i) (fun j _ => Q.QgK j)
end Qd.Ql
end
end
section
noncomputable section
namespace Qc
open Qd
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
 {graph : Qz Vertex Edge}
theorem Qi6 (N : Xh graph) (O : W8 N)
  (V : Qn N.toContinuousDrawing) (C : Ql V)
  (hnode : ∀v (e f : Qv graph v),
   Zarankiewicz.ZP (C.node v e) (C.node v f) = Zl O v e.val f.val)
  (z z' : Edge → ℝ) (hz : ∀v, boundary graph z v = 0) (hz' : ∀v, boundary graph z' v = 0) :
  Xk (ZM O) z z' = 0 := by
 have hmatrix : C.Qa7 = ZM O := by
  funext e f
  unfold Ql.Qa7 ZM
  rw [Qn.Qfc N V,
   C.Qhl O hnode]
 rw [← hmatrix]
 exact C.Qks (Qcl N) (QaD N)
  (QiZ N) z z' hz hz'
end Qc
end
end
section
noncomputable section
namespace Qc
open Qd
theorem Qna {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
  (G : Qz Vertex Edge) (N : Xh G) (O : W8 N)
  (z z' : Edge → ℝ) (hz : ∀v, boundary G z v = 0) (hz' : ∀v, boundary G z' v = 0) :
  Xk (ZM O) z z' = 0 := by
 obtain ⟨V⟩ := Qjo N
 obtain ⟨C,hC⟩ := QeS N V O
 exact Qi6 N O V C hC z z' hz hz'
theorem QmB {n : ℕ} (N : Xh (completeGraph n)) (O : W8 N)
  (z z' : Fin n → Fin n → ℝ) (hz : ∀v, Qhn z v = 0) (hz' : ∀v, Qhn z' v = 0) :
  Qke (Xy O) z z' = 0 := by
 rw [Qg5]
 apply Qna (completeGraph n) N O (QeB z) (QeB z')
 ·simpa only [Qii] using hz
 ·simpa only [Qii] using hz'
end Qc
end
end
end Qo
end
section
namespace Qo
section
open scoped BigOperators
noncomputable section
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
section
noncomputable section
open scoped BigOperators
namespace Qc
end Qc
end
end
section
noncomputable section
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
@[simp] theorem Qnz : inversion 0 = 0 := by
 simp [inversion, Qa]
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
noncomputable section
namespace Zarankiewicz
open scoped BigOperators
end Zarankiewicz
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set
open scoped Classical
namespace Qc
variable {V E : Type} {m : ℕ}
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
namespace Qc
variable {V E : Type}
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set
open Zarankiewicz
open scoped Classical
namespace Qc
end Qc
end
end
section
noncomputable section
open Set
open Zarankiewicz
open scoped Classical
namespace Qc
end Qc
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
def WC (D : Qg graph) : Set Plane :=
 Set.range D.vertex ∪ Qc.crossingPoints D.toContinuousDrawing
theorem QcR (D : Qg graph) (x : Plane)
  (hx : x ∈ Qc.crossingPoints D.toContinuousDrawing) (v : Vertex) : x ≠ D.vertex v := by
 obtain ⟨e,f,hef,⟨t,ht,he⟩,hf⟩ := hx
 intro hh
 exact D.interior_avoids_vertices e t ht v (he.trans hh)
theorem QeZ (D : Qg graph) (e : Edge) :
  (0 : unitInterval) ∈ (D.edge e) ⁻¹' WC D := by
 exact Or.inl ⟨graph.src e,(D.edge e).source.symm⟩
theorem Qfq (D : Qg graph) (e : Edge) :
  (1 : unitInterval) ∈ (D.edge e) ⁻¹' WC D := by
 exact Or.inl ⟨graph.dst e,(D.edge e).target.symm⟩
theorem QaX (D : Qg graph) (e : Edge)
  (t : unitInterval) (ht : D.edge e t ∉ WC D) : t ∈ Set.Ioo (0 : unitInterval) 1 := by
 have ht0 : t ≠ 0 := by
  intro he
  subst t
  exact ht (QeZ D e)
 have ht1 : t ≠ 1 := by
  intro he
  subst t
  exact ht (Qfq D e)
 exact ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
theorem Qcq (D : Qg graph)
  (e f : Edge) (s t : unitInterval)
  (he : D.edge e s=D.edge f t) (hs : D.edge e s ∉ WC D) : e=f := by
 by_contra hef
 have hsi := QaX D e s hs
 have hti := QaX D f t (he ▸ hs)
 exact hs (Or.inr ⟨e,f,hef,⟨s,hsi,rfl⟩,⟨t,hti,he.symm⟩⟩)
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D : Qc.AdmissibleDrawing graph}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D : Qc.AdmissibleDrawing graph}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D : Qc.AdmissibleDrawing graph}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D : Qc.AdmissibleDrawing graph}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D : Qc.AdmissibleDrawing graph}
end Qd
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
abbrev XP (D : Qg graph) := ↥(WC D)
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
structure Qb (D : Qg graph) where
 radius : ℝ
 radius_pos : 0 < radius
 ZV : ∀ x y : XP D, x ≠ y →
  Disjoint (QZ x.val radius) (QZ y.val radius)
 count : Edge → ℕ
 count_pos : ∀ e, 0 < count e
 node : ∀ e, Fin (count e+1) → unitInterval
 increasing : ∀ e, StrictMono (node e)
 first : ∀ e, node e 0=0
 last : ∀ e, node e (Fin.last (count e))=1
 Qil : ∀ e, Set.range (node e)=(D.edge e) ⁻¹' WC D
 ZH : ∀ e i, Qc8 (D.edge e) (D.edge e (node e i)) radius (node e i)
 separated : ∀ e i j, i < j → (ZH e i).leave < (ZH e j).enter
 QlQ : ∀ e (x : XP D) t,
  D.edge e t ∈ QZ x.val radius → ∃ u, D.edge e u=x.val
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
abbrev Xz (C : Qb D) := (e : Edge) × Fin (C.count e)
theorem Qgq (C : Qb D) (e : Edge) (i : Fin (C.count e+1)) :
  D.edge e (C.node e i) ∈ WC D := by
 change C.node e i ∈ (D.edge e) ⁻¹' WC D
 rw [← C.Qil e]
 exact ⟨i,rfl⟩
def QdU (C : Qb D) (i : C.Xz) : XP D :=
 ⟨D.edge i.1 (C.node i.1 i.2.castSucc),C.Qgq i.1 i.2.castSucc⟩
def Qft (C : Qb D) (i : C.Xz) : XP D :=
 ⟨D.edge i.1 (C.node i.1 i.2.succ),C.Qgq i.1 i.2.succ⟩
def WE (C : Qb D) (i : C.Xz) : Plane :=
 D.edge i.1 (C.ZH i.1 i.2.castSucc).leave
def QaG (C : Qb D) (i : C.Xz) : Plane :=
 D.edge i.1 (C.ZH i.1 i.2.succ).enter
def arc (C : Qb D) (i : C.Xz) : Path (C.WE i) (C.QaG i) :=
 Qlv (D.edge i.1) (C.node i.1) C.radius (C.ZH i.1) i.2
theorem QgD (C : Qb D) (i : C.Xz) :
  (C.ZH i.1 i.2.castSucc).leave < (C.ZH i.1 i.2.succ).enter :=
 C.separated i.1 i.2.castSucc i.2.succ (by change i.2.val < i.2.val+1; omega)
theorem QdV (C : Qb D) (i : C.Xz) : C.WE i ≠ C.QaG i := by
 intro he
 exact (C.QgD i).ne (D.edge_injective i.1 he)
theorem Qji (C : Qb D) (i : C.Xz) :
  Set.range (C.arc i)=D.edge i.1 '' Set.Icc (C.ZH i.1 i.2.castSucc).leave (C.ZH i.1 i.2.succ).enter :=
 Qj9 (D.edge i.1) _ _ (C.QgD i)
theorem Qhy (C : Qb D) (i : C.Xz) (x : Plane)
  (hx : x ∈ Set.range (C.arc i)) : x ∉ WC D := by
 rw [C.Qji] at hx
 obtain ⟨t,ht,rfl⟩ := hx
 intro hh
 have hp : t ∈ Set.range (C.node i.1) := by rw [C.Qil]; exact hh
 exact Qf7 (D.edge i.1) (C.node i.1) (C.increasing i.1)
  (C.first i.1) (C.last i.1) C.radius (C.ZH i.1) i.2 t ht hp
theorem QfY (C : Qb D) (i : C.Xz) :
  Qa (C.WE i-(C.QdU i).val)=C.radius^2 := by
 exact (C.ZH i.1 i.2.castSucc).Qlu
  ((C.QgD i).trans_le (show (C.ZH i.1 i.2.succ).enter ≤ 1 from (C.ZH i.1 i.2.succ).enter.property.2))
theorem QgT (C : Qb D) (i : C.Xz) :
  Qa (C.QaG i-(C.Qft i).val)=C.radius^2 := by
 exact (C.ZH i.1 i.2.succ).Qls
  ((show 0 ≤ (C.ZH i.1 i.2.castSucc).leave from (C.ZH i.1 i.2.castSucc).leave.property.1).trans_lt (C.QgD i))
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
theorem QeD (C : Qb D) (p q : C.Xz) (hpq : p ≠ q) :
  Disjoint (Set.range (C.arc p)) (Set.range (C.arc q)) := by
 apply Set.disjoint_left.mpr
 intro x hx hy
 have hxm := C.Qhy p x hx
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 rw [C.Qji] at hx hy
 obtain ⟨s,hs,hsx⟩ := hx
 obtain ⟨t,ht,htx⟩ := hy
 have hef : e=f := Qcq D e f s t (hsx.trans htx.symm)
  (hsx.symm ▸ hxm)
 subst f
 have hst : s=t := D.edge_injective e (hsx.trans htx.symm)
 rw [← hst] at ht
 have hij : i ≠ j := by
  intro he
  subst j
  exact hpq rfl
 rcases lt_or_gt_of_ne hij with hij | hji
 ·exact Set.disjoint_left.mp
   (Qbh (D.edge e) (C.node e) C.radius (C.ZH e) (C.separated e) i j hij) hs ht
 ·exact Set.disjoint_left.mp
   (Qbh (D.edge e) (C.node e) C.radius (C.ZH e) (C.separated e) j i hji) ht hs
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
abbrev Port (C : Qb D) := C.Xz × Bool
def Qw (C : Qb D) (p : C.Port) : Plane :=
 if p.2 then C.QaG p.1 else C.WE p.1
def Qbb (C : Qb D) (p : C.Port) : XP D :=
 if p.2 then C.Qft p.1 else C.QdU p.1
theorem QdB (C : Qb D) (p : C.Port) :
  C.Qw p ∈ Set.range (C.arc p.1) := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact ⟨0,(C.arc i).source⟩
 ·exact ⟨1,(C.arc i).target⟩
theorem Xq (C : Qb D) : Function.Injective C.Qw := by
 rintro ⟨i,s⟩ ⟨j,t⟩ he
 have hij : i=j := by
  by_contra h
  exact Set.disjoint_left.mp (C.QeD i j h)
   (C.QdB (i,s)) (he.symm ▸ C.QdB (j,t))
 subst j
 have hst : s=t := by
  cases s <;> cases t
  ·rfl
  ·exact False.elim (C.QdV i he)
  ·exact False.elim (C.QdV i he.symm)
  ·rfl
 subst t
 rfl
theorem WR (C : Qb D) (p : C.Port) :
  Qa (C.Qw p-(C.Qbb p).val)=C.radius^2 := by
 rcases p with ⟨i,flag⟩
 cases flag
 ·exact C.QfY i
 ·exact C.QgT i
abbrev XQ (C : Qb D) (x : XP D) := {p : C.Port // C.Qbb p=x}
theorem QaV (C : Qb D) (x : XP D) (p : C.XQ x) :
  Qa (C.Qw p.val-x.val)=C.radius^2 := by
 simpa only [p.property] using C.WR p.val
end Qd.Qb
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
abbrev QC (C : Qb D) :=
 (e : Edge) × {i : Fin (C.count e+1) // 0 < i.val ∧ i.val < C.count e}
def QS (C : Qb D) (p : C.QC) : XP D :=
 ⟨D.edge p.1 (C.node p.1 p.2.val),C.Qgq p.1 p.2.val⟩
def Qae (C : Qb D) (p : C.QC) : C.Xz :=
 ⟨p.1,⟨p.2.val.val-1,by have h := p.2.property; omega⟩⟩
def Qb4 (C : Qb D) (p : C.QC) : C.Xz :=
 ⟨p.1,⟨p.2.val.val,p.2.property.2⟩⟩
def XH (C : Qb D) (p : C.QC) : C.Port := (C.Qae p,true)
def XL (C : Qb D) (p : C.QC) : C.Port := (C.Qb4 p,false)
theorem QfN (C : Qb D) (p : C.QC) :
  (C.Qae p).2.succ=p.2.val := by
 apply Fin.ext
 change p.2.val.val-1+1=p.2.val.val
 have h := p.2.property.1
 omega
theorem QdC (C : Qb D) (p : C.QC) :
  C.Qbb (C.XH p)=C.QS p := by
 apply Subtype.ext
 change D.edge p.1 (C.node p.1 (C.Qae p).2.succ)=D.edge p.1 (C.node p.1 p.2.val)
 rw [C.QfN]
theorem QdD (C : Qb D) (p : C.QC) :
  C.Qbb (C.XL p)=C.QS p := rfl
theorem Qgr (C : Qb D) (p : C.QC) :
  C.Qw (C.XH p)=D.edge p.1 (C.ZH p.1 p.2.val).enter := by
 change D.edge p.1 (C.ZH p.1 (C.Qae p).2.succ).enter=_
 rw [C.QfN]
theorem Qgs (C : Qb D) (p : C.QC) :
  C.Qw (C.XL p)=D.edge p.1 (C.ZH p.1 p.2.val).leave := rfl
theorem WH (C : Qb D) (p : C.QC) :
  C.node p.1 p.2.val ∈ Set.Ioo (0 : unitInterval) 1 := by
 constructor
 ·rw [← C.first p.1]
  exact C.increasing p.1 (show (0 : Fin (C.count p.1+1)) < p.2.val from p.2.property.1)
 ·rw [← C.last p.1]
  exact C.increasing p.1 (show p.2.val < Fin.last (C.count p.1) from p.2.property.2)
theorem QaZ (C : Qb D) (p : C.QC) :
  (C.QS p).val ∈ Qc.crossingPoints D.toContinuousDrawing := by
 have hm := (C.QS p).property
 rcases hm with ⟨v,hv⟩ | hcross
 ·exact False.elim (D.interior_avoids_vertices p.1 (C.node p.1 p.2.val)
   (C.WH p) v hv.symm)
 ·exact hcross
def QX (C : Qb D) (p : C.QC) :
  Path (C.Qw (C.XH p)) (C.Qw (C.XL p)) :=
 Path.segment _ _
theorem Qei (C : Qb D) (p : C.QC) :
  Function.Injective (C.QX p) := by
 apply Path.segment_injective_of_ne
 intro he
 rw [C.Qgr,C.Qgs] at he
 exact (C.ZH p.1 p.2.val).QgC.ne (D.edge_injective p.1 he)
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
def Q7 (_C : Qb D) (v : Vertex) : XP D :=
 ⟨D.vertex v,Or.inl ⟨v,rfl⟩⟩
theorem QcC (C : Qb D) : Function.Injective C.Q7 := by
 intro v w he
 exact D.vertex_injective (congrArg Subtype.val he)
theorem Qb5 (C : Qb D) (v : Vertex → Plane)
  (hv : ∀ i, Qa (v i-D.vertex i) < C.radius^2)
  (i : Vertex) (p : C.XQ (C.Q7 i)) :
  Function.Injective (Path.segment (v i) (C.Qw p.val)) := by
 apply Path.segment_injective_of_ne
 intro he
 have h := hv i
 have hp : Qa (C.Qw p.val-D.vertex i)=C.radius^2 := C.QaV (C.Q7 i) p
 rw [he,hp] at h
 exact lt_irrefl _ h
theorem Qcg (C : Qb D) (v : Vertex → Plane)
  (hv : ∀ i, Qa (v i-D.vertex i) < C.radius^2)
  (i : Vertex) (p : C.XQ (C.Q7 i)) (t : unitInterval)
  (ht : t < 1) : Qa ((Path.segment (v i) (C.Qw p.val)) t-D.vertex i) < C.radius^2 := by
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact Qjj (D.vertex i) (v i) (C.Qw p.val) C.radius (hv i)
  (C.QaV (C.Q7 i) p) t.val ⟨t.property.1,ht⟩
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
theorem XT (C : Qb D) (p q : C.QC)
  (he : p.1=q.1) (hm : C.QS p=C.QS q) : p=q := by
 rcases p with ⟨e,i⟩
 rcases q with ⟨f,j⟩
 change e=f at he
 subst f
 congr 1
 apply Subtype.ext
 exact (C.increasing e).injective (D.edge_injective e (congrArg Subtype.val hm))
theorem QeE (C : Qb D) : Function.Injective C.XH := by
 intro p q he
 apply C.XT p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qbb he
 simpa only [C.QdC] using hh
theorem QeF (C : Qb D) : Function.Injective C.XL := by
 intro p q he
 apply C.XT p q (congrArg (fun x : C.Port => x.1.1) he)
 have hh := congrArg C.Qbb he
 simpa only [C.QdD] using hh
theorem ZE (C : Qb D) (p q : C.QC) :
  C.XH p ≠ C.XL q := by
 intro he
 have hh : true=false := congrArg Prod.snd he
 cases hh
theorem ZW (C : Qb D) (p : C.QC) :
  Qa (C.Qw (C.XH p)-(C.QS p).val)=C.radius^2 := by
 simpa only [C.QdC] using C.WR (C.XH p)
theorem Z1 (C : Qb D) (p : C.QC) :
  Qa (C.Qw (C.XL p)-(C.QS p).val)=C.radius^2 := by
 simpa only [C.QdD] using C.WR (C.XL p)
theorem Qaa (C : Qb D) (p q : C.QC)
  (hpq : p ≠ q) (hm : C.QS p=C.QS q) :
  Q8 (C.Qw (C.XH p)) (C.Qw (C.XL p))
   (C.Qw (C.XH q)) (C.Qw (C.XL q)) := by
 apply QcA (C.QS p).val _ _ _ _ C.radius
 ·exact C.ZW p
 ·exact C.Z1 p
 ·simpa only [hm] using C.ZW q
 ·simpa only [hm] using C.Z1 q
 ·exact C.Xq.ne (C.ZE p p)
 ·exact C.Xq.ne (C.ZE q q)
 ·exact C.Xq.ne (C.QeE.ne hpq)
 ·exact C.Xq.ne (C.ZE p q)
 ·exact C.Xq.ne (Ne.symm (C.ZE q p))
 ·exact C.Xq.ne (C.QeF.ne hpq)
theorem QcB (C : Qb D) (p q r : C.QC)
  (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
  (hpqM : C.QS p=C.QS q) (hprM : C.QS p=C.QS r) : False := by
 have heq : p.1 ≠ q.1 := fun he => hpq (C.XT p q he hpqM)
 have her : p.1 ≠ r.1 := fun he => hpr (C.XT p r he hprM)
 have hqrM : C.QS q=C.QS r := hpqM.symm.trans hprM
 have hfr : q.1 ≠ r.1 := fun he => hqr (C.XT q r he hqrM)
 have hp : (C.QS p).val ∈ Qc.edgeInterior D.toContinuousDrawing p.1 :=
  ⟨C.node p.1 p.2.val,C.WH p,rfl⟩
 have hq : (C.QS p).val ∈ Qc.edgeInterior D.toContinuousDrawing q.1 := by
  rw [hpqM]
  exact ⟨C.node q.1 q.2.val,C.WH q,rfl⟩
 have hr : (C.QS p).val ∈ Qc.edgeInterior D.toContinuousDrawing r.1 := by
  rw [hprM]
  exact ⟨C.node r.1 r.2.val,C.WH r,rfl⟩
 have hmem : (C.QS p).val ∈ Qc.edgeInterior D.toContinuousDrawing p.1 ∩
   Qc.edgeInterior D.toContinuousDrawing q.1 ∩ Qc.edgeInterior D.toContinuousDrawing r.1 := ⟨⟨hp,hq⟩,hr⟩
 rw [D.no_triples p.1 q.1 r.1 heq her hfr] at hmem
 exact hmem
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
def QcX (C : Qb D) (e : Edge) : C.Xz :=
 ⟨e,⟨0,C.count_pos e⟩⟩
def Qch (C : Qb D) (e : Edge) : C.Xz :=
 ⟨e,⟨C.count e-1,by have h := C.count_pos e; omega⟩⟩
theorem Qkg (C : Qb D) (e : Edge) :
  (C.Qch e).2.succ=Fin.last (C.count e) := by
 apply Fin.ext
 have h := C.count_pos e
 change C.count e-1+1=C.count e
 omega
theorem QjB (C : Qb D) (e : Edge) :
  C.QdU (C.QcX e)=C.Q7 (graph.src e) := by
 apply Subtype.ext
 change D.edge e (C.node e 0)=D.vertex (graph.src e)
 rw [C.first,Path.source]
theorem Qkh (C : Qb D) (e : Edge) :
  C.Qft (C.Qch e)=C.Q7 (graph.dst e) := by
 apply Subtype.ext
 change D.edge e (C.node e (C.Qch e).2.succ)=D.vertex (graph.dst e)
 rw [C.Qkg,C.last,Path.target]
def QaM (C : Qb D) (e : Edge) : C.XQ (C.Q7 (graph.src e)) :=
 ⟨(C.QcX e,false),C.QjB e⟩
def Qa4 (C : Qb D) (e : Edge) : C.XQ (C.Q7 (graph.dst e)) :=
 ⟨(C.Qch e,true),C.Qkh e⟩
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
theorem QfZ (z a b : Plane) (r : ℝ)
  (ha : Qa (a-z)=r^2) (hb : Qa (b-z)=r^2)
  (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
  Qa (Qk a b t-z) ≤ r^2 := by
 have he : Qa (Qk a b t-z)=
   (1-t)*Qa (a-z)+t*Qa (b-z)-t*(1-t)*Qa (b-a) := by
  dsimp [Qa,Qk]
  ring
 have hnon : 0 ≤ t*(1-t)*Qa (b-a) := by
  apply mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  dsimp [Qa]
  positivity
 rw [he,ha,hb]
 linarith
namespace Qb
variable  {D : Qg graph}
theorem Zr (C : Qb D) (p : C.QC) :
  Set.range (C.QX p) ⊆ QZ (C.QS p).val C.radius := by
 rintro x ⟨t,rfl⟩
 change Qa ((Path.segment _ _) t-(C.QS p).val) ≤ C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact QfZ _ _ _ _ (C.ZW p) (C.Z1 p) t.val t.property
theorem QaH (C : Qb D) (p : C.QC)
  (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
  Qa (C.QX p t-(C.QS p).val) < C.radius^2 := by
 change Qa ((Path.segment _ _) t-(C.QS p).val) < C.radius^2
 simp only [Path.segment_apply,AffineMap.lineMap_apply_module]
 exact QdW _ _ _ _ (C.ZW p) (C.Z1 p)
  (C.Xq.ne (C.ZE p p)) t.val ht
theorem W7 (C : Qb D) (p q : C.QC)
  (hm : C.QS p ≠ C.QS q) :
  Disjoint (Set.range (C.QX p)) (Set.range (C.QX q)) :=
 (C.ZV _ _ hm).mono (C.Zr p) (C.Zr q)
theorem QcW (C : Qb D) (p : C.Port) (x : XP D)
  (hx : C.Qbb p ≠ x) : C.radius^2 < Qa (C.Qw p-x.val) := by
 apply lt_of_not_ge
 intro hh
 have hp : C.Qw p ∈ QZ (C.Qbb p).val C.radius := (C.WR p).le
 exact Set.disjoint_left.mp (C.ZV _ _ hx) hp hh
theorem Qa0 (C : Qb D) (p : C.Port) (x : XP D) :
  C.radius^2 ≤ Qa (C.Qw p-x.val) := by
 by_cases he : C.Qbb p=x
 ·have hp := C.WR p
  rw [he] at hp
  exact hp.ge
 ·exact (C.QcW p x he).le
theorem Wh (C : Qb D) (p : C.QC)
  (v : Vertex) :
  Disjoint (Set.range (C.QX p)) (QZ (D.vertex v) C.radius) := by
 have hn : C.QS p ≠ C.Q7 v := by
  intro he
  exact QcR D (C.QS p).val (C.QaZ p) v (congrArg Subtype.val he)
 exact (C.ZV _ _ hn).mono (C.Zr p) Set.Subset.rfl
end Qb
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
theorem QbO (C : Qb D) (p q r : C.QC)
  (hpq : p ≠ q) (hpqM : C.QS p=C.QS q) (hprM : C.QS p=C.QS r) :
  r=p ∨ r=q := by
 by_cases hrp : r=p
 ·exact Or.inl hrp
 by_cases hrq : r=q
 ·exact Or.inr hrq
 exact False.elim (C.QcB p q r hpq (Ne.symm hrp) (Ne.symm hrq) hpqM hprM)
def Qbc (C : Qb D) (w : XP D) : Set Plane :=
 {x | ∃ p q : C.QC, p ≠ q ∧ C.QS p=w ∧ C.QS q=w ∧
  x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q)}
theorem QcL (C : Qb D) (w : XP D) :
  (C.Qbc w).Subsingleton := by
 rintro x ⟨p,q,hpq,hp,hq,hxp,hxq⟩ y ⟨r,s,hrs,hr,hs,hyr,hys⟩
 have hpm : C.QS p=C.QS q := hp.trans hq.symm
 have hrpair := C.QbO p q r hpq hpm (hp.trans hr.symm)
 have hspair := C.QbO p q s hpq hpm (hp.trans hs.symm)
 have hunique := Qb7 _ _ _ _
  (C.Qaa p q hpq hpm)
 rcases hrpair with rfl | rfl <;> rcases hspair with rfl | rfl
 ·exact False.elim (hrs rfl)
 ·exact hunique ⟨hxp,hxq⟩ ⟨hyr,hys⟩
 ·exact hunique ⟨hxp,hxq⟩ ⟨hys,hyr⟩
 ·exact False.elim (hrs rfl)
theorem Wi (C : Qb D) (p q : C.QC) {x : Plane}
  (hp : x ∈ Set.range (C.QX p)) (hq : x ∈ Set.range (C.QX q)) :
  C.QS p=C.QS q := by
 by_contra h
 exact Set.disjoint_left.mp (C.W7 p q h) hp hq
def Qak (C : Qb D) : Set Plane :=
 {x | ∃ p q : C.QC, p ≠ q ∧ x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q)}
theorem Zk (C : Qb D) {x : Plane} (hx : x ∈ C.Qak) :
  ∃ w : XP D, w.val ∈ Qc.crossingPoints D.toContinuousDrawing ∧ x ∈ C.Qbc w := by
 obtain ⟨p,q,hpq,hp,hq⟩ := hx
 refine ⟨C.QS p,C.QaZ p,p,q,hpq,rfl,?_,hp,hq⟩
 exact (C.Wi p q hp hq).symm
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
open scoped Classical
variable  {D : Qg graph}
def Qas (C : Qb D) (x : Plane) : Plane :=
 if hx : x ∈ C.Qak then (C.Zk hx).choose.val else 0
theorem Qdo (C : Qb D) :
  Set.MapsTo C.Qas C.Qak (Qc.crossingPoints D.toContinuousDrawing) := by
 intro x hx
 have hh := (C.Zk hx).choose_spec.1
 simpa only [Qas,dif_pos hx] using hh
theorem QdH (C : Qb D) :
  Set.InjOn C.Qas C.Qak := by
 intro x hx y hy he
 let w : XP D := (C.Zk hx).choose
 let v : XP D := (C.Zk hy).choose
 have hwx : x ∈ C.Qbc w := (C.Zk hx).choose_spec.2
 have hvy : y ∈ C.Qbc v := (C.Zk hy).choose_spec.2
 have hvw : w=v := by
  apply Subtype.ext
  simpa only [Qas,dif_pos hx,dif_pos hy] using he
 rw [← hvw] at hvy
 exact (C.QcL w) hwx hvy
theorem Qe4 (C : Qb D) : C.Qak.Finite :=
 Set.Finite.of_injOn C.Qdo C.QdH D.crossings_finite
end Qd.Qb
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D : Qg graph}
structure Qj (C : Qb D) where
 chain : ∀ i : C.Xz, Qe Set.univ (C.WE i) (C.QaG i)
 injective : ∀ i, Function.Injective (chain i).path
 outside : ∀ i t, t ∈ Set.Ioo (0 : unitInterval) 1 →
  (chain i).path t ∈ Qmf (fun x : XP D => x.val) C.radius
 disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (chain i).path) (Set.range (chain j).path)
namespace Qj
variable {C : Qb D}
theorem QaI (E : Qj C) (i : C.Xz) (t : unitInterval)
  (x : XP D) : C.radius^2 ≤ Qa ((E.chain i).path t-x.val) := by
 by_cases ht0 : t=0
 ·subst t
  rw [(E.chain i).path.source]
  exact C.Qa0 (i,false) x
 by_cases ht1 : t=1
 ·subst t
  rw [(E.chain i).path.target]
  exact C.Qa0 (i,true) x
 exact (E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩ x).le
theorem Qf0 (E : Qj C) (v : Vertex → Plane)
  (hv : ∀ i, Qa (v i-D.vertex i) < C.radius^2)
  (i : C.Xz) (t : unitInterval) (j : Vertex) : (E.chain i).path t ≠ v j := by
 intro he
 have h := E.QaI i t (C.Q7 j)
 rw [he] at h
 exact (hv j).not_ge h
theorem QaJ (E : Qj C) (i : C.Xz)
  (t : unitInterval) (x : XP D)
  (ht : (E.chain i).path t ∈ QZ x.val C.radius) : t=0 ∨ t=1 := by
 by_cases h0 : t=0
 ·exact Or.inl h0
 by_cases h1 : t=1
 ·exact Or.inr h1
 have h := E.outside i t ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm h0),
  lt_of_le_of_ne (show t ≤ 1 from t.property.2) h1⟩ x
 exact False.elim (h.not_ge ht)
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qg graph} {C : Qb D}
theorem QdX (E : Qj C) (i : C.Xz) (p : C.QC)
  (s t : unitInterval) (he : (E.chain i).path s=C.QX p t) : t=0 ∨ t=1 := by
 by_cases ht0 : t=0
 ·exact Or.inl ht0
 by_cases ht1 : t=1
 ·exact Or.inr ht1
 have h := C.QaH p t
  ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩
 have hx := E.QaI i s (C.QS p)
 rw [he] at hx
 exact False.elim (h.not_ge hx)
theorem Qaf (E : Qj C) (i : C.Xz) (p : C.QC)
  (s t : unitInterval) (he : (E.chain i).path s=C.QX p t) :
  (i=C.Qae p ∧ s=1 ∧ t=0) ∨ (i=C.Qb4 p ∧ s=0 ∧ t=1) := by
 have hs := E.QaJ i s (C.QS p) (by
  rw [he]
  exact C.Zr p ⟨t,rfl⟩)
 have ht := E.QdX i p s t he
 rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
 ·simp only [Path.source] at he
  have hp : (i,false)=C.XH p := C.Xq he
  have hh : false=true := congrArg Prod.snd hp
  cases hh
 ·simp only [Path.source,Path.target] at he
  have hp : (i,false)=C.XL p := C.Xq he
  exact Or.inr ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.source,Path.target] at he
  have hp : (i,true)=C.XH p := C.Xq he
  exact Or.inl ⟨congrArg Prod.fst hp,rfl,rfl⟩
 ·simp only [Path.target] at he
  have hp : (i,true)=C.XL p := C.Xq he
  have hh : true=false := congrArg Prod.snd hp
  cases hh
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qg graph} {C : Qb D}
theorem Qag (E : Qj C)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (i : C.Xz) (j : Vertex) (p : C.XQ (C.Q7 j))
  (s t : unitInterval) (he : (E.chain i).path s=(Path.segment (v j) (C.Qw p.val)) t) :
  t=1 ∧ ((s=0 ∧ (i,false)=p.val) ∨ (s=1 ∧ (i,true)=p.val)) := by
 have ht : t=1 := by
  apply le_antisymm (show t ≤ 1 from t.property.2)
  apply le_of_not_gt
  intro ht1
  have hinside := C.Qcg v hv j p t ht1
  have hout := E.QaI i s (C.Q7 j)
  rw [he] at hout
  exact hinside.not_ge hout
 subst t
 rw [Path.target] at he
 have hs := E.QaJ i s (C.Q7 j) (by
  rw [he]
  exact (C.QaV (C.Q7 j) p).le)
 refine ⟨rfl,?_⟩
 rcases hs with rfl | rfl
 ·rw [Path.source] at he
  exact Or.inl ⟨rfl,C.Xq he⟩
 ·rw [Path.target] at he
  exact Or.inr ⟨rfl,C.Xq he⟩
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
def Xn (C : Qb D) (e : Edge) (i : ℕ) : C.Xz :=
 ⟨e,⟨min i (C.count e-1),by have h := C.count_pos e; omega⟩⟩
theorem Qe3 (C : Qb D) (e : Edge) (i : ℕ)
  (hi : i < C.count e) : (C.Xn e i).2.val=i := by
 change min i (C.count e-1)=i
 omega
theorem QcY (C : Qb D) (e : Edge) (i j : ℕ)
  (hi : i < C.count e) (hj : j < C.count e)
  (h : C.Xn e i=C.Xn e j) : i=j := by
 have hh := congrArg (fun p : C.Xz => p.2.val) h
 simpa only [C.Qe3 e i hi,C.Qe3 e j hj] using hh
theorem Qhz (C : Qb D) (e : Edge) :
  C.Xn e 0=C.QcX e := by
 simp [Xn,QcX]
theorem Qim (C : Qb D) (e : Edge) :
  C.Xn e (C.count e-1)=C.Qch e := by
 simp [Xn,Qch]
def XR (C : Qb D) (e : Edge) (j : ℕ)
  (hj : j+1 < C.count e) : C.QC :=
 ⟨e,⟨⟨j+1,by omega⟩,⟨Nat.succ_pos j,hj⟩⟩⟩
theorem Qci (C : Qb D) (e : Edge)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.Qae (C.XR e j hj)=C.Xn e j := by
 unfold Qae XR Xn
 congr 1
 apply Fin.ext
 change j+1-1=min j (C.count e-1)
 omega
theorem Qcj (C : Qb D) (e : Edge)
  (j : ℕ) (hj : j+1 < C.count e) :
  C.Qb4 (C.XR e j hj)=C.Xn e (j+1) := by
 unfold Qb4 XR Xn
 congr 1
 apply Fin.ext
 change j+1=min (j+1) (C.count e-1)
 omega
theorem QhA (C : Qb D) (e : Edge) (i j : ℕ)
  (hi : i+1 < C.count e) (hj : j+1 < C.count e)
  (h : C.XR e i hi=C.XR e j hj) : i=j := by
 have hh : i+1=j+1 := congrArg (fun p : C.QC => p.2.val.val) h
 omega
end Qb
namespace Qj
variable  {D : Qg graph} {C : Qb D}
def QeG (E : Qj C) (e : Edge) (i : ℕ) :
  Path (C.WE (C.Xn e i)) (C.QaG (C.Xn e i)) :=
 (E.chain (C.Xn e i)).path
def Qdm (C : Qb D) (e : Edge) (i : ℕ) :
  Path (C.QaG (C.Xn e i)) (C.WE (C.Xn e (i+1))) := Path.segment _ _
theorem Qbp (e : Edge) (j : ℕ) (hj : j+1 < C.count e)
  (t : unitInterval) :
  Qdm C e j t=C.QX (C.XR e j hj) t := by
 change (Path.segment _ _ : Path _ _) t=(Path.segment _ _ : Path _ _) t
 have ha : C.Qw (C.XH (C.XR e j hj))=C.QaG (C.Xn e j) := by
  change C.QaG (C.Qae (C.XR e j hj))=_
  rw [C.Qci]
 have hb : C.Qw (C.XL (C.XR e j hj))=C.WE (C.Xn e (j+1)) := by
  change C.WE (C.Qb4 (C.XR e j hj))=_
  rw [C.Qcj]
 simp only [Path.segment_apply,ha,hb]
theorem Qar (e : Edge) (j : ℕ) (hj : j+1 < C.count e) :
  Set.range (Qdm C e j)=Set.range (C.QX (C.XR e j hj)) := by
 congr 1
 funext t
 exact Qbp e j hj t
def Wn (E : Qj C) (e : Edge) :
  Path (C.WE (C.Xn e 0)) (C.QaG (C.Xn e (C.count e-1))) :=
 QbU (fun i => C.WE (C.Xn e i))
  (fun i => C.QaG (C.Xn e i)) (E.QeG e) (Qdm C e) (C.count e-1)
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qg graph} {C : Qb D}
theorem Qfu (E : Qj C) (e : Edge) :
  Function.Injective (E.Wn e) := by
 have hc := C.count_pos e
 apply QdF
 ·intro i hi
  exact E.injective _
 ·intro j hj
  have h := C.Qei (C.XR e j (by omega))
  intro s t he
  apply h
  simpa only [Qbp (C:=C) e j (by omega)] using he
 ·intro i j hi hj hij
  exact E.disjoint _ _ (fun he => hij (C.QcY e i j (by omega) (by omega) he))
 ·intro i j hi hj hij
  rw [Qar e i (by omega),Qar e j (by omega)]
  apply C.W7
  intro he
  apply hij
  apply C.QhA e i j
  exact C.XT _ _ rfl he
 ·intro i j hi hj x hx hy
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  have hbridge := Qbp (C:=C) e j (by omega) t
  have hm := E.Qaf (C.Xn e i)
   (C.XR e j (by omega)) s t (hs.trans (ht.symm.trans hbridge))
  rcases hm with ⟨he,rfl,rfl⟩ | ⟨he,rfl,rfl⟩
  ·rw [C.Qci] at he
   have hij := C.QcY e i j (by omega) (by omega) he
   refine Or.inl ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QeG e j).target
  ·rw [C.Qcj] at he
   have hij := C.QcY e i (j+1) (by omega) (by omega) he
   refine Or.inr ⟨hij,?_⟩
   subst i
   exact hs.symm.trans (E.QeG e (j+1)).source
theorem ZI (E : Qj C) (e : Edge) (x : Plane) :
  x ∈ Set.range (E.Wn e) ↔
   (∃ i : C.Xz, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
   (∃ p : C.QC, p.1=e ∧ x ∈ Set.range (C.QX p)) := by
 have hc := C.count_pos e
 rw [Wn,Qbq]
 constructor
 ·rintro (⟨i,hi,hx⟩ | ⟨j,hj,hx⟩)
  ·exact Or.inl ⟨C.Xn e i,rfl,hx⟩
  ·exact Or.inr ⟨C.XR e j (by omega),rfl,
    by simpa only [Qar (C:=C) e j (by omega)] using hx⟩
 ·rintro (⟨⟨f,i⟩,he,hx⟩ | ⟨⟨f,⟨j,hj⟩⟩,he,hx⟩)
  ·change f=e at he
   subst f
   refine Or.inl ⟨i.val,by omega,?_⟩
   have heq : C.Xn e i.val=⟨e,i⟩ := by
    unfold Qb.Xn
    congr 1
    apply Fin.ext
    change min i.val (C.count e-1)=i.val
    omega
   change x ∈ Set.range (E.chain (C.Xn e i.val)).path
   rw [heq]
   exact hx
  ·change f=e at he
   subst f
   refine Or.inr ⟨j.val-1,by omega,?_⟩
   rw [Qar e (j.val-1) (by omega)]
   have heq : C.XR e (j.val-1) (by omega)=⟨e,⟨j,hj⟩⟩ := by
    unfold Qb.XR
    congr 1
    apply Subtype.ext
    apply Fin.ext
    change j.val-1+1=j.val
    omega
   rw [heq]
   exact hx
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
theorem Zb (C : Qb D)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (j : Vertex) (p : C.XQ (C.Q7 j)) :
  Set.range (Path.segment (v j) (C.Qw p.val)) ⊆ QZ (D.vertex j) C.radius := by
 rintro x ⟨t,rfl⟩
 by_cases ht : t=1
 ·subst t
  rw [Path.target]
  exact (C.QaV (C.Q7 j) p).le
 ·exact (C.Qcg v hv j p t
   (lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht)).le
theorem WZ (C : Qb D)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (j k : Vertex) (hjk : j ≠ k)
  (p : C.XQ (C.Q7 j)) (q : C.XQ (C.Q7 k)) :
  Disjoint (Set.range (Path.segment (v j) (C.Qw p.val)))
   (Set.range (Path.segment (v k) (C.Qw q.val))) :=
 (C.ZV _ _ (C.QcC.ne hjk)).mono
  (C.Zb v hv j p) (C.Zb v hv k q)
end Qb
namespace Qj
variable  {D : Qg graph} {C : Qb D}
theorem QcD (E : Qj C)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (e : Edge) (j : Vertex) (p : C.XQ (C.Q7 j))
  (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : x=C.Qw p.val := by
 rcases (E.ZI e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have he := E.Qag v hv i j p s t (hs.trans ht.symm)
  rw [he.1,Path.target] at ht
  exact ht.symm
 ·exact False.elim (Set.disjoint_left.mp (C.Wh q j)
   hx (C.Zb v hv j p hy))
def QbI (E : Qj C) (e : Edge) :
  Path (C.WE (C.QcX e)) (C.QaG (C.Qch e)) :=
 (E.Wn e).cast (congrArg C.WE (C.Qhz e).symm)
  (congrArg C.QaG (C.Qim e).symm)
theorem Qfv (E : Qj C) (e : Edge) :
  Set.range (E.QbI e)=Set.range (E.Wn e) := rfl
theorem QdY (E : Qj C) (e : Edge) :
  Function.Injective (E.QbI e) := E.Qfu e
end Qj
end Qd
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qg graph} {C : Qb D}
def QdG (C : Qb D) (v : Vertex → Plane) (e : Edge) :
  Path (v (graph.src e)) (C.WE (C.QcX e)) := Path.segment _ _
def Qfw (C : Qb D) (v : Vertex → Plane) (e : Edge) :
  Path (C.QaG (C.Qch e)) (v (graph.dst e)) := (Path.segment _ _).symm
def XC (E : Qj C) (v : Vertex → Plane)
  (e : Edge) : Path (v (graph.src e)) (v (graph.dst e)) :=
 ((QdG C v e).trans (E.QbI e)).trans (Qfw C v e)
theorem Qfx (v : Vertex → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Edge) :
  Function.Injective (QdG C v e) := C.Qb5 v hv _ (C.QaM e)
theorem Qa1 (v : Vertex → Plane) (e : Edge) :
  Set.range (Qfw C v e)=Set.range (Path.segment (v (graph.dst e)) (C.Qw (C.Qa4 e).val)) := by
 exact Path.symm_range _
theorem Qgt (v : Vertex → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Edge) :
  Function.Injective (Qfw C v e) := by
 intro s t he
 have hh := C.Qb5 v hv _ (C.Qa4 e) he
 have hval := congrArg Subtype.val hh
 apply Subtype.ext
 change 1-s.val=1-t.val at hval
 linarith
theorem Qaz (E : Qj C) (v : Vertex → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Edge) :
  Function.Injective (E.XC v e) := by
 have hfirst : Function.Injective ((QdG C v e).trans (E.QbI e)) := by
  apply Qba _ _ (Qfx v hv e) (E.QdY e)
  intro x hx hy
  exact E.QcD v hv e _ (C.QaM e) x hy hx
 apply Qba _ _ hfirst (Qgt v hv e)
 intro x hx hy
 rw [Path.trans_range] at hx
 rw [Qa1] at hy
 rcases hx with hx | hx
 ·have hd := C.WZ v hv (graph.src e) (graph.dst e)
   (graph.loopless e) (C.QaM e) (C.Qa4 e)
  exact False.elim (Set.disjoint_left.mp hd hx hy)
 ·exact E.QcD v hv e _ (C.Qa4 e) x hx hy
theorem QbM (E : Qj C) (v : Vertex → Plane)
  (e : Edge) (x : Plane) :
  x ∈ Set.range (E.XC v e) ↔
   (x ∈ Set.range (QdG C v e) ∨
    (∃ i : C.Xz, i.1=e ∧ x ∈ Set.range (E.chain i).path) ∨
    (∃ p : C.QC, p.1=e ∧ x ∈ Set.range (C.QX p))) ∨
   x ∈ Set.range (Qfw C v e) := by
 simp only [XC,Path.trans_range,Set.mem_union,Qfv,E.ZI]
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
theorem Qb6 (C : Qb D)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (j k : Vertex) (p : C.XQ (C.Q7 j))
  (hk : v k ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : k=j := by
 by_contra hkj
 have hd := C.ZV _ _ (C.QcC.ne (Ne.symm hkj))
 exact Set.disjoint_left.mp hd (C.Zb v hv j p hk) (hv k).le
end Qb
namespace Qj
variable  {D : Qg graph} {C : Qb D}
theorem Qdn (E : Qj C) (v : Vertex → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Edge)
  (j : Vertex) : v j ∉ Set.range (E.Wn e) := by
 intro hx
 rcases (E.ZI e (v j)).mp hx with ⟨i,hi,⟨t,ht⟩⟩ | ⟨p,hp,hx⟩
 ·exact E.Qf0 v hv i t j ht
 ·exact Set.disjoint_left.mp (C.Wh p j) hx (hv j).le
theorem Qej (E : Qj C) (v : Vertex → Plane)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) (e : Edge)
  (j : Vertex) (hj : v j ∈ Set.range (E.XC v e)) :
  j=graph.src e ∨ j=graph.dst e := by
 rw [XC,Path.trans_range,Path.trans_range] at hj
 rcases hj with (hj | hj) | hj
 ·exact Or.inl (C.Qb6 v hv _ j (C.QaM e) hj)
 ·exact False.elim (E.Qdn v hv e j hj)
 ·rw [Qa1] at hj
  exact Or.inr (C.Qb6 v hv _ j (C.Qa4 e) hj)
theorem Zn (E : Qj C)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (e : Edge) (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
  (j : Vertex) : E.XC v e t ≠ v j := by
 intro he
 rcases E.Qej v hv e j ⟨t,he⟩ with rfl | rfl
 ·have hh := E.Qaz v hv e (he.trans (E.XC v e).source.symm)
  exact ht.1.ne hh.symm
 ·have hh := E.Qaz v hv e (he.trans (E.XC v e).target.symm)
  exact ht.2.ne hh
def Zm (E : Qj C) (v : Vertex → Plane)
  (hvinj : Function.Injective v) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2) :
  Qc.ContinuousDrawing graph where
 vertex := v
 vertex_injective := hvinj
 edge := E.XC v
 edge_injective := E.Qaz v hv
 interior_avoids_vertices := E.Zn v hv
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qg graph} {C : Qb D}
theorem QbN (E : Qj C) (e : Edge)
  (i : C.Xz) (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (E.chain i).path) : e=i.1 := by
 rcases (E.ZI e x).mp hx with ⟨j,hj,hx⟩ | ⟨p,hp,hx⟩
 ·have he : j=i := by
   by_contra hji
   exact Set.disjoint_left.mp (E.disjoint j i hji) hx hy
  exact hj.symm.trans (congrArg Sigma.fst he)
 ·obtain ⟨s,hs⟩ := hy
  obtain ⟨t,ht⟩ := hx
  rcases E.Qaf i p s t (hs.trans ht.symm) with
   ⟨hi,_,_⟩ | ⟨hi,_,_⟩
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
  ·exact hp.symm.trans (congrArg Sigma.fst hi).symm
theorem Qfy (E : Qj C)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (e : Edge) (j : Vertex) (p : C.XQ (C.Q7 j))
  (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : e=p.val.1.1 := by
 rcases (E.ZI e x).mp hx with ⟨i,hi,⟨s,hs⟩⟩ | ⟨q,hq,hx⟩
 ·obtain ⟨t,ht⟩ := hy
  have hm := E.Qag v hv i j p s t (hs.trans ht.symm)
  rcases hm.2 with ⟨_,he⟩ | ⟨_,he⟩
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
  ·exact hi.symm.trans (congrArg (fun r : C.Port => r.1.1) he)
 ·exact False.elim (Set.disjoint_left.mp (C.Wh q j)
   hx (C.Zb v hv j p hy))
theorem QcZ (E : Qj C) (e f : Edge)
  (hef : e ≠ f) (x : Plane) (hx : x ∈ Set.range (E.Wn e))
  (hy : x ∈ Set.range (E.Wn f)) :
  ∃ p q : C.QC, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q) := by
 have he : ∃ p : C.QC, p.1=e ∧ x ∈ Set.range (C.QX p) := by
  rcases (E.ZI e x).mp hx with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.QbN f i x hy hh).trans hi).symm)
  ·exact hh
 have hf : ∃ q : C.QC, q.1=f ∧ x ∈ Set.range (C.QX q) := by
  rcases (E.ZI f x).mp hy with ⟨i,hi,hh⟩ | hh
  ·exact False.elim (hef ((E.QbN e i x hx hh).trans hi))
  ·exact hh
 obtain ⟨p,hp,hxp⟩ := he
 obtain ⟨q,hq,hxq⟩ := hf
 exact ⟨p,q,hp,hq,hxp,hxq⟩
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
theorem Qck (C : Qb D)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (j k : Vertex) (p : C.XQ (C.Q7 j)) (q : C.XQ (C.Q7 k))
  (hpq : p.val ≠ q.val) (x : Plane)
  (hx : x ∈ Set.range (Path.segment (v j) (C.Qw p.val)))
  (hy : x ∈ Set.range (Path.segment (v k) (C.Qw q.val))) : x=v j := by
 by_cases hjk : j=k
 ·subst k
  exact QfO _ _ _ (hdet j p q (fun he => hpq (congrArg Subtype.val he)))
   (by simpa only [Path.range_segment] using hx) (by simpa only [Path.range_segment] using hy)
 ·exact False.elim (Set.disjoint_left.mp (C.WZ v hv j k hjk p q) hx hy)
end Qb
namespace Qj
variable  {D : Qg graph} {C : Qb D}
theorem QbP (E : Qj C)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e : Edge) (j : Vertex) (p : C.XQ (C.Q7 j))
  (hep : e ≠ p.val.1.1) (x : Plane) (hx : x ∈ Set.range (E.XC v e))
  (hy : x ∈ Set.range (Path.segment (v j) (C.Qw p.val))) : x=v j := by
 rw [XC,Path.trans_range,Path.trans_range] at hx
 rcases hx with (hx | hx) | hx
 ·exact C.Qck v hv hdet j _ p (C.QaM e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
 ·exact False.elim (hep (E.Qfy v hv e j p x hx hy))
 ·rw [Qa1] at hx
  exact C.Qck v hv hdet j _ p (C.Qa4 e)
   (fun he => hep (congrArg (fun r : C.Port => r.1.1) he).symm) x hy hx
theorem WI (E : Qj C)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e f : Edge) (hef : e ≠ f) (x : Plane)
  (havoid : ∀ j, x ≠ v j) (hx : x ∈ Set.range (E.XC v e))
  (hy : x ∈ Set.range (E.XC v f)) :
  ∃ p q : C.QC, p.1=e ∧ q.1=f ∧
   x ∈ Set.range (C.QX p) ∧ x ∈ Set.range (C.QX q) := by
 have hm (a b : Edge) (hab : a ≠ b)
   (ha : x ∈ Set.range (E.XC v a)) (hb : x ∈ Set.range (E.XC v b)) :
   x ∈ Set.range (E.Wn a) := by
  rw [XC,Path.trans_range,Path.trans_range] at ha
  rcases ha with (ha | ha) | ha
  ·exact False.elim (havoid _ (E.QbP v hv hdet b _ (C.QaM a)
    (Ne.symm hab) x hb ha))
  ·exact ha
  ·rw [Qa1] at ha
   exact False.elim (havoid _ (E.QbP v hv hdet b _ (C.Qa4 a)
    (Ne.symm hab) x hb ha))
 exact E.QcZ e f hef x (hm e f hef hx hy) (hm f e (Ne.symm hef) hy hx)
theorem Qdp (E : Qj C)
  (v : Vertex → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0) :
  Qc.crossingPoints (E.Zm v hvinj hv) ⊆ C.Qak := by
 rintro x ⟨e,f,hef,⟨s,hs,he⟩,⟨t,ht,hf⟩⟩
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.WI v hv hdet e f hef x
  (fun j heq => E.Zn v hv e s hs j (he.trans heq))
  ⟨s,he⟩ ⟨t,hf⟩
 exact ⟨p,q,(fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))),hxp,hxq⟩
theorem Qdq (E : Qj C)
  (v : Vertex → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0) :
  (Qc.crossingPoints (E.Zm v hvinj hv)).Finite :=
 C.Qe4.subset (E.Qdp v hvinj hv hdet)
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qg graph} {C : Qb D}
theorem Qfz (E : Qj C)
  (v : Vertex → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e f g : Edge) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
  Qc.edgeInterior (E.Zm v hvinj hv) e ∩
   Qc.edgeInterior (E.Zm v hvinj hv) f ∩
   Qc.edgeInterior (E.Zm v hvinj hv) g=∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro x ⟨⟨⟨s,hs,he⟩,⟨t,ht,hf⟩⟩,⟨u,hu,hg⟩⟩
 have ha : ∀ j, x ≠ v j := fun j heq =>
  E.Zn v hv e s hs j (he.trans heq)
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.WI v hv hdet e f hef x ha ⟨s,he⟩ ⟨t,hf⟩
 obtain ⟨r,z,hr,hz,hxr,hxz⟩ := E.WI v hv hdet e g heg x ha ⟨s,he⟩ ⟨u,hg⟩
 apply C.QcB p q z
 ·intro heq
  exact hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 ·intro heq
  exact heg (hp.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·intro heq
  exact hfg (hq.symm.trans ((congrArg Sigma.fst heq).trans hz))
 ·exact C.Wi p q hxp hxq
 ·exact C.Wi p z hxp hxz
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qd.Qj
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
def WJ (C : Qb D) (p : C.QC) : Set Plane :=
 {x | Qa (x-(C.QS p).val) < C.radius^2}
theorem Qf1 (C : Qb D) (p : C.QC) : IsOpen (C.WJ p) := by
 apply isOpen_lt _ continuous_const
 unfold Qa
 fun_prop
theorem Qbe (C : Qb D) (p : C.QC) :
  C.WJ p ⊆ QZ (C.QS p).val C.radius := by
 intro x hx
 exact (show Qa (x-(C.QS p).val) < C.radius^2 from hx).le
theorem Wj (C : Qb D) (p : C.QC)
  (j : Vertex) :
  Disjoint (C.WJ p) (QZ (D.vertex j) C.radius) := by
 have hn : C.QS p ≠ C.Q7 j := by
  intro he
  exact QcR D (C.QS p).val (C.QaZ p) j (congrArg Subtype.val he)
 exact (C.ZV _ _ hn).mono (C.Qbe p) Set.Subset.rfl
theorem Qdd (C : Qb D) (p : C.QC)
  (x : Plane) (hx : x ∈ C.WJ p) :
  x ∈ Set.range (C.QX p) ↔
   x ∈ QJ (C.Qw (C.XH p)) (C.Qw (C.XL p)) := by
 constructor
 ·rintro ⟨t,ht⟩
  have ht0 : t ≠ 0 := by
   intro he
   subst t
   rw [Path.source] at ht
   change Qa (x-(C.QS p).val) < C.radius^2 at hx
   rw [← ht,C.ZW] at hx
   exact lt_irrefl _ hx
  have ht1 : t ≠ 1 := by
   intro he
   subst t
   rw [Path.target] at ht
   change Qa (x-(C.QS p).val) < C.radius^2 at hx
   rw [← ht,C.Z1] at hx
   exact lt_irrefl _ hx
  refine ⟨t.val,⟨?_,?_⟩,?_⟩
  ·exact lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm))
  ·exact lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))
  ·simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht
 ·rintro ⟨t,ht,he⟩
  refine ⟨⟨t,ht.1.le,ht.2.le⟩,?_⟩
  simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using he
end Qb
namespace Qj
variable  {D : Qg graph} {C : Qb D}
theorem Qcr (E : Qj C)
  (v : Vertex → Plane) (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (p : C.QC) (x : Plane) (hx : x ∈ C.WJ p) :
  x ∈ Set.range (E.XC v p.1) ↔ x ∈ Set.range (C.QX p) := by
 constructor
 ·intro he
  rcases (E.QbM v p.1 x).mp he with (he | ⟨i,hi,he⟩ | ⟨q,hq,he⟩) | he
  ·exact False.elim (Set.disjoint_left.mp (C.Wj p _)
    hx (C.Zb v hv _ (C.QaM p.1) he))
  ·obtain ⟨t,rfl⟩ := he
   exact False.elim (hx.not_ge (E.QaI i t (C.QS p)))
  ·have hm : C.QS q=C.QS p := by
    by_contra hn
    exact Set.disjoint_left.mp (C.ZV _ _ hn)
     (C.Zr q he) (C.Qbe p hx)
   have hqp := C.XT q p hq hm
   exact hqp ▸ he
  ·rw [Qa1] at he
   exact False.elim (Set.disjoint_left.mp (C.Wj p _)
    hx (C.Zb v hv _ (C.Qa4 p.1) he))
 ·intro he
  apply (E.QbM v p.1 x).mpr
  exact Or.inl (Or.inr (Or.inr ⟨p,rfl,he⟩))
theorem Qaw (E : Qj C)
  (v : Vertex → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (p : C.QC) (x : Plane) (hx : x ∈ C.WJ p) :
  x ∈ Qc.edgeInterior (E.Zm v hvinj hv) p.1 ↔
   x ∈ QJ (C.Qw (C.XH p)) (C.Qw (C.XL p)) := by
 have havoid : ∀ j, x ≠ v j := by
  intro j he
  exact Set.disjoint_left.mp (C.Wj p j) hx (he.symm ▸ (hv j).le)
 rw [← C.Qdd p x hx,← E.Qcr v hv p x hx]
 constructor
 ·rintro ⟨t,ht,he⟩
  exact ⟨t,he⟩
 ·rintro ⟨t,he⟩
  have ht0 : t ≠ 0 := by
   intro ht
   subst t
   rw [Path.source] at he
   exact havoid _ he.symm
  have ht1 : t ≠ 1 := by
   intro ht
   subst t
   rw [Path.target] at he
   exact havoid _ he.symm
  exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) (Ne.symm ht0),
   lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht1⟩,he⟩
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qg graph}
theorem Qc0 (C : Qb D) (p q : C.QC)
  (hpq : p ≠ q) (x : Plane) (hxp : x ∈ Set.range (C.QX p))
  (hxq : x ∈ Set.range (C.QX q)) :
  x ∈ C.WJ p ∧
   Qc.ProperCrossing
    (QJ (C.Qw (C.XH p)) (C.Qw (C.XL p)))
    (QJ (C.Qw (C.XH q)) (C.Qw (C.XL q))) x := by
 have hm := C.Wi p q hxp hxq
 obtain ⟨s,hs⟩ := hxp
 obtain ⟨t,ht⟩ := hxq
 have hst : Qk (C.Qw (C.XH p)) (C.Qw (C.XL p)) s.val =
   Qk (C.Qw (C.XH q)) (C.Qw (C.XL q)) t.val := by
  simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs.trans ht.symm
 obtain ⟨hd,hsi,hti⟩ := C.Qaa p q hpq hm s.val s.property t.val t.property hst
 refine ⟨?_,?_⟩
 ·rw [← hs]
  exact C.QaH p s hsi
 ·constructor
  apply Qfk _ _ _ _ x hd
  ·exact ⟨s.val,hsi,by simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using hs⟩
  ·exact ⟨t.val,hti,by simpa only [QX,Path.segment_apply,AffineMap.lineMap_apply_module,Qk] using ht⟩
end Qb
namespace Qj
variable  {D : Qg graph} {C : Qb D}
theorem Qdr (E : Qj C)
  (v : Vertex → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
  (e f : Edge) (hef : e ≠ f) (x : Plane)
  (hx : x ∈ Qc.edgeInterior (E.Zm v hvinj hv) e)
  (hy : x ∈ Qc.edgeInterior (E.Zm v hvinj hv) f) :
  Qc.ProperCrossing (Qc.edgeInterior (E.Zm v hvinj hv) e)
   (Qc.edgeInterior (E.Zm v hvinj hv) f) x := by
 obtain ⟨s,hs,he⟩ := hx
 obtain ⟨t,ht,hf⟩ := hy
 obtain ⟨p,q,hp,hq,hxp,hxq⟩ := E.WI v hv hdet e f hef x
  (fun j heq => E.Zn v hv e s hs j (he.trans heq)) ⟨s,he⟩ ⟨t,hf⟩
 have hpq : p ≠ q := fun heq => hef (hp.symm.trans ((congrArg Sigma.fst heq).trans hq))
 have hm := C.Wi p q hxp hxq
 obtain ⟨hxin,hproper⟩ := C.Qc0 p q hpq x hxp hxq
 constructor
 apply QfP _ _ _ _ x hproper.chart_exists (C.WJ p) (C.Qf1 p) hxin
 ·intro z hz
  simpa only [hp] using (E.Qaw v hvinj hv p z hz).symm
 ·intro z hz
  have hzq : z ∈ C.WJ q := by
   change Qa (z-(C.QS q).val) < C.radius^2
   rw [← hm]
   exact hz
  simpa only [hq] using (E.Qaw v hvinj hv q z hzq).symm
def Wd (E : Qj C)
  (v : Vertex → Plane) (hvinj : Function.Injective v)
  (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
  (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
   QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0) : Qc.AdmissibleDrawing graph where
 toContinuousDrawing := E.Zm v hvinj hv
 crossings_finite := E.Qdq v hvinj hv hdet
 crossings_proper := E.Qdr v hvinj hv hdet
 no_triples := E.Qfz v hvinj hv hdet
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
namespace Qj
variable  {D : Qg graph} {C : Qb D}
end Qj
end Qd
end
end
section
noncomputable section
open Set
namespace Qd
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qb
variable {D : Qg graph}
end Qb
namespace Qj
variable {D : Qg graph} {C : Qb D}
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
namespace Qj
variable {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qj
end Qd
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qc.AdmissibleDrawing graph}
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qc.AdmissibleDrawing graph}
end Qd.Qb
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
end Qd
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qb
variable  {D : Qc.AdmissibleDrawing graph}
end Qb
namespace Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
namespace WS
variable {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q r : C.QC}
end WS
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
namespace WS
variable {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {r : C.QC}
end WS
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.WS
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {r : C.QC}
end Qd.WS
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qc.ContinuousDrawing
end Qc.ContinuousDrawing
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qc.ContinuousDrawing
end Qc.ContinuousDrawing
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
variable  {D D' : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg} {P : ∀ e, Qr (D'.edge e)}
 {p q : C.QC}
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qd.Qj
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd
namespace Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qj
end Qd
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
 (E : Qj C) (v : Vertex → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
 (E : Qj C) (v : Vertex → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
 (E : Qj C) (v : Vertex → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
 (E : Qj C) (v : Vertex → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
 (E : Qj C) (v : Vertex → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 {p q : C.QC}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
 (E : Qj C) (v : Vertex → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
 (E : Qj C) (v : Vertex → Plane) (hvinj : Function.Injective v)
 (hv : ∀ j, Qa (v j-D.vertex j) < C.radius^2)
 (hdet : ∀ j (p q : C.XQ (C.Q7 j)), p ≠ q →
  QG (C.Qw p.val-v j) (C.Qw q.val-v j) ≠ 0)
 (P : ∀ e, Qr ((E.Wd v hvinj hv hdet).edge e))
 {p q : C.QC}
end Qd.Qj
end
end
section
noncomputable section
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qd.Qj
variable  {D : Qc.AdmissibleDrawing graph} {C : Qb D.toQg}
end Qd.Qj
end
end
end Qo
end
section
namespace Qo
section
noncomputable section
open Set
open scoped Classical
namespace Qc
variable {V E : Type}
namespace ContinuousDrawing
variable {G : Qz V E}
end ContinuousDrawing
namespace AdmissibleDrawing
variable {G : Qz V E}
end AdmissibleDrawing
end Qc
end
end
section
noncomputable section
namespace Qc
variable {V E : Type}
namespace AdmissibleDrawing
variable {G H : Qz V E}
end AdmissibleDrawing
end Qc
end
end
section
noncomputable section
open Set
open scoped Classical
namespace Qc
variable {V E : Type} {G : Qz V E}
end Qc
end
end
section
noncomputable section
namespace Qd
open Zarankiewicz
variable {Vertex Edge : Type} {graph : Qc.Qz Vertex Edge}
namespace Qj
variable {D : Qc.AdmissibleDrawing graph}
 {C : Qb D.toQg}
end Qj
end Qd
end
end
section
noncomputable section
namespace Qd
open Zarankiewicz
open scoped Classical
variable {Vertex Edge : Type} [Fintype Vertex] [Fintype Edge]
 {graph : Qc.Qz Vertex Edge}
end Qd
end
end
section
noncomputable section
namespace Qc
variable {V E : Type} [Fintype V] [Fintype E] (G : Qz V E)
end Qc
end
end
end Qo
end
namespace CertificateRealization
open Qo Qo.Qc
end CertificateRealization

namespace TensorLeaf
open Qo Qo.Qc
noncomputable def push {n} (D : OMA.S_arxiv_2009_03418.AdmissibleDrawing (OMA.S_arxiv_2009_03418.completeGraph n)) : Qc.AdmissibleDrawing (Qc.completeGraph n) where
 vertex := D.vertex
 vertex_injective := D.vertex_injective
 edge := D.edge
 edge_injective := D.edge_injective
 interior_avoids_vertices := D.interior_avoids_vertices
 crossings_finite := D.crossings_finite
 no_triples := D.no_triples
 crossings_proper e f h x he hf := ⟨(D.crossings_proper e f h x he hf).chart_exists⟩
theorem leaf : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H2 := by
 intro s hs
 dsimp only
 intro A ⟨hadj, hpoly⟩
 choose m hm k hk h0 h1 hnk haff using hpoly
 let N : Xh (Qc.completeGraph (2*s+1)) :=
  {toAdmissibleDrawing := push A
   QE := fun e => ⟨m e, hm e, k e, hk e, h0 e, h1 e, haff e⟩
   Qi7 := hadj
   QfW := hnk }
 obtain ⟨O⟩ := Qmj _ N
 obtain ⟨orders, hlocal⟩ := Qln N O
 obtain ⟨hl, hr, hL, hR, hS⟩ := Qie N O
 exact ⟨Xy O, ⟨orders, hl, hr, hL, hR, hS, hlocal, QmB N O⟩, QlM N O⟩
end TensorLeaf
theorem OMA.solution : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H2 := TensorLeaf.leaf

