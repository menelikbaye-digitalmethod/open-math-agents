import OMAReductions.R_Erdos643_erdos_643_parts_ii_R3_H2_R1

/-!
# E643Z: shared definitions for Zhang's charge inequality (arXiv:2610.34038, Sections 2-4)

Target: `Erdos643.erdos_643.parts.ii.R3.H2.R1.H2`.
Every block file in study/E643Z_gen starts with a verbatim copy of this file (study files cannot import
each other).  Do not change a definition here without updating every block file.

Layers
* H-level: `codeg`, `wcount`, `charge` are exactly the expressions of the Lean statement H2.
* abstract tagged tripartite graphs `TG` (Zhang's K_E): vertices are pairs (part, label) in Fin 3 × α,
  `Φ` is Zhang's Φ(K), `Good` collects the properties of K_E that the local analysis uses.
* `KE H e` is Zhang's K_E for the edge E = {e 0, e 1, e 2}: part i holds the labels x ∉ E with
  (E \ {e i}) ∪ {x} ∈ H, and (i,x) ~ (j,y) iff {e k, x, y} ∈ H for the third index k.
-/

namespace E643Z

open Finset

section HLevel
variable {α : Type} [DecidableEq α]

/-- Every edge has `r` vertices (copy of formal-conjectures `Finset.IsUniform`). -/
def IsUniform (H : Finset (Finset α)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- Copy of formal-conjectures `Finset.HasRepeatedDisjointUnion`. -/
def HasRDU (H : Finset (Finset α)) : Prop :=
  ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H,
    Disjoint A B ∧ Disjoint C D ∧ A ∪ B = C ∪ D ∧
    A ≠ B ∧ C ≠ D ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D

/-- d(p): number of edges containing p. -/
def codeg (H : Finset (Finset α)) (p : Finset α) : ℕ := (H.filter (fun e => p ⊆ e)).card

/-- w(x,y) = |E(CN(x,y))| (edges e ∋ x, y ∉ e, e - x + y ∈ H). -/
def wcount (H : Finset (Finset α)) (x y : α) : ℕ :=
  (H.filter (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card

variable [Fintype α]

/-- Zhang's charge C(E), written exactly as in the statement H2. -/
def charge (H : Finset (Finset α)) (E : Finset α) : ℚ :=
  (∑ p ∈ E.powersetCard 2, (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)) +
    (∑ x : α, ∑ y : α,
      (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
        (1 : ℚ) / (2 * ((H.filter
          (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
      else 0))

end HLevel

/-- The final statement (= H2 of reductions/Erdos643.erdos_643.parts.ii.R3.H2.R1 with the FC
definitions replaced by the copies above). -/
def Target : Prop := ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
  IsUniform H 3 → ¬ HasRDU H → 2 * (H.card : ℚ) ≤ ∑ E ∈ H, charge H E

/-! ## Abstract tagged tripartite graphs -/

/-- A tagged tripartite graph: vertex set `V ⊆ Fin 3 × α` (part, label) and an adjacency relation
(only its restriction to `V` matters). -/
structure TG (α : Type) where
  V : Finset (Fin 3 × α)
  adj : Fin 3 × α → Fin 3 × α → Prop

namespace TG
variable {α : Type} [DecidableEq α]

open Classical in
/-- Neighbours of `v` inside `V`. -/
noncomputable def nbr (K : TG α) (v : Fin 3 × α) : Finset (Fin 3 × α) := K.V.filter (fun w => K.adj v w)

noncomputable def deg (K : TG α) (v : Fin 3 × α) : ℕ := (K.nbr v).card

/-- Part `i`. -/
noncomputable def part (K : TG α) (i : Fin 3) : Finset (Fin 3 × α) := K.V.filter (fun v => v.1 = i)

/-- Zhang's Φ(K) = Σ_i 1/(|V_i|+1) + 1/2 Σ_v 1/(deg v + 1). -/
noncomputable def Φ (K : TG α) : ℚ :=
  (∑ i : Fin 3, (1 : ℚ) / (((K.part i).card : ℚ) + 1)) +
    (1 / 2) * ∑ v ∈ K.V, (1 : ℚ) / ((K.deg v : ℚ) + 1)

/-- A switch: a vertex with neighbours in two different parts. -/
def IsSwitch (K : TG α) (v : Fin 3 × α) : Prop :=
  v ∈ K.V ∧ ∃ w₁ ∈ K.V, ∃ w₂ ∈ K.V, K.adj v w₁ ∧ K.adj v w₂ ∧ w₁.1 ≠ w₂.1

open Classical in
/-- Number of isolated vertices. -/
noncomputable def isoCount (K : TG α) : ℕ := (K.V.filter (fun v => K.deg v = 0)).card

/-- Induced subgraph on `W`. -/
def restrict (K : TG α) (W : Finset (Fin 3 × α)) : TG α := ⟨W, K.adj⟩

/-- The properties of Zhang's K_E used by the local analysis (all are inherited by induced
subgraphs, see `Good.restrict`). -/
structure Good (K : TG α) : Prop where
  symm : ∀ v w, K.adj v w → K.adj w v
  ne_part : ∀ v w, K.adj v w → v.1 ≠ w.1
  ne_label : ∀ v w, K.adj v w → v.2 ≠ w.2
  /-- a vertex with neighbours in two parts has exactly two neighbours, with one label -/
  switch : ∀ v ∈ K.V, ∀ w₁ ∈ K.V, ∀ w₂ ∈ K.V, K.adj v w₁ → K.adj v w₂ → w₁.1 ≠ w₂.1 →
    w₁.2 = w₂.2 ∧ ∀ w₃ ∈ K.V, K.adj v w₃ → w₃ = w₁ ∨ w₃ = w₂
  /-- Lemma 2.3 (first assertion): labels common to the two target parts of a switch are its own
  label or its target label -/
  label : ∀ v ∈ K.V, ∀ w₁ ∈ K.V, ∀ w₂ ∈ K.V, K.adj v w₁ → K.adj v w₂ → w₁.1 ≠ w₂.1 →
    ∀ z : α, (w₁.1, z) ∈ K.V → (w₂.1, z) ∈ K.V → z = v.2 ∨ z = w₁.2
  /-- Lemma 2.3 (second assertion): both edges are witnessed by the same triple -/
  sym_label : ∀ (i j : Fin 3) (r s : α), i ≠ j → (i, r) ∈ K.V → (i, s) ∈ K.V → (j, r) ∈ K.V →
    (j, s) ∈ K.V → (K.adj (i, r) (j, s) ↔ K.adj (i, s) (j, r))

/-- `v` is an ordinary vertex all of whose (≥ 1) neighbours lie in part `j`. -/
def IsOrdTo (K : TG α) (v : Fin 3 × α) (j : Fin 3) : Prop :=
  v ∈ K.V ∧ (∃ w ∈ K.V, K.adj v w) ∧ ∀ w ∈ K.V, K.adj v w → w.1 = j

open Classical in
/-- The ordinary class i → j (Zhang: size a_ij). -/
noncomputable def cls (K : TG α) (i j : Fin 3) : Finset (Fin 3 × α) :=
  (K.part i).filter (fun v => K.IsOrdTo v j)

/-- The pair {i, j} is active: both ordinary classes i → j and j → i are nonempty. -/
def Active (K : TG α) (i j : Fin 3) : Prop := (K.cls i j).Nonempty ∧ (K.cls j i).Nonempty

open Classical in
/-- Number of active pairs among {0,1}, {0,2}, {1,2}. -/
noncomputable def numActive (K : TG α) : ℕ :=
  (({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)).filter (fun p => K.Active p.1 p.2)).card

open Classical in
/-- Number of switches in part `i` (Zhang: t_i). -/
noncomputable def swCount (K : TG α) (i : Fin 3) : ℕ := ((K.part i).filter (fun v => K.IsSwitch v)).card

/-- The structure of a graph of charge below two (Lemmas 3.4, 3.5): a unique switch `(i,x)` with
targets `(j,y)`, `(k,y)`, the part `k` is the single vertex `(k,y)`, part `j` has ≥ 2 vertices, and
the deficit is below 1/12 - 1/(2(deg(j,y)+1)). -/
def DefStruct (K : TG α) : Prop :=
  ∃ i j k : Fin 3, ∃ x y : α, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (i, x) ∈ K.V ∧ (j, y) ∈ K.V ∧ (k, y) ∈ K.V ∧ K.adj (i, x) (j, y) ∧ K.adj (i, x) (k, y) ∧
    K.part k = {(k, y)} ∧ 2 ≤ (K.part j).card ∧
    (∀ s, K.IsSwitch s → s = (i, x)) ∧
    2 - K.Φ < 1 / 12 - 1 / (2 * ((K.deg (j, y) : ℚ) + 1))

end TG

/-! ## Statements of the blocks (each block file proves one of these) -/

/-- Lemma 2.2: if every vertex has neighbours in at most one other part (no adjacency inside a
part, symmetric adjacency), then Φ ≥ 2 + 1/(M+1), M the largest part size. No label conditions. -/
def L22 : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α),
  (∀ v w, K.adj v w → K.adj w v) → (∀ v w, K.adj v w → v.1 ≠ w.1) →
  (∀ v ∈ K.V, ¬ K.IsSwitch v) →
  ∀ M : ℕ, (∀ i, (K.part i).card ≤ M) → 2 + 1 / ((M : ℚ) + 1) ≤ K.Φ

/-- Core of Lemmas 3.2-3.4: no isolated vertex, at most two switches per part. -/
def CoreHyp {α : Type} [DecidableEq α] (K : TG α) : Prop :=
  K.Good ∧ (∀ v ∈ K.V, 0 < K.deg v) ∧ (∀ i, K.swCount i ≤ 2)

/-- Lemma 3.3 (no active pair). -/
def Core0 : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α), CoreHyp K → K.numActive = 0 → 2 ≤ K.Φ

/-- Lemma 3.4 (exactly one active pair). -/
def Core1 : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α), CoreHyp K → K.numActive = 1 →
  23 / 12 < K.Φ ∧ (K.Φ < 2 → K.DefStruct)

/-- Lemma 3.2 (at least two active pairs). -/
def Core2 : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α), CoreHyp K → 2 ≤ K.numActive → 2 ≤ K.Φ

/-- Lemma 3.5, universal bound. -/
def LT1 : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α), K.Good → 23 / 12 < K.Φ

/-- Lemma 3.5, structure of a graph of charge below two. -/
def LT2 : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α), K.Good → K.Φ < 2 → K.DefStruct

/-- Lemma 3.7. -/
def LT3 : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α), K.Good →
  (∀ i, 2 ≤ (K.part i).card) → 2 + (K.isoCount : ℚ) / 6 ≤ K.Φ

/-- Abstract core of the type B case of Lemma 4.1: deleting the sources `S` and restoring them. -/
def TypeBAbs : Prop := ∀ {α : Type} [DecidableEq α] (K : TG α), K.Good →
  ∀ (S : Finset (Fin 3 × α)) (δ : Fin 3 × α → ℚ),
    (∀ s ∈ S, K.IsSwitch s) →
    (∀ s ∈ S, ∀ s' ∈ S, s.1 = s'.1 → s = s') →
    (∀ s ∈ S, ∀ t ∈ K.V, K.adj s t → ¬ K.IsSwitch t) →
    (∀ i, 2 ≤ ((K.part i) \ S).card) →
    (∀ t, 0 ≤ δ t) →
    (∀ t, δ t ≠ 0 → t ∈ K.V ∧ (∃ s ∈ S, K.adj s t) ∧
        δ t < 1 / 12 - 1 / (2 * ((K.deg t : ℚ) + 1))) →
    (∀ s ∈ S, ∃ t ∈ K.V, K.adj s t ∧ δ t ≠ 0) →
    ∑ t ∈ K.V, δ t ≤ K.Φ - 2

/-! ## Zhang's K_E -/

section KE
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Zhang's tagged graph K_E for E = {e 0, e 1, e 2}. -/
def KE (H : Finset (Finset α)) (e : Fin 3 → α) : TG α where
  V := (Finset.univ : Finset (Fin 3 × α)).filter (fun v =>
    v.2 ∉ Finset.univ.image e ∧ insert v.2 ((Finset.univ.image e).erase (e v.1)) ∈ H)
  adj := fun v w => v.1 ≠ w.1 ∧ v.2 ≠ w.2 ∧
    ∃ k : Fin 3, k ≠ v.1 ∧ k ≠ w.1 ∧ ({e k, v.2, w.2} : Finset α) ∈ H

end KE

section HTri
variable {α : Type} [DecidableEq α]

/-- E(CN(u, x)) contains the triangle on {p, q, y}; then {u,p,q} is a wing of the root {u,x} at
apex u. -/
def TriWing (H : Finset (Finset α)) (u p q x y : α) : Prop :=
  ({u, p, q} : Finset α) ∈ H ∧ ({x, p, q} : Finset α) ∈ H ∧ ({u, p, y} : Finset α) ∈ H ∧
    ({x, p, y} : Finset α) ∈ H ∧ ({u, q, y} : Finset α) ∈ H ∧ ({x, q, y} : Finset α) ∈ H

end HTri

/-- Lemma 3.5 at the level of H: a deficient edge E = {u,p,q} is a wing at apex u of a unique
triangular common link CN(u,x) = triangle on {p,q,y}; its spoke {u,p} is low (codegree 2), {u,q}
is high (codegree ≥ 3), and its deficit is below 1/12 - 1/(2(m+1)), where m is the degree in K_E
of the copy of y in the part of the pair {u,q}. -/
def DefData {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (E : Finset α)
    (u p q x y : α) : Prop :=
  E = {u, p, q} ∧
    u ≠ p ∧ u ≠ q ∧ p ≠ q ∧ x ∉ E ∧ y ∉ E ∧ x ≠ y ∧
    TriWing H u p q x y ∧ codeg H {u, p} = 2 ∧ 3 ≤ codeg H {u, q} ∧
    (∀ u' p' q' x' y' : α, E = {u', p', q'} → x' ∉ E → y' ∉ E → x' ≠ y' →
        TriWing H u' p' q' x' y' → u' = u ∧ x' = x) ∧
    2 - charge H E < 1 / 12 - 1 / (2 * ((((Finset.univ : Finset α).filter (fun s =>
        s ∉ ({u, p, q, y} : Finset α) ∧ ({q, y, s} : Finset α) ∈ H ∧
          ({p, q, s} : Finset α) ∈ H)).card : ℚ) + 1))

def DefH : Prop := ∀ {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α)),
  IsUniform H 3 → ¬ HasRDU H → ∀ E ∈ H, charge H E < 2 →
  ∃ u p q x y : α, DefData H E u p q x y

/-- E (deficient) sends its deficit to F as a type A request (two low spokes at the apex u). -/
def ReqA {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (E F : Finset α) : Prop :=
  E ∈ H ∧ charge H E < 2 ∧ ∃ u p q x y : α, DefData H E u p q x y ∧ codeg H {u, y} = 2 ∧
    F = {u, p, y}

/-- E (deficient) sends its deficit to F as a type B request (one low spoke at the apex u). -/
def ReqB {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α)) (E F : Finset α) : Prop :=
  E ∈ H ∧ charge H E < 2 ∧ ∃ u p q x y : α, DefData H E u p q x y ∧ codeg H {u, y} ≠ 2 ∧
    F = {u, q, y}

open Classical in
/-- Lemma 4.1, type A receivers: all requests to F (there is a type A one) are covered. -/
def TAH : Prop := ∀ {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α)),
  IsUniform H 3 → ¬ HasRDU H → ∀ F ∈ H, (∃ E, ReqA H E F) →
  ∑ E ∈ H.filter (fun E => ReqA H E F ∨ ReqB H E F), (2 - charge H E) ≤ charge H F - 2

open Classical in
/-- Lemma 4.1, type B receivers (no type A request). -/
def TBH : Prop := ∀ {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α)),
  IsUniform H 3 → ¬ HasRDU H → ∀ F ∈ H, (¬ ∃ E, ReqA H E F) → (∃ E, ReqB H E F) →
  ∑ E ∈ H.filter (fun E => ReqB H E F), (2 - charge H E) ≤ charge H F - 2

/-- H-level basics: K_E is good and C(E) = Φ(K_E) (eq. 2.2). -/
def HBasic : Prop := ∀ {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α))
  (e : Fin 3 → α), IsUniform H 3 → ¬ HasRDU H → Function.Injective e →
  Finset.univ.image e ∈ H → (KE H e).Good ∧ charge H (Finset.univ.image e) = (KE H e).Φ

end E643Z


namespace E643Z.A

open Finset

section Basic
variable {α : Type} [DecidableEq α]

lemma memH {H : Finset (Finset α)} {S T : Finset α} (h : S ∈ H) (hST : ∀ z, z ∈ S ↔ z ∈ T) :
    T ∈ H := (Finset.ext hST) ▸ h

lemma tri_ne {H : Finset (Finset α)} (hU : IsUniform H 3) {a b c : α}
    (h : ({a, b, c} : Finset α) ∈ H) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3 := hU _ h
  refine ⟨?_, ?_, ?_⟩ <;> intro hab <;> subst hab
  · have e1 : ({a, a, c} : Finset α) = {a, c} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    rw [e1] at h3
    have : ({a, c} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  · have e1 : ({a, b, a} : Finset α) = {a, b} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    rw [e1] at h3
    have : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  · have e1 : ({a, b, b} : Finset α) = {a, b} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    rw [e1] at h3
    have : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
    omega

lemma rdu_of {H : Finset (Finset α)} {a b s t p q : α} (hab : a ≠ b)
    (has : a ≠ s) (hat : a ≠ t) (hap : a ≠ p) (haq : a ≠ q)
    (hbs : b ≠ s) (hbt : b ≠ t) (hbp : b ≠ p) (hbq : b ≠ q)
    (hsp : s ≠ p) (hsq : s ≠ q) (htp : t ≠ p) (htq : t ≠ q)
    (h1 : ({a, s, t} : Finset α) ∈ H) (h2 : ({b, s, t} : Finset α) ∈ H)
    (h3 : ({a, p, q} : Finset α) ∈ H) (h4 : ({b, p, q} : Finset α) ∈ H) : HasRDU H := by
  refine ⟨{a, s, t}, h1, {b, p, q}, h4, {a, p, q}, h3, {b, s, t}, h2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro z hz hz'
    simp only [mem_insert, mem_singleton] at hz hz'; grind
  · rw [Finset.disjoint_left]; intro z hz hz'
    simp only [mem_insert, mem_singleton] at hz hz'; grind
  · ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  · intro h
    have : a ∈ ({b, p, q} : Finset α) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this; grind
  · intro h
    have : a ∈ ({b, s, t} : Finset α) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this; grind
  · intro h
    have : s ∈ ({a, p, q} : Finset α) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this; grind
  · intro h
    have : a ∈ ({b, s, t} : Finset α) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this; grind
  · intro h
    have : b ∈ ({a, p, q} : Finset α) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this; grind
  · intro h
    have : p ∈ ({b, s, t} : Finset α) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this; grind

/-- Common links are intersecting. -/
lemma inter {H : Finset (Finset α)} (hU : IsUniform H 3) (hR : ¬ HasRDU H) {u v s t p q : α}
    (huv : u ≠ v)
    (h1 : ({u, s, t} : Finset α) ∈ H) (h2 : ({v, s, t} : Finset α) ∈ H)
    (h3 : ({u, p, q} : Finset α) ∈ H) (h4 : ({v, p, q} : Finset α) ∈ H) :
    s = p ∨ s = q ∨ t = p ∨ t = q := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hus, hut, -⟩ := tri_ne hU h1
  obtain ⟨hvs, hvt, -⟩ := tri_ne hU h2
  obtain ⟨hup, huq, -⟩ := tri_ne hU h3
  obtain ⟨hvp, hvq, -⟩ := tri_ne hU h4
  exact hR (rdu_of huv hus hut hup huq hvs hvt hvp hvq hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 h1 h2 h3 h4)

lemma fin3 (i j k a : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    a = i ∨ a = j ∨ a = k := by
  revert i j k a; decide

lemma eraseE {e : Fin 3 → α} (he : Function.Injective e) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (univ.image e).erase (e i) = {e j, e k} := by
  ext y
  simp only [mem_erase, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hy, a, rfl⟩
    rcases fin3 i j k a hij hik hjk with rfl | rfl | rfl
    · exact absurd rfl hy
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨fun h => hij (he h).symm, j, rfl⟩
    · exact ⟨fun h => hik (he h).symm, k, rfl⟩

lemma imgE {e : Fin 3 → α} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    univ.image e = {e i, e j, e k} := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases fin3 i j k a hij hik hjk with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨k, rfl⟩

end Basic

section KESec
variable {α : Type} [DecidableEq α] [Fintype α]

lemma memV0 {H : Finset (Finset α)} {e : Fin 3 → α} {v : Fin 3 × α} :
    v ∈ (KE H e).V ↔ v.2 ∉ univ.image e ∧ insert v.2 ((univ.image e).erase (e v.1)) ∈ H := by
  simp only [KE, mem_filter, mem_univ, true_and]

lemma memV {H : Finset (Finset α)} {e : Fin 3 → α} (he : Function.Injective e) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : α} :
    (i, x) ∈ (KE H e).V ↔ (∀ a, ¬ e a = x) ∧ ({x, e j, e k} : Finset α) ∈ H := by
  rw [memV0]
  simp only [mem_image, mem_univ, true_and, not_exists]
  rw [eraseE he hij hik hjk]

lemma adjE {H : Finset (Finset α)} {e : Fin 3 → α} {i j l : Fin 3} {x y : α}
    (hil : i ≠ l) (hjl : j ≠ l) (h : (KE H e).adj (i, x) (j, y)) :
    i ≠ j ∧ x ≠ y ∧ ({e l, x, y} : Finset α) ∈ H := by
  obtain ⟨h1, h2, m, hm1, hm2, hm⟩ := h
  have : m = l := by
    rcases fin3 i j l m h1 hil hjl with h | h | h
    · exact absurd h hm1
    · exact absurd h hm2
    · exact h
  subst this
  exact ⟨h1, h2, hm⟩

lemma adjI {H : Finset (Finset α)} {e : Fin 3 → α} {i j l : Fin 3} {x y : α}
    (hij : i ≠ j) (hxy : x ≠ y) (hli : l ≠ i) (hlj : l ≠ j)
    (h : ({e l, x, y} : Finset α) ∈ H) : (KE H e).adj (i, x) (j, y) := by
  show _ ∧ _ ∧ _
  exact ⟨hij, hxy, l, hli, hlj, h⟩

lemma switch_core {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3) (hR : ¬ HasRDU H)
    (he : Function.Injective e) (hE : univ.image e ∈ H) {i j l : Fin 3} {x y z : α}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hv : (i, x) ∈ (KE H e).V) (hw1 : (j, y) ∈ (KE H e).V) (hw2 : (l, z) ∈ (KE H e).V)
    (ha1 : (KE H e).adj (i, x) (j, y)) (ha2 : (KE H e).adj (i, x) (l, z)) : y = z := by
  obtain ⟨hx, -⟩ := (memV he hij hil hjl).1 hv
  obtain ⟨hy, hy3⟩ := (memV he hij.symm hjl hil).1 hw1
  obtain ⟨hz, hz3⟩ := (memV he hil.symm hjl.symm hij).1 hw2
  obtain ⟨-, -, h1⟩ := adjE hil hjl ha1
  obtain ⟨-, -, h2⟩ := adjE hij hjl.symm ha2
  have hxi : e i ≠ x := hx i
  rcases inter hU hR (s := e l) (t := y) (p := e j) (q := z) hxi
      (memH hy3 (by intro w; simp only [mem_insert, mem_singleton]; tauto))
      (memH h1 (by intro w; simp only [mem_insert, mem_singleton]; tauto))
      (memH hz3 (by intro w; simp only [mem_insert, mem_singleton]; tauto))
      (memH h2 (by intro w; simp only [mem_insert, mem_singleton]; tauto)) with h | h | h | h
  · exact absurd (he h) hjl.symm
  · exact absurd h (hz l)
  · exact absurd h.symm (hy j)
  · exact h

theorem good {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3) (hR : ¬ HasRDU H)
    (he : Function.Injective e) (hE : univ.image e ∈ H) : (KE H e).Good where
  symm := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h1, h2, k, hk1, hk2, hk⟩
    exact adjI (Ne.symm h1) (Ne.symm h2) hk2 hk1
      (memH hk (by intro w; simp only [mem_insert, mem_singleton]; tauto))
  ne_part := by
    rintro v w ⟨h1, -⟩
    exact h1
  ne_label := by
    rintro v w ⟨-, h2, -⟩
    exact h2
  switch := by
    rintro ⟨i, x⟩ hv ⟨j, y⟩ hw1 ⟨l, z⟩ hw2 ha1 ha2 hjl
    have hij : i ≠ j := by obtain ⟨h, -⟩ := ha1; exact h
    have hil : i ≠ l := by obtain ⟨h, -⟩ := ha2; exact h
    have hyz := switch_core hU hR he hE hij hil hjl hv hw1 hw2 ha1 ha2
    subst hyz
    refine ⟨rfl, ?_⟩
    rintro ⟨n, t⟩ hw3 ha3
    have hin : i ≠ n := by obtain ⟨h, -⟩ := ha3; exact h
    rcases fin3 i j l n hij hil hjl with h | h | h
    · exact absurd h.symm hin
    · subst h
      have := switch_core hU hR he hE hij hil hjl hv hw3 hw2 ha3 ha2
      subst this
      left; rfl
    · subst h
      have := switch_core hU hR he hE hij hil hjl hv hw1 hw3 ha1 ha3
      subst this
      right; rfl
  label := by
    rintro ⟨i, x⟩ hv ⟨j, y⟩ hw1 ⟨l, z0⟩ hw2 ha1 ha2 hjl z hz1 hz2
    have hij : i ≠ j := by obtain ⟨h, -⟩ := ha1; exact h
    have hil : i ≠ l := by obtain ⟨h, -⟩ := ha2; exact h
    have hjl' : j ≠ l := hjl
    have hyz := switch_core hU hR he hE hij hil hjl' hv hw1 hw2 ha1 ha2
    subst hyz
    obtain ⟨hx, -⟩ := (memV he hij hil hjl').1 hv
    obtain ⟨hy, -⟩ := (memV he hij.symm hjl' hil).1 hw1
    obtain ⟨-, hz3⟩ := (memV he hij.symm hjl' hil).1 hz1
    obtain ⟨-, hz4⟩ := (memV he hil.symm hjl'.symm hij).1 hz2
    obtain ⟨-, -, h1⟩ := adjE hil hjl' ha1
    obtain ⟨-, -, h2⟩ := adjE hij hjl'.symm ha2
    have hejl : e j ≠ e l := fun h => hjl' (he h)
    rcases inter hU hR (s := x) (t := y) (p := e i) (q := z) hejl h2 h1
      (memH hz4 (by intro w; simp only [mem_insert, mem_singleton]; tauto))
      (memH hz3 (by intro w; simp only [mem_insert, mem_singleton]; tauto)) with h | h | h | h
    · exact absurd h.symm (hx i)
    · left; exact h.symm
    · exact absurd h.symm (hy i)
    · right; exact h.symm
  sym_label := by
    intro i j r s _ _ _ _ _
    constructor
    · rintro ⟨h1, h2, k, hk1, hk2, hk⟩
      exact adjI h1 (Ne.symm h2) hk1 hk2
        (memH hk (by intro w; simp only [mem_insert, mem_singleton]; tauto))
    · rintro ⟨h1, h2, k, hk1, hk2, hk⟩
      exact adjI h1 (Ne.symm h2) hk1 hk2
        (memH hk (by intro w; simp only [mem_insert, mem_singleton]; tauto))

/-! ### The charge identity -/

lemma psi_inj {H : Finset (Finset α)} {e : Fin 3 → α} (he : Function.Injective e)
    {v w : Fin 3 × α} (hv : v ∈ (KE H e).V) (hw : w ∈ (KE H e).V)
    (h : insert v.2 ((univ.image e).erase (e v.1)) = insert w.2 ((univ.image e).erase (e w.1))) :
    v = w := by
  obtain ⟨n, z⟩ := v
  obtain ⟨n', z'⟩ := w
  have hz : z ∉ univ.image e := (memV0.1 hv).1
  change insert z ((univ.image e).erase (e n)) = insert z' ((univ.image e).erase (e n')) at h
  have h1 : z = z' := by
    have : z ∈ insert z' ((univ.image e).erase (e n')) := by rw [← h]; exact mem_insert_self _ _
    rcases mem_insert.1 this with h' | h'
    · exact h'
    · exact absurd (mem_of_mem_erase h') hz
  subst h1
  have h2 : n = n' := by
    by_contra hne
    have : e n ∈ insert z ((univ.image e).erase (e n')) :=
      mem_insert_of_mem (mem_erase.2 ⟨fun h => hne (he h), mem_image_of_mem e (mem_univ n)⟩)
    rw [← h] at this
    rcases mem_insert.1 this with h' | h'
    · exact hz (h' ▸ mem_image_of_mem e (mem_univ n))
    · exact notMem_erase _ _ h'
  rw [h2]

lemma partV {H : Finset (Finset α)} {e : Fin 3 → α} {i : Fin 3} {v : Fin 3 × α}
    (h : v ∈ (KE H e).part i) : v ∈ (KE H e).V := by
  rw [TG.part, mem_filter] at h
  exact h.1

lemma nbrV {H : Finset (Finset α)} {e : Fin 3 → α} {u v : Fin 3 × α}
    (h : v ∈ (KE H e).nbr u) : v ∈ (KE H e).V := by
  classical
  rw [TG.nbr, mem_filter] at h
  exact h.1

lemma codeg_core {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3)
    (he : Function.Injective e) (hE : univ.image e ∈ H) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (H.filter (fun f => (univ.image e).erase (e i) ⊆ f)).card = ((KE H e).part i).card + 1 := by
  have hP : (univ.image e).erase (e i) = {e j, e k} := eraseE he hij hik hjk
  have hEq : H.filter (fun f => (univ.image e).erase (e i) ⊆ f) =
      insert (univ.image e) (((KE H e).part i).image
        (fun v => insert v.2 ((univ.image e).erase (e v.1)))) := by
    ext f
    simp only [mem_filter, mem_insert, mem_image]
    constructor
    · rintro ⟨hf, hsub⟩
      rw [hP] at hsub
      have hf3 := hU f hf
      have hP2 : ({e j, e k} : Finset α).card = 2 :=
        Finset.card_pair_eq_two_iff.2 (fun h => hjk (he h))
      obtain ⟨y, hyf, hyP⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (s := {e j, e k}) (t := f) (by omega)
      have hins : insert y ({e j, e k} : Finset α) = f := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset hyf hsub
        · rw [Finset.card_insert_of_notMem hyP]; omega
      by_cases hyi : y = e i
      · left
        rw [← hins, hyi, imgE (e := e) hij hik hjk]
      · right
        have hyE : ∀ a, ¬ e a = y := by
          intro a ha
          subst ha
          rcases fin3 i j k a hij hik hjk with rfl | rfl | rfl
          · exact hyi rfl
          · simp at hyP
          · simp at hyP
        refine ⟨(i, y), ?_, ?_⟩
        · rw [TG.part, mem_filter]
          exact ⟨(memV he hij hik hjk).2 ⟨hyE, by rw [hins]; exact hf⟩, rfl⟩
        · show insert y ((univ.image e).erase (e i)) = f
          rw [hP]; exact hins
    · rintro (rfl | ⟨⟨i', x⟩, hv, rfl⟩)
      · exact ⟨hE, erase_subset _ _⟩
      · rw [TG.part, mem_filter] at hv
        obtain ⟨hv, hi⟩ := hv
        change i' = i at hi
        subst hi
        exact ⟨(memV0.1 hv).2, subset_insert _ _⟩
  have hinj : Set.InjOn (fun v : Fin 3 × α => insert v.2 ((univ.image e).erase (e v.1)))
      ((KE H e).part i : Set (Fin 3 × α)) := by
    intro v1 h1 v2 h2 h
    exact psi_inj he (partV (Finset.mem_coe.1 h1)) (partV (Finset.mem_coe.1 h2)) h
  have hnot : univ.image e ∉ ((KE H e).part i).image
      (fun v => insert v.2 ((univ.image e).erase (e v.1))) := by
    intro h
    obtain ⟨w, hw, hwe⟩ := mem_image.1 h
    apply (memV0.1 (partV hw)).1
    rw [← hwe]
    exact mem_insert_self _ _
  rw [hEq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]

lemma codeg_eq {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3)
    (he : Function.Injective e) (hE : univ.image e ∈ H) (i : Fin 3) :
    (H.filter (fun f => (univ.image e).erase (e i) ⊆ f)).card = ((KE H e).part i).card + 1 := by
  fin_cases i
  · exact codeg_core hU he hE (j := 1) (k := 2) (by decide) (by decide) (by decide)
  · exact codeg_core hU he hE (j := 0) (k := 2) (by decide) (by decide) (by decide)
  · exact codeg_core hU he hE (j := 0) (k := 1) (by decide) (by decide) (by decide)

lemma pc2 {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3)
    (hE : univ.image e ∈ H) :
    (univ.image e).powersetCard 2 = univ.image (fun i => (univ.image e).erase (e i)) := by
  have hE3 : (univ.image e).card = 3 := hU _ hE
  ext p
  simp only [mem_powersetCard, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hp, hp2⟩
    obtain ⟨z, hz, hzp⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := p) (t := univ.image e) (by omega)
    have hz' := hz
    rw [mem_image] at hz'
    obtain ⟨i, -, rfl⟩ := hz'
    refine ⟨i, ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rw [mem_erase]
      exact ⟨fun h => hzp (h ▸ ha), hp ha⟩
    · rw [Finset.card_erase_of_mem hz, hE3]; omega
  · rintro ⟨i, rfl⟩
    refine ⟨erase_subset _ _, ?_⟩
    rw [Finset.card_erase_of_mem (mem_image_of_mem e (mem_univ i)), hE3]

lemma part1 {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3)
    (he : Function.Injective e) (hE : univ.image e ∈ H) :
    (∑ p ∈ (univ.image e).powersetCard 2, (1 : ℚ) / ((H.filter (fun f => p ⊆ f)).card : ℚ)) =
      ∑ i : Fin 3, (1 : ℚ) / ((((KE H e).part i).card : ℚ) + 1) := by
  have hinj : Set.InjOn (fun i => (univ.image e).erase (e i)) ((univ : Finset (Fin 3)) : Set (Fin 3)) := by
    intro a _ b _ hab
    have hab' : (univ.image e).erase (e a) = (univ.image e).erase (e b) := hab
    by_contra hne
    have : e b ∈ (univ.image e).erase (e a) :=
      mem_erase.2 ⟨fun h => hne (he h).symm, mem_image_of_mem e (mem_univ b)⟩
    rw [hab'] at this
    exact notMem_erase _ _ this
  rw [pc2 hU hE, sum_image hinj]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [codeg_eq hU he hE i, Nat.cast_add, Nat.cast_one]

lemma fwd_case {H : Finset (Finset α)} {e : Fin 3 → α} (he : Function.Injective e)
    {i m n : Fin 3} (him : i ≠ m) (hin : i ≠ n) (hmn : m ≠ n) {y b : α} {f : Finset α}
    (hfz : ∀ z, z ∈ f ↔ z = e i ∨ z = e m ∨ z = b) (hbi : b ≠ e i) (hbm : b ≠ e m)
    (hyb : y ≠ b) (hf : f ∈ H) (hg : ({e m, y, b} : Finset α) ∈ H) :
    f = univ.image e ∨
      ∃ w ∈ (KE H e).nbr (i, y), insert w.2 ((univ.image e).erase (e w.1)) = f := by
  by_cases hb : ∃ c, e c = b
  · left
    obtain ⟨c, rfl⟩ := hb
    rcases fin3 i m n c him hin hmn with rfl | rfl | rfl
    · exact absurd rfl hbi
    · exact absurd rfl hbm
    · rw [imgE (e := e) him hin hmn]
      ext z
      rw [hfz]
      simp only [mem_insert, mem_singleton]
  · right
    push_neg at hb
    refine ⟨(n, b), ?_, ?_⟩
    · classical
      rw [TG.nbr, mem_filter]
      refine ⟨(memV he hin.symm hmn.symm him).2 ⟨hb, memH hf ?_⟩, adjI hin hyb him.symm hmn hg⟩
      intro z; rw [hfz]; simp only [mem_insert, mem_singleton]; tauto
    · show insert b ((univ.image e).erase (e n)) = f
      rw [eraseE he hin.symm hmn.symm him]
      ext z; rw [hfz]; simp only [mem_insert, mem_singleton]; tauto

lemma wcount_core {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3)
    (hR : ¬ HasRDU H) (he : Function.Injective e) (hE : univ.image e ∈ H) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {y : α} (hv : (i, y) ∈ (KE H e).V) :
    (H.filter (fun f => e i ∈ f ∧ y ∉ f ∧ insert y (f.erase (e i)) ∈ H)).card =
      (KE H e).deg (i, y) + 1 := by
  obtain ⟨hy, hy3⟩ := (memV he hij hik hjk).1 hv
  have hEi : ({e i, e j, e k} : Finset α) ∈ H := by rw [← imgE (e := e) hij hik hjk]; exact hE
  have hEq : H.filter (fun f => e i ∈ f ∧ y ∉ f ∧ insert y (f.erase (e i)) ∈ H) =
      insert (univ.image e) (((KE H e).nbr (i, y)).image
        (fun v => insert v.2 ((univ.image e).erase (e v.1)))) := by
    ext f
    simp only [mem_filter, mem_insert, mem_image]
    constructor
    · rintro ⟨hf, hif, hyf, hg⟩
      have hf3 := hU f hf
      have h2 : (f.erase (e i)).card = 2 := by rw [card_erase_of_mem hif, hf3]
      obtain ⟨a, b, hab, hfe⟩ := card_eq_two.1 h2
      have hfz : ∀ z, z ∈ f ↔ z = e i ∨ z = a ∨ z = b := by
        intro z; rw [← insert_erase hif, hfe]; simp only [mem_insert, mem_singleton]
      have hai : a ≠ e i := by
        have : a ∈ f.erase (e i) := by rw [hfe]; simp
        exact (mem_erase.1 this).1
      have hbi : b ≠ e i := by
        have : b ∈ f.erase (e i) := by rw [hfe]; simp
        exact (mem_erase.1 this).1
      have hya : y ≠ a := by
        rintro rfl; exact hyf ((hfz y).2 (by simp))
      have hyb : y ≠ b := by
        rintro rfl; exact hyf ((hfz y).2 (by simp))
      rw [hfe] at hg
      have hf' : ({e i, a, b} : Finset α) ∈ H :=
        memH hf (fun z => by rw [hfz]; simp only [mem_insert, mem_singleton])
      have hyi : e i ≠ y := hy i
      rcases inter hU hR (s := e j) (t := e k) (p := a) (q := b) hyi hEi hy3 hf' hg with
        h | h | h | h
      · subst h
        exact fwd_case he hij hik hjk hfz hbi hab.symm hyb hf
          (memH hg (by intro w; simp only [mem_insert, mem_singleton]; tauto))
      · subst h
        exact fwd_case he hij hik hjk (fun z => by rw [hfz]; tauto) hai hab hya hf
          (memH hg (by intro w; simp only [mem_insert, mem_singleton]; tauto))
      · subst h
        exact fwd_case he hik hij hjk.symm hfz hbi hab.symm hyb hf
          (memH hg (by intro w; simp only [mem_insert, mem_singleton]; tauto))
      · subst h
        exact fwd_case he hik hij hjk.symm (fun z => by rw [hfz]; tauto) hai hab hya hf
          (memH hg (by intro w; simp only [mem_insert, mem_singleton]; tauto))
    · rintro (rfl | ⟨⟨n, z⟩, hw, rfl⟩)
      · exact ⟨hE, mem_image_of_mem e (mem_univ i), (memV0.1 hv).1, (memV0.1 hv).2⟩
      · classical
        rw [TG.nbr, mem_filter] at hw
        obtain ⟨hwV, hin, hyz, m, hmi, hmn, hm⟩ := hw
        change i ≠ n at hin
        change y ≠ z at hyz
        change m ≠ i at hmi
        change m ≠ n at hmn
        obtain ⟨hz, hzH⟩ := (memV he hin.symm hmn.symm hmi.symm).1 hwV
        change insert z ((univ.image e).erase (e n)) ∈ H ∧ e i ∈ insert z ((univ.image e).erase (e n)) ∧
          y ∉ insert z ((univ.image e).erase (e n)) ∧
          insert y ((insert z ((univ.image e).erase (e n))).erase (e i)) ∈ H
        rw [eraseE he hin.symm hmn.symm hmi.symm]
        have hzi : ¬ e i = z := hz i
        have hmi' : e m ≠ e i := fun h => hmi (he h)
        refine ⟨hzH, by simp, ?_, ?_⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hyz, fun h => hy i h.symm, fun h => hy m h.symm⟩
        · exact memH hm (fun w => by simp only [mem_insert, mem_erase, mem_singleton]; grind)
  have hinj : Set.InjOn (fun v : Fin 3 × α => insert v.2 ((univ.image e).erase (e v.1)))
      ((KE H e).nbr (i, y) : Set (Fin 3 × α)) := by
    intro v1 h1 v2 h2 h
    exact psi_inj he (nbrV (Finset.mem_coe.1 h1)) (nbrV (Finset.mem_coe.1 h2)) h
  have hnot : univ.image e ∉ ((KE H e).nbr (i, y)).image
      (fun v => insert v.2 ((univ.image e).erase (e v.1))) := by
    intro h
    obtain ⟨w, hw, hwe⟩ := mem_image.1 h
    apply (memV0.1 (nbrV hw)).1
    rw [← hwe]
    exact mem_insert_self _ _
  rw [hEq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, TG.deg]

lemma wcount_eq {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3)
    (hR : ¬ HasRDU H) (he : Function.Injective e) (hE : univ.image e ∈ H)
    (v : Fin 3 × α) (hv : v ∈ (KE H e).V) :
    (H.filter (fun f => e v.1 ∈ f ∧ v.2 ∉ f ∧ insert v.2 (f.erase (e v.1)) ∈ H)).card =
      (KE H e).deg v + 1 := by
  obtain ⟨i, y⟩ := v
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases fin3 0 1 2 i h01 h02 h12 with rfl | rfl | rfl
  · exact wcount_core hU hR he hE h01 h02 h12 hv
  · exact wcount_core hU hR he hE h01.symm h12 h02 hv
  · exact wcount_core hU hR he hE h02.symm h12.symm h01 hv

lemma reindex (V : Finset (Fin 3 × α)) {e : Fin 3 → α} (he : Function.Injective e)
    (P : α → α → Prop) [DecidableRel P] (g : α → α → ℚ)
    (hP : ∀ x y, P x y ↔ ∃ i, e i = x ∧ (i, y) ∈ V) :
    (∑ x : α, ∑ y : α, if P x y then g x y else 0) = ∑ v ∈ V, g (e v.1) v.2 := by
  have h1 : (∑ x : α, ∑ y : α, if P x y then g x y else 0) =
      ∑ p : α × α, if P p.1 p.2 then g p.1 p.2 else 0 :=
    (Fintype.sum_prod_type' (fun x y => if P x y then g x y else 0)).symm
  have h2 : (univ : Finset (α × α)).filter (fun p => P p.1 p.2) =
      V.image (fun v => (e v.1, v.2)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, hP, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, h⟩
      exact ⟨(i, y), h, rfl, rfl⟩
    · rintro ⟨⟨i, y'⟩, h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      exact ⟨i, rfl, h⟩
  have hinj : Set.InjOn (fun v : Fin 3 × α => (e v.1, v.2)) (V : Set (Fin 3 × α)) := by
    rintro ⟨i, y⟩ _ ⟨i', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [he h.1, h.2]
  rw [h1, ← Finset.sum_filter, h2, sum_image hinj]

lemma part2 {H : Finset (Finset α)} {e : Fin 3 → α} (hU : IsUniform H 3)
    (hR : ¬ HasRDU H) (he : Function.Injective e) (hE : univ.image e ∈ H) :
    (∑ x : α, ∑ y : α,
      (if x ∈ univ.image e ∧ y ∉ univ.image e ∧ insert y ((univ.image e).erase x) ∈ H then
        (1 : ℚ) / (2 * ((H.filter
          (fun f => x ∈ f ∧ y ∉ f ∧ insert y (f.erase x) ∈ H)).card : ℚ))
      else 0)) = (1 / 2) * ∑ v ∈ (KE H e).V, (1 : ℚ) / (((KE H e).deg v : ℚ) + 1) := by
  rw [reindex (KE H e).V he]
  · rw [mul_sum]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [wcount_eq hU hR he hE v hv]
    push_cast
    rw [one_div_mul_one_div]
  · intro x y
    constructor
    · rintro ⟨hx, hy, h⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact ⟨i, rfl, memV0.2 ⟨hy, h⟩⟩
    · rintro ⟨i, rfl, h⟩
      obtain ⟨h1, h2⟩ := memV0.1 h
      exact ⟨mem_image_of_mem e (mem_univ i), h1, h2⟩

end KESec

theorem main : HBasic := by
  intro α _ _ H e hU hR he hE
  refine ⟨good hU hR he hE, ?_⟩
  unfold charge TG.Φ
  rw [part1 hU he hE, part2 hU hR he hE]

end E643Z.A



namespace E643Z.L22

/-! ### Numeric part (paper (2.3), (2.4), Lemma 2.1) -/

/-- (2.3): P(a,c) + 1/(c+1) ≥ 1 (with a = 0 iff c = 0). -/
lemma Q (a c : ℕ) (h : a = 0 ↔ c = 0) :
    1 ≤ ((a : ℚ) / ((c : ℚ) + 1) + (c : ℚ) / ((a : ℚ) + 1)) / 2 + 1 / ((c : ℚ) + 1) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hc : c = 0 := h.mp ha
    subst ha; subst hc; norm_num
  · have hc : c ≠ 0 := fun hc => (Nat.pos_iff_ne_zero.mp ha) (h.mpr hc)
    have key : (0 : ℚ) ≤ ((a : ℚ) - c) * ((a : ℚ) - c + 1) := by
      rcases le_or_gt c a with hle | hlt
      · have : (c : ℚ) ≤ a := by exact_mod_cast hle
        nlinarith
      · have : (a : ℚ) + 1 ≤ c := by exact_mod_cast hlt
        nlinarith
    have hA : (0 : ℚ) < (a : ℚ) + 1 := by positivity
    have hC : (0 : ℚ) < (c : ℚ) + 1 := by positivity
    rw [div_add_div _ _ (ne_of_gt hC) (ne_of_gt hA), div_div, div_add_div _ _ (by positivity)
      (ne_of_gt hC), le_div_iff₀ (by positivity)]
    nlinarith [key]

/-- Restoration of a third component (paper p. 5): needs p, q ≥ 1. -/
lemma R (p q d f sp sq : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hsp : sp = p + d) (hsq : sq = q + f) :
    1 / ((p : ℚ) + 1) + 1 / ((q : ℚ) + 1) ≤
      ((d : ℚ) / ((f : ℚ) + 1) + (f : ℚ) / ((d : ℚ) + 1)) / 2 + 1 / ((sp : ℚ) + 1)
        + 1 / ((sq : ℚ) + 1) := by
  subst hsp; subst hsq
  push_cast
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hd : (0 : ℚ) ≤ d := by positivity
  have hf : (0 : ℚ) ≤ f := by positivity
  have L1 : 1 / ((p : ℚ) + 1) - 1 / ((p : ℚ) + d + 1) ≤ (d : ℚ) / (2 * ((d : ℚ) + 2)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hp'), mul_nonneg (mul_nonneg hd hd) (sub_nonneg.mpr hp'),
      mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hp')) (sub_nonneg.mpr hp')]
  have L2 : 1 / ((q : ℚ) + 1) - 1 / ((q : ℚ) + f + 1) ≤ (f : ℚ) / (2 * ((f : ℚ) + 2)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_nonneg hf (sub_nonneg.mpr hq'), mul_nonneg (mul_nonneg hf hf) (sub_nonneg.mpr hq'),
      mul_nonneg (mul_nonneg hf (sub_nonneg.mpr hq')) (sub_nonneg.mpr hq')]
  have E1 : (d : ℚ) / (2 * ((d : ℚ) + 2)) ≤ (d : ℚ) / ((d : ℚ) + 1) / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have E2 : (f : ℚ) / (2 * ((f : ℚ) + 2)) ≤ (f : ℚ) / ((f : ℚ) + 1) / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have E3 : (d : ℚ) / ((d : ℚ) + 1) + (f : ℚ) / ((f : ℚ) + 1) ≤
      (d : ℚ) / ((f : ℚ) + 1) + (f : ℚ) / ((d : ℚ) + 1) := by
    have h1 : (d : ℚ) / ((f : ℚ) + 1) + (f : ℚ) / ((d : ℚ) + 1) -
        ((d : ℚ) / ((d : ℚ) + 1) + (f : ℚ) / ((f : ℚ) + 1)) =
        ((d : ℚ) - f) ^ 2 / (((d : ℚ) + 1) * ((f : ℚ) + 1)) := by
      field_simp
      ring
    have h2 : (0 : ℚ) ≤ ((d : ℚ) - f) ^ 2 / (((d : ℚ) + 1) * ((f : ℚ) + 1)) := by positivity
    linarith
  linarith

/-- Common part i with the other parts j, k: the bound without the term of part i. -/
lemma core (xij xji xik xki xjk xkj sj sk : ℕ) (hsj : sj = xji + xjk) (hsk : sk = xki + xkj)
    (hij : xij = 0 ↔ xji = 0) (hik : xik = 0 ↔ xki = 0) (hjk : xjk = 0 ↔ xkj = 0)
    (hc : xjk = 0 ∨ (1 ≤ xji ∧ 1 ≤ xki)) :
    2 ≤ 1 / ((sj : ℚ) + 1) + 1 / ((sk : ℚ) + 1) +
      ((xij : ℚ) / ((xji : ℚ) + 1) + (xji : ℚ) / ((xij : ℚ) + 1) + (xik : ℚ) / ((xki : ℚ) + 1) +
        (xki : ℚ) / ((xik : ℚ) + 1) + (xjk : ℚ) / ((xkj : ℚ) + 1) +
        (xkj : ℚ) / ((xjk : ℚ) + 1)) / 2 := by
  have q1 := Q xij xji hij
  have q2 := Q xik xki hik
  rcases hc with h0 | ⟨h1, h2⟩
  · have h0' : xkj = 0 := hjk.mp h0
    subst h0; subst h0'
    simp only [add_zero] at hsj hsk
    subst hsj; subst hsk
    simp only [Nat.cast_zero, zero_div, add_zero]
    linarith
  · have r := R xji xki xjk xkj sj sk h1 h2 hsj hsk
    linarith

/-- Lemma 2.1 (isolated vertices), in the form used here. -/
lemma iso_part (s I h : ℕ) (hh : h = I + s) :
    1 / ((s : ℚ) + 1) ≤ 1 / ((h : ℚ) + 1) + (I : ℚ) / 2 := by
  subst hh
  push_cast
  rcases Nat.eq_zero_or_pos I with hI | hI
  · subst hI; simp
  · have hI' : (1 : ℚ) ≤ I := by exact_mod_cast hI
    have hs : (0 : ℚ) ≤ s := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hI'), mul_nonneg (mul_nonneg hs hs) (sub_nonneg.mpr hI'),
      mul_nonneg (mul_nonneg hs hs) hs, mul_nonneg (sub_nonneg.mpr hI') (sub_nonneg.mpr hI')]

lemma numeric0 (x01 x02 x10 x12 x20 x21 s0 s1 s2 : ℕ)
    (hs0 : s0 = x01 + x02) (hs1 : s1 = x10 + x12) (hs2 : s2 = x20 + x21)
    (h01 : x01 = 0 ↔ x10 = 0) (h02 : x02 = 0 ↔ x20 = 0) (h12 : x12 = 0 ↔ x21 = 0) :
    let T : ℚ := 1 / ((s0 : ℚ) + 1) + 1 / ((s1 : ℚ) + 1) + 1 / ((s2 : ℚ) + 1) +
      ((x01 : ℚ) / ((x10 : ℚ) + 1) + (x02 : ℚ) / ((x20 : ℚ) + 1) + (x10 : ℚ) / ((x01 : ℚ) + 1) +
        (x12 : ℚ) / ((x21 : ℚ) + 1) + (x20 : ℚ) / ((x02 : ℚ) + 1) +
        (x21 : ℚ) / ((x12 : ℚ) + 1)) / 2
    2 + 1 / ((s0 : ℚ) + 1) ≤ T ∨ 2 + 1 / ((s1 : ℚ) + 1) ≤ T ∨ 2 + 1 / ((s2 : ℚ) + 1) ≤ T := by
  intro T
  by_cases c12 : x12 = 0
  · left
    have := core x01 x10 x02 x20 x12 x21 s1 s2 hs1 hs2 h01 h02 h12 (Or.inl c12)
    simp only [T]; linarith
  by_cases c02 : x02 = 0
  · right; left
    have := core x10 x01 x12 x21 x02 x20 s0 s2 hs0 (by omega) h01.symm h12 h02 (Or.inl c02)
    simp only [T]; linarith
  by_cases c01 : x01 = 0
  · right; right
    have := core x20 x02 x21 x12 x01 x10 s0 s1 (by omega) (by omega) h02.symm h12.symm h01
      (Or.inl c01)
    simp only [T]; linarith
  · left
    have a10 : x10 ≠ 0 := fun h => c01 (h01.mpr h)
    have a20 : x20 ≠ 0 := fun h => c02 (h02.mpr h)
    have := core x01 x10 x02 x20 x12 x21 s1 s2 hs1 hs2 h01 h02 h12
      (Or.inr ⟨Nat.one_le_iff_ne_zero.mpr a10, Nat.one_le_iff_ne_zero.mpr a20⟩)
    simp only [T]; linarith

lemma numeric (I0 I1 I2 x01 x02 x10 x12 x20 x21 h0 h1 h2 M : ℕ)
    (S00 S01 S02 S10 S11 S12 S20 S21 S22 : ℚ)
    (hh0 : h0 = I0 + x01 + x02) (hh1 : h1 = x10 + I1 + x12) (hh2 : h2 = x20 + x21 + I2)
    (h01 : x01 = 0 ↔ x10 = 0) (h02 : x02 = 0 ↔ x20 = 0) (h12 : x12 = 0 ↔ x21 = 0)
    (hM0 : h0 ≤ M) (hM1 : h1 ≤ M) (hM2 : h2 ≤ M)
    (e00 : S00 = I0) (e11 : S11 = I1) (e22 : S22 = I2)
    (b01 : (x01 : ℚ) / ((x10 : ℚ) + 1) ≤ S01) (b02 : (x02 : ℚ) / ((x20 : ℚ) + 1) ≤ S02)
    (b10 : (x10 : ℚ) / ((x01 : ℚ) + 1) ≤ S10) (b12 : (x12 : ℚ) / ((x21 : ℚ) + 1) ≤ S12)
    (b20 : (x20 : ℚ) / ((x02 : ℚ) + 1) ≤ S20) (b21 : (x21 : ℚ) / ((x12 : ℚ) + 1) ≤ S21) :
    2 + 1 / ((M : ℚ) + 1) ≤ 1 / ((h0 : ℚ) + 1) + 1 / ((h1 : ℚ) + 1) + 1 / ((h2 : ℚ) + 1) +
      1 / 2 * (S00 + S01 + S02 + S10 + S11 + S12 + S20 + S21 + S22) := by
  have i0 := iso_part (x01 + x02) I0 h0 (by omega)
  have i1 := iso_part (x10 + x12) I1 h1 (by omega)
  have i2 := iso_part (x20 + x21) I2 h2 (by omega)
  have mono : ∀ s : ℕ, s ≤ M → 1 / ((M : ℚ) + 1) ≤ 1 / ((s : ℚ) + 1) := by
    intro s hs
    apply one_div_le_one_div_of_le (by positivity)
    have : (s : ℚ) ≤ M := by exact_mod_cast hs
    linarith
  have m0 := mono (x01 + x02) (by omega)
  have m1 := mono (x10 + x12) (by omega)
  have m2 := mono (x20 + x21) (by omega)
  have n := numeric0 x01 x02 x10 x12 x20 x21 (x01 + x02) (x10 + x12) (x20 + x21) rfl rfl rfl
    h01 h02 h12
  simp only at n
  rcases n with n | n | n <;> linarith

/-! ### Graph part: ordinary classes N i j (i ≠ j) and isolated vertices N i i -/

open Finset

section Graph
variable {α : Type} [DecidableEq α]

open Classical in
/-- The part containing the neighbours of `v` (its own part if `v` is isolated). -/
noncomputable def tgt (K : TG α) (v : Fin 3 × α) : Fin 3 :=
  if h : ∃ w ∈ K.V, K.adj v w then h.choose.1 else v.1

noncomputable def N (K : TG α) (i j : Fin 3) : Finset (Fin 3 × α) :=
  (K.part i).filter (fun v => tgt K v = j)

noncomputable def S (K : TG α) (i j : Fin 3) : ℚ :=
  ∑ v ∈ N K i j, 1 / ((K.deg v : ℚ) + 1)

lemma tgt_eq (K : TG α) (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) {v w : Fin 3 × α}
    (hv : v ∈ K.V) (hw : w ∈ K.V) (hvw : K.adj v w) : tgt K v = w.1 := by
  have hex : ∃ w ∈ K.V, K.adj v w := ⟨w, hw, hvw⟩
  unfold tgt
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  by_contra hne
  exact hns v hv ⟨hv, _, h1, w, hw, h2, hvw, hne⟩

lemma mem_N {K : TG α} {i j : Fin 3} {v : Fin 3 × α} :
    v ∈ N K i j ↔ v ∈ K.V ∧ v.1 = i ∧ tgt K v = j := by
  simp [N, TG.part, and_assoc]

lemma mem_nbr {K : TG α} {v w : Fin 3 × α} : w ∈ K.nbr v ↔ w ∈ K.V ∧ K.adj v w := by
  simp [TG.nbr]

lemma nbr_sub (K : TG α) (hsymm : ∀ v w, K.adj v w → K.adj w v)
    (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) {i j : Fin 3} {v : Fin 3 × α} (hv : v ∈ N K i j) :
    K.nbr v ⊆ N K j i := by
  intro w hw
  rw [mem_N] at hv ⊢
  obtain ⟨hvV, hvi, hvj⟩ := hv
  have hw' := mem_nbr.mp hw
  refine ⟨hw'.1, ?_, ?_⟩
  · rw [← hvj, tgt_eq K hns hvV hw'.1 hw'.2]
  · rw [← hvi, tgt_eq K hns hw'.1 hvV (hsymm _ _ hw'.2)]

lemma iso_N (K : TG α) (hne : ∀ v w, K.adj v w → v.1 ≠ w.1)
    (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) {i : Fin 3} {v : Fin 3 × α} (hv : v ∈ N K i i) :
    K.deg v = 0 := by
  rw [mem_N] at hv
  obtain ⟨hvV, hvi, hvj⟩ := hv
  unfold TG.deg
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hw' := mem_nbr.mp hw
  have := tgt_eq K hns hvV hw'.1 hw'.2
  exact hne v w hw'.2 (by rw [hvi, ← hvj, this])

lemma N_nonempty (K : TG α) (hsymm : ∀ v w, K.adj v w → K.adj w v)
    (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) {i j : Fin 3} (hij : i ≠ j) (h : (N K i j).Nonempty) :
    (N K j i).Nonempty := by
  obtain ⟨v, hv⟩ := h
  have hv' := mem_N.mp hv
  have hex : ∃ w ∈ K.V, K.adj v w := by
    by_contra hno
    have ht : tgt K v = v.1 := by unfold tgt; rw [dif_neg hno]
    exact hij (hv'.2.1.symm.trans (ht.symm.trans hv'.2.2))
  obtain ⟨w, hw, hvw⟩ := hex
  exact ⟨w, nbr_sub K hsymm hns hv (mem_nbr.mpr ⟨hw, hvw⟩)⟩

lemma card_zero_iff (K : TG α) (hsymm : ∀ v w, K.adj v w → K.adj w v)
    (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) {i j : Fin 3} (hij : i ≠ j) :
    (N K i j).card = 0 ↔ (N K j i).card = 0 := by
  rw [Finset.card_eq_zero, Finset.card_eq_zero]
  constructor
  · intro h
    by_contra h'
    have := N_nonempty K hsymm hns (Ne.symm hij) (Finset.nonempty_iff_ne_empty.mpr h')
    exact (Finset.nonempty_iff_ne_empty.mp this) h
  · intro h
    by_contra h'
    have := N_nonempty K hsymm hns hij (Finset.nonempty_iff_ne_empty.mpr h')
    exact (Finset.nonempty_iff_ne_empty.mp this) h

lemma sum_split (K : TG α) (g : Fin 3 × α → ℚ) :
    ∑ v ∈ K.V, g v = ∑ i : Fin 3, ∑ j : Fin 3, ∑ v ∈ N K i j, g v := by
  rw [← Finset.sum_fiberwise K.V Prod.fst g]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_fiberwise _ (tgt K) g]
  rfl

lemma card_split (K : TG α) (i : Fin 3) :
    (K.part i).card = ∑ j : Fin 3, (N K i j).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise (K.part i) (tgt K)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.card_eq_sum_ones]
  rfl

lemma lower (K : TG α) (hsymm : ∀ v w, K.adj v w → K.adj w v)
    (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) (i j : Fin 3) :
    ((N K i j).card : ℚ) / (((N K j i).card : ℚ) + 1) ≤ S K i j := by
  have hb : ∀ v ∈ N K i j, 1 / (((N K j i).card : ℚ) + 1) ≤ 1 / ((K.deg v : ℚ) + 1) := by
    intro v hv
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : K.deg v ≤ (N K j i).card := Finset.card_le_card (nbr_sub K hsymm hns hv)
    have h2 : (K.deg v : ℚ) ≤ (N K j i).card := by exact_mod_cast h1
    linarith
  calc ((N K i j).card : ℚ) / (((N K j i).card : ℚ) + 1)
      = ∑ v ∈ N K i j, 1 / (((N K j i).card : ℚ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ S K i j := Finset.sum_le_sum hb

lemma iso_sum (K : TG α) (hne : ∀ v w, K.adj v w → v.1 ≠ w.1)
    (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) (i : Fin 3) : S K i i = ((N K i i).card : ℚ) := by
  have hb : ∀ v ∈ N K i i, 1 / ((K.deg v : ℚ) + 1) = 1 := by
    intro v hv
    rw [iso_N K hne hns hv]
    norm_num
  unfold S
  rw [Finset.sum_congr rfl hb]
  simp

end Graph

theorem main : L22 := by
  intro α _ K hsymm hne hns M hM
  have hΦ : K.Φ = 1 / (((K.part 0).card : ℚ) + 1) + 1 / (((K.part 1).card : ℚ) + 1) +
      1 / (((K.part 2).card : ℚ) + 1) + 1 / 2 * (S K 0 0 + S K 0 1 + S K 0 2 + S K 1 0 +
        S K 1 1 + S K 1 2 + S K 2 0 + S K 2 1 + S K 2 2) := by
    unfold TG.Φ
    rw [sum_split K]
    simp only [Fin.sum_univ_three, S]
    ring
  rw [hΦ]
  exact numeric (N K 0 0).card (N K 1 1).card (N K 2 2).card (N K 0 1).card (N K 0 2).card
    (N K 1 0).card (N K 1 2).card (N K 2 0).card (N K 2 1).card
    (K.part 0).card (K.part 1).card (K.part 2).card M
    (S K 0 0) (S K 0 1) (S K 0 2) (S K 1 0) (S K 1 1) (S K 1 2) (S K 2 0) (S K 2 1) (S K 2 2)
    (by rw [card_split, Fin.sum_univ_three]) (by rw [card_split, Fin.sum_univ_three])
    (by rw [card_split, Fin.sum_univ_three])
    (card_zero_iff K hsymm hns (by decide)) (card_zero_iff K hsymm hns (by decide))
    (card_zero_iff K hsymm hns (by decide))
    (hM 0) (hM 1) (hM 2)
    (iso_sum K hne hns 0) (iso_sum K hne hns 1) (iso_sum K hne hns 2)
    (lower K hsymm hns 0 1) (lower K hsymm hns 0 2) (lower K hsymm hns 1 0)
    (lower K hsymm hns 1 2) (lower K hsymm hns 2 0) (lower K hsymm hns 2 1)

end E643Z.L22



/-!
# Block C0: Lemma 3.3 of Zhang (no active pair gives Φ ≥ 2)

Proof (a counting version of Zhang's classification, no explicit shapes):
* every non-switch vertex is ordinary and, as there is no active pair, all its neighbours are switches;
* port accounting: (1/2) Σ_v 1/(deg v + 1) ≥ |O|/3 + C/12, where C is the number of ordered adjacent
  switch pairs (ordinary vertex of degree d: 1/(2(d+1)) ≥ 1/3 - d/12, switch: deg 2);
* E i j = number of adjacent switch pairs between parts i and j satisfies E i j = E j i ≤ t_i and,
  since {i,j} is inactive, E i j ≥ min(t_i, t_j) (Zhang's Lemma 2.6); if t_i < t_j the ordinary class
  i → j is nonempty;
* the numeric inequality Σ_i (1/(t_i+o_i+1) + o_i/3) + (E01+E02+E12)/6 ≥ 2 follows by cases on t.
-/

namespace E643Z.C0

open Finset TG

open Classical

/-! ### Numerics -/

lemma fin3 : ∀ a b c d : Fin 3, b ≠ a → c ≠ a → b ≠ c → d ≠ a → d = b ∨ d = c := by decide

lemma ord_bound (d : ℕ) (hd : 1 ≤ d) : 2 / 3 - (d : ℚ) / 6 ≤ 1 / ((d : ℚ) + 1) := by
  have h : (0 : ℚ) ≤ ((d : ℚ) - 1) * ((d : ℚ) - 2) := by
    rcases Nat.lt_or_ge d 2 with h | h
    · have : d = 1 := by omega
      subst this; norm_num
    · have h2 : (2 : ℚ) ≤ d := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h]

lemma base (o : ℕ) : 5 / 6 ≤ 1 / ((0 : ℚ) + o + 1) + (o : ℚ) / 3 := by
  have h : (0 : ℚ) ≤ (2 * (o : ℚ) - 1) * ((o : ℚ) - 1) := by
    rcases Nat.eq_zero_or_pos o with h | h
    · subst h; norm_num
    · have h1 : (1 : ℚ) ≤ o := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have hp : (0 : ℚ) < (0 : ℚ) + o + 1 := by positivity
  rw [div_add_div _ _ hp.ne' (by norm_num), le_div_iff₀ (by positivity)]
  nlinarith [h]

lemma mono (s o m : ℕ) (hmo : m ≤ o) (hsm : 1 ≤ s + m) :
    1 / ((s : ℚ) + m + 1) + (m : ℚ) / 3 ≤ 1 / ((s : ℚ) + o + 1) + (o : ℚ) / 3 := by
  have h1 : (m : ℚ) ≤ o := by exact_mod_cast hmo
  have h2 : (1 : ℚ) ≤ (s : ℚ) + m := by exact_mod_cast hsm
  have hs : (0 : ℚ) ≤ s := by positivity
  have hp1 : (0 : ℚ) < (s : ℚ) + m + 1 := by linarith
  have hp2 : (0 : ℚ) < (s : ℚ) + o + 1 := by linarith
  rw [div_add_div _ _ hp1.ne' (by norm_num), div_add_div _ _ hp2.ne' (by norm_num),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : (0 : ℚ) ≤ (o : ℚ) - m := by linarith
  have hn1 : (0 : ℚ) ≤ (s : ℚ) + m - 1 := by linarith
  have hN : (0 : ℚ) ≤ 2 * ((s : ℚ) + o) - 1 := by linarith
  nlinarith [mul_nonneg (mul_nonneg ht hn1) hp2.le, mul_nonneg ht hN]

lemma num (s0 s1 s2 o0 o1 o2 : ℕ) (e01 e02 e12 : ℚ) (hs0 : s0 ≤ 2) (hs1 : s1 ≤ 2) (hs2 : s2 ≤ 2)
    (he01 : ((min s0 s1 : ℕ) : ℚ) ≤ e01) (he02 : ((min s0 s2 : ℕ) : ℚ) ≤ e02)
    (he12 : ((min s1 s2 : ℕ) : ℚ) ≤ e12)
    (hm0 : (if s0 < s1 then 1 else 0) + (if s0 < s2 then 1 else 0) ≤ o0)
    (hm1 : (if s1 < s0 then 1 else 0) + (if s1 < s2 then 1 else 0) ≤ o1)
    (hm2 : (if s2 < s0 then 1 else 0) + (if s2 < s1 then 1 else 0) ≤ o2) :
    2 ≤ (1 / ((s0 : ℚ) + o0 + 1) + (o0 : ℚ) / 3) + (1 / ((s1 : ℚ) + o1 + 1) + (o1 : ℚ) / 3) +
      (1 / ((s2 : ℚ) + o2 + 1) + (o2 : ℚ) / 3) + (e01 + e02 + e12) / 6 := by
  have f0 := mono s0 o0 _ hm0
  have f1 := mono s1 o1 _ hm1
  have f2 := mono s2 o2 _ hm2
  have g0 : s0 = 0 → 5 / 6 ≤ 1 / ((s0 : ℚ) + o0 + 1) + (o0 : ℚ) / 3 := fun h => by
    subst h; simpa using base o0
  have g1 : s1 = 0 → 5 / 6 ≤ 1 / ((s1 : ℚ) + o1 + 1) + (o1 : ℚ) / 3 := fun h => by
    subst h; simpa using base o1
  have g2 : s2 = 0 → 5 / 6 ≤ 1 / ((s2 : ℚ) + o2 + 1) + (o2 : ℚ) / 3 := fun h => by
    subst h; simpa using base o2
  interval_cases s0 <;> interval_cases s1 <;> interval_cases s2 <;>
    norm_num at f0 f1 f2 g0 g1 g2 he01 he02 he12 ⊢ <;> linarith

/-! ### Graph facts -/

variable {α : Type} [DecidableEq α] {K : TG α}

lemma sw_nbrs (hG : K.Good) {v : Fin 3 × α} (hv : K.IsSwitch v) :
    ∃ w₁ ∈ K.V, ∃ w₂ ∈ K.V, K.adj v w₁ ∧ K.adj v w₂ ∧ w₁.1 ≠ w₂.1 ∧
      ∀ w ∈ K.V, K.adj v w → w = w₁ ∨ w = w₂ := by
  obtain ⟨hvV, w₁, hw₁, w₂, hw₂, h1, h2, h12⟩ := hv
  exact ⟨w₁, hw₁, w₂, hw₂, h1, h2, h12, (hG.switch v hvV w₁ hw₁ w₂ hw₂ h1 h2 h12).2⟩

lemma sw_deg (hG : K.Good) {v : Fin 3 × α} (hv : K.IsSwitch v) : K.deg v = 2 := by
  obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, h12, hall⟩ := sw_nbrs hG hv
  have : K.nbr v = {w₁, w₂} := by
    ext u
    simp only [TG.nbr, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hu, hadj⟩; exact hall u hu hadj
    · rintro (h | h)
      · rw [h]; exact ⟨hw₁, h1⟩
      · rw [h]; exact ⟨hw₂, h2⟩
  rw [TG.deg, this, card_pair (fun h => h12 (by rw [h]))]

lemma sw_hits (hG : K.Good) {v : Fin 3 × α} (hv : K.IsSwitch v) (j : Fin 3) (hj : j ≠ v.1) :
    ∃ u ∈ K.V, K.adj v u ∧ u.1 = j := by
  obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, h12, -⟩ := sw_nbrs hG hv
  rcases fin3 v.1 w₁.1 w₂.1 j (hG.ne_part v w₁ h1).symm (hG.ne_part v w₂ h2).symm h12 hj with h | h
  · exact ⟨w₁, hw₁, h1, h.symm⟩
  · exact ⟨w₂, hw₂, h2, h.symm⟩

lemma sw_le_one (hG : K.Good) {v : Fin 3 × α} (hv : K.IsSwitch v) (j : Fin 3)
    (T : Finset (Fin 3 × α)) (hT : ∀ u ∈ T, u ∈ K.V ∧ u.1 = j) :
    (T.filter (fun u => K.adj v u)).card ≤ 1 := by
  obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, h12, hall⟩ := sw_nbrs hG hv
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter] at ha hb
  obtain ⟨haV, haj⟩ := hT a ha.1
  obtain ⟨hbV, hbj⟩ := hT b hb.1
  rcases hall a haV ha.2 with ha' | ha' <;> rcases hall b hbV hb.2 with hb' | hb'
  · rw [ha', hb']
  · exact (h12 (by rw [← ha', ← hb', haj, hbj])).elim
  · exact (h12 (by rw [← ha', ← hb', haj, hbj])).elim
  · rw [ha', hb']

lemma nonsw_same {v : Fin 3 × α} (hvV : v ∈ K.V) (hns : ¬ K.IsSwitch v) {w w' : Fin 3 × α}
    (hw : w ∈ K.V) (hw' : w' ∈ K.V) (h : K.adj v w) (h' : K.adj v w') : w'.1 = w.1 := by
  by_contra hne
  exact hns ⟨hvV, w, hw, w', hw', h, h', fun e => hne e.symm⟩

lemma ord_of_nonsw {v w : Fin 3 × α} (hvV : v ∈ K.V) (hns : ¬ K.IsSwitch v) (hw : w ∈ K.V)
    (h : K.adj v w) : K.IsOrdTo v w.1 :=
  ⟨hvV, ⟨w, hw, h⟩, fun _ hw' h' => nonsw_same hvV hns hw hw' h h'⟩

lemma mem_cls {v : Fin 3 × α} {j : Fin 3} (h : K.IsOrdTo v j) : v ∈ K.cls v.1 j := by
  simp only [TG.cls, TG.part, mem_filter, and_true]
  exact ⟨h.1, h⟩

lemma cls_spec {v : Fin 3 × α} {i j : Fin 3} (h : v ∈ K.cls i j) :
    v ∈ K.V ∧ v.1 = i ∧ K.IsOrdTo v j := by
  simp only [TG.cls, TG.part, mem_filter] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma ord_not_sw {v : Fin 3 × α} {j : Fin 3} (h : K.IsOrdTo v j) : ¬ K.IsSwitch v := by
  rintro ⟨_, w₁, hw₁, w₂, hw₂, h1, h2, h12⟩
  exact h12 ((h.2.2 w₁ hw₁ h1).trans (h.2.2 w₂ hw₂ h2).symm)

lemma noActive (hact : K.numActive = 0) {i j : Fin 3} (hij : i ≠ j) :
    ¬ ((K.cls i j).Nonempty ∧ (K.cls j i).Nonempty) := by
  unfold TG.numActive at hact
  have hE := Finset.card_eq_zero.mp hact
  rw [Finset.filter_eq_empty_iff] at hE
  have h01 : ¬ K.Active 0 1 := @hE ((0 : Fin 3), (1 : Fin 3)) (by simp)
  have h02 : ¬ K.Active 0 2 := @hE ((0 : Fin 3), (2 : Fin 3)) (by simp)
  have h12 : ¬ K.Active 1 2 := @hE ((1 : Fin 3), (2 : Fin 3)) (by simp)
  intro h
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hij rfl
    | exact h01 h | exact h01 ⟨h.2, h.1⟩
    | exact h02 h | exact h02 ⟨h.2, h.1⟩
    | exact h12 h | exact h12 ⟨h.2, h.1⟩

lemma nbr_sw (hG : K.Good) (hact : K.numActive = 0) {v w : Fin 3 × α} (hvV : v ∈ K.V)
    (hns : ¬ K.IsSwitch v) (hw : w ∈ K.V) (h : K.adj v w) : K.IsSwitch w := by
  by_contra hws
  have h1 := mem_cls (ord_of_nonsw hvV hns hw h)
  have h2 := mem_cls (ord_of_nonsw hw hws hvV (hG.symm v w h))
  exact noActive hact (hG.ne_part v w h) ⟨⟨v, h1⟩, ⟨w, h2⟩⟩

/-! ### Counting -/

/-- all switches -/
noncomputable def SS (K : TG α) : Finset (Fin 3 × α) := K.V.filter (fun v => K.IsSwitch v)
/-- all non-switches -/
noncomputable def OO (K : TG α) : Finset (Fin 3 × α) := K.V.filter (fun v => ¬ K.IsSwitch v)
/-- switches of part i -/
noncomputable def Sp (K : TG α) (i : Fin 3) : Finset (Fin 3 × α) :=
  (K.part i).filter (fun v => K.IsSwitch v)
/-- non-switches of part i -/
noncomputable def Op (K : TG α) (i : Fin 3) : Finset (Fin 3 × α) :=
  (K.part i).filter (fun v => ¬ K.IsSwitch v)
/-- ordered adjacent switch pairs from part i to part j -/
noncomputable def Ecnt (K : TG α) (i j : Fin 3) : ℕ :=
  ∑ w ∈ Sp K i, ((Sp K j).filter (fun u => K.adj w u)).card
/-- ordered adjacent switch pairs -/
noncomputable def Ccnt (K : TG α) : ℕ := ∑ w ∈ SS K, ((SS K).filter (fun u => K.adj w u)).card

lemma mem_Sp {i : Fin 3} {v : Fin 3 × α} : v ∈ Sp K i ↔ v ∈ K.V ∧ v.1 = i ∧ K.IsSwitch v := by
  simp [Sp, TG.part, and_assoc]

lemma swCount_eq (i : Fin 3) : K.swCount i = (Sp K i).card := rfl

lemma countD (hG : K.Good) (hact : K.numActive = 0) :
    (∑ v ∈ OO K, K.deg v) + Ccnt K = 2 * (SS K).card := by
  have h1 : ∀ v ∈ OO K, K.deg v = ((SS K).filter (fun u => K.adj v u)).card := by
    intro v hv
    rw [OO, mem_filter] at hv
    unfold TG.deg TG.nbr
    congr 1
    ext u
    simp only [SS, mem_filter]
    constructor
    · rintro ⟨huV, h⟩; exact ⟨⟨huV, nbr_sw hG hact hv.1 hv.2 huV h⟩, h⟩
    · rintro ⟨⟨huV, _⟩, h⟩; exact ⟨huV, h⟩
  have h2 : ∑ v ∈ OO K, ((SS K).filter (fun u => K.adj v u)).card =
      ∑ w ∈ SS K, ((OO K).filter (fun v => K.adj w v)).card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro w _; apply sum_congr rfl; intro v _
    by_cases h : K.adj v w
    · rw [if_pos h, if_pos (hG.symm _ _ h)]
    · rw [if_neg h, if_neg (fun h' => h (hG.symm _ _ h'))]
  have h3 : ∀ w ∈ SS K, ((OO K).filter (fun v => K.adj w v)).card +
      ((SS K).filter (fun u => K.adj w u)).card = 2 := by
    intro w hw
    rw [SS, mem_filter] at hw
    have e1 : (SS K).filter (fun u => K.adj w u) =
        (K.V.filter (fun u => K.adj w u)).filter (fun u => K.IsSwitch u) := by
      rw [SS, filter_comm]
    have e2 : (OO K).filter (fun u => K.adj w u) =
        (K.V.filter (fun u => K.adj w u)).filter (fun u => ¬ K.IsSwitch u) := by
      rw [OO, filter_comm]
    rw [e1, e2, add_comm, card_filter_add_card_filter_not]
    exact sw_deg hG hw.2
  rw [sum_congr rfl h1, h2, Ccnt, ← sum_add_distrib, sum_congr rfl h3, sum_const, smul_eq_mul,
    mul_comm]

lemma vsum (hG : K.Good) (hpos : ∀ v ∈ K.V, 0 < K.deg v) (hact : K.numActive = 0) :
    ((OO K).card : ℚ) / 3 + (Ccnt K : ℚ) / 12 ≤
      (1 / 2) * ∑ v ∈ K.V, (1 : ℚ) / ((K.deg v : ℚ) + 1) := by
  have hD := countD hG hact
  have hD' : ((∑ v ∈ OO K, K.deg v : ℕ) : ℚ) + (Ccnt K : ℚ) = 2 * ((SS K).card : ℚ) := by
    exact_mod_cast hD
  rw [← sum_filter_add_sum_filter_not K.V (fun v => K.IsSwitch v)]
  have hS1 : ∀ v ∈ K.V.filter (fun v => K.IsSwitch v),
      (1 : ℚ) / ((K.deg v : ℚ) + 1) = 1 / 3 := by
    intro v hv
    rw [sw_deg hG (mem_filter.mp hv).2]
    norm_num
  have hS : ∑ v ∈ K.V.filter (fun v => K.IsSwitch v), (1 : ℚ) / ((K.deg v : ℚ) + 1) =
      ((SS K).card : ℚ) / 3 := by
    rw [sum_congr rfl hS1, sum_const, nsmul_eq_mul, SS]
    ring
  have hO : ∑ v ∈ K.V.filter (fun v => ¬ K.IsSwitch v), ((2 : ℚ) / 3 - (K.deg v : ℚ) / 6) ≤
      ∑ v ∈ K.V.filter (fun v => ¬ K.IsSwitch v), (1 : ℚ) / ((K.deg v : ℚ) + 1) :=
    sum_le_sum (fun v hv => ord_bound _ (hpos v (mem_filter.mp hv).1))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← Nat.cast_sum] at hO
  rw [hS]
  have hOO : (K.V.filter (fun v => ¬ K.IsSwitch v)) = OO K := rfl
  rw [hOO] at hO ⊢
  linarith

lemma SS_part (i : Fin 3) : (SS K).filter (fun v => v.1 = i) = Sp K i := by
  ext v
  simp only [SS, Sp, TG.part, mem_filter]
  tauto

lemma c_split (w : Fin 3 × α) : ((SS K).filter (fun u => K.adj w u)).card =
    ∑ j, ((Sp K j).filter (fun u => K.adj w u)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun u => u.1) (t := univ) (by intro x _; simp)]
  apply sum_congr rfl
  intro j _
  congr 1
  ext v
  simp only [SS, Sp, TG.part, mem_filter]
  tauto

lemma E_symm (hG : K.Good) (i j : Fin 3) : Ecnt K i j = Ecnt K j i := by
  unfold Ecnt
  simp only [card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
  by_cases h : K.adj w u
  · rw [if_pos h, if_pos (hG.symm _ _ h)]
  · rw [if_neg h, if_neg (fun h' => h (hG.symm _ _ h'))]

lemma csum (hG : K.Good) : 2 * (Ecnt K 0 1 + Ecnt K 0 2 + Ecnt K 1 2) ≤ Ccnt K := by
  unfold Ccnt
  rw [← sum_fiberwise (SS K) (fun v => v.1)]
  simp only [SS_part, c_split]
  have : ∀ i, ∑ w ∈ Sp K i, ∑ j, ((Sp K j).filter (fun u => K.adj w u)).card =
      ∑ j, Ecnt K i j := by
    intro i
    rw [Finset.sum_comm]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp only [Fin.sum_univ_three]
  rw [E_symm hG 1 0, E_symm hG 2 0, E_symm hG 2 1]
  omega

lemma E_le (hG : K.Good) (i j : Fin 3) : Ecnt K i j ≤ (Sp K i).card := by
  unfold Ecnt
  rw [card_eq_sum_ones (Sp K i)]
  apply sum_le_sum
  intro w hw
  rw [mem_Sp] at hw
  exact sw_le_one hG hw.2.2 j (Sp K j) (fun u hu => by rw [mem_Sp] at hu; exact ⟨hu.1, hu.2.1⟩)

lemma E_ge (hG : K.Good) {i j : Fin 3} (hij : i ≠ j) (h : ¬ (K.cls j i).Nonempty) :
    (Sp K i).card ≤ Ecnt K i j := by
  unfold Ecnt
  rw [card_eq_sum_ones (Sp K i)]
  apply sum_le_sum
  intro w hw
  rw [mem_Sp] at hw
  obtain ⟨hwV, hwi, hws⟩ := hw
  obtain ⟨u, huV, hadj, huj⟩ := sw_hits hG hws j (by rw [hwi]; exact hij.symm)
  apply Finset.one_le_card.mpr
  refine ⟨u, ?_⟩
  rw [mem_filter, mem_Sp]
  refine ⟨⟨huV, huj, ?_⟩, hadj⟩
  by_contra hus
  apply h
  refine ⟨u, ?_⟩
  have := mem_cls (ord_of_nonsw huV hus hwV (hG.symm w u hadj))
  rw [huj, hwi] at this
  exact this

lemma E_min (hG : K.Good) (hact : K.numActive = 0) {i j : Fin 3} (hij : i ≠ j) :
    min (K.swCount i) (K.swCount j) ≤ Ecnt K i j := by
  have hna := noActive hact hij
  rw [swCount_eq, swCount_eq]
  by_cases h : (K.cls j i).Nonempty
  · have h' : ¬ (K.cls i j).Nonempty := fun h' => hna ⟨h', h⟩
    have := E_ge hG hij.symm h'
    rw [E_symm hG j i] at this
    exact le_trans (min_le_right _ _) this
  · exact le_trans (min_le_left _ _) (E_ge hG hij h)

lemma cls_ne (hG : K.Good) {i j : Fin 3} (hij : i ≠ j)
    (hlt : K.swCount i < K.swCount j) : (K.cls i j).Nonempty := by
  by_contra h
  have h1 := E_ge hG hij.symm h
  have h2 := E_le hG i j
  rw [E_symm hG j i] at h1
  rw [swCount_eq, swCount_eq] at hlt
  omega

lemma cls_sub {i j : Fin 3} : K.cls i j ⊆ Op K i := by
  intro v hv
  obtain ⟨hvV, hvi, hord⟩ := cls_spec hv
  simp only [Op, TG.part, mem_filter]
  exact ⟨⟨hvV, hvi⟩, ord_not_sw hord⟩

lemma o_ge (hG : K.Good) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (if K.swCount i < K.swCount j then 1 else 0) + (if K.swCount i < K.swCount k then 1 else 0)
      ≤ (Op K i).card := by
  by_cases h1 : K.swCount i < K.swCount j <;> by_cases h2 : K.swCount i < K.swCount k <;>
    simp only [h1, h2, if_true, if_false, zero_add, add_zero, Nat.zero_le]
  · obtain ⟨a, ha⟩ := cls_ne hG hij h1
    obtain ⟨b, hb⟩ := cls_ne hG hik h2
    have hab : a ≠ b := by
      intro e
      rw [← e] at hb
      obtain ⟨-, -, haj⟩ := cls_spec ha
      obtain ⟨-, -, hak⟩ := cls_spec hb
      obtain ⟨w, hw, hadj⟩ := haj.2.1
      exact hjk ((haj.2.2 w hw hadj).symm.trans (hak.2.2 w hw hadj))
    have hsub : ({a, b} : Finset (Fin 3 × α)) ⊆ Op K i := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with e | e
      · rw [e]; exact cls_sub ha
      · rw [e]; exact cls_sub hb
    have := card_le_card hsub
    rw [card_pair hab] at this
    omega
  · obtain ⟨a, ha⟩ := cls_ne hG hij h1
    exact Finset.one_le_card.mpr ⟨a, cls_sub ha⟩
  · obtain ⟨b, hb⟩ := cls_ne hG hik h2
    exact Finset.one_le_card.mpr ⟨b, cls_sub hb⟩

lemma part_card (i : Fin 3) : (K.part i).card = K.swCount i + (Op K i).card := by
  unfold TG.swCount Op
  rw [card_filter_add_card_filter_not]

lemma O_card : (OO K).card = (Op K 0).card + (Op K 1).card + (Op K 2).card := by
  rw [card_eq_sum_card_fiberwise (f := fun u => u.1) (t := univ) (by intro x _; simp),
    Fin.sum_univ_three]
  have : ∀ i, (OO K).filter (fun u => u.1 = i) = Op K i := by
    intro i
    ext v
    simp only [OO, Op, TG.part, mem_filter]
    tauto
  simp only [this]

theorem main : L22 → Core0 := by
  intro _ α _ K hK hact
  obtain ⟨hG, hpos, hsw⟩ := hK
  have hv := vsum hG hpos hact
  have hc : ((2 * (Ecnt K 0 1 + Ecnt K 0 2 + Ecnt K 1 2) : ℕ) : ℚ) ≤ (Ccnt K : ℚ) := by
    exact_mod_cast csum hG
  have hO : ((OO K).card : ℚ) = (Op K 0).card + (Op K 1).card + (Op K 2).card := by
    exact_mod_cast O_card
  have hn : ∀ i, ((K.part i).card : ℚ) = (K.swCount i : ℚ) + (Op K i).card := by
    intro i; rw [part_card]; push_cast; ring
  have hnum := num (K.swCount 0) (K.swCount 1) (K.swCount 2) (Op K 0).card (Op K 1).card
    (Op K 2).card (Ecnt K 0 1) (Ecnt K 0 2) (Ecnt K 1 2) (hsw 0) (hsw 1) (hsw 2)
    (by exact_mod_cast E_min hG hact (by decide)) (by exact_mod_cast E_min hG hact (by decide))
    (by exact_mod_cast E_min hG hact (by decide))
    (o_ge hG (by decide) (by decide) (by decide)) (o_ge hG (by decide) (by decide) (by decide))
    (o_ge hG (by decide) (by decide) (by decide))
  unfold TG.Φ
  rw [Fin.sum_univ_three, hn 0, hn 1, hn 2]
  push_cast at hc
  linarith

end E643Z.C0



/-!
# Block C1: Zhang's Lemma 3.4 (exactly one active pair)

Proof plan (see study/E643Z_gen/notes_C1.md).  Roles: active pair {p,q} with class sizes
a = |p → q|, b = |q → p|, third part r.  Every switch has exactly one neighbour in each other part;
its value 1/6 is split into two ports of 1/12.  Counting ports (no label argument is needed):
* `Xc i j` = switch-switch ports from part i to part j (symmetric), `Yc i j` = ports from the
  switches of part i into the ordinary class j → i, and `Xc i j + Yc i j = t_i`;
* a vertex of an active class j → i has degree ≤ |i → j| + (its ports), a vertex of an inactive
  class has only switch neighbours.
This yields the numeric record `record`, which gives Φ ≥ 2 except in the deficient configuration
(one switch, in an active part); there `defic` proves Zhang's bound (3.5) and the structure.
-/

namespace E643Z.C1

open Finset TG
open Classical

/-! ## Numerics -/

/-- Zhang's P(a,b). -/
def P (a b : ℚ) : ℚ := (1 / 2) * (a / (b + 1) + b / (a + 1))

/-- loss of one port on a vertex of an active class whose opposite class has size c. -/
def Lc (c : ℚ) : ℚ := 1 / (2 * (c + 1) * (c + 2))

lemma Lc_le (c : ℚ) (hc : 1 ≤ c) : Lc c ≤ 1 / 12 := by
  unfold Lc
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma K33 (a b : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ 1 / (a + 3) + 1 / (b + 3) + P a b := by
  have hs : 0 ≤ a - 1 := by linarith
  have ht : 0 ≤ b - 1 := by linarith
  have hD : 0 < 2 * (a + 1) * (a + 3) * (b + 1) * (b + 3) := by positivity
  have key : 1 / (a + 3) + 1 / (b + 3) + P a b - 1 =
      (a^3*b + 3*a^3 - 2*a^2*b^2 - 2*a^2*b + 8*a^2 + a*b^3 - 2*a*b^2 - 10*a*b - a + 3*b^3
        + 8*b^2 - b - 6) / (2 * (a + 1) * (a + 3) * (b + 1) * (b + 3)) := by
    unfold P; field_simp; ring
  have hN : 0 ≤ a^3*b + 3*a^3 - 2*a^2*b^2 - 2*a^2*b + 8*a^2 + a*b^3 - 2*a*b^2 - 10*a*b - a
      + 3*b^3 + 8*b^2 - b - 6 := by
    nlinarith [mul_nonneg hs ht, sq_nonneg (a - b), mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a - b)),
      mul_nonneg hs (sq_nonneg (a - b)), mul_nonneg ht (sq_nonneg (a - b)),
      mul_nonneg (mul_nonneg hs ht) hs, mul_nonneg (mul_nonneg hs ht) ht]
  have := div_nonneg hN hD.le
  linarith

/-- inequality (3.3) of the paper (u, v ≤ 2). -/
lemma K33' (a b u v : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hu0 : 0 ≤ u) (hu : u ≤ 2) (hv0 : 0 ≤ v)
    (hv : v ≤ 2) : 1 ≤ 1 / (a + u + 1) + 1 / (b + v + 1) + P a b := by
  have h1 : 1 / (a + 3) ≤ 1 / (a + u + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (b + 3) ≤ 1 / (b + v + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith [K33 a b ha hb]

lemma KS1 (a b : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    7 / 6 ≤ 1 / (a + 3) + 1 / (b + 1) + P a b + 2 * (1 / 12 - Lc a) := by
  have hs : 0 ≤ a - 1 := by linarith
  have ht : 0 ≤ b - 1 := by linarith
  have hD : 0 < 2 * (a + 1) * (a + 2) * (a + 3) * (b + 1) := by positivity
  have key : 1 / (a + 3) + 1 / (b + 1) + P a b + 2 * (1 / 12 - Lc a) - 7 / 6 =
      (a^4 - 2*a^3*b + 6*a^3 + a^2*b^2 - 9*a^2*b + 13*a^2 + 5*a*b^2 - 13*a*b + 10*a + 6*b^2
        - 8*b - 2) / (2 * (a + 1) * (a + 2) * (a + 3) * (b + 1)) := by
    unfold P Lc; field_simp; ring
  have hN : 0 ≤ a^4 - 2*a^3*b + 6*a^3 + a^2*b^2 - 9*a^2*b + 13*a^2 + 5*a*b^2 - 13*a*b + 10*a
      + 6*b^2 - 8*b - 2 := by
    nlinarith [mul_nonneg hs ht, sq_nonneg (a - b), mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a - b)),
      mul_nonneg hs (sq_nonneg (a - b)), mul_nonneg ht (sq_nonneg (a - b)),
      mul_nonneg (mul_nonneg hs hs) (sq_nonneg (a - b)), mul_nonneg (mul_nonneg hs hs) hs,
      mul_nonneg (mul_nonneg hs ht) hs, mul_nonneg (mul_nonneg hs ht) ht, sq_nonneg (2 * a - b - 1)]
  have := div_nonneg hN hD.le
  linarith

/-- inequality (3.6) of the paper with m = n = 1. -/
lemma KS3 (a b : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    7 / 6 ≤ 1 / (a + 2) + 1 / (b + 2) + P a b + (1 / 12 - Lc a) + (1 / 12 - Lc b) := by
  have hs : 0 ≤ a - 1 := by linarith
  have ht : 0 ≤ b - 1 := by linarith
  have hD : 0 < 2 * (a + 1) * (a + 2) * (b + 1) * (b + 2) := by positivity
  have key : 1 / (a + 2) + 1 / (b + 2) + P a b + (1 / 12 - Lc a) + (1 / 12 - Lc b) - 7 / 6 =
      (a^3*b + 2*a^3 - 2*a^2*b^2 - a^2*b + 3*a^2 + a*b^3 - a*b^2 - 2*a*b - a + 2*b^3 + 3*b^2
        - b - 4) / (2 * (a + 1) * (a + 2) * (b + 1) * (b + 2)) := by
    unfold P Lc; field_simp; ring
  have hN : 0 ≤ a^3*b + 2*a^3 - 2*a^2*b^2 - a^2*b + 3*a^2 + a*b^3 - a*b^2 - 2*a*b - a + 2*b^3
      + 3*b^2 - b - 4 := by
    nlinarith [mul_nonneg hs ht, sq_nonneg (a - b), mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a - b)),
      mul_nonneg hs (sq_nonneg (a - b)), mul_nonneg ht (sq_nonneg (a - b)),
      mul_nonneg (mul_nonneg hs ht) hs, mul_nonneg (mul_nonneg hs ht) ht]
  have := div_nonneg hN hD.le
  linarith

lemma E1b1 (a : ℚ) (ha : 1 ≤ a) :
    7 / 6 ≤ 1 / (a + 2) + 1 / 2 + P a 1 + (1 / 12 - Lc a) := by
  have hD : 0 < 12 * (a + 1) * (a + 2) := by positivity
  have key : 1 / (a + 2) + 1 / 2 + P a 1 + (1 / 12 - Lc a) - 7 / 6 =
      (3*a^3 + 2*a^2 + 3*a + 4) / (12 * (a + 1) * (a + 2)) := by
    unfold P Lc; field_simp; ring
  have hN : 0 ≤ 3*a^3 + 2*a^2 + 3*a + 4 := by positivity
  have := div_nonneg hN hD.le
  linarith

/-- the last step of (3.5), via (3.4). -/
lemma E1ref (a b : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 < 1 / (a + 2) + (a + 2) / (2 * (b + 1)) + (b - 1) / (2 * (a + 1)) := by
  have hs : 0 ≤ a - 1 := by linarith
  have ht : 0 ≤ b - 1 := by linarith
  have hD : 0 < 2 * (a + 1) * (a + 2) * (b + 1) := by positivity
  have key : 1 / (a + 2) + (a + 2) / (2 * (b + 1)) + (b - 1) / (2 * (a + 1)) - 1 =
      (a^3 - 2*a^2*b + 3*a^2 + a*b^2 - 4*a*b + 3*a + 2*b^2 - 2*b)
        / (2 * (a + 1) * (a + 2) * (b + 1)) := by
    field_simp; ring
  have hN : 0 < a^3 - 2*a^2*b + 3*a^2 + a*b^2 - 4*a*b + 3*a + 2*b^2 - 2*b := by
    nlinarith [mul_nonneg hs ht, sq_nonneg (a - b), mul_nonneg hs (sq_nonneg (a - b)),
      mul_nonneg ht (sq_nonneg (a - b)), sq_nonneg (a - b + 1)]
  have := div_pos hN hD
  linarith

lemma P_eq (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P a b = a / (2 * (b + 1)) + b / (2 * (a + 1)) := by
  unfold P
  have : b + 1 ≠ 0 := by positivity
  have : a + 1 ≠ 0 := by positivity
  field_simp

lemma P_symm (a b : ℚ) : P a b = P b a := by unfold P; ring

lemma inv_line (n : ℕ) : ((4 : ℚ) - n) / 6 ≤ 1 / ((n : ℚ) + 1) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · have : (2 : ℚ) ≤ n := by exact_mod_cast h
    nlinarith

lemma port_nonneg (m : ℕ) (c : ℚ) (hc : 1 ≤ c) : 0 ≤ (m : ℚ) * (1 / 12 - Lc c) :=
  mul_nonneg (Nat.cast_nonneg m) (by linarith [Lc_le c hc])

/-- an inactive pair {i, r} (Lemma 2.6 by counting). -/
lemma pairI (ti tr x yir yri eir eri : ℕ) (h1 : ti = x + yir) (h2 : tr = x + yri)
    (i : eir = 0 ∨ eri = 0) (p1 : yir = 0 ∨ 1 ≤ eri) (p2 : yri = 0 ∨ 1 ≤ eir)
    (u1 : eir ≠ 0 ∨ eri ≤ yir) (u2 : eri ≠ 0 ∨ eir ≤ yri) :
    (ti = tr ∧ x = ti ∧ eri = 0 ∧ eir = 0) ∨
    (ti < tr ∧ x = ti ∧ eri = 0 ∧ 1 ≤ eir ∧ eir + ti ≤ tr) ∨
    (tr < ti ∧ x = tr ∧ eir = 0 ∧ 1 ≤ eri ∧ eri + tr ≤ ti) := by
  omega

/-- the natural-number case distinction behind the table of Lemma 3.4 -/
lemma cert (tp tq tr x1 x2 x3 ypq ypr yqp yqr yrp yrq epr erp eqr erq : ℕ)
    (htp : tp ≤ 2) (htq : tq ≤ 2) (htr : tr ≤ 2)
    (e1 : tp = x1 + ypq) (e2 : tp = x2 + ypr) (e3 : tq = x1 + yqp) (e4 : tq = x3 + yqr)
    (e5 : tr = x2 + yrp) (e6 : tr = x3 + yrq)
    (i1 : epr = 0 ∨ erp = 0) (i2 : eqr = 0 ∨ erq = 0)
    (p1 : ypr = 0 ∨ 1 ≤ erp) (p2 : yrp = 0 ∨ 1 ≤ epr) (p3 : yqr = 0 ∨ 1 ≤ erq)
    (p4 : yrq = 0 ∨ 1 ≤ eqr)
    (u1 : epr ≠ 0 ∨ erp ≤ ypr) (u2 : erp ≠ 0 ∨ epr ≤ yrp) (u3 : eqr ≠ 0 ∨ erq ≤ yqr)
    (u4 : erq ≠ 0 ∨ eqr ≤ yrq) :
    tp + epr ≤ 2 ∧ tq + eqr ≤ 2 ∧
    (tr + erp + erq = 0 ∨
      tr + erp + erq + 2 ≤ 2 * (epr + erp + eqr + erq) + (x1 + x2 + x3) ∨
      (tr + erp + erq + 1 = 2 * (epr + erp + eqr + erq) + (x1 + x2 + x3) ∧
        ((tq + eqr = 0 ∧ 2 ≤ ypq) ∨ (tp + epr = 0 ∧ 2 ≤ yqp) ∨
          (tp + epr ≤ 1 ∧ tq + eqr ≤ 1 ∧ 1 ≤ ypq ∧ 1 ≤ yqp))) ∨
      (tp = 1 ∧ tq = 0 ∧ tr = 0) ∨ (tp = 0 ∧ tq = 1 ∧ tr = 0)) := by
  have hA := pairI tp tr x2 ypr yrp epr erp e2 e5 i1 p1 p2 u1 u2
  have hB := pairI tq tr x3 yqr yrq eqr erq e4 e6 i2 p3 p4 u3 u4
  clear i1 i2 p1 p2 p3 p4 u1 u2 u3 u4
  refine ⟨by omega, by omega, ?_⟩
  rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;>
    interval_cases tp <;> interval_cases tq <;> interval_cases tr <;> omega

set_option maxHeartbeats 1000000 in
/-- The numeric record: all small parameters of a graph with one active pair. -/
lemma record (a b epr erp eqr erq tp tq tr x1 x2 x3 ypq ypr yqp yqr yrp yrq : ℕ)
    (Cpq Cqp Cpr Crp Cqr Crq Φ : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (htp : tp ≤ 2) (htq : tq ≤ 2) (htr : tr ≤ 2)
    (e1 : tp = x1 + ypq) (e2 : tp = x2 + ypr) (e3 : tq = x1 + yqp) (e4 : tq = x3 + yqr)
    (e5 : tr = x2 + yrp) (e6 : tr = x3 + yrq)
    (i1 : epr = 0 ∨ erp = 0) (i2 : eqr = 0 ∨ erq = 0)
    (p1 : ypr = 0 ∨ 1 ≤ erp) (p2 : yrp = 0 ∨ 1 ≤ epr) (p3 : yqr = 0 ∨ 1 ≤ erq)
    (p4 : yrq = 0 ∨ 1 ≤ eqr)
    (u1 : epr ≠ 0 ∨ erp ≤ ypr) (u2 : erp ≠ 0 ∨ epr ≤ yrp) (u3 : eqr ≠ 0 ∨ erq ≤ yqr)
    (u4 : erq ≠ 0 ∨ eqr ≤ yrq)
    (cA : (a : ℚ) / (2 * ((b : ℚ) + 1)) + (yqp : ℚ) * (1 / 12 - Lc b) ≤ Cpq + (yqp : ℚ) / 12)
    (cB : (b : ℚ) / (2 * ((a : ℚ) + 1)) + (ypq : ℚ) * (1 / 12 - Lc a) ≤ Cqp + (ypq : ℚ) / 12)
    (c1 : (epr : ℚ) / 3 ≤ Cpr + (yrp : ℚ) / 12) (c2 : (erp : ℚ) / 3 ≤ Crp + (ypr : ℚ) / 12)
    (c3 : (eqr : ℚ) / 3 ≤ Cqr + (yrq : ℚ) / 12) (c4 : (erq : ℚ) / 3 ≤ Crq + (yqr : ℚ) / 12)
    (hΦ : Φ = 1 / (((tp + a + epr : ℕ) : ℚ) + 1) + 1 / (((tq + b + eqr : ℕ) : ℚ) + 1) +
      1 / (((tr + erp + erq : ℕ) : ℚ) + 1) + ((tp : ℚ) + tq + tr) / 6 +
      (Cpq + Cqp + Cpr + Crp + Cqr + Crq)) :
    2 ≤ Φ ∨ (tp = 1 ∧ tq = 0 ∧ tr = 0 ∧ epr = 0 ∧ erp = 1 ∧ eqr = 0 ∧ erq = 0 ∧ 2 ≤ b) ∨
      (tp = 0 ∧ tq = 1 ∧ tr = 0 ∧ epr = 0 ∧ erp = 0 ∧ eqr = 0 ∧ erq = 1 ∧ 2 ≤ a) := by
  obtain ⟨hu, hv, hc⟩ := cert tp tq tr x1 x2 x3 ypq ypr yqp yqr yrp yrq epr erp eqr erq htp htq htr
    e1 e2 e3 e4 e5 e6 i1 i2 p1 p2 p3 p4 u1 u2 u3 u4
  have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hP := P_eq a b (by linarith) (by linarith)
  -- the generic lower bound (2.5) with ports
  have E1q : (tp : ℚ) = x1 + ypq := by exact_mod_cast e1
  have E2q : (tp : ℚ) = x2 + ypr := by exact_mod_cast e2
  have E3q : (tq : ℚ) = x1 + yqp := by exact_mod_cast e3
  have E4q : (tq : ℚ) = x3 + yqr := by exact_mod_cast e4
  have E5q : (tr : ℚ) = x2 + yrp := by exact_mod_cast e5
  have E6q : (tr : ℚ) = x3 + yrq := by exact_mod_cast e6
  have hU : 1 / (((tp + a + epr : ℕ) : ℚ) + 1) = 1 / ((a : ℚ) + ((tp + epr : ℕ) : ℚ) + 1) := by
    push_cast; ring_nf
  have hV : 1 / (((tq + b + eqr : ℕ) : ℚ) + 1) = 1 / ((b : ℚ) + ((tq + eqr : ℕ) : ℚ) + 1) := by
    push_cast; ring_nf
  have gen : 1 / ((a : ℚ) + ((tp + epr : ℕ) : ℚ) + 1) + 1 / ((b : ℚ) + ((tq + eqr : ℕ) : ℚ) + 1) +
      P a b + (ypq : ℚ) * (1 / 12 - Lc a) + (yqp : ℚ) * (1 / 12 - Lc b) +
      (1 / (((tr + erp + erq : ℕ) : ℚ) + 1) + ((epr : ℚ) + erp + eqr + erq) / 3 +
        ((x1 : ℚ) + x2 + x3) / 6) ≤ Φ := by
    rw [hΦ, hU, hV, hP]; linarith
  have hpa := port_nonneg ypq a haq
  have hpb := port_nonneg yqp b hbq
  have huq : ((tp + epr : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hu
  have hvq : ((tq + eqr : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hv
  have k33 := K33' a b _ _ haq hbq (Nat.cast_nonneg _) huq (Nat.cast_nonneg _) hvq
  have line := inv_line (tr + erp + erq)
  have hR : (0 : ℚ) ≤ ((epr : ℚ) + erp + eqr + erq) / 3 := by positivity
  have hX : (0 : ℚ) ≤ ((x1 : ℚ) + x2 + x3) / 6 := by positivity
  rcases hc with h0 | h2 | ⟨h1, hs⟩ | hE1 | hE2
  · left
    have f : ((tr + erp + erq : ℕ) : ℚ) = 0 := by exact_mod_cast h0
    rw [f, zero_add, div_one] at gen
    linarith
  · left
    have : ((tr + erp + erq : ℕ) : ℚ) + 2 ≤ 2 * ((epr : ℚ) + erp + eqr + erq) + ((x1 : ℚ) + x2 + x3) := by
      exact_mod_cast h2
    linarith
  · left
    have h1q : ((tr + erp + erq : ℕ) : ℚ) + 1 = 2 * ((epr : ℚ) + erp + eqr + erq) + ((x1 : ℚ) + x2 + x3) := by
      exact_mod_cast h1
    have hW : (5 : ℚ) / 6 ≤ 1 / (((tr + erp + erq : ℕ) : ℚ) + 1) + ((epr : ℚ) + erp + eqr + erq) / 3 +
        ((x1 : ℚ) + x2 + x3) / 6 := by linarith
    rcases hs with ⟨hv0, hy⟩ | ⟨hu0, hy⟩ | ⟨hu1, hv1, hy1, hy2⟩
    · -- one part with two switches sharing a target in the third part
      have hv0' : ((tq + eqr : ℕ) : ℚ) = 0 := by exact_mod_cast hv0
      have hy' : (2 : ℚ) ≤ ypq := by exact_mod_cast hy
      have m1 : 1 / (a + 3 : ℚ) ≤ 1 / ((a : ℚ) + ((tp + epr : ℕ) : ℚ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have m2 : (2 : ℚ) * (1 / 12 - Lc a) ≤ (ypq : ℚ) * (1 / 12 - Lc a) :=
        mul_le_mul_of_nonneg_right hy' (by linarith [Lc_le a haq])
      have k := KS1 a b haq hbq
      rw [hv0', add_zero] at gen
      linarith
    · -- the mirror case
      have hu0' : ((tp + epr : ℕ) : ℚ) = 0 := by exact_mod_cast hu0
      have hy' : (2 : ℚ) ≤ yqp := by exact_mod_cast hy
      have m1 : 1 / (b + 3 : ℚ) ≤ 1 / ((b : ℚ) + ((tq + eqr : ℕ) : ℚ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have m2 : (2 : ℚ) * (1 / 12 - Lc b) ≤ (yqp : ℚ) * (1 / 12 - Lc b) :=
        mul_le_mul_of_nonneg_right hy' (by linarith [Lc_le b hbq])
      have k := KS1 b a hbq haq
      rw [P_symm b a] at k
      rw [hu0', add_zero] at gen
      linarith
    · -- switch counts (1,1,1), inequality (3.6)
      have hu1' : ((tp + epr : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hu1
      have hv1' : ((tq + eqr : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hv1
      have hy1' : (1 : ℚ) ≤ ypq := by exact_mod_cast hy1
      have hy2' : (1 : ℚ) ≤ yqp := by exact_mod_cast hy2
      have m1 : 1 / (a + 2 : ℚ) ≤ 1 / ((a : ℚ) + ((tp + epr : ℕ) : ℚ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have m1' : 1 / (b + 2 : ℚ) ≤ 1 / ((b : ℚ) + ((tq + eqr : ℕ) : ℚ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have m2 : (1 : ℚ) * (1 / 12 - Lc a) ≤ (ypq : ℚ) * (1 / 12 - Lc a) :=
        mul_le_mul_of_nonneg_right hy1' (by linarith [Lc_le a haq])
      have m2' : (1 : ℚ) * (1 / 12 - Lc b) ≤ (yqp : ℚ) * (1 / 12 - Lc b) :=
        mul_le_mul_of_nonneg_right hy2' (by linarith [Lc_le b hbq])
      have k := KS3 a b haq hbq
      linarith
  · obtain ⟨g1, g2, g3⟩ := hE1
    obtain ⟨g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ : epr = 0 ∧ erp = 1 ∧ eqr = 0 ∧ erq = 0 ∧
        x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ ypq = 1 ∧ yqp = 0 := by omega
    rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · left
      have hb1 : (b : ℚ) = 1 := by exact_mod_cast (show b = 1 by omega)
      have f1 : ((tp + epr : ℕ) : ℚ) = 1 := by rw [g1, g4]; norm_num
      have f2 : ((tq + eqr : ℕ) : ℚ) = 0 := by rw [g2, g6]; norm_num
      have f3 : ((tr + erp + erq : ℕ) : ℚ) = 1 := by rw [g3, g5, g7]; norm_num
      have f4 : ((epr : ℚ) + erp + eqr + erq) = 1 := by rw [g4, g5, g6, g7]; norm_num
      have f5 : ((x1 : ℚ) + x2 + x3) = 0 := by rw [g8, g9, g10]; norm_num
      have f6 : (ypq : ℚ) = 1 := by rw [g11]; norm_num
      have f7 : (yqp : ℚ) = 0 := by rw [g12]; norm_num
      rw [f1, f2, f3, f4, f5, f6, f7, hb1] at gen
      have k := E1b1 a haq
      have r1 : 1 / ((a : ℚ) + 1 + 1) = 1 / (a + 2) := by ring
      have r2 : (1 : ℚ) / (1 + 0 + 1) = 1 / 2 := by norm_num
      have r3 : (1 : ℚ) / (1 + 1) = 1 / 2 := by norm_num
      linarith
    · right; left; exact ⟨g1, g2, g3, g4, g5, g6, g7, hb2⟩
  · obtain ⟨g1, g2, g3⟩ := hE2
    obtain ⟨g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ : epr = 0 ∧ erp = 0 ∧ eqr = 0 ∧ erq = 1 ∧
        x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ ypq = 0 ∧ yqp = 1 := by omega
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · left
      have ha1 : (a : ℚ) = 1 := by exact_mod_cast (show a = 1 by omega)
      have f1 : ((tp + epr : ℕ) : ℚ) = 0 := by rw [g1, g4]; norm_num
      have f2 : ((tq + eqr : ℕ) : ℚ) = 1 := by rw [g2, g6]; norm_num
      have f3 : ((tr + erp + erq : ℕ) : ℚ) = 1 := by rw [g3, g5, g7]; norm_num
      have f4 : ((epr : ℚ) + erp + eqr + erq) = 1 := by rw [g4, g5, g6, g7]; norm_num
      have f5 : ((x1 : ℚ) + x2 + x3) = 0 := by rw [g8, g9, g10]; norm_num
      have f6 : (ypq : ℚ) = 0 := by rw [g11]; norm_num
      have f7 : (yqp : ℚ) = 1 := by rw [g12]; norm_num
      rw [f1, f2, f3, f4, f5, f6, f7, ha1] at gen
      have k := E1b1 b hbq
      rw [P_symm b 1] at k
      have r1 : 1 / ((b : ℚ) + 1 + 1) = 1 / (b + 2) := by ring
      have r2 : (1 : ℚ) / (1 + 0 + 1) = 1 / 2 := by norm_num
      have r3 : (1 : ℚ) / (1 + 1) = 1 / 2 := by norm_num
      linarith
    · right; right; exact ⟨g1, g2, g3, g4, g5, g6, g7, ha2⟩

/-! ## Graph part -/

variable {α : Type} [DecidableEq α]

lemma fin3_other : ∀ x y z j : Fin 3, x ≠ y → x ≠ z → y ≠ z → j ≠ x → j = y ∨ j = z := by
  decide

lemma fin3_cover : ∀ p q r x : Fin 3, p ≠ q → p ≠ r → q ≠ r → x = p ∨ x = q ∨ x = r := by
  decide

lemma sum_three {β : Type} [AddCommMonoid β] (p q r : Fin 3) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (f : Fin 3 → β) : ∑ i, f i = f p + f q + f r := by
  have hu : (univ : Finset (Fin 3)) = {p, q, r} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact fin3_cover p q r x hpq hpr hqr
  rw [hu, sum_insert (by simp [hpq, hpr]), sum_insert (by simp [hqr]), sum_singleton, add_assoc]

/-- switches of part `i` -/
noncomputable def Sw (K : TG α) (i : Fin 3) : Finset (Fin 3 × α) :=
  (K.part i).filter (fun v => K.IsSwitch v)

/-- number of neighbours of `v` in `X` -/
noncomputable def cnt (K : TG α) (v : Fin 3 × α) (X : Finset (Fin 3 × α)) : ℕ :=
  (X.filter (fun w => K.adj v w)).card

/-- switch-switch ports from part `i` to part `j` -/
noncomputable def Xc (K : TG α) (i j : Fin 3) : ℕ := ∑ s ∈ Sw K i, cnt K s (Sw K j)

/-- ports from the switches of part `i` into the class `j → i` -/
noncomputable def Yc (K : TG α) (i j : Fin 3) : ℕ := ∑ s ∈ Sw K i, cnt K s (K.cls j i)

/-- vertex contribution -/
noncomputable def cc (K : TG α) (v : Fin 3 × α) : ℚ := 1 / (2 * ((K.deg v : ℚ) + 1))

/-- contribution of the class `i → j` -/
noncomputable def Cs (K : TG α) (i j : Fin 3) : ℚ := ∑ v ∈ K.cls i j, cc K v

lemma swCount_eq (K : TG α) (i : Fin 3) : K.swCount i = (Sw K i).card := rfl

lemma mem_part {K : TG α} {i : Fin 3} {v : Fin 3 × α} : v ∈ K.part i ↔ v ∈ K.V ∧ v.1 = i := by
  simp [TG.part]

lemma mem_nbr {K : TG α} {v w : Fin 3 × α} : w ∈ K.nbr v ↔ w ∈ K.V ∧ K.adj v w := by
  simp [TG.nbr]

lemma mem_cls {K : TG α} {i j : Fin 3} {v : Fin 3 × α} :
    v ∈ K.cls i j ↔ v ∈ K.part i ∧ K.IsOrdTo v j := by
  simp [TG.cls]

lemma mem_Sw {K : TG α} {i : Fin 3} {v : Fin 3 × α} : v ∈ Sw K i ↔ v ∈ K.part i ∧ K.IsSwitch v := by
  simp [Sw]

lemma cc_nonneg (K : TG α) (v : Fin 3 × α) : 0 ≤ cc K v := by unfold cc; positivity

lemma Cs_nonneg (K : TG α) (i j : Fin 3) : 0 ≤ Cs K i j :=
  sum_nonneg (fun v _ => cc_nonneg K v)

section Struct
variable {K : TG α}

lemma exists_nbr (hdeg : ∀ v ∈ K.V, 0 < K.deg v) {v : Fin 3 × α} (hv : v ∈ K.V) :
    ∃ w ∈ K.V, K.adj v w := by
  have := hdeg v hv
  unfold TG.deg at this
  obtain ⟨w, hw⟩ := card_pos.1 this
  exact ⟨w, (mem_nbr.1 hw).1, (mem_nbr.1 hw).2⟩

lemma ord_of_nbr {v w : Fin 3 × α} (hv : v ∈ K.V) (hns : ¬ K.IsSwitch v) (hw : w ∈ K.V)
    (hvw : K.adj v w) : K.IsOrdTo v w.1 := by
  refine ⟨hv, ⟨w, hw, hvw⟩, fun w' hw' hvw' => ?_⟩
  by_contra h
  exact hns ⟨hv, w, hw, w', hw', hvw, hvw', fun e => h e.symm⟩

lemma sw_not_ord {v : Fin 3 × α} {j : Fin 3} (hs : K.IsSwitch v) : ¬ K.IsOrdTo v j := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, w1, hw1, w2, hw2, a1, a2, hne⟩ := hs
  exact hne ((h w1 hw1 a1).trans (h w2 hw2 a2).symm)

lemma ord_unique {v : Fin 3 × α} {j k : Fin 3} (h1 : K.IsOrdTo v j) (h2 : K.IsOrdTo v k) :
    j = k := by
  obtain ⟨-, ⟨w, hw, a⟩, h⟩ := h1
  exact (h w hw a).symm.trans (h2.2.2 w hw a)

lemma ord_ne (hG : K.Good) {v : Fin 3 × α} {j : Fin 3} (h : K.IsOrdTo v j) : v.1 ≠ j := by
  obtain ⟨-, ⟨w, hw, a⟩, h'⟩ := h
  rw [← h' w hw a]
  exact hG.ne_part v w a

/-- a switch has exactly one neighbour in each other part -/
lemma sw_nbr (hG : K.Good) {s : Fin 3 × α} (hs : K.IsSwitch s) (j : Fin 3) (hj : j ≠ s.1) :
    ∃ w ∈ K.V, K.adj s w ∧ w.1 = j ∧ ∀ w' ∈ K.V, K.adj s w' → w'.1 = j → w' = w := by
  obtain ⟨hsV, w1, hw1, w2, hw2, a1, a2, hne⟩ := hs
  have n1 := hG.ne_part s w1 a1
  have n2 := hG.ne_part s w2 a2
  obtain ⟨-, honly⟩ := hG.switch s hsV w1 hw1 w2 hw2 a1 a2 hne
  rcases fin3_other s.1 w1.1 w2.1 j n1 n2 hne hj with h | h
  · refine ⟨w1, hw1, a1, h.symm, fun w' hw' a' hj' => ?_⟩
    rcases honly w' hw' a' with e | e
    · exact e
    · subst e
      exact absurd (hj'.trans h).symm hne
  · refine ⟨w2, hw2, a2, h.symm, fun w' hw' a' hj' => ?_⟩
    rcases honly w' hw' a' with e | e
    · subst e
      exact absurd (hj'.trans h) hne
    · exact e

lemma deg_sw (hG : K.Good) {s : Fin 3 × α} (hs : K.IsSwitch s) : K.deg s = 2 := by
  obtain ⟨hsV, w1, hw1, w2, hw2, a1, a2, hne⟩ := hs
  obtain ⟨-, honly⟩ := hG.switch s hsV w1 hw1 w2 hw2 a1 a2 hne
  have : K.nbr s = {w1, w2} := by
    ext w
    simp only [mem_nbr, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, a⟩
      exact honly w hw a
    · rintro (rfl | rfl)
      · exact ⟨hw1, a1⟩
      · exact ⟨hw2, a2⟩
  unfold TG.deg
  rw [this, card_pair]
  intro e
  exact hne (congrArg Prod.fst e)

/-- each switch of part `i` has exactly one neighbour in part `j`: a switch or a vertex of `j → i` -/
lemma cnt_one (hG : K.Good) {i j : Fin 3} (hij : i ≠ j) {s : Fin 3 × α} (hs : s ∈ Sw K i) :
    cnt K s (Sw K j) + cnt K s (K.cls j i) = 1 := by
  obtain ⟨hsp, hsw⟩ := mem_Sw.1 hs
  obtain ⟨hsV, hsi⟩ := mem_part.1 hsp
  obtain ⟨w, hw, a, hwj, huniq⟩ := sw_nbr hG hsw j (by rw [hsi]; exact hij.symm)
  have key : ∀ X : Finset (Fin 3 × α), X ⊆ K.part j → cnt K s X = if w ∈ X then 1 else 0 := by
    intro X hX
    unfold cnt
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨w, ?_⟩
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hx, ax⟩
        have := mem_part.1 (hX hx)
        exact huniq x this.1 ax this.2
      · rintro rfl
        exact ⟨h, a⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx ax
      have := mem_part.1 (hX hx)
      have := huniq x this.1 ax this.2
      subst this
      exact h hx
  rw [key _ (fun x hx => (mem_Sw.1 hx).1), key _ (fun x hx => (mem_cls.1 hx).1)]
  have hwpart : w ∈ K.part j := mem_part.2 ⟨hw, hwj⟩
  by_cases hsw' : K.IsSwitch w
  · have h1 : w ∈ Sw K j := mem_Sw.2 ⟨hwpart, hsw'⟩
    have h2 : w ∉ K.cls j i := fun h => sw_not_ord hsw' (mem_cls.1 h).2
    simp [h1, h2]
  · have hord : K.IsOrdTo w i := by
      have := ord_of_nbr hw hsw' hsV (hG.symm _ _ a)
      rwa [hsi] at this
    have h1 : w ∉ Sw K j := fun h => hsw' (mem_Sw.1 h).2
    have h2 : w ∈ K.cls j i := mem_cls.2 ⟨hwpart, hord⟩
    simp [h1, h2]

/-- double counting along the symmetric adjacency -/
lemma dc (hsymm : ∀ v w, K.adj v w → K.adj w v) (A B : Finset (Fin 3 × α)) :
    ∑ s ∈ A, cnt K s B = ∑ v ∈ B, cnt K v A := by
  unfold cnt
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun s _ => ?_))
  by_cases h : K.adj s v
  · rw [if_pos h, if_pos (hsymm _ _ h)]
  · rw [if_neg h, if_neg (fun h' => h (hsymm _ _ h'))]

lemma part_eq (hG : K.Good) (hdeg : ∀ v ∈ K.V, 0 < K.deg v) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : K.part i = Sw K i ∪ K.cls i j ∪ K.cls i k := by
  ext v
  simp only [mem_union, mem_Sw, mem_cls]
  constructor
  · intro hv
    by_cases hs : K.IsSwitch v
    · exact Or.inl (Or.inl ⟨hv, hs⟩)
    obtain ⟨hvV, hvi⟩ := mem_part.1 hv
    obtain ⟨w, hw, a⟩ := exists_nbr hdeg hvV
    have ho := ord_of_nbr hvV hs hw a
    have hne := ord_ne hG ho
    rcases fin3_other i j k w.1 hij hik hjk (by rw [← hvi]; exact hne.symm) with h | h
    · exact Or.inl (Or.inr ⟨hv, h ▸ ho⟩)
    · exact Or.inr ⟨hv, h ▸ ho⟩
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h

lemma disj1 {i j : Fin 3} : Disjoint (Sw K i) (K.cls i j) :=
  disjoint_left.2 fun _ h1 h2 => sw_not_ord (mem_Sw.1 h1).2 (mem_cls.1 h2).2

lemma disj2 {i j k : Fin 3} (hjk : j ≠ k) : Disjoint (K.cls i j) (K.cls i k) :=
  disjoint_left.2 fun _ h1 h2 => hjk (ord_unique (mem_cls.1 h1).2 (mem_cls.1 h2).2)

lemma disj3 {i j k : Fin 3} (hjk : j ≠ k) : Disjoint (Sw K i ∪ K.cls i j) (K.cls i k) :=
  disjoint_union_left.2 ⟨disj1, disj2 hjk⟩

lemma card_part (hG : K.Good) (hdeg : ∀ v ∈ K.V, 0 < K.deg v) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (K.part i).card = (Sw K i).card + (K.cls i j).card + (K.cls i k).card := by
  rw [part_eq hG hdeg hij hik hjk, card_union_of_disjoint (disj3 hjk),
    card_union_of_disjoint disj1]

lemma sum_part (hG : K.Good) (hdeg : ∀ v ∈ K.V, 0 < K.deg v) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 × α → ℚ) :
    ∑ v ∈ K.part i, f v = ∑ v ∈ Sw K i, f v + ∑ v ∈ K.cls i j, f v + ∑ v ∈ K.cls i k, f v := by
  rw [part_eq hG hdeg hij hik hjk, sum_union (disj3 hjk), sum_union disj1]

lemma sum_V (f : Fin 3 × α → ℚ) : ∑ v ∈ K.V, f v = ∑ i, ∑ v ∈ K.part i, f v := by
  unfold TG.part
  exact (Finset.sum_fiberwise K.V Prod.fst f).symm

lemma Phi_eq : K.Φ = ∑ i, 1 / (((K.part i).card : ℚ) + 1) + ∑ v ∈ K.V, cc K v := by
  unfold TG.Φ cc
  congr 1
  rw [mul_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [one_div_mul_one_div]

lemma sum_Sw (hG : K.Good) (i : Fin 3) : ∑ v ∈ Sw K i, cc K v = ((Sw K i).card : ℚ) / 6 := by
  rw [sum_congr rfl (fun v hv => show cc K v = 1 / 6 by
    unfold cc; rw [deg_sw hG (mem_Sw.1 hv).2]; norm_num)]
  rw [sum_const, nsmul_eq_mul]
  ring

lemma card_Sw_eq (hG : K.Good) {i j : Fin 3} (hij : i ≠ j) :
    (Sw K i).card = Xc K i j + Yc K i j := by
  unfold Xc Yc
  rw [← sum_add_distrib, card_eq_sum_ones]
  exact sum_congr rfl (fun s hs => (cnt_one hG hij hs).symm)

lemma Yc_eq (hG : K.Good) (i j : Fin 3) :
    Yc K i j = ∑ v ∈ K.cls j i, cnt K v (Sw K i) := dc hG.symm _ _

lemma Xc_symm (hG : K.Good) (i j : Fin 3) : Xc K i j = Xc K j i := dc hG.symm _ _

/-- neighbours of a vertex of `j → i` lie in `i → j` or are switches of part `i` -/
lemma deg_le (hG : K.Good) {i j : Fin 3} {v : Fin 3 × α} (hv : v ∈ K.cls j i) :
    K.deg v ≤ (K.cls i j).card + cnt K v (Sw K i) := by
  obtain ⟨hvp, hvo⟩ := mem_cls.1 hv
  have hsub : K.nbr v ⊆ K.cls i j ∪ (Sw K i).filter (fun w => K.adj v w) := by
    intro w hw
    obtain ⟨hwV, a⟩ := mem_nbr.1 hw
    have hwi : w.1 = i := hvo.2.2 w hwV a
    have hwp : w ∈ K.part i := mem_part.2 ⟨hwV, hwi⟩
    by_cases hs : K.IsSwitch w
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Sw.2 ⟨hwp, hs⟩, a⟩)
    · have ho := ord_of_nbr hwV hs (mem_part.1 hvp).1 (hG.symm _ _ a)
      rw [(mem_part.1 hvp).2] at ho
      exact mem_union_left _ (mem_cls.2 ⟨hwp, ho⟩)
  unfold TG.deg cnt
  exact (card_le_card hsub).trans (card_union_le _ _)

end Struct

/-! ### Per-vertex estimates -/

lemma act_vertex (d A s : ℕ) (h : d ≤ A + s) :
    1 / (2 * ((A : ℚ) + 1)) + (s : ℚ) * (1 / 12 - Lc A) ≤ 1 / (2 * ((d : ℚ) + 1)) + (s : ℚ) / 12 := by
  have h1 : 1 / (2 * ((A : ℚ) + s + 1)) ≤ 1 / (2 * ((d : ℚ) + 1)) :=
    one_div_le_one_div_of_le (by positivity)
      (by have : (d : ℚ) ≤ A + s := by exact_mod_cast h
          linarith)
  have hss : 0 ≤ (s : ℚ) * ((s : ℚ) - 1) := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · simp [h0]
    · have : (1 : ℚ) ≤ s := by exact_mod_cast h0
      nlinarith
  have key : 1 / (2 * ((A : ℚ) + s + 1)) - (1 / (2 * ((A : ℚ) + 1)) - (s : ℚ) * Lc A) =
      (s : ℚ) * ((s : ℚ) - 1) / (2 * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + s + 1)) := by
    unfold Lc; field_simp; ring
  have : 0 ≤ (s : ℚ) * ((s : ℚ) - 1) / (2 * ((A : ℚ) + 1) * ((A : ℚ) + 2) * ((A : ℚ) + s + 1)) :=
    div_nonneg hss (by positivity)
  have e : (s : ℚ) * (1 / 12 - Lc A) = (s : ℚ) / 12 - (s : ℚ) * Lc A := by ring
  rw [e]
  linarith

lemma inact_vertex (d s : ℕ) (h1 : 1 ≤ d) (h : d ≤ s) :
    (1 : ℚ) / 3 ≤ 1 / (2 * ((d : ℚ) + 1)) + (s : ℚ) / 12 := by
  have h2 : 1 / (2 * ((s : ℚ) + 1)) ≤ 1 / (2 * ((d : ℚ) + 1)) :=
    one_div_le_one_div_of_le (by positivity)
      (by have : (d : ℚ) ≤ s := by exact_mod_cast h
          linarith)
  have hss : 0 ≤ ((s : ℚ) - 1) * ((s : ℚ) - 2) := by
    rcases Nat.lt_or_ge s 2 with h0 | h0
    · have : s = 1 := by omega
      subst this
      norm_num
    · have : (2 : ℚ) ≤ s := by exact_mod_cast h0
      nlinarith
  have key : 1 / (2 * ((s : ℚ) + 1)) + (s : ℚ) / 12 - 1 / 3 =
      ((s : ℚ) - 1) * ((s : ℚ) - 2) / (12 * ((s : ℚ) + 1)) := by
    field_simp; ring
  have : 0 ≤ ((s : ℚ) - 1) * ((s : ℚ) - 2) / (12 * ((s : ℚ) + 1)) := div_nonneg hss (by positivity)
  linarith

/-! ### Class estimates and port facts -/

section Classes
variable {K : TG α}

lemma act_class (hG : K.Good) {i j : Fin 3} :
    ((K.cls j i).card : ℚ) * (1 / (2 * (((K.cls i j).card : ℚ) + 1))) +
      (Yc K i j : ℚ) * (1 / 12 - Lc ((K.cls i j).card : ℚ)) ≤ Cs K j i + (Yc K i j : ℚ) / 12 := by
  have hv : ∀ v ∈ K.cls j i, 1 / (2 * (((K.cls i j).card : ℚ) + 1)) +
      (cnt K v (Sw K i) : ℚ) * (1 / 12 - Lc ((K.cls i j).card : ℚ)) ≤
      cc K v + (cnt K v (Sw K i) : ℚ) / 12 :=
    fun v hv => act_vertex _ _ _ (deg_le hG hv)
  have := sum_le_sum hv
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← sum_div] at this
  rw [Yc_eq hG, Nat.cast_sum]
  unfold Cs
  linarith

lemma inact_class (hG : K.Good) (hdeg : ∀ v ∈ K.V, 0 < K.deg v) {i j : Fin 3}
    (hemp : K.cls i j = ∅) : ((K.cls j i).card : ℚ) * (1 / 3) ≤ Cs K j i + (Yc K i j : ℚ) / 12 := by
  have hv : ∀ v ∈ K.cls j i, (1 : ℚ) / 3 ≤ cc K v + (cnt K v (Sw K i) : ℚ) / 12 := by
    intro v hv
    have h1 := deg_le hG hv
    rw [hemp, card_empty, zero_add] at h1
    have h0 := hdeg v (mem_part.1 (mem_cls.1 hv).1).1
    exact inact_vertex _ _ (by omega) h1
  have := sum_le_sum hv
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_div] at this
  rw [Yc_eq hG, Nat.cast_sum]
  unfold Cs
  linarith

lemma inact_both (hG : K.Good) (hdeg : ∀ v ∈ K.V, 0 < K.deg v) {i j : Fin 3}
    (h : K.cls i j = ∅ ∨ K.cls j i = ∅) :
    ((K.cls j i).card : ℚ) / 3 ≤ Cs K j i + (Yc K i j : ℚ) / 12 := by
  rcases h with h | h
  · have := inact_class hG hdeg h
    linarith
  · have h1 := Cs_nonneg K j i
    have h2 : (0 : ℚ) ≤ Yc K i j := Nat.cast_nonneg _
    rw [h, card_empty]
    push_cast
    linarith

lemma Y_pos (hG : K.Good) (i j : Fin 3) : Yc K i j = 0 ∨ 1 ≤ (K.cls j i).card := by
  rcases Nat.eq_zero_or_pos (K.cls j i).card with h | h
  · left
    rw [Yc_eq hG, card_eq_zero.1 h, sum_empty]
  · right
    exact h

lemma Y_upper (hG : K.Good) (hdeg : ∀ v ∈ K.V, 0 < K.deg v) (i j : Fin 3) :
    (K.cls i j).card ≠ 0 ∨ (K.cls j i).card ≤ Yc K i j := by
  by_cases h : (K.cls i j).card = 0
  · right
    have hemp := card_eq_zero.1 h
    rw [Yc_eq hG, card_eq_sum_ones]
    apply sum_le_sum
    intro v hv
    have h1 := deg_le hG hv
    rw [hemp, card_empty, zero_add] at h1
    have h0 := hdeg v (mem_part.1 (mem_cls.1 hv).1).1
    omega
  · left
    exact h

lemma not_active {i j : Fin 3} (h : ¬ K.Active i j) : K.cls i j = ∅ ∨ K.cls j i = ∅ := by
  unfold TG.Active at h
  rw [not_and_or] at h
  rcases h with h | h
  · exact Or.inl (not_nonempty_iff_eq_empty.1 h)
  · exact Or.inr (not_nonempty_iff_eq_empty.1 h)

lemma not_active_card {i j : Fin 3} (h : ¬ K.Active i j) :
    (K.cls i j).card = 0 ∨ (K.cls j i).card = 0 := by
  rcases not_active h with h | h
  · left; rw [h, card_empty]
  · right; rw [h, card_empty]

lemma active_symm {i j : Fin 3} : K.Active i j ↔ K.Active j i := And.comm

lemma Phi_decomp (hG : K.Good) (hdeg : ∀ v ∈ K.V, 0 < K.deg v) {p q r : Fin 3} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    K.Φ = 1 / ((((Sw K p).card + (K.cls p q).card + (K.cls p r).card : ℕ) : ℚ) + 1) +
      1 / ((((Sw K q).card + (K.cls q p).card + (K.cls q r).card : ℕ) : ℚ) + 1) +
      1 / ((((Sw K r).card + (K.cls r p).card + (K.cls r q).card : ℕ) : ℚ) + 1) +
      (((Sw K p).card : ℚ) + (Sw K q).card + (Sw K r).card) / 6 +
      (Cs K p q + Cs K q p + Cs K p r + Cs K r p + Cs K q r + Cs K r q) := by
  rw [Phi_eq, sum_V, sum_three p q r hpq hpr hqr, sum_three p q r hpq hpr hqr,
    card_part hG hdeg hpq hpr hqr, card_part hG hdeg hpq.symm hqr hpr,
    card_part hG hdeg hpr.symm hqr.symm hpq,
    sum_part hG hdeg hpq hpr hqr, sum_part hG hdeg hpq.symm hqr hpr,
    sum_part hG hdeg hpr.symm hqr.symm hpq, sum_Sw hG, sum_Sw hG, sum_Sw hG]
  unfold Cs
  ring

/-- the class `j → i` with one designated vertex `w` and no switch neighbours elsewhere -/
lemma refined (hG : K.Good) {i j : Fin 3} {w : Fin 3 × α} (hw : w ∈ K.cls j i)
    (hother : ∀ v ∈ K.cls j i, v ≠ w → cnt K v (Sw K i) = 0) :
    cc K w + (((K.cls j i).card : ℚ) - 1) * (1 / (2 * (((K.cls i j).card : ℚ) + 1))) ≤
      Cs K j i := by
  unfold Cs
  rw [← sum_erase_add _ _ hw]
  have hv : ∀ v ∈ (K.cls j i).erase w, 1 / (2 * (((K.cls i j).card : ℚ) + 1)) ≤ cc K v := by
    intro v hv
    obtain ⟨hne, hv'⟩ := mem_erase.1 hv
    have hd := deg_le hG hv'
    rw [hother v hv' hne, add_zero] at hd
    unfold cc
    exact one_div_le_one_div_of_le (by positivity)
      (by have : (K.deg v : ℚ) ≤ (K.cls i j).card := by exact_mod_cast hd
          linarith)
  have := sum_le_sum hv
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hw] at this
  have hc : (((K.cls j i).card - 1 : ℕ) : ℚ) = ((K.cls j i).card : ℚ) - 1 := by
    rw [Nat.cast_sub (card_pos.2 ⟨w, hw⟩)]
    simp
  rw [hc] at this
  linarith

end Classes

/-! ## The case analysis -/

section Main
variable {K : TG α}

/-- one active pair {p,q}, third part r: Φ ≥ 2 unless the configuration is deficient -/
lemma core_roles (hK : CoreHyp K) {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hact : K.Active p q) (hpr' : ¬ K.Active p r) (hqr' : ¬ K.Active q r) :
    2 ≤ K.Φ ∨
      ((Sw K p).card = 1 ∧ (Sw K q).card = 0 ∧ (Sw K r).card = 0 ∧ (K.cls p r).card = 0 ∧
        (K.cls r p).card = 1 ∧ (K.cls q r).card = 0 ∧ (K.cls r q).card = 0 ∧
        2 ≤ (K.cls q p).card) ∨
      ((Sw K p).card = 0 ∧ (Sw K q).card = 1 ∧ (Sw K r).card = 0 ∧ (K.cls p r).card = 0 ∧
        (K.cls r p).card = 0 ∧ (K.cls q r).card = 0 ∧ (K.cls r q).card = 1 ∧
        2 ≤ (K.cls p q).card) := by
  obtain ⟨hG, hdeg, hsw⟩ := hK
  have ha : 1 ≤ (K.cls p q).card := card_pos.2 hact.1
  have hb : 1 ≤ (K.cls q p).card := card_pos.2 hact.2
  have cA := act_class hG (i := q) (j := p)
  rw [mul_one_div] at cA
  have cB := act_class hG (i := p) (j := q)
  rw [mul_one_div] at cB
  exact record (K.cls p q).card (K.cls q p).card (K.cls p r).card (K.cls r p).card
    (K.cls q r).card (K.cls r q).card (Sw K p).card (Sw K q).card (Sw K r).card
    (Xc K p q) (Xc K p r) (Xc K q r) (Yc K p q) (Yc K p r) (Yc K q p) (Yc K q r) (Yc K r p)
    (Yc K r q) (Cs K p q) (Cs K q p) (Cs K p r) (Cs K r p) (Cs K q r) (Cs K r q) K.Φ ha hb
    (hsw p) (hsw q) (hsw r)
    (card_Sw_eq hG hpq) (card_Sw_eq hG hpr)
    (by rw [card_Sw_eq hG hpq.symm, Xc_symm hG q p]) (card_Sw_eq hG hqr)
    (by rw [card_Sw_eq hG hpr.symm, Xc_symm hG r p])
    (by rw [card_Sw_eq hG hqr.symm, Xc_symm hG r q])
    (not_active_card hpr') (not_active_card hqr')
    (Y_pos hG p r) (Y_pos hG r p) (Y_pos hG q r) (Y_pos hG r q)
    (Y_upper hG hdeg p r) (Y_upper hG hdeg r p) (Y_upper hG hdeg q r) (Y_upper hG hdeg r q)
    cA cB
    (inact_both hG hdeg (i := r) (j := p) (not_active hpr').symm)
    (inact_both hG hdeg (i := p) (j := r) (not_active hpr'))
    (inact_both hG hdeg (i := r) (j := q) (not_active hqr').symm)
    (inact_both hG hdeg (i := q) (j := r) (not_active hqr'))
    (Phi_decomp hG hdeg hpq hpr hqr)

/-- the deficient configuration: one switch (in part i), Zhang's bound (3.5) and the structure -/
lemma defic (hK : CoreHyp K) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : (Sw K i).card = 1) (h2 : (Sw K j).card = 0) (h3 : (Sw K k).card = 0)
    (h4 : (K.cls i k).card = 0) (h5 : (K.cls k i).card = 1) (h6 : (K.cls j k).card = 0)
    (h7 : (K.cls k j).card = 0) (h8 : 2 ≤ (K.cls j i).card) (h9 : 1 ≤ (K.cls i j).card) :
    23 / 12 < K.Φ ∧ K.DefStruct := by
  obtain ⟨hG, hdeg, -⟩ := hK
  obtain ⟨s, hs⟩ := card_eq_one.1 h1
  have hsS : s ∈ Sw K i := by rw [hs]; exact mem_singleton_self s
  obtain ⟨hsp, hssw⟩ := mem_Sw.1 hsS
  obtain ⟨hsV, hsi⟩ := mem_part.1 hsp
  obtain ⟨w, hw, aw, hwj, uw⟩ := sw_nbr hG hssw j (by rw [hsi]; exact hij.symm)
  obtain ⟨w', hw', aw', hwk, -⟩ := sw_nbr hG hssw k (by rw [hsi]; exact hik.symm)
  have hlab : w.2 = w'.2 :=
    (hG.switch s hsV w hw w' hw' aw aw' (by rw [hwj, hwk]; exact hjk)).1
  have hSwj : Sw K j = ∅ := card_eq_zero.1 h2
  have hSwk : Sw K k = ∅ := card_eq_zero.1 h3
  have hwcls : w ∈ K.cls j i := by
    have hwp : w ∈ K.part j := mem_part.2 ⟨hw, hwj⟩
    have hns : ¬ K.IsSwitch w := by
      intro h
      have : w ∈ Sw K j := mem_Sw.2 ⟨hwp, h⟩
      rw [hSwj] at this
      simp at this
    have := ord_of_nbr hw hns hsV (hG.symm _ _ aw)
    rw [hsi] at this
    exact mem_cls.2 ⟨hwp, this⟩
  have hother : ∀ v ∈ K.cls j i, v ≠ w → cnt K v (Sw K i) = 0 := by
    intro v hv hne
    unfold cnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro s' hs' a'
    rw [hs, mem_singleton] at hs'
    subst hs'
    obtain ⟨hvp, -⟩ := mem_cls.1 hv
    obtain ⟨hvV, hvj⟩ := mem_part.1 hvp
    exact hne (uw v hvV (hG.symm _ _ a') hvj)
  -- the numerical estimate (3.5)
  have hΦ := Phi_decomp hG hdeg hij hik hjk
  have q1 : (((Sw K i).card + (K.cls i j).card + (K.cls i k).card : ℕ) : ℚ) + 1 =
      ((K.cls i j).card : ℚ) + 2 := by
    rw [h1, h4]; push_cast; ring
  have q2 : (((Sw K j).card + (K.cls j i).card + (K.cls j k).card : ℕ) : ℚ) + 1 =
      ((K.cls j i).card : ℚ) + 1 := by
    rw [h2, h6]; push_cast; ring
  have q3 : (((Sw K k).card + (K.cls k i).card + (K.cls k j).card : ℕ) : ℚ) + 1 = 2 := by
    rw [h3, h5, h7]; norm_num
  have q4 : (((Sw K i).card : ℚ) + (Sw K j).card + (Sw K k).card) = 1 := by
    rw [h1, h2, h3]; norm_num
  rw [q1, q2, q3, q4] at hΦ
  have hYji : Yc K j i = 0 := by unfold Yc; rw [hSwj, sum_empty]
  have hA := act_class hG (i := j) (j := i)
  rw [hYji] at hA
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero] at hA
  have hI := inact_both hG hdeg (i := i) (j := k) (Or.inl (card_eq_zero.1 h4))
  have q5 : ((K.cls k i).card : ℚ) = 1 := by rw [h5]; norm_num
  rw [q5] at hI
  have hYik : Yc K i k ≤ 1 := by have := card_Sw_eq hG hik (K := K); omega
  have hYikq : (Yc K i k : ℚ) ≤ 1 := by exact_mod_cast hYik
  have hR := refined hG hwcls hother
  have c1 := Cs_nonneg K i k
  have c2 := Cs_nonneg K j k
  have c3 := Cs_nonneg K k j
  have ha1 : (1 : ℚ) ≤ (K.cls i j).card := by exact_mod_cast h9
  have hb1 : (1 : ℚ) ≤ (K.cls j i).card := by
    have : 1 ≤ (K.cls j i).card := by omega
    exact_mod_cast this
  have key := E1ref ((K.cls i j).card : ℚ) ((K.cls j i).card : ℚ) ha1 hb1
  have e1 : 1 / (((K.cls j i).card : ℚ) + 1) +
      ((K.cls i j).card : ℚ) * (1 / (2 * (((K.cls j i).card : ℚ) + 1))) =
      (((K.cls i j).card : ℚ) + 2) / (2 * (((K.cls j i).card : ℚ) + 1)) := by
    field_simp; ring
  have e2 : (((K.cls j i).card : ℚ) - 1) * (1 / (2 * (((K.cls i j).card : ℚ) + 1))) =
      (((K.cls j i).card : ℚ) - 1) / (2 * (((K.cls i j).card : ℚ) + 1)) := by ring
  have hcc := cc_nonneg K w
  have hbound : 23 / 12 + cc K w < K.Φ := by rw [hΦ]; linarith
  refine ⟨by linarith, ?_⟩
  -- the structure
  have es : ((i, s.2) : Fin 3 × α) = s := Prod.ext hsi.symm rfl
  have ew : ((j, w.2) : Fin 3 × α) = w := Prod.ext hwj.symm rfl
  have ew' : ((k, w.2) : Fin 3 × α) = w' := Prod.ext hwk.symm hlab
  unfold TG.DefStruct
  refine ⟨i, j, k, s.2, w.2, hij, hik, hjk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [es]; exact hsV
  · rw [ew]; exact hw
  · rw [ew']; exact hw'
  · rw [es, ew]; exact aw
  · rw [es, ew']; exact aw'
  · rw [ew']
    have hc : (K.part k).card = 1 := by
      rw [card_part hG hdeg hik.symm hjk.symm hij, h3, h5, h7]
    obtain ⟨z, hz⟩ := card_eq_one.1 hc
    have hmem : w' ∈ K.part k := mem_part.2 ⟨hw', hwk⟩
    rw [hz, mem_singleton] at hmem
    rw [hz, hmem]
  · rw [card_part hG hdeg hij.symm hjk hik, h2, h6]
    omega
  · intro s' hs'
    rw [es]
    have hs'V := hs'.1
    rcases fin3_cover i j k s'.1 hij hik hjk with h | h | h
    · have : s' ∈ Sw K i := mem_Sw.2 ⟨mem_part.2 ⟨hs'V, h⟩, hs'⟩
      rw [hs, mem_singleton] at this
      exact this
    · have : s' ∈ Sw K j := mem_Sw.2 ⟨mem_part.2 ⟨hs'V, h⟩, hs'⟩
      rw [hSwj] at this
      simp at this
    · have : s' ∈ Sw K k := mem_Sw.2 ⟨mem_part.2 ⟨hs'V, h⟩, hs'⟩
      rw [hSwk] at this
      simp at this
  · rw [ew]
    unfold cc at hbound
    linarith

lemma solve_roles (hK : CoreHyp K) {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hact : K.Active p q) (hpr' : ¬ K.Active p r) (hqr' : ¬ K.Active q r) :
    23 / 12 < K.Φ ∧ (K.Φ < 2 → K.DefStruct) := by
  have ha : 1 ≤ (K.cls p q).card := card_pos.2 hact.1
  have hb : 1 ≤ (K.cls q p).card := card_pos.2 hact.2
  rcases core_roles hK hpq hpr hqr hact hpr' hqr' with h | ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ |
      ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩
  · exact ⟨by linarith, fun h' => absurd h' (not_lt.2 h)⟩
  · have := defic hK hpq hpr hqr g1 g2 g3 g4 g5 g6 g7 g8 ha
    exact ⟨this.1, fun _ => this.2⟩
  · have := defic hK hpq.symm hqr hpr g2 g1 g3 g6 g7 g4 g5 g8 hb
    exact ⟨this.1, fun _ => this.2⟩

end Main

lemma numActive_cases (K : TG α) (h : K.numActive = 1) :
    (K.Active 0 1 ∧ ¬ K.Active 0 2 ∧ ¬ K.Active 1 2) ∨
      (¬ K.Active 0 1 ∧ K.Active 0 2 ∧ ¬ K.Active 1 2) ∨
      (¬ K.Active 0 1 ∧ ¬ K.Active 0 2 ∧ K.Active 1 2) := by
  unfold TG.numActive at h
  by_cases h01 : K.Active 0 1 <;> by_cases h02 : K.Active 0 2 <;> by_cases h12 : K.Active 1 2 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h01, h02, h12] at h ⊢

/-- Zhang's Lemma 3.4. -/
theorem main : L22 → Core1 := by
  intro _ α _ K hK h1
  rcases numActive_cases K h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact solve_roles hK (p := 0) (q := 1) (r := 2) (by decide) (by decide) (by decide) a b c
  · exact solve_roles hK (p := 0) (q := 2) (r := 1) (by decide) (by decide) (by decide) b a
      (fun h => c (active_symm.1 h))
  · exact solve_roles hK (p := 1) (q := 2) (r := 0) (by decide) (by decide) (by decide) c
      (fun h => a (active_symm.1 h)) (fun h => b (active_symm.1 h))

end E643Z.C1



/-! # Block C2: Lemma 3.2 (at least two active pairs)

Proof outline (simpler than the paper; Lemma 2.5 is not needed):
* the 1/6 of each switch is redistributed as 1/12 to each of its two neighbours
  (`vertex_sum`), so the vertex part of Φ is Σ_v val v;
* an ordinary vertex of the class i → j has degree at most a_ji + σ(v) (σ = number of switch
  neighbours), so val v ≥ fv a_ji (`fv_bound`), fv 0 = 1/3, fv n = 1/(2(n+1));
* `graph_bound`: Φ ≥ Σ_l 1/(t_l + a_lm + a_ln + 1) + Σ a_lm fv(a_ml) + Σ_s σ(s)/12;
* two active pairs: record constraints (matching of switch-switch edges between the outer
  parts, an unmatched outer switch forces an inactive class) and the numeric lemma `NumTwo`;
* three active pairs: `NumThree` ((2.4), concavity, Cauchy).
-/

namespace E643Z.C2

/-! ## Numerics -/

/-- outer part + pair value: P(a,c) + 1/(c+k+1). -/
noncomputable def W (a c k : ℚ) : ℚ := a / (2 * (c + 1)) + c / (2 * (a + 1)) + 1 / (c + k + 1)

lemma int_hint (a c : ℕ) : (0 : ℚ) ≤ ((a : ℚ) - c) * ((a : ℚ) - c + 1) := by
  rcases le_or_gt c a with h | h
  · have : (c : ℚ) ≤ a := by exact_mod_cast h
    nlinarith
  · have : (a : ℚ) + 1 ≤ c := by exact_mod_cast h
    nlinarith

lemma W0 (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) : 1 ≤ W a c 0 := by
  have h := int_hint a c
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  unfold W
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
    le_div_iff₀ (by positivity)]
  nlinarith

lemma W_eq (a c k : ℚ) : W a c k = W a c 0 - (1 / (c + 1) - 1 / (c + k + 1)) := by
  unfold W; ring_nf

lemma W_low (a c : ℕ) (k : ℚ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hk : 0 ≤ k) :
    1 - k / (2 * (k + 2)) ≤ W a c k := by
  have h0 := W0 a c ha hc
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  rw [W_eq]
  have : 1 / ((c : ℚ) + 1) - 1 / (c + k + 1) ≤ k / (2 * (k + 2)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hc'), mul_nonneg (mul_nonneg hk hk) (sub_nonneg.mpr hc'),
      mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hc')) (sub_nonneg.mpr hc')]
  linarith

lemma W_mono (a c k k' : ℚ) (hc : 0 ≤ c) (hk : 0 ≤ k) (hkk : k ≤ k') : W a c k' ≤ W a c k := by
  unfold W
  have : 1 / (c + k' + 1) ≤ 1 / (c + k + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma A1 (a c : ℕ) (ha : 1 ≤ a) (hc : 2 ≤ c) : 11 / 12 ≤ W a c 1 := by
  have h0 := W0 a c ha (by omega)
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  rw [W_eq]
  have : 1 / ((c : ℚ) + 1) - 1 / (c + 1 + 1) ≤ 1 / 12 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma B1 (a c : ℕ) (ha : 1 ≤ a) (hc : 2 ≤ c) : 13 / 15 ≤ W a c 2 := by
  have h0 := W0 a c ha (by omega)
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  rw [W_eq]
  have : 1 / ((c : ℚ) + 1) - 1 / (c + 2 + 1) ≤ 2 / 15 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma A2 (a : ℕ) (ha : 2 ≤ a) : 1 ≤ W a 1 1 := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  unfold W
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
    le_div_iff₀ (by positivity)]
  nlinarith

lemma B2 (a : ℕ) (ha : 2 ≤ a) : 11 / 12 ≤ W a 1 2 := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  unfold W
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma W111 : W 1 1 1 = 5 / 6 := by unfold W; norm_num
lemma W112 : W 1 1 2 = 3 / 4 := by unfold W; norm_num

/-- M1: 1/(b+4) + W(b,e,1) ≥ 1. -/
lemma M1 (b e : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) : 1 ≤ 1 / ((b : ℚ) + 4) + W b e 1 := by
  have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  rcases le_or_gt b e with h | h
  · have h0 := W0 b e hb he
    have hbe : (b : ℚ) ≤ e := by exact_mod_cast h
    rw [W_eq]
    have h1 : 1 / ((e : ℚ) + 4) ≤ 1 / ((b : ℚ) + 4) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / ((e : ℚ) + 1) - 1 / (e + 1 + 1) ≤ 1 / ((e : ℚ) + 4) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · have hbe : (e : ℚ) + 1 ≤ b := by exact_mod_cast h
    have : 1 ≤ W b e 1 := by
      unfold W
      rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
        le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hbe) (sub_nonneg.mpr hbe),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hbe) (sub_nonneg.mpr hbe)) (sub_nonneg.mpr he'),
        mul_nonneg (sub_nonneg.mpr hbe) (sub_nonneg.mpr he'),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hbe) (sub_nonneg.mpr he')) (sub_nonneg.mpr he')]
    have : 0 ≤ 1 / ((b : ℚ) + 4) := by positivity
    linarith

/-- M2: 1/(b+4) + W(b,e,2) ≥ 11/12. -/
lemma M2 (b e : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) : 11 / 12 ≤ 1 / ((b : ℚ) + 4) + W b e 2 := by
  have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hpos : 0 ≤ 1 / ((b : ℚ) + 4) := by positivity
  rcases (show e = 1 ∨ e = 2 ∨ 3 ≤ e by omega) with h | h | h
  · subst h
    rcases (show b = 1 ∨ 2 ≤ b by omega) with hb1 | hb1
    · subst hb1; unfold W; norm_num
    · have := B2 b hb1; push_cast at this ⊢; linarith
  · subst h
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with hb1 | hb1 | hb1 | hb1 | hb1
    · subst hb1; unfold W; norm_num
    · subst hb1; unfold W; norm_num
    · subst hb1; unfold W; norm_num
    · subst hb1; unfold W; norm_num
    · have hb5 : (5 : ℚ) ≤ b := by exact_mod_cast hb1
      unfold W
      push_cast
      have h1 : (5 : ℚ) / 6 ≤ (b : ℚ) / (2 * (2 + 1)) := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      have h2 : (0 : ℚ) ≤ 2 / (2 * ((b : ℚ) + 1)) := by positivity
      have h3 : (1 : ℚ) / (2 + 2 + 1) = 1 / 5 := by norm_num
      linarith
  · have h0 := W0 b e hb he
    have he3 : (3 : ℚ) ≤ e := by exact_mod_cast h
    rw [W_eq]
    have : 1 / ((e : ℚ) + 1) - 1 / (e + 2 + 1) ≤ 1 / 12 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma N2 (a b c e : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) :
    11 / 6 ≤ 1 / ((a : ℚ) + b + 3) + W a c 1 + W b e 1 := by
  have hz : 0 ≤ 1 / ((a : ℚ) + b + 3) := by positivity
  have l1 := W_low a c 1 ha hc (by norm_num)
  have l2 := W_low b e 1 hb he (by norm_num)
  norm_num at l1 l2
  rcases (show c = 1 ∨ 2 ≤ c by omega) with hc1 | hc1 <;>
    rcases (show e = 1 ∨ 2 ≤ e by omega) with he1 | he1
  · subst hc1; subst he1
    rcases (show a = 1 ∨ 2 ≤ a by omega) with ha1 | ha1
    · subst ha1
      have := M1 b 1 hb le_rfl
      have hw := W111
      push_cast at this hw ⊢
      have : (1 : ℚ) + b + 3 = b + 4 := by ring
      rw [this]; linarith
    · have := A2 a ha1; push_cast at this ⊢; linarith
  · subst hc1
    rcases (show a = 1 ∨ 2 ≤ a by omega) with ha1 | ha1
    · subst ha1
      have := M1 b e hb he
      have hw := W111
      push_cast at this hw ⊢
      have : (1 : ℚ) + b + 3 = b + 4 := by ring
      rw [this]; linarith
    · have := A2 a ha1; push_cast at this ⊢; linarith
  · subst he1
    rcases (show b = 1 ∨ 2 ≤ b by omega) with hb1 | hb1
    · subst hb1
      have := M1 a c ha hc
      have hw := W111
      push_cast at this hw ⊢
      have : (a : ℚ) + 1 + 3 = a + 4 := by ring
      rw [this]; linarith
    · have := A2 b hb1; push_cast at this ⊢; linarith
  · have := A1 a c ha hc1
    have := A1 b e hb he1
    linarith

lemma N3 (a b c e : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) :
    5 / 3 ≤ 1 / ((a : ℚ) + b + 3) + W a c 2 + W b e 2 := by
  have hz : 0 ≤ 1 / ((a : ℚ) + b + 3) := by positivity
  have l1 := W_low a c 2 ha hc (by norm_num)
  have l2 := W_low b e 2 hb he (by norm_num)
  norm_num at l1 l2
  rcases (show c = 1 ∨ 2 ≤ c by omega) with hc1 | hc1 <;>
    rcases (show e = 1 ∨ 2 ≤ e by omega) with he1 | he1
  · subst hc1; subst he1
    rcases (show a = 1 ∨ 2 ≤ a by omega) with ha1 | ha1
    · subst ha1
      have := M2 b 1 hb le_rfl
      have hw := W112
      push_cast at this hw ⊢
      have : (1 : ℚ) + b + 3 = b + 4 := by ring
      rw [this]; linarith
    · have := B2 a ha1; push_cast at this ⊢; linarith
  · subst hc1
    rcases (show a = 1 ∨ 2 ≤ a by omega) with ha1 | ha1
    · subst ha1
      have := M2 b e hb he
      have hw := W112
      push_cast at this hw ⊢
      have : (1 : ℚ) + b + 3 = b + 4 := by ring
      rw [this]; linarith
    · have := B2 a ha1; push_cast at this ⊢; linarith
  · subst he1
    rcases (show b = 1 ∨ 2 ≤ b by omega) with hb1 | hb1
    · subst hb1
      have := M2 a c ha hc
      have hw := W112
      push_cast at this hw ⊢
      have : (a : ℚ) + 1 + 3 = a + 4 := by ring
      rw [this]; linarith
    · have := B2 b hb1; push_cast at this ⊢; linarith
  · have := B1 a c ha hc1
    have := B1 b e hb he1
    linarith

/-- vertex value of an ordinary class whose opposite class has size n. -/
noncomputable def fv (n : ℕ) : ℚ := if n = 0 then 1 / 3 else 1 / (2 * ((n : ℚ) + 1))

lemma fv_pos (n : ℕ) (h : 1 ≤ n) : fv n = 1 / (2 * ((n : ℚ) + 1)) := by
  unfold fv; rw [if_neg (by omega)]

lemma pair_eq (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    (a : ℚ) * fv c + c * fv a = a / (2 * ((c : ℚ) + 1)) + c / (2 * ((a : ℚ) + 1)) := by
  rw [fv_pos a ha, fv_pos c hc]; ring

lemma inact_eq (r1 r2 : ℕ) (h : r1 = 0 ∨ r2 = 0) :
    (r1 : ℚ) * fv r2 + r2 * fv r1 = ((r1 : ℚ) + r2) / 3 := by
  rcases h with h | h <;> subst h <;> simp [fv] <;> ring

/-- the combinatorial core of the two-active case, with abstract W-values. -/
lemma comb (t1 t2 m ρ1 ρ2 : ℕ) (ht1 : t1 ≤ 2) (ht2 : t2 ≤ 2) (hm1 : m ≤ t1) (hm2 : m ≤ t2)
    (hρ1 : ρ1 ≤ 1) (hρ2 : ρ2 ≤ 1) (hρ : ρ1 = 0 ∨ ρ2 = 0)
    (hq1 : m < t1 → ρ2 = 1) (hq2 : m < t2 → ρ1 = 1)
    (u v : ℕ → ℚ) (z Y1 Y2 : ℚ) (hz : 0 ≤ z)
    (hu : ∀ k : ℕ, 1 - (k : ℚ) / (2 * ((k : ℚ) + 2)) ≤ u k)
    (hv : ∀ k : ℕ, 1 - (k : ℚ) / (2 * ((k : ℚ) + 2)) ≤ v k)
    (hum : ∀ k : ℕ, u (k + 1) ≤ u k) (hvm : ∀ k : ℕ, v (k + 1) ≤ v k)
    (hN2 : 11 / 6 ≤ z + u 1 + v 1) (hN3 : 5 / 3 ≤ z + u 2 + v 2)
    (hY1 : u (t1 + ρ1) + (ρ1 : ℚ) / 3 ≤ Y1) (hY2 : v (t2 + ρ2) + (ρ2 : ℚ) / 3 ≤ Y2) :
    2 ≤ z + Y1 + Y2 + 2 * (m : ℚ) / 12 := by
  have u0 := hu 0; have u1 := hu 1; have u2 := hu 2; have u3 := hu 3
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  have um0 := hum 0; have um1 := hum 1; have um2 := hum 2
  have vm0 := hvm 0; have vm1 := hvm 1; have vm2 := hvm 2
  norm_num at u0 u1 u2 u3 v0 v1 v2 v3 um0 um1 um2 vm0 vm1 vm2
  interval_cases t1 <;> interval_cases t2 <;> interval_cases m <;> interval_cases ρ1 <;>
    interval_cases ρ2 <;> first | omega | (norm_num at hY1 hY2 ⊢; linarith)

lemma Y_step (x r : ℚ) (hx : 2 ≤ x) (hr : 1 ≤ r) : 1 / (x + 1) + 1 / 3 ≤ 1 / (x + r) + r / 3 := by
  have : 1 / (x + 1) - 1 / (x + r) ≤ (r - 1) / 3 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx)]
  linarith

/-- the numeric inequality of the two-active case (center part with t0, a, b; outer parts with
(t1, c, r1) and (t2, e, r2); m matched switch-switch edges between the outer parts). -/
lemma NumTwo (t0 t1 t2 a b c e r1 r2 m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (ht0 : t0 ≤ 2) (ht1 : t1 ≤ 2) (ht2 : t2 ≤ 2) (hr : r1 = 0 ∨ r2 = 0)
    (hm1 : m ≤ t1) (hm2 : m ≤ t2) (hq1 : m < t1 → 1 ≤ r2) (hq2 : m < t2 → 1 ≤ r1)
    (S0 S1 S2 : ℚ) (hS0 : 0 ≤ S0) (hS1 : (m : ℚ) / 12 ≤ S1) (hS2 : (m : ℚ) / 12 ≤ S2) :
    2 ≤ 1 / ((t0 : ℚ) + a + b + 1) + 1 / ((t1 : ℚ) + c + r1 + 1) + 1 / ((t2 : ℚ) + e + r2 + 1) +
      ((a : ℚ) * fv c + b * fv e + S0) + ((c : ℚ) * fv a + r1 * fv r2 + S1) +
      ((e : ℚ) * fv b + r2 * fv r1 + S2) := by
  have hpa := pair_eq a c ha hc
  have hpb := pair_eq b e hb he
  have hin := inact_eq r1 r2 hr
  have hz : 1 / ((a : ℚ) + b + 3) ≤ 1 / ((t0 : ℚ) + a + b + 1) := by
    have : (t0 : ℚ) ≤ 2 := by exact_mod_cast ht0
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hz0 : 0 ≤ 1 / ((a : ℚ) + b + 3) := by positivity
  set Y1 := 1 / ((t1 : ℚ) + c + r1 + 1) + (a / (2 * ((c : ℚ) + 1)) + c / (2 * ((a : ℚ) + 1)))
    + (r1 : ℚ) / 3 with hY1def
  set Y2 := 1 / ((t2 : ℚ) + e + r2 + 1) + (b / (2 * ((e : ℚ) + 1)) + e / (2 * ((b : ℚ) + 1)))
    + (r2 : ℚ) / 3 with hY2def
  have key : 2 ≤ 1 / ((a : ℚ) + b + 3) + Y1 + Y2 + 2 * (m : ℚ) / 12 := by
    have hu := fun k : ℕ => W_low a c (k : ℚ) ha hc (by positivity)
    have hv := fun k : ℕ => W_low b e (k : ℚ) hb he (by positivity)
    have hum : ∀ k : ℕ, W a c ((k + 1 : ℕ) : ℚ) ≤ W a c (k : ℚ) := fun k =>
      W_mono _ _ _ _ (by positivity) (by positivity) (by push_cast; linarith)
    have hvm : ∀ k : ℕ, W b e ((k + 1 : ℕ) : ℚ) ≤ W b e (k : ℚ) := fun k =>
      W_mono _ _ _ _ (by positivity) (by positivity) (by push_cast; linarith)
    have hN2 := N2 a b c e ha hb hc he
    have hN3 := N3 a b c e ha hb hc he
    have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
    have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
    have hYa : ∀ ρ1 : ℕ, (r1 = 0 → ρ1 = 0) → (1 ≤ r1 → ρ1 = 1) →
        W a c ((t1 + ρ1 : ℕ) : ℚ) + (ρ1 : ℚ) / 3 ≤ Y1 := by
      intro ρ1 h0 h1
      rcases Nat.eq_zero_or_pos r1 with hr1 | hr1
      · rw [h0 hr1, hY1def, hr1]; unfold W; push_cast; ring_nf; rfl
      · rw [h1 hr1, hY1def]; unfold W
        have := Y_step ((t1 : ℚ) + c + 1) r1
          (by have := (Nat.cast_nonneg t1 : (0 : ℚ) ≤ t1); linarith) (by exact_mod_cast hr1)
        push_cast
        have e1 : (t1 : ℚ) + c + r1 + 1 = (t1 : ℚ) + c + 1 + r1 := by ring
        have e2 : (c : ℚ) + (t1 + 1) + 1 = (t1 : ℚ) + c + 1 + 1 := by ring
        rw [e1, e2]; linarith
    have hYb : ∀ ρ2 : ℕ, (r2 = 0 → ρ2 = 0) → (1 ≤ r2 → ρ2 = 1) →
        W b e ((t2 + ρ2 : ℕ) : ℚ) + (ρ2 : ℚ) / 3 ≤ Y2 := by
      intro ρ2 h0 h1
      rcases Nat.eq_zero_or_pos r2 with hr2 | hr2
      · rw [h0 hr2, hY2def, hr2]; unfold W; push_cast; ring_nf; rfl
      · rw [h1 hr2, hY2def]; unfold W
        have := Y_step ((t2 : ℚ) + e + 1) r2
          (by have := (Nat.cast_nonneg t2 : (0 : ℚ) ≤ t2); linarith) (by exact_mod_cast hr2)
        push_cast
        have e1 : (t2 : ℚ) + e + r2 + 1 = (t2 : ℚ) + e + 1 + r2 := by ring
        have e2 : (e : ℚ) + (t2 + 1) + 1 = (t2 : ℚ) + e + 1 + 1 := by ring
        rw [e1, e2]; linarith
    have go := fun ρ1 ρ2 (hρ1 : ρ1 ≤ 1) (hρ2 : ρ2 ≤ 1) (hρ : ρ1 = 0 ∨ ρ2 = 0)
        (hq1' : m < t1 → ρ2 = 1) (hq2' : m < t2 → ρ1 = 1)
        (hA : W a c ((t1 + ρ1 : ℕ) : ℚ) + (ρ1 : ℚ) / 3 ≤ Y1)
        (hB : W b e ((t2 + ρ2 : ℕ) : ℚ) + (ρ2 : ℚ) / 3 ≤ Y2) =>
      comb t1 t2 m ρ1 ρ2 ht1 ht2 hm1 hm2 hρ1 hρ2 hρ hq1' hq2'
        (fun k => W a c (k : ℚ)) (fun k => W b e (k : ℚ)) _ Y1 Y2 hz0 hu hv hum hvm
        (by simpa using hN2) (by simpa using hN3) hA hB
    rcases Nat.eq_zero_or_pos r1 with hr1 | hr1 <;> rcases Nat.eq_zero_or_pos r2 with hr2 | hr2
    · exact go 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        (hYa 0 (by omega) (by omega)) (hYb 0 (by omega) (by omega))
    · exact go 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (hYa 0 (by omega) (by omega)) (hYb 1 (by omega) (by omega))
    · exact go 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        (hYa 1 (by omega) (by omega)) (hYb 0 (by omega) (by omega))
    · omega
  rw [fv_pos a ha, fv_pos b hb, fv_pos c hc, fv_pos e he]
  simp only [mul_one_div]
  linarith

lemma P24 (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 - 2 / (x + y + 2) ≤ x / (2 * (y + 1)) + y / (2 * (x + 1)) := by
  have key : x / (2 * (y + 1)) + y / (2 * (x + 1)) - (1 - 2 / (x + y + 2)) =
      (x + y + 1) * (x - y) ^ 2 / (2 * (x + 1) * (y + 1) * (x + y + 2)) := by
    field_simp
    ring
  have : 0 ≤ (x + y + 1) * (x - y) ^ 2 / (2 * (x + 1) * (y + 1) * (x + y + 2)) := by positivity
  linarith

lemma conc2 (x y : ℚ) (hx : 2 ≤ x) (hy : 2 ≤ y) : 1 / (x + 2) + 1 / (y + 2) ≤ 1 / 4 + 1 / (x + y) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (by linarith : (0 : ℚ) ≤ x + y + 4)]

lemma cauchy3 (x y w : ℚ) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    9 / (x + y + w) ≤ 1 / x + 1 / y + 1 / w := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hx hy, mul_pos hy hw, mul_pos hx hw, mul_nonneg hx.le (sq_nonneg (y - w)),
    mul_nonneg hy.le (sq_nonneg (x - w)), mul_nonneg hw.le (sq_nonneg (x - y))]

/-- the numeric inequality of the three-active case. -/
lemma NumThree (t0 t1 t2 a01 a10 a02 a20 a12 a21 : ℕ) (h1 : 1 ≤ a01) (h2 : 1 ≤ a10) (h3 : 1 ≤ a02)
    (h4 : 1 ≤ a20) (h5 : 1 ≤ a12) (h6 : 1 ≤ a21) (ht0 : t0 ≤ 2) (ht1 : t1 ≤ 2) (ht2 : t2 ≤ 2)
    (S0 S1 S2 : ℚ) (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) :
    2 ≤ 1 / ((t0 : ℚ) + a01 + a02 + 1) + 1 / ((t1 : ℚ) + a10 + a12 + 1) +
      1 / ((t2 : ℚ) + a20 + a21 + 1) +
      ((a01 : ℚ) * fv a10 + a02 * fv a20 + S0) + ((a10 : ℚ) * fv a01 + a12 * fv a21 + S1) +
      ((a20 : ℚ) * fv a02 + a21 * fv a12 + S2) := by
  have c1 : (1 : ℚ) ≤ a01 := by exact_mod_cast h1
  have c2 : (1 : ℚ) ≤ a10 := by exact_mod_cast h2
  have c3 : (1 : ℚ) ≤ a02 := by exact_mod_cast h3
  have c4 : (1 : ℚ) ≤ a20 := by exact_mod_cast h4
  have c5 : (1 : ℚ) ≤ a12 := by exact_mod_cast h5
  have c6 : (1 : ℚ) ≤ a21 := by exact_mod_cast h6
  have d0 : (t0 : ℚ) ≤ 2 := by exact_mod_cast ht0
  have d1 : (t1 : ℚ) ≤ 2 := by exact_mod_cast ht1
  have d2 : (t2 : ℚ) ≤ 2 := by exact_mod_cast ht2
  have p1 := P24 a01 a10 (by positivity) (by positivity)
  have p2 := P24 a02 a20 (by positivity) (by positivity)
  have p3 := P24 a12 a21 (by positivity) (by positivity)
  set u1 : ℚ := a01 + a10
  set u2 : ℚ := a02 + a20
  set u3 : ℚ := a12 + a21
  have k1 := conc2 u1 u2 (by linarith) (by linarith)
  have k2 := conc2 (u1 + u2 - 2) u3 (by linarith) (by linarith)
  have q1 : 1 / ((a01 : ℚ) + a02 + 3) ≤ 1 / ((t0 : ℚ) + a01 + a02 + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have q2 : 1 / ((a10 : ℚ) + a12 + 3) ≤ 1 / ((t1 : ℚ) + a10 + a12 + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have q3 : 1 / ((a20 : ℚ) + a21 + 3) ≤ 1 / ((t2 : ℚ) + a20 + a21 + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have cs := cauchy3 ((a01 : ℚ) + a02 + 3) ((a10 : ℚ) + a12 + 3) ((a20 : ℚ) + a21 + 3)
    (by positivity) (by positivity) (by positivity)
  have fin : 2 / (u1 + u2 + u3 - 2) ≤ 9 / (u1 + u2 + u3 + 9) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hs : (a01 : ℚ) + a02 + 3 + (a10 + a12 + 3) + (a20 + a21 + 3) = u1 + u2 + u3 + 9 := by ring
  rw [hs] at cs
  have hk : u1 + u2 - 2 + 2 = u1 + u2 := by ring
  have hk2 : u1 + u2 - 2 + u3 = u1 + u2 + u3 - 2 := by ring
  rw [hk, hk2] at k2
  rw [fv_pos a01 h1, fv_pos a10 h2, fv_pos a02 h3, fv_pos a20 h4, fv_pos a12 h5, fv_pos a21 h6]
  simp only [mul_one_div]
  have r1 : (2 : ℚ) / (u1 + 2) = 2 * (1 / (u1 + 2)) := by ring
  have r2 : (2 : ℚ) / (u2 + 2) = 2 * (1 / (u2 + 2)) := by ring
  have r3 : (2 : ℚ) / (u3 + 2) = 2 * (1 / (u3 + 2)) := by ring
  have r4 : (2 : ℚ) / (u1 + u2 + u3 - 2) = 2 * (1 / (u1 + u2 + u3 - 2)) := by ring
  rw [r1] at p1; rw [r2] at p2; rw [r3] at p3; rw [r4] at fin
  linarith

/-- the value bound of an ordinary vertex: degree d ≥ 1, d ≤ A + s (A = opposite class size,
s = number of switch neighbours, each paying 1/12). -/
lemma fv_bound (d A s : ℕ) (hd : 1 ≤ d) (h : d ≤ A + s) :
    fv A ≤ 1 / (2 * ((d : ℚ) + 1)) + (s : ℚ) / 12 := by
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have h' : (d : ℚ) ≤ A + s := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA
    have hi := int_hint d 2
    push_cast at hi h'
    have : (1 : ℚ) / 3 ≤ 1 / (2 * ((d : ℚ) + 1)) + (d : ℚ) / 12 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hf : fv 0 = 1 / 3 := by simp [fv]
    rw [hf]; linarith
  · rw [fv_pos A hA]
    have hA' : (1 : ℚ) ≤ A := by exact_mod_cast hA
    have hs : (0 : ℚ) ≤ s := by positivity
    have h1 : 1 / (2 * ((A : ℚ) + s + 1)) ≤ 1 / (2 * ((d : ℚ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (2 * ((A : ℚ) + 1)) ≤ 1 / (2 * ((A : ℚ) + s + 1)) + (s : ℚ) / 12 := by
      rcases Nat.eq_zero_or_pos s with hs0 | hs0
      · subst hs0; simp
      · have hs1 : (1 : ℚ) ≤ s := by exact_mod_cast hs0
        have x1 : (0 : ℚ) ≤ A - 1 := by linarith
        have y1 : (0 : ℚ) ≤ s - 1 := by linarith
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hs (mul_nonneg x1 x1), mul_nonneg hs x1, mul_nonneg hs y1,
          mul_nonneg hs (mul_nonneg x1 y1)]
    linarith

/-! ## Graph part -/

open Finset Classical

variable {α : Type} [DecidableEq α]

/-- switches of part i. -/
noncomputable def sw (K : TG α) (i : Fin 3) : Finset (Fin 3 × α) :=
  (K.part i).filter (fun v => K.IsSwitch v)

/-- number of switch neighbours. -/
noncomputable def sig (K : TG α) (v : Fin 3 × α) : ℕ :=
  (K.V.filter (fun w => K.adj v w ∧ K.IsSwitch w)).card

/-- redistributed vertex value. -/
noncomputable def val (K : TG α) (v : Fin 3 × α) : ℚ :=
  (if K.IsSwitch v then 0 else 1 / (2 * ((K.deg v : ℚ) + 1))) + (sig K v : ℚ) / 12

lemma mem_nbr (K : TG α) (v w : Fin 3 × α) : w ∈ K.nbr v ↔ w ∈ K.V ∧ K.adj v w := by
  simp [TG.nbr]

lemma mem_part (K : TG α) (i : Fin 3) (v : Fin 3 × α) : v ∈ K.part i ↔ v ∈ K.V ∧ v.1 = i := by
  simp [TG.part]

lemma mem_cls (K : TG α) (i j : Fin 3) (v : Fin 3 × α) :
    v ∈ K.cls i j ↔ v ∈ K.part i ∧ K.IsOrdTo v j := by
  simp [TG.cls]

lemma mem_sw (K : TG α) (i : Fin 3) (v : Fin 3 × α) : v ∈ sw K i ↔ v ∈ K.part i ∧ K.IsSwitch v := by
  simp [sw]

lemma swCount_eq (K : TG α) (i : Fin 3) : K.swCount i = (sw K i).card := rfl

lemma switch_nbrs (K : TG α) (hG : K.Good) {s : Fin 3 × α} (hs : K.IsSwitch s) :
    ∃ w₁ ∈ K.V, ∃ w₂ ∈ K.V, K.adj s w₁ ∧ K.adj s w₂ ∧ w₁.1 ≠ w₂.1 ∧
      ∀ w ∈ K.V, K.adj s w → w = w₁ ∨ w = w₂ := by
  obtain ⟨hsV, w₁, h1, w₂, h2, a1, a2, hne⟩ := hs
  exact ⟨w₁, h1, w₂, h2, a1, a2, hne, (hG.switch s hsV w₁ h1 w₂ h2 a1 a2 hne).2⟩

lemma switch_deg (K : TG α) (hG : K.Good) {s : Fin 3 × α} (hs : K.IsSwitch s) : K.deg s = 2 := by
  obtain ⟨w₁, h1, w₂, h2, a1, a2, hne, hall⟩ := switch_nbrs K hG hs
  have : K.nbr s = {w₁, w₂} := by
    ext w
    rw [mem_nbr, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, ha⟩; exact hall w hw ha
    · rintro (rfl | rfl)
      · exact ⟨h1, a1⟩
      · exact ⟨h2, a2⟩
  unfold TG.deg
  rw [this]
  exact card_pair_eq_two_iff.mpr (fun h => hne (by rw [h]))

lemma ord_of_not_switch (K : TG α) {v w : Fin 3 × α} (hv : v ∈ K.V) (hns : ¬ K.IsSwitch v)
    (hw : w ∈ K.V) (ha : K.adj v w) : K.IsOrdTo v w.1 := by
  refine ⟨hv, ⟨w, hw, ha⟩, fun u hu hu' => ?_⟩
  by_contra hne
  exact hns ⟨hv, w, hw, u, hu, ha, hu', fun h => hne h.symm⟩

lemma not_switch_of_ord (K : TG α) {v : Fin 3 × α} {j : Fin 3} (h : K.IsOrdTo v j) :
    ¬ K.IsSwitch v := by
  rintro ⟨_, w₁, h1, w₂, h2, a1, a2, hne⟩
  exact hne ((h.2.2 w₁ h1 a1).trans (h.2.2 w₂ h2 a2).symm)

lemma ord_unique (K : TG α) {v : Fin 3 × α} {j k : Fin 3} (hj : K.IsOrdTo v j)
    (hk : K.IsOrdTo v k) : j = k := by
  obtain ⟨w, hw, ha⟩ := hj.2.1
  exact (hj.2.2 w hw ha).symm.trans (hk.2.2 w hw ha)

lemma ord_ne (K : TG α) (hG : K.Good) {v : Fin 3 × α} {j : Fin 3} (h : K.IsOrdTo v j) :
    v.1 ≠ j := by
  obtain ⟨w, hw, ha⟩ := h.2.1
  rw [← h.2.2 w hw ha]; exact hG.ne_part v w ha

lemma fin3_other (i j k l : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hl : l ≠ i) :
    l = j ∨ l = k := by
  revert i j k l; decide

lemma exists_nbr (K : TG α) {v : Fin 3 × α} (hd : 0 < K.deg v) : ∃ w ∈ K.V, K.adj v w := by
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (K.nbr v).card from hd)
  exact ⟨w, (mem_nbr K v w).mp hw⟩

lemma part_eq (K : TG α) (hG : K.Good) (hd : ∀ v ∈ K.V, 0 < K.deg v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    K.part i = sw K i ∪ K.cls i j ∪ K.cls i k := by
  ext v
  simp only [mem_union, mem_sw, mem_cls]
  constructor
  · intro hv
    by_cases hs : K.IsSwitch v
    · exact Or.inl (Or.inl ⟨hv, hs⟩)
    · have hvV := ((mem_part K i v).mp hv).1
      obtain ⟨w, hw, ha⟩ := exists_nbr K (hd v hvV)
      have ho := ord_of_not_switch K hvV hs hw ha
      have hne : w.1 ≠ i := by
        rw [← ((mem_part K i v).mp hv).2]; exact fun h => ord_ne K hG ho h.symm
      rcases fin3_other i j k w.1 hij hik hjk hne with h | h
      · exact Or.inl (Or.inr ⟨hv, h ▸ ho⟩)
      · exact Or.inr ⟨hv, h ▸ ho⟩
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

lemma disj1 (K : TG α) (i j : Fin 3) : Disjoint (sw K i) (K.cls i j) := by
  rw [disjoint_left]
  intro v h1 h2
  exact not_switch_of_ord K ((mem_cls K i j v).mp h2).2 ((mem_sw K i v).mp h1).2

lemma disj2 (K : TG α) (i j k : Fin 3) (hjk : j ≠ k) :
    Disjoint (sw K i ∪ K.cls i j) (K.cls i k) := by
  rw [disjoint_left]
  intro v h1 h2
  have hk := ((mem_cls K i k v).mp h2).2
  rcases mem_union.mp h1 with h | h
  · exact not_switch_of_ord K hk ((mem_sw K i v).mp h).2
  · exact hjk (ord_unique K ((mem_cls K i j v).mp h).2 hk)

lemma part_card (K : TG α) (hG : K.Good) (hd : ∀ v ∈ K.V, 0 < K.deg v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (K.part i).card = (sw K i).card + (K.cls i j).card + (K.cls i k).card := by
  rw [part_eq K hG hd hij hik hjk, card_union_of_disjoint (disj2 K i j k hjk),
    card_union_of_disjoint (disj1 K i j)]

lemma part_sum (K : TG α) (hG : K.Good) (hd : ∀ v ∈ K.V, 0 < K.deg v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 × α → ℚ) :
    ∑ v ∈ K.part i, f v = ∑ v ∈ sw K i, f v + ∑ v ∈ K.cls i j, f v + ∑ v ∈ K.cls i k, f v := by
  rw [part_eq K hG hd hij hik hjk, sum_union (disj2 K i j k hjk), sum_union (disj1 K i j)]

lemma deg_le (K : TG α) (hG : K.Good) {i j : Fin 3} {v : Fin 3 × α} (hv : v ∈ K.cls i j) :
    K.deg v ≤ (K.cls j i).card + sig K v := by
  obtain ⟨hvp, ho⟩ := (mem_cls K i j v).mp hv
  obtain ⟨hvV, hvi⟩ := (mem_part K i v).mp hvp
  have hsub : K.nbr v ⊆ K.cls j i ∪ K.V.filter (fun w => K.adj v w ∧ K.IsSwitch w) := by
    intro w hw
    obtain ⟨hwV, ha⟩ := (mem_nbr K v w).mp hw
    by_cases hs : K.IsSwitch w
    · exact mem_union_right _ (mem_filter.mpr ⟨hwV, ha, hs⟩)
    · apply mem_union_left
      have how := ord_of_not_switch K hwV hs hvV (hG.symm v w ha)
      rw [hvi] at how
      exact (mem_cls K j i w).mpr ⟨(mem_part K j w).mpr ⟨hwV, ho.2.2 w hwV ha⟩, how⟩
  unfold TG.deg sig
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma cls_sum (K : TG α) (hG : K.Good) (hd : ∀ v ∈ K.V, 0 < K.deg v) (i j : Fin 3) :
    ((K.cls i j).card : ℚ) * fv (K.cls j i).card ≤ ∑ v ∈ K.cls i j, val K v := by
  have hb : ∀ v ∈ K.cls i j, fv (K.cls j i).card ≤ val K v := by
    intro v hv
    have hns := not_switch_of_ord K ((mem_cls K i j v).mp hv).2
    have hvV := ((mem_part K i v).mp ((mem_cls K i j v).mp hv).1).1
    unfold val
    rw [if_neg hns]
    exact fv_bound _ _ _ (hd v hvV) (deg_le K hG hv)
  calc ((K.cls i j).card : ℚ) * fv (K.cls j i).card
      = ∑ v ∈ K.cls i j, fv (K.cls j i).card := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hb

lemma sw_sum (K : TG α) (i : Fin 3) :
    ∑ v ∈ sw K i, val K v = ∑ v ∈ sw K i, (sig K v : ℚ) / 12 := by
  apply sum_congr rfl
  intro v hv
  unfold val
  rw [if_pos ((mem_sw K i v).mp hv).2, zero_add]

lemma sig_sum (K : TG α) (hG : K.Good) :
    ∑ v ∈ K.V, (sig K v : ℚ) = ∑ v ∈ K.V, (if K.IsSwitch v then (2 : ℚ) else 0) := by
  have h1 : ∀ v, (sig K v : ℚ) =
      ∑ w ∈ K.V, (if K.adj v w ∧ K.IsSwitch w then (1 : ℚ) else 0) := by
    intro v
    unfold sig
    rw [sum_boole]
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hs : K.IsSwitch w
  · simp only [hs, and_true]
    rw [sum_boole]
    have : K.V.filter (fun v => K.adj v w) = K.nbr w := by
      ext v
      rw [mem_filter, mem_nbr]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hG.symm _ _ b⟩, fun ⟨a, b⟩ => ⟨a, hG.symm _ _ b⟩⟩
    rw [this, if_pos trivial]
    have h2 := switch_deg K hG hs
    unfold TG.deg at h2
    rw [h2]; norm_num
  · simp [hs]

lemma vertex_sum (K : TG α) (hG : K.Good) :
    (1 / 2 : ℚ) * ∑ v ∈ K.V, 1 / ((K.deg v : ℚ) + 1) = ∑ v ∈ K.V, val K v := by
  have e1 : ∑ v ∈ K.V, val K v = ∑ v ∈ K.V,
      (if K.IsSwitch v then 0 else 1 / (2 * ((K.deg v : ℚ) + 1))) + (∑ v ∈ K.V, (sig K v : ℚ)) / 12 := by
    rw [sum_div, ← sum_add_distrib]; rfl
  rw [e1, sig_sum K hG, sum_div, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases hs : K.IsSwitch v
  · rw [if_pos hs, if_pos hs, switch_deg K hG hs]; norm_num
  · rw [if_neg hs, if_neg hs]
    have : (0 : ℚ) < (K.deg v : ℚ) + 1 := by positivity
    field_simp
    try ring

lemma sum_fin3 (F : Fin 3 → ℚ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, F l = F i + F j + F k := by
  have hu : (univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k; decide
  rw [hu, sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton]
  ring

/-- the main lower bound for Φ in terms of the record of K. -/
lemma graph_bound (K : TG α) (hK : CoreHyp K) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    1 / (((sw K i).card : ℚ) + (K.cls i j).card + (K.cls i k).card + 1) +
      1 / (((sw K j).card : ℚ) + (K.cls j i).card + (K.cls j k).card + 1) +
      1 / (((sw K k).card : ℚ) + (K.cls k i).card + (K.cls k j).card + 1) +
      (((K.cls i j).card : ℚ) * fv (K.cls j i).card + (K.cls i k).card * fv (K.cls k i).card +
        ∑ s ∈ sw K i, (sig K s : ℚ) / 12) +
      (((K.cls j i).card : ℚ) * fv (K.cls i j).card + (K.cls j k).card * fv (K.cls k j).card +
        ∑ s ∈ sw K j, (sig K s : ℚ) / 12) +
      (((K.cls k i).card : ℚ) * fv (K.cls i k).card + (K.cls k j).card * fv (K.cls j k).card +
        ∑ s ∈ sw K k, (sig K s : ℚ) / 12) ≤ K.Φ := by
  obtain ⟨hG, hd, _⟩ := hK
  have hfib : ∑ v ∈ K.V, val K v = ∑ l, ∑ v ∈ K.part l, val K v := by
    rw [← sum_fiberwise K.V Prod.fst (val K)]
    rfl
  unfold TG.Φ
  rw [vertex_sum K hG, hfib, sum_fin3 _ hij hik hjk, sum_fin3 _ hij hik hjk,
    part_card K hG hd hij hik hjk, part_card K hG hd hij.symm hjk hik,
    part_card K hG hd hik.symm hjk.symm hij,
    part_sum K hG hd hij hik hjk, part_sum K hG hd hij.symm hjk hik,
    part_sum K hG hd hik.symm hjk.symm hij, sw_sum, sw_sum, sw_sum]
  have b1 := cls_sum K hG hd i j
  have b2 := cls_sum K hG hd i k
  have b3 := cls_sum K hG hd j i
  have b4 := cls_sum K hG hd j k
  have b5 := cls_sum K hG hd k i
  have b6 := cls_sum K hG hd k j
  push_cast
  linarith

/-! ## Two active pairs: the record constraints -/

/-- switches of part j with a switch neighbour in part k. -/
noncomputable def Qs (K : TG α) (j k : Fin 3) : Finset (Fin 3 × α) :=
  (sw K j).filter (fun s => ∃ w ∈ sw K k, K.adj s w)

lemma match_le (K : TG α) (hG : K.Good) (j k : Fin 3) : (Qs K j k).card ≤ (Qs K k j).card := by
  apply card_le_card_of_forall_subsingleton (fun s w => K.adj s w)
  · intro s hs
    obtain ⟨hsw, w, hw, ha⟩ := mem_filter.mp hs
    exact ⟨w, mem_filter.mpr ⟨hw, s, hsw, hG.symm s w ha⟩, ha⟩
  · intro w hw s1 hs1 s2 hs2
    obtain ⟨hs1Q, a1⟩ := hs1
    obtain ⟨hs2Q, a2⟩ := hs2
    have hs1sw := (mem_filter.mp (mem_coe.mp hs1Q)).1
    have hs2sw := (mem_filter.mp (mem_coe.mp hs2Q)).1
    obtain ⟨hp1, _⟩ := (mem_sw K j s1).mp hs1sw
    obtain ⟨hp2, _⟩ := (mem_sw K j s2).mp hs2sw
    obtain ⟨hV1, e1⟩ := (mem_part K j s1).mp hp1
    obtain ⟨hV2, e2⟩ := (mem_part K j s2).mp hp2
    have hwsw := (mem_sw K k w).mp (mem_filter.mp hw).1
    obtain ⟨w₁, _, w₂, _, _, _, hne, hall⟩ := switch_nbrs K hG hwsw.2
    rcases hall s1 hV1 (hG.symm _ _ a1) with h1 | h1 <;>
      rcases hall s2 hV2 (hG.symm _ _ a2) with h2 | h2
    · exact h1.trans h2.symm
    · exact absurd (by rw [← h1, ← h2, e1, e2]) hne
    · exact absurd (by rw [← h1, ← h2, e1, e2]) (Ne.symm hne)
    · exact h1.trans h2.symm

lemma lack (K : TG α) (hG : K.Good) (hd : ∀ v ∈ K.V, 0 < K.deg v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : (Qs K j k).card < (sw K j).card) :
    1 ≤ (K.cls k j).card := by
  have hex : ∃ s ∈ sw K j, ¬ ∃ w ∈ sw K k, K.adj s w := by
    by_contra hc
    push_neg at hc
    have : Qs K j k = sw K j := filter_true_of_mem hc
    rw [this] at h; exact lt_irrefl _ h
  obtain ⟨s, hs, hno⟩ := hex
  obtain ⟨hsp, hssw⟩ := (mem_sw K j s).mp hs
  obtain ⟨hsV, hsj⟩ := (mem_part K j s).mp hsp
  obtain ⟨w₁, hw1, w₂, hw2, a1, a2, hne, _⟩ := switch_nbrs K hG hssw
  have n1 : w₁.1 ≠ j := by rw [← hsj]; exact fun h => hG.ne_part s w₁ a1 h.symm
  have n2 : w₂.1 ≠ j := by rw [← hsj]; exact fun h => hG.ne_part s w₂ a2 h.symm
  have hex2 : ∃ w ∈ K.V, K.adj s w ∧ w.1 = k := by
    rcases fin3_other j i k w₁.1 hij.symm hjk hik n1 with h1 | h1
    · rcases fin3_other j i k w₂.1 hij.symm hjk hik n2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨w₂, hw2, a2, h2⟩
    · exact ⟨w₁, hw1, a1, h1⟩
  obtain ⟨w, hwV, ha, hwk⟩ := hex2
  have hwns : ¬ K.IsSwitch w := by
    intro hw
    exact hno ⟨w, (mem_sw K k w).mpr ⟨(mem_part K k w).mpr ⟨hwV, hwk⟩, hw⟩, ha⟩
  have ho := ord_of_not_switch K hwV hwns hsV (hG.symm s w ha)
  rw [hsj] at ho
  have hmem : w ∈ K.cls k j := (mem_cls K k j w).mpr ⟨(mem_part K k w).mpr ⟨hwV, hwk⟩, ho⟩
  exact card_pos.mpr ⟨w, hmem⟩

lemma Q_sum (K : TG α) (j k : Fin 3) :
    ((Qs K j k).card : ℚ) / 12 ≤ ∑ s ∈ sw K j, (sig K s : ℚ) / 12 := by
  have h1 : ∑ s ∈ Qs K j k, (sig K s : ℚ) / 12 ≤ ∑ s ∈ sw K j, (sig K s : ℚ) / 12 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have h2 : ∑ s ∈ Qs K j k, (1 : ℚ) / 12 ≤ ∑ s ∈ Qs K j k, (sig K s : ℚ) / 12 := by
    apply sum_le_sum
    intro s hs
    obtain ⟨_, w, hw, ha⟩ := mem_filter.mp hs
    obtain ⟨hwp, hwsw⟩ := (mem_sw K k w).mp hw
    have hwV := ((mem_part K k w).mp hwp).1
    have : 1 ≤ sig K s := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwV, ha, hwsw⟩⟩
    have : (1 : ℚ) ≤ sig K s := by exact_mod_cast this
    linarith
  rw [sum_const, nsmul_eq_mul] at h2
  linarith

lemma sw_nonneg (K : TG α) (j : Fin 3) : 0 ≤ ∑ s ∈ sw K j, (sig K s : ℚ) / 12 :=
  sum_nonneg (fun _ _ => by positivity)

lemma active_card (K : TG α) {i j : Fin 3} (h : K.Active i j) :
    1 ≤ (K.cls i j).card ∧ 1 ≤ (K.cls j i).card :=
  ⟨card_pos.mpr h.1, card_pos.mpr h.2⟩

lemma inactive_card (K : TG α) {j k : Fin 3} (h : ¬ K.Active j k) :
    (K.cls j k).card = 0 ∨ (K.cls k j).card = 0 := by
  by_contra hc
  push_neg at hc
  exact h ⟨card_pos.mp (Nat.pos_of_ne_zero hc.1), card_pos.mp (Nat.pos_of_ne_zero hc.2)⟩

lemma two_active (K : TG α) (hK : CoreHyp K) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : K.Active i j) (h2 : K.Active i k) (h3 : ¬ K.Active j k) : 2 ≤ K.Φ := by
  have gb := graph_bound K hK hij hik hjk
  obtain ⟨hG, hd, hsw⟩ := hK
  have q12 := match_le K hG j k
  have q21 := match_le K hG k j
  have hm1 : (Qs K j k).card ≤ (sw K j).card := card_filter_le _ _
  have hm2 : (Qs K k j).card ≤ (sw K k).card := card_filter_le _ _
  have l1 := fun h => lack K hG hd hij hik hjk h
  have l2 := fun h => lack K hG hd hik hij hjk.symm h
  have hQ : (Qs K k j).card = (Qs K j k).card := by omega
  have hS2 := Q_sum K k j
  rw [hQ] at hS2
  have num := NumTwo (sw K i).card (sw K j).card (sw K k).card (K.cls i j).card (K.cls i k).card
    (K.cls j i).card (K.cls k i).card (K.cls j k).card (K.cls k j).card (Qs K j k).card
    (active_card K h1).1 (active_card K h2).1 (active_card K h1).2 (active_card K h2).2
    (by rw [← swCount_eq]; exact hsw i) (by rw [← swCount_eq]; exact hsw j)
    (by rw [← swCount_eq]; exact hsw k) (inactive_card K h3) hm1 (by omega) l1
    (fun h => l2 (by omega))
    _ _ _ (sw_nonneg K i) (Q_sum K j k) hS2
  linarith

lemma three_active (K : TG α) (hK : CoreHyp K) (h01 : K.Active 0 1) (h02 : K.Active 0 2)
    (h12 : K.Active 1 2) : 2 ≤ K.Φ := by
  have gb := graph_bound K hK (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨_, _, hsw⟩ := hK
  have num := NumThree (sw K 0).card (sw K 1).card (sw K 2).card (K.cls 0 1).card (K.cls 1 0).card
    (K.cls 0 2).card (K.cls 2 0).card (K.cls 1 2).card (K.cls 2 1).card
    (active_card K h01).1 (active_card K h01).2 (active_card K h02).1 (active_card K h02).2
    (active_card K h12).1 (active_card K h12).2
    (by rw [← swCount_eq]; exact hsw 0) (by rw [← swCount_eq]; exact hsw 1)
    (by rw [← swCount_eq]; exact hsw 2)
    _ _ _ (sw_nonneg K 0) (sw_nonneg K 1) (sw_nonneg K 2)
  linarith

theorem main : L22 → Core2 := by
  intro _ α _ K hK hnum
  have symm : ∀ {a b : Fin 3}, K.Active a b → K.Active b a := fun h => ⟨h.2, h.1⟩
  by_cases h01 : K.Active 0 1 <;> by_cases h02 : K.Active 0 2 <;> by_cases h12 : K.Active 1 2
  · exact three_active K hK h01 h02 h12
  · exact two_active K hK (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h01 h02 h12
  · exact two_active K hK (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      (symm h01) h12 h02
  · exfalso
    simp [TG.numActive, Finset.filter_insert, Finset.filter_singleton, h01, h02, h12] at hnum
  · exact two_active K hK (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
      (symm h02) (symm h12) h01
  · exfalso
    simp [TG.numActive, Finset.filter_insert, Finset.filter_singleton, h01, h02, h12] at hnum
  · exfalso
    simp [TG.numActive, Finset.filter_insert, Finset.filter_singleton, h01, h02, h12] at hnum
  · exfalso
    simp [TG.numActive, Finset.filter_insert, Finset.filter_singleton, h01, h02, h12] at hnum

end E643Z.C2



namespace E643Z.AS

/-! ## Block AS: Lemmas 2.1, 2.4, 3.5, 3.7 (assembly from L22 and the cores) -/

/-! ### Fin 3 helpers -/

theorem fin3_cover : ∀ a b c i : Fin 3, a ≠ b → a ≠ c → b ≠ c → i = a ∨ i = b ∨ i = c := by
  decide

theorem fin3_other : ∀ i : Fin 3, ∃ j l : Fin 3, j ≠ i ∧ l ≠ i ∧ j ≠ l := by decide

theorem fin3_pair : ∀ i j l a b : Fin 3, j ≠ i → l ≠ i → j ≠ l → a ≠ i → b ≠ i → a ≠ b →
    (a = j ∧ b = l) ∨ (a = l ∧ b = j) := by decide

/-! ### Numerics -/

noncomputable def Qf (a k : ℕ) : ℚ := 1 / ((a : ℚ) + k + 1) - 1 / ((a : ℚ) + 1) + (k : ℚ) / 2

theorem q_nonneg (a k : ℕ) : 0 ≤ Qf a k := by
  unfold Qf
  have ha : (0:ℚ) ≤ a := Nat.cast_nonneg a
  have hk : (0:ℚ) ≤ k := Nat.cast_nonneg k
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have hk1 : (1:ℚ) ≤ k := by exact_mod_cast h
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity)]
    apply div_nonneg _ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hk ha) ha, mul_nonneg (mul_nonneg hk ha) hk,
      mul_nonneg hk ha, mul_nonneg hk (sub_nonneg.2 hk1)]

theorem q_one (a k : ℕ) (ha1 : 1 ≤ a) : (k : ℚ) / 3 ≤ Qf a k := by
  unfold Qf
  have ha : (1:ℚ) ≤ a := by exact_mod_cast ha1
  have ha0 : (0:ℚ) ≤ a := Nat.cast_nonneg a
  have hk : (0:ℚ) ≤ k := Nat.cast_nonneg k
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have hk1 : (1:ℚ) ≤ k := by exact_mod_cast h
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hk (sub_nonneg.2 ha)) (by positivity : (0:ℚ) ≤ a + k + 3),
      mul_nonneg hk (sub_nonneg.2 hk1)]

theorem q_two (a k : ℕ) (h2 : 2 ≤ a + k) : (k : ℚ) / 6 ≤ Qf a k := by
  unfold Qf
  have ha : (0:ℚ) ≤ a := Nat.cast_nonneg a
  have hk : (0:ℚ) ≤ k := Nat.cast_nonneg k
  have h2' : (2:ℚ) ≤ a + k := by exact_mod_cast h2
  rw [div_sub_div _ _ (by positivity) (by positivity),
    div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hk ha) ha, mul_nonneg (mul_nonneg hk ha) hk,
    mul_nonneg hk ha, mul_nonneg hk (sub_nonneg.2 h2')]

theorem num_step (d : ℕ) (hd : 2 ≤ d) : (1:ℚ) / ((d : ℚ) + 1) - 1 / ((d : ℚ) + 1 + 1) ≤ 1 / 12 := by
  have hd' : (2:ℚ) ≤ d := by exact_mod_cast hd
  rw [div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (sub_nonneg.2 hd') (by positivity : (0:ℚ) ≤ (d : ℚ) + 5)]

/-! ### Sum helpers -/

theorem sum3_single (f g : Fin 3 → ℚ) (i₀ : Fin 3) (h : ∀ i, i ≠ i₀ → f i = g i) :
    ∑ i, f i = ∑ i, g i + (f i₀ - g i₀) := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ g (Finset.mem_univ i₀),
    Finset.sum_congr rfl (fun i hi => h i (Finset.ne_of_mem_erase hi))]
  ring

theorem sum_two {β : Type} [DecidableEq β] (s : Finset β) (f g : β → ℚ) (a b : β) (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (h : ∀ c ∈ s, c ≠ a → c ≠ b → f c = g c) :
    ∑ c ∈ s, f c = ∑ c ∈ s, g c + (f a - g a) + (f b - g b) := by
  have key : ∑ c ∈ s, (f c - g c) = (f a - g a) + (f b - g b) :=
    Finset.sum_eq_add (s := s) (f := fun c => f c - g c) a b hab
      (fun c hc hne => by rw [h c hc hne.1 hne.2, sub_self])
      (fun h' => absurd ha h') (fun h' => absurd hb h')
  rw [Finset.sum_sub_distrib] at key
  linarith

theorem three_le_card {β : Type} [DecidableEq β] {S : Finset β} {a b c : β} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.card := by
  have hsub : ({a, b, c} : Finset β) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rwa [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at this

variable {α : Type} [DecidableEq α]

/-! ### Basic graph facts -/

theorem mem_nbr {K : TG α} {v w : Fin 3 × α} : w ∈ K.nbr v ↔ w ∈ K.V ∧ K.adj v w := by
  classical
  unfold TG.nbr; exact Finset.mem_filter

theorem mem_part {K : TG α} {i : Fin 3} {v : Fin 3 × α} : v ∈ K.part i ↔ v ∈ K.V ∧ v.1 = i := by
  unfold TG.part; exact Finset.mem_filter

theorem restrict_V (K : TG α) (W : Finset (Fin 3 × α)) : (K.restrict W).V = W := rfl

theorem restrict_adj (K : TG α) (W : Finset (Fin 3 × α)) : (K.restrict W).adj = K.adj := rfl

theorem deg_def (K : TG α) (v : Fin 3 × α) : K.deg v = (K.nbr v).card := rfl

theorem sw_mem {K : TG α} {s : Fin 3 × α} (h : K.IsSwitch s) : s ∈ K.V := by
  unfold TG.IsSwitch at h; exact h.1

theorem sum_parts (K : TG α) (g : Fin 3 × α → ℚ) :
    ∑ v ∈ K.V, g v = ∑ i : Fin 3, ∑ v ∈ K.part i, g v :=
  (Finset.sum_fiberwise K.V Prod.fst g).symm

theorem good_restrict {K : TG α} (hK : K.Good) {W : Finset (Fin 3 × α)} (hW : W ⊆ K.V) :
    (K.restrict W).Good where
  symm := hK.symm
  ne_part := hK.ne_part
  ne_label := hK.ne_label
  switch := fun v hv w₁ hw₁ w₂ hw₂ h₁ h₂ h₁₂ => by
    obtain ⟨e, h3⟩ := hK.switch v (hW hv) w₁ (hW hw₁) w₂ (hW hw₂) h₁ h₂ h₁₂
    exact ⟨e, fun w₃ hw₃ h => h3 w₃ (hW hw₃) h⟩
  label := fun v hv w₁ hw₁ w₂ hw₂ h₁ h₂ h₁₂ z hz₁ hz₂ =>
    hK.label v (hW hv) w₁ (hW hw₁) w₂ (hW hw₂) h₁ h₂ h₁₂ z (hW hz₁) (hW hz₂)
  sym_label := fun i j r s hij h₁ h₂ h₃ h₄ =>
    hK.sym_label i j r s hij (hW h₁) (hW h₂) (hW h₃) (hW h₄)

/-- A switch forces all three parts to be nonempty. -/
theorem parts_pos {K : TG α} (hK : K.Good) {s : Fin 3 × α} (hs : K.IsSwitch s) (i : Fin 3) :
    1 ≤ (K.part i).card := by
  obtain ⟨hsV, w₁, hw₁, w₂, hw₂, h₁, h₂, h₁₂⟩ := hs
  show 0 < (K.part i).card
  apply Finset.card_pos.2
  rcases fin3_cover s.1 w₁.1 w₂.1 i (hK.ne_part _ _ h₁) (hK.ne_part _ _ h₂) h₁₂ with h | h | h
  · exact ⟨s, mem_part.2 ⟨hsV, h.symm⟩⟩
  · exact ⟨w₁, mem_part.2 ⟨hw₁, h.symm⟩⟩
  · exact ⟨w₂, mem_part.2 ⟨hw₂, h.symm⟩⟩

theorem l22_noswitch (hL : L22) {K : TG α} (hK : K.Good) (hns : ∀ v ∈ K.V, ¬ K.IsSwitch v) :
    2 < K.Φ := by
  have h := hL K hK.symm hK.ne_part hns K.V.card (fun i => Finset.card_filter_le _ _)
  have : (0:ℚ) < 1 / ((K.V.card : ℚ) + 1) := by positivity
  linarith

/-! ### Deleting the isolated vertices (Lemma 2.1, all at once) -/

noncomputable def Kp (K : TG α) : TG α := K.restrict (K.V.filter (fun v => ¬ K.deg v = 0))

noncomputable def kk (K : TG α) (i : Fin 3) : ℕ := ((K.part i).filter (fun v => K.deg v = 0)).card

theorem Kp_V (K : TG α) : (Kp K).V = K.V.filter (fun v => ¬ K.deg v = 0) := rfl

theorem Kp_nbr {K : TG α} (hK : K.Good) {v : Fin 3 × α} (hv : v ∈ K.V) :
    (Kp K).nbr v = K.nbr v := by
  ext w
  rw [mem_nbr, mem_nbr, Kp_V, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hw, -⟩, h⟩; exact ⟨hw, h⟩
  · rintro ⟨hw, h⟩
    refine ⟨⟨hw, ?_⟩, h⟩
    rw [deg_def]
    exact Finset.card_ne_zero_of_mem (mem_nbr.2 ⟨hv, hK.symm _ _ h⟩)

theorem Kp_deg {K : TG α} (hK : K.Good) {v : Fin 3 × α} (hv : v ∈ K.V) :
    (Kp K).deg v = K.deg v := by
  rw [deg_def, deg_def, Kp_nbr hK hv]

theorem Kp_part (K : TG α) (i : Fin 3) :
    (Kp K).part i = (K.part i).filter (fun v => ¬ K.deg v = 0) := by
  ext v
  simp only [mem_part, Kp_V, Finset.mem_filter]
  tauto

theorem Kp_good {K : TG α} (hK : K.Good) : (Kp K).Good :=
  good_restrict hK (Finset.filter_subset _ _)

theorem Kp_noiso {K : TG α} (hK : K.Good) : ∀ v ∈ (Kp K).V, 0 < (Kp K).deg v := by
  intro v hv
  rw [Kp_V, Finset.mem_filter] at hv
  rw [Kp_deg hK hv.1]
  exact Nat.pos_of_ne_zero hv.2

theorem part_card (K : TG α) (i : Fin 3) :
    (K.part i).card = ((Kp K).part i).card + kk K i := by
  rw [Kp_part, kk]
  have := Finset.card_filter_add_card_filter_not (s := K.part i) (fun v => K.deg v = 0)
  omega

theorem sum_part_split {K : TG α} (hK : K.Good) (i : Fin 3) :
    ∑ v ∈ K.part i, (1:ℚ) / ((K.deg v : ℚ) + 1) =
      ∑ v ∈ (Kp K).part i, (1:ℚ) / (((Kp K).deg v : ℚ) + 1) + (kk K i : ℚ) := by
  have h := Finset.sum_filter_add_sum_filter_not (K.part i) (fun v => K.deg v = 0)
    (fun v => (1:ℚ) / ((K.deg v : ℚ) + 1))
  have h1 : ∑ v ∈ (K.part i).filter (fun v => K.deg v = 0), (1:ℚ) / ((K.deg v : ℚ) + 1) =
      (kk K i : ℚ) := by
    rw [kk, Finset.sum_congr rfl (g := fun _ => (1:ℚ)), Finset.sum_const, nsmul_eq_mul, mul_one]
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [hv.2]; norm_num
  have h2 : ∑ v ∈ (Kp K).part i, (1:ℚ) / (((Kp K).deg v : ℚ) + 1) =
      ∑ v ∈ (K.part i).filter (fun v => ¬ K.deg v = 0), (1:ℚ) / ((K.deg v : ℚ) + 1) := by
    rw [Kp_part]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter, mem_part] at hv
    rw [Kp_deg hK hv.1.1]
  rw [← h, h1, h2]; ring

theorem phi_parts (K : TG α) : K.Φ = ∑ i : Fin 3, ((1:ℚ) / (((K.part i).card : ℚ) + 1) +
    (1 / 2) * ∑ v ∈ K.part i, (1:ℚ) / ((K.deg v : ℚ) + 1)) := by
  unfold TG.Φ
  rw [sum_parts K (fun v => (1:ℚ) / ((K.deg v : ℚ) + 1)), Finset.sum_add_distrib, Finset.mul_sum]

theorem phi_iso {K : TG α} (hK : K.Good) :
    K.Φ = (Kp K).Φ + ∑ i : Fin 3, Qf (((Kp K).part i).card) (kk K i) := by
  rw [phi_parts K, phi_parts (Kp K)]
  simp only [sum_part_split hK, part_card K, Nat.cast_add, Qf]
  simp only [Fin.sum_univ_three]
  ring

theorem iso_eq (K : TG α) : K.isoCount = (K.V.filter (fun v => K.deg v = 0)).card := by
  unfold TG.isoCount
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]

theorem iso_sum (K : TG α) : (K.isoCount : ℚ) = ∑ i : Fin 3, (kk K i : ℚ) := by
  rw [iso_eq, Finset.natCast_card_filter, sum_parts K]
  apply Finset.sum_congr rfl
  intro i _
  rw [kk, Finset.natCast_card_filter]

theorem noiso_of_iso0 {K : TG α} (h : K.isoCount = 0) : ∀ v ∈ K.V, 0 < K.deg v := by
  intro v hv
  rw [iso_eq, Finset.card_eq_zero] at h
  have hm : v ∉ K.V.filter (fun v => K.deg v = 0) := by rw [h]; exact Finset.notMem_empty v
  rw [Finset.mem_filter] at hm
  exact Nat.pos_of_ne_zero (fun h0 => hm ⟨hv, h0⟩)

/-! ### Switch structure (Lemma 2.3 consequences) -/

theorem sw_targets {K : TG α} (hK : K.Good) {s : Fin 3 × α} (hs : K.IsSwitch s) {j l : Fin 3}
    (hj : j ≠ s.1) (hl : l ≠ s.1) (hjl : j ≠ l) :
    ∃ y, (j, y) ∈ K.V ∧ (l, y) ∈ K.V ∧ K.adj s (j, y) ∧ K.adj s (l, y) ∧
      ∀ w ∈ K.V, K.adj s w → w = (j, y) ∨ w = (l, y) := by
  obtain ⟨hsV, ⟨a₁, z₁⟩, hw₁, ⟨a₂, z₂⟩, hw₂, h₁, h₂, h₁₂⟩ := hs
  obtain ⟨hlab, hall⟩ := hK.switch s hsV _ hw₁ _ hw₂ h₁ h₂ h₁₂
  have n₁ : a₁ ≠ s.1 := fun h => hK.ne_part s _ h₁ h.symm
  have n₂ : a₂ ≠ s.1 := fun h => hK.ne_part s _ h₂ h.symm
  have e : z₁ = z₂ := hlab
  have h12' : a₁ ≠ a₂ := h₁₂
  subst e
  rcases fin3_pair s.1 j l a₁ a₂ hj hl hjl n₁ n₂ h12' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hw₁, hw₂, h₁, h₂, hall⟩
  · exact ⟨_, hw₂, hw₁, h₂, h₁, fun w hw h => (hall w hw h).symm⟩

theorem sw_label {K : TG α} (hK : K.Good) {s : Fin 3 × α} (hsV : s ∈ K.V) {j l : Fin 3}
    (hjl : j ≠ l) {y y' : α} (h1 : (j, y) ∈ K.V) (h2 : (l, y) ∈ K.V) (a1 : K.adj s (j, y))
    (a2 : K.adj s (l, y)) (h1' : (j, y') ∈ K.V) (h2' : (l, y') ∈ K.V) (hne : y ≠ y') :
    s.2 = y' := by
  rcases hK.label s hsV _ h1 _ h2 a1 a2 hjl y' h1' h2' with h | h
  · exact h.symm
  · exact absurd h.symm hne

theorem three_sw {K : TG α} (hK : K.Good) {j l : Fin 3} (hjl : j ≠ l) {s₁ s₂ s₃ : Fin 3 × α}
    (hp12 : s₁.1 = s₂.1) (hp13 : s₁.1 = s₃.1) (n12 : s₁ ≠ s₂) (n13 : s₁ ≠ s₃) (n23 : s₂ ≠ s₃)
    (v1 : s₁ ∈ K.V) (v2 : s₂ ∈ K.V) (v3 : s₃ ∈ K.V) {y₁ y₂ y₃ : α}
    (b1 : (j, y₁) ∈ K.V) (c1 : (l, y₁) ∈ K.V) (d1 : K.adj s₁ (j, y₁)) (e1 : K.adj s₁ (l, y₁))
    (b2 : (j, y₂) ∈ K.V) (c2 : (l, y₂) ∈ K.V) (d2 : K.adj s₂ (j, y₂)) (e2 : K.adj s₂ (l, y₂))
    (b3 : (j, y₃) ∈ K.V) (c3 : (l, y₃) ∈ K.V) (d3 : K.adj s₃ (j, y₃)) (e3 : K.adj s₃ (l, y₃)) :
    y₁ = y₂ := by
  by_contra hne
  have x1 : s₁.2 = y₂ := sw_label hK v1 hjl b1 c1 d1 e1 b2 c2 hne
  have x2 : s₂.2 = y₁ := sw_label hK v2 hjl b2 c2 d2 e2 b1 c1 (Ne.symm hne)
  by_cases h31 : y₃ = y₁
  · have x3 : s₃.2 = y₂ :=
      sw_label hK v3 hjl b3 c3 d3 e3 b2 c2 (fun h => hne (h31.symm.trans h))
    exact n13 (Prod.ext hp13 (x1.trans x3.symm))
  · have x3 : s₃.2 = y₁ := sw_label hK v3 hjl b3 c3 d3 e3 b1 c1 h31
    exact n23 (Prod.ext (hp12.symm.trans hp13) (x2.trans x3.symm))

/-! ### Deleting one switch (Lemma 2.4, one step) -/

theorem nbr_erase (K : TG α) (s v : Fin 3 × α) :
    (K.restrict (K.V.erase s)).nbr v = (K.nbr v).erase s := by
  ext w
  simp only [mem_nbr, Finset.mem_erase, restrict_V, restrict_adj]
  tauto

theorem part_erase (K : TG α) (s : Fin 3 × α) (i : Fin 3) :
    (K.restrict (K.V.erase s)).part i = (K.part i).erase s := by
  ext w
  simp only [mem_part, Finset.mem_erase, restrict_V]
  tauto

theorem swdel {K : TG α} (hK : K.Good) (hno : ∀ v ∈ K.V, 0 < K.deg v)
    {s₁ s₂ s₃ : Fin 3 × α} (hs1 : K.IsSwitch s₁) (hs2 : K.IsSwitch s₂) (hs3 : K.IsSwitch s₃)
    (hp12 : s₁.1 = s₂.1) (hp13 : s₁.1 = s₃.1) (n12 : s₁ ≠ s₂) (n13 : s₁ ≠ s₃) (n23 : s₂ ≠ s₃) :
    (K.restrict (K.V.erase s₁)).Good ∧
    (∀ v ∈ (K.restrict (K.V.erase s₁)).V, 0 < (K.restrict (K.V.erase s₁)).deg v) ∧
    (K.restrict (K.V.erase s₁)).Φ ≤ K.Φ ∧
    (K.restrict (K.V.erase s₁)).IsSwitch s₂ ∧ (K.restrict (K.V.erase s₁)).IsSwitch s₃ := by
  obtain ⟨j, l, hj, hl, hjl⟩ := fin3_other s₁.1
  have v1 := sw_mem hs1
  have v2 := sw_mem hs2
  have v3 := sw_mem hs3
  obtain ⟨y₁, b1, c1, d1, e1, f1⟩ := sw_targets hK hs1 hj hl hjl
  obtain ⟨y₂, b2, c2, d2, e2, -⟩ :=
    sw_targets hK hs2 (by rw [← hp12]; exact hj) (by rw [← hp12]; exact hl) hjl
  obtain ⟨y₃, b3, c3, d3, e3, -⟩ :=
    sw_targets hK hs3 (by rw [← hp13]; exact hj) (by rw [← hp13]; exact hl) hjl
  have q2 : y₁ = y₂ := three_sw hK hjl hp12 hp13 n12 n13 n23 v1 v2 v3
    b1 c1 d1 e1 b2 c2 d2 e2 b3 c3 d3 e3
  have q3 : y₁ = y₃ := three_sw hK hjl hp13 hp12 n13 n12 (Ne.symm n23) v1 v3 v2
    b1 c1 d1 e1 b3 c3 d3 e3 b2 c2 d2 e2
  rw [← q2] at d2 e2
  rw [← q3] at d3 e3
  have ht1 : 3 ≤ K.deg (j, y₁) := by
    rw [deg_def]
    exact three_le_card (mem_nbr.2 ⟨v1, hK.symm _ _ d1⟩) (mem_nbr.2 ⟨v2, hK.symm _ _ d2⟩)
      (mem_nbr.2 ⟨v3, hK.symm _ _ d3⟩) n12 n13 n23
  have ht2 : 3 ≤ K.deg (l, y₁) := by
    rw [deg_def]
    exact three_le_card (mem_nbr.2 ⟨v1, hK.symm _ _ e1⟩) (mem_nbr.2 ⟨v2, hK.symm _ _ e2⟩)
      (mem_nbr.2 ⟨v3, hK.symm _ _ e3⟩) n12 n13 n23
  have ht12 : (j, y₁) ≠ (l, y₁) := fun h => hjl (congrArg Prod.fst h)
  have hns1 : K.nbr s₁ = {(j, y₁), (l, y₁)} := by
    ext w
    rw [mem_nbr, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, h⟩; exact f1 w hw h
    · rintro (rfl | rfl)
      · exact ⟨b1, d1⟩
      · exact ⟨c1, e1⟩
  have hdeg1 : K.deg s₁ = 2 := by
    rw [deg_def, hns1]; exact Finset.card_pair_eq_two_iff.2 ht12
  have degK' : ∀ v, (K.restrict (K.V.erase s₁)).deg v = ((K.nbr v).erase s₁).card := fun v => by
    rw [deg_def, nbr_erase]
  have deg_other : ∀ v ∈ K.V, v ≠ (j, y₁) → v ≠ (l, y₁) →
      (K.restrict (K.V.erase s₁)).deg v = K.deg v := by
    intro v hv h1 h2
    rw [degK', Finset.erase_eq_of_notMem, deg_def]
    intro hm
    rcases f1 v hv (hK.symm _ _ (mem_nbr.1 hm).2) with h | h
    · exact h1 h
    · exact h2 h
  have dt1 : (K.restrict (K.V.erase s₁)).deg (j, y₁) + 1 = K.deg (j, y₁) := by
    rw [degK', Finset.card_erase_add_one (mem_nbr.2 ⟨v1, hK.symm _ _ d1⟩), deg_def]
  have dt2 : (K.restrict (K.V.erase s₁)).deg (l, y₁) + 1 = K.deg (l, y₁) := by
    rw [degK', Finset.card_erase_add_one (mem_nbr.2 ⟨v1, hK.symm _ _ e1⟩), deg_def]
  refine ⟨good_restrict hK (Finset.erase_subset _ _), ?_, ?_, ?_, ?_⟩
  · -- no isolated vertex
    intro v hv
    have hv' : v ∈ K.V := Finset.mem_of_mem_erase (show v ∈ K.V.erase s₁ from hv)
    by_cases h1 : v = (j, y₁)
    · subst h1; omega
    · by_cases h2 : v = (l, y₁)
      · subst h2; omega
      · rw [deg_other v hv' h1 h2]; exact hno v hv'
  · -- Φ does not increase
    have hpart : ∀ i, i ≠ s₁.1 → (K.restrict (K.V.erase s₁)).part i = K.part i := by
      intro i hi
      rw [part_erase, Finset.erase_eq_of_notMem]
      intro hm; exact hi (mem_part.1 hm).2.symm
    have hi1 : s₁ ∈ K.part s₁.1 := mem_part.2 ⟨v1, rfl⟩
    have hcard : ((K.restrict (K.V.erase s₁)).part s₁.1).card + 1 = (K.part s₁.1).card := by
      rw [part_erase]; exact Finset.card_erase_add_one hi1
    have hcard3 : 3 ≤ (K.part s₁.1).card :=
      three_le_card hi1 (mem_part.2 ⟨v2, hp12.symm⟩) (mem_part.2 ⟨v3, hp13.symm⟩) n12 n13 n23
    have hP : ∑ i : Fin 3, (1:ℚ) / ((((K.restrict (K.V.erase s₁)).part i).card : ℚ) + 1) =
        ∑ i : Fin 3, (1:ℚ) / (((K.part i).card : ℚ) + 1) +
        ((1:ℚ) / ((((K.restrict (K.V.erase s₁)).part s₁.1).card : ℚ) + 1) -
          1 / (((K.part s₁.1).card : ℚ) + 1)) :=
      sum3_single (fun i => (1:ℚ) / ((((K.restrict (K.V.erase s₁)).part i).card : ℚ) + 1))
        (fun i => (1:ℚ) / (((K.part i).card : ℚ) + 1)) s₁.1
        (fun i hi => by simp only [hpart i hi])
    have c0 : ((K.part s₁.1).card : ℚ) = (((K.restrict (K.V.erase s₁)).part s₁.1).card : ℚ) + 1 := by
      exact_mod_cast hcard.symm
    rw [c0] at hP
    have hS : ∑ v ∈ K.V, (1:ℚ) / ((K.deg v : ℚ) + 1) =
        1 / 3 + ∑ v ∈ K.V.erase s₁, (1:ℚ) / ((K.deg v : ℚ) + 1) := by
      rw [← Finset.add_sum_erase K.V (fun v => (1:ℚ) / ((K.deg v : ℚ) + 1)) v1]
      simp only [hdeg1]; norm_num
    have t1E : (j, y₁) ∈ K.V.erase s₁ := Finset.mem_erase.2 ⟨fun h => hj (congrArg Prod.fst h), b1⟩
    have t2E : (l, y₁) ∈ K.V.erase s₁ := Finset.mem_erase.2 ⟨fun h => hl (congrArg Prod.fst h), c1⟩
    have hS' : ∑ v ∈ K.V.erase s₁, (1:ℚ) / (((K.restrict (K.V.erase s₁)).deg v : ℚ) + 1) =
        ∑ v ∈ K.V.erase s₁, (1:ℚ) / ((K.deg v : ℚ) + 1) +
        ((1:ℚ) / (((K.restrict (K.V.erase s₁)).deg (j, y₁) : ℚ) + 1) -
          1 / ((K.deg (j, y₁) : ℚ) + 1)) +
        ((1:ℚ) / (((K.restrict (K.V.erase s₁)).deg (l, y₁) : ℚ) + 1) -
          1 / ((K.deg (l, y₁) : ℚ) + 1)) :=
      sum_two (K.V.erase s₁) (fun v => (1:ℚ) / (((K.restrict (K.V.erase s₁)).deg v : ℚ) + 1))
        (fun v => (1:ℚ) / ((K.deg v : ℚ) + 1)) _ _ ht12 t1E t2E
        (fun c hc h1 h2 => by simp only [deg_other c (Finset.mem_of_mem_erase hc) h1 h2])
    have c1' : (K.deg (j, y₁) : ℚ) = ((K.restrict (K.V.erase s₁)).deg (j, y₁) : ℚ) + 1 := by
      exact_mod_cast dt1.symm
    have c2' : (K.deg (l, y₁) : ℚ) = ((K.restrict (K.V.erase s₁)).deg (l, y₁) : ℚ) + 1 := by
      exact_mod_cast dt2.symm
    rw [c1', c2'] at hS'
    have n0 := num_step ((K.restrict (K.V.erase s₁)).part s₁.1).card (by omega)
    have n1 := num_step ((K.restrict (K.V.erase s₁)).deg (j, y₁)) (by omega)
    have n2 := num_step ((K.restrict (K.V.erase s₁)).deg (l, y₁)) (by omega)
    unfold TG.Φ
    rw [restrict_V]
    linarith
  · -- s₂ stays a switch
    obtain ⟨-, w₁, hw₁, w₂, hw₂, a₁, a₂, a₁₂⟩ := hs2
    refine ⟨Finset.mem_erase.2 ⟨Ne.symm n12, v2⟩, w₁, ?_, w₂, ?_, a₁, a₂, a₁₂⟩
    · exact Finset.mem_erase.2 ⟨fun h => hK.ne_part s₂ w₁ a₁ (by rw [h, hp12]), hw₁⟩
    · exact Finset.mem_erase.2 ⟨fun h => hK.ne_part s₂ w₂ a₂ (by rw [h, hp12]), hw₂⟩
  · -- s₃ stays a switch
    obtain ⟨-, w₁, hw₁, w₂, hw₂, a₁, a₂, a₁₂⟩ := hs3
    refine ⟨Finset.mem_erase.2 ⟨Ne.symm n13, v3⟩, w₁, ?_, w₂, ?_, a₁, a₂, a₁₂⟩
    · exact Finset.mem_erase.2 ⟨fun h => hK.ne_part s₃ w₁ a₁ (by rw [h, hp13]), hw₁⟩
    · exact Finset.mem_erase.2 ⟨fun h => hK.ne_part s₃ w₂ a₂ (by rw [h, hp13]), hw₂⟩

/-! ### Graphs without isolated vertices (pruning + cores) -/

theorem NI (hC0 : Core0) (hC1 : Core1) (hC2 : Core2) :
    ∀ (n : ℕ) (K : TG α), K.V.card = n → K.Good → (∀ v ∈ K.V, 0 < K.deg v) →
      23 / 12 < K.Φ ∧ (K.Φ < 2 → K.DefStruct) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hn hK hno
    classical
    by_cases h3 : ∃ i, 3 ≤ K.swCount i
    · obtain ⟨i, hi⟩ := h3
      unfold TG.swCount at hi
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card_iff.1 (Nat.lt_of_lt_of_le (by norm_num) hi)
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      have pa := (mem_part.1 ha1).2
      have pb := (mem_part.1 hb1).2
      have pc := (mem_part.1 hc1).2
      obtain ⟨g1, g2, g3, g4, g5⟩ :=
        swdel hK hno ha2 hb2 hc2 (pa.trans pb.symm) (pa.trans pc.symm) hab hac hbc
      have hlt : (K.restrict (K.V.erase a)).V.card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem (sw_mem ha2)
      obtain ⟨ih1, ih2⟩ := ih _ hlt _ rfl g1 g2
      refine ⟨lt_of_lt_of_le ih1 g3, fun hlt2 => ?_⟩
      obtain ⟨i', j', k', x, y, -, -, -, -, -, -, -, -, -, -, huniq, -⟩ :=
        ih2 (lt_of_le_of_lt g3 hlt2)
      exact (hbc ((huniq b g4).trans (huniq c g5).symm)).elim
    · push_neg at h3
      have hcore : CoreHyp K := ⟨hK, hno, fun i => by have := h3 i; omega⟩
      rcases (by omega : K.numActive = 0 ∨ K.numActive = 1 ∨ 2 ≤ K.numActive) with h | h | h
      · have := hC0 K hcore h
        exact ⟨by linarith, fun h' => absurd h' (not_lt.2 this)⟩
      · exact hC1 K hcore h
      · have := hC2 K hcore h
        exact ⟨by linarith, fun h' => absurd h' (not_lt.2 this)⟩

/-! ### Lemma 3.5 and Lemma 3.7 -/

theorem lt1 (hC0 : Core0) (hC1 : Core1) (hC2 : Core2) : LT1 := by
  intro β _ K hK
  have hP := phi_iso hK
  have hq : 0 ≤ ∑ i : Fin 3, Qf (((Kp K).part i).card) (kk K i) :=
    Finset.sum_nonneg (fun i _ => q_nonneg _ _)
  have := (NI hC0 hC1 hC2 _ (Kp K) rfl (Kp_good hK) (Kp_noiso hK)).1
  linarith

theorem lt2 (hL : L22) (hC0 : Core0) (hC1 : Core1) (hC2 : Core2) : LT2 := by
  intro β _ K hK hlt
  have hP := phi_iso hK
  have hNI := NI hC0 hC1 hC2 _ (Kp K) rfl (Kp_good hK) (Kp_noiso hK)
  have hq0 : 0 ≤ ∑ i : Fin 3, Qf (((Kp K).part i).card) (kk K i) :=
    Finset.sum_nonneg (fun i _ => q_nonneg _ _)
  by_cases hsw : ∃ v ∈ (Kp K).V, (Kp K).IsSwitch v
  · obtain ⟨v, -, hv⟩ := hsw
    have hpos := parts_pos (Kp_good hK) hv
    have hq : ∑ i : Fin 3, (kk K i : ℚ) / 3 ≤ ∑ i : Fin 3, Qf (((Kp K).part i).card) (kk K i) :=
      Finset.sum_le_sum (fun i _ => q_one _ _ (hpos i))
    rw [← Finset.sum_div, ← iso_sum] at hq
    have hlt1 : (K.isoCount : ℚ) < 1 := by linarith [hNI.1]
    have h0 : K.isoCount = 0 := by
      have : K.isoCount < 1 := by exact_mod_cast hlt1
      omega
    exact (NI hC0 hC1 hC2 _ K rfl hK (noiso_of_iso0 h0)).2 hlt
  · push_neg at hsw
    have := l22_noswitch hL (Kp_good hK) hsw
    linarith

theorem lt3 (hL : L22) (hC0 : Core0) (hC1 : Core1) (hC2 : Core2) : LT3 := by
  intro β _ K hK hsz
  by_cases h0 : K.isoCount = 0
  · rw [h0, Nat.cast_zero, zero_div, add_zero]
    by_contra hc
    push_neg at hc
    obtain ⟨i, j, k, x, y, -, -, -, -, -, -, -, -, hk, -⟩ :=
      (NI hC0 hC1 hC2 _ K rfl hK (noiso_of_iso0 h0)).2 hc
    have := hsz k
    rw [hk, Finset.card_singleton] at this
    omega
  · have hP := phi_iso hK
    have hI1 : (1:ℚ) ≤ K.isoCount := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    by_cases hsw : ∃ v ∈ (Kp K).V, (Kp K).IsSwitch v
    · obtain ⟨v, -, hv⟩ := hsw
      have hNI := NI hC0 hC1 hC2 _ (Kp K) rfl (Kp_good hK) (Kp_noiso hK)
      have hpos := parts_pos (Kp_good hK) hv
      have hq : ∑ i : Fin 3, (kk K i : ℚ) / 3 ≤
          ∑ i : Fin 3, Qf (((Kp K).part i).card) (kk K i) :=
        Finset.sum_le_sum (fun i _ => q_one _ _ (hpos i))
      rw [← Finset.sum_div, ← iso_sum] at hq
      linarith [hNI.1]
    · push_neg at hsw
      have hL' := l22_noswitch hL (Kp_good hK) hsw
      have hq : ∑ i : Fin 3, (kk K i : ℚ) / 6 ≤
          ∑ i : Fin 3, Qf (((Kp K).part i).card) (kk K i) :=
        Finset.sum_le_sum (fun i _ => q_two _ _ (by have := hsz i; rw [part_card] at this; exact this))
      rw [← Finset.sum_div, ← iso_sum] at hq
      linarith

theorem main : L22 → Core0 → Core1 → Core2 → LT1 ∧ LT2 ∧ LT3 :=
  fun hL h0 h1 h2 => ⟨lt1 h0 h1 h2, lt2 hL h0 h1 h2, lt3 hL h0 h1 h2⟩

end E643Z.AS



/-! # Block TB: the abstract type B transfer (Zhang, proof of Lemma 4.1, (4.4)-(4.5)) -/

namespace E643Z.TB

open Finset TG

/-! ## Numerical lemmas -/

theorem num_psi (h : ℕ) : (1:ℚ)/(((h+1:ℕ):ℚ)+1) - 1/((h:ℚ)+1) ≤ 0 := by
  have : (1:ℚ)/(((h+1:ℕ):ℚ)+1) ≤ 1/((h:ℚ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  linarith

theorem num_unch (d : ℕ) :
    (0:ℚ) - (if d = 0 then (1:ℚ) else 0)/6 - 1/2*(1/(((d+1:ℕ):ℚ)+1) - 1/((d:ℚ)+1)) ≤ 1/12 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · rw [if_neg (by omega)]
    have h1 : (1:ℚ) ≤ d := by exact_mod_cast hd
    have e : (1:ℚ)/(((d+1:ℕ):ℚ)+1) - 1/((d:ℚ)+1) = -(1/(((d:ℚ)+1)*((d:ℚ)+2))) := by
      push_cast
      field_simp
      ring
    have h6 : (1:ℚ)/(((d:ℚ)+1)*((d:ℚ)+2)) ≤ 1/6 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    rw [e]
    linarith

theorem num_ch (d h : ℕ) (δ : ℚ) (hd : d ≤ h) (h0 : 0 ≤ δ) (hne : δ ≠ 0)
    (hδ : δ < 1/12 - 1/(2*(((d+1:ℕ):ℚ)+1))) :
    δ - (if d = 0 then (1:ℚ) else 0)/6 - 1/2*(1/(((d+1:ℕ):ℚ)+1) - 1/((d:ℚ)+1)) ≤
      1/12 + (1/(((h+1:ℕ):ℚ)+1) - 1/((h:ℚ)+1)) := by
  have hpos : 0 < δ := lt_of_le_of_ne h0 (Ne.symm hne)
  have d5 : 5 ≤ d := by
    by_contra hlt
    push Not at hlt
    interval_cases d <;> norm_num at hδ <;> linarith
  rw [if_neg (by omega)]
  have hD : (5:ℚ) ≤ d := by exact_mod_cast d5
  have hDH : (d:ℚ) ≤ h := by exact_mod_cast hd
  have e1 : (1:ℚ)/(((d+1:ℕ):ℚ)+1) - 1/((d:ℚ)+1) = -(1/(((d:ℚ)+1)*((d:ℚ)+2))) := by
    push_cast
    field_simp
    ring
  have e2 : (1:ℚ)/(((h+1:ℕ):ℚ)+1) - 1/((h:ℚ)+1) = -(1/(((h:ℚ)+1)*((h:ℚ)+2))) := by
    push_cast
    field_simp
    ring
  have e3 : (1:ℚ)/(2*(((d+1:ℕ):ℚ)+1)) = (1/((d:ℚ)+2))/2 := by
    push_cast
    field_simp
    ring
  have i1 : (1:ℚ)/(((h:ℚ)+1)*((h:ℚ)+2)) ≤ 1/(((d:ℚ)+1)*((d:ℚ)+2)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have i2 : 3 * (1/(((d:ℚ)+1)*((d:ℚ)+2))) ≤ 1/((d:ℚ)+2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2]
  rw [e3] at hδ
  linarith

/-! ## Restriction -/

variable {α : Type} [DecidableEq α]

theorem good_restrict {K : TG α} (hG : K.Good) (W : Finset (Fin 3 × α)) (hW : W ⊆ K.V) :
    (K.restrict W).Good where
  symm := hG.symm
  ne_part := hG.ne_part
  ne_label := hG.ne_label
  switch := by
    intro v hv w₁ h1 w₂ h2 a1 a2 hne
    obtain ⟨hl, hr⟩ := hG.switch v (hW hv) w₁ (hW h1) w₂ (hW h2) a1 a2 hne
    exact ⟨hl, fun w₃ h3 a3 => hr w₃ (hW h3) a3⟩
  label := by
    intro v hv w₁ h1 w₂ h2 a1 a2 hne z hz1 hz2
    exact hG.label v (hW hv) w₁ (hW h1) w₂ (hW h2) a1 a2 hne z (hW hz1) (hW hz2)
  sym_label := by
    intro i j r s hij h1 h2 h3 h4
    exact hG.sym_label i j r s hij (hW h1) (hW h2) (hW h3) (hW h4)

theorem restrict_nbr (K : TG α) (S : Finset (Fin 3 × α)) (v : Fin 3 × α) :
    (K.restrict (K.V \ S)).nbr v = K.nbr v \ S := by
  ext w
  classical
  unfold TG.nbr
  rw [mem_filter, mem_sdiff, mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(mem_sdiff.mp h1).1, h2⟩, (mem_sdiff.mp h1).2⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨mem_sdiff.mpr ⟨h1, h3⟩, h2⟩⟩

theorem restrict_part (K : TG α) (S : Finset (Fin 3 × α)) (i : Fin 3) :
    (K.restrict (K.V \ S)).part i = K.part i \ S := by
  ext w
  simp only [TG.part, TG.restrict, mem_filter, mem_sdiff]
  tauto

/-- per-vertex quantity: δ minus the isolation bonus minus the vertex-term loss -/
noncomputable def gq (K : TG α) (S : Finset (Fin 3 × α)) (δ : Fin 3 × α → ℚ)
    (v : Fin 3 × α) : ℚ :=
  δ v - (if (K.nbr v \ S).card = 0 then (1:ℚ) else 0)/6 -
    1/2 * (1/((K.deg v:ℚ)+1) - 1/(((K.nbr v \ S).card:ℚ)+1))

/-- change of the part term of part `i` -/
noncomputable def psi (K : TG α) (S : Finset (Fin 3 × α)) (i : Fin 3) : ℚ :=
  1/(((K.part i).card:ℚ)+1) - 1/(((K.part i \ S).card:ℚ)+1)

theorem main : LT3 → TypeBAbs := by
  intro hLT3 α _ K hG S δ hsw hinj htgt hpart hδ0 hδ hch
  have hSV : S ⊆ K.V := fun s hs => (hsw s hs).1
  have tgt_part : ∀ s ∈ S, ∀ t ∈ K.V, K.adj s t → ∀ w ∈ K.V, K.adj t w → w.1 = s.1 := by
    intro s hs t ht hst w hw htw
    by_contra hne
    exact htgt s hs t ht hst ⟨ht, s, hSV hs, w, hw, hG.symm _ _ hst, htw, fun h => hne h.symm⟩
  have tgt_uniq : ∀ s ∈ S, ∀ t ∈ K.V, K.adj s t → ∀ s' ∈ S, K.adj s' t → s' = s := by
    intro s hs t ht hst s' hs' hs't
    exact hinj s' hs' s hs (tgt_part s hs t ht hst s' (hSV hs') (hG.symm _ _ hs't))
  have tgt_notS : ∀ s ∈ S, ∀ t ∈ K.V, K.adj s t → t ∉ S := by
    intro s hs t ht hst htS
    exact htgt s hs t ht hst (hsw t htS)
  have tgt_deg : ∀ s ∈ S, ∀ t ∈ K.V, K.adj s t → K.deg t = (K.nbr t \ S).card + 1 := by
    intro s hs t ht hst
    have hi : K.nbr t ∩ S = {s} := by
      ext w
      simp only [mem_inter, mem_singleton, TG.nbr, mem_filter]
      constructor
      · rintro ⟨⟨_, htw⟩, hwS⟩
        exact tgt_uniq s hs t ht hst w hwS (hG.symm _ _ htw)
      · rintro rfl
        exact ⟨⟨hSV hs, hG.symm _ _ hst⟩, hs⟩
    have := Finset.card_sdiff_add_card_inter (K.nbr t) S
    rw [hi, card_singleton] at this
    unfold TG.deg
    omega
  have tgt_le : ∀ s ∈ S, ∀ t ∈ K.V, K.adj s t →
      (K.nbr t \ S).card ≤ (K.part s.1 \ S).card := by
    intro s hs t ht hst
    apply card_le_card
    intro w hw
    simp only [TG.nbr, TG.part, mem_sdiff, mem_filter] at hw ⊢
    exact ⟨⟨hw.1.1, tgt_part s hs t ht hst w hw.1.1 hw.1.2⟩, hw.2⟩
  have part_card : ∀ s ∈ S, (K.part s.1).card = (K.part s.1 \ S).card + 1 := by
    intro s hs
    have hi : K.part s.1 ∩ S = {s} := by
      ext w
      simp only [mem_inter, mem_singleton, TG.part, mem_filter]
      constructor
      · rintro ⟨⟨_, h1⟩, hwS⟩
        exact hinj w hwS s hs h1
      · rintro rfl
        exact ⟨⟨hSV hs, rfl⟩, hs⟩
    have := Finset.card_sdiff_add_card_inter (K.part s.1) S
    rw [hi, card_singleton] at this
    omega
  have nbr_src : ∀ s ∈ S, ∃ w₁ w₂, w₁ ≠ w₂ ∧ K.nbr s = {w₁, w₂} := by
    intro s hs
    obtain ⟨hv, w₁, h1, w₂, h2, a1, a2, hne⟩ := hsw s hs
    obtain ⟨-, hr⟩ := hG.switch s hv w₁ h1 w₂ h2 a1 a2 hne
    refine ⟨w₁, w₂, fun h => hne (by rw [h]), ?_⟩
    ext w
    simp only [TG.nbr, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, a⟩
      exact hr w hw a
    · rintro (rfl | rfl)
      · exact ⟨h1, a1⟩
      · exact ⟨h2, a2⟩
  have src_deg : ∀ s ∈ S, K.deg s = 2 := by
    intro s hs
    unfold TG.deg
    exact Finset.card_eq_two.mpr (nbr_src s hs)
  have δS : ∀ v ∈ S, δ v = 0 := by
    intro v hv
    by_contra h
    obtain ⟨hvV, ⟨s, hs, hsv⟩, _⟩ := hδ v h
    exact tgt_notS s hs v hvV hsv hv
  -- per source
  have key1 : ∀ s ∈ S, ∑ t ∈ K.nbr s, gq K S δ t ≤ 1/6 + psi K S s.1 := by
    intro s hs
    have hb : ∀ t ∈ K.nbr s, gq K S δ t ≤ 1/12 ∧
        (δ t ≠ 0 → gq K S δ t ≤ 1/12 + psi K S s.1) := by
      intro t ht
      simp only [TG.nbr, mem_filter] at ht
      have hdeg := tgt_deg s hs t ht.1 ht.2
      have hle := tgt_le s hs t ht.1 ht.2
      have hpc := part_card s hs
      have hps : psi K S s.1 = 1/((((K.part s.1 \ S).card + 1 : ℕ):ℚ)+1) -
          1/(((K.part s.1 \ S).card:ℚ)+1) := by
        unfold psi
        rw [hpc]
      have hgt : gq K S δ t = δ t - (if (K.nbr t \ S).card = 0 then (1:ℚ) else 0)/6 -
          1/2 * (1/((((K.nbr t \ S).card + 1 : ℕ):ℚ)+1) - 1/(((K.nbr t \ S).card:ℚ)+1)) := by
        unfold gq
        rw [hdeg]
      have hpsi0 := num_psi (K.part s.1 \ S).card
      rw [hgt, hps]
      by_cases h0 : δ t = 0
      · have := num_unch (K.nbr t \ S).card
        rw [h0]
        exact ⟨this, fun h => (h rfl).elim⟩
      · have hc := hδ t h0
        rw [hdeg] at hc
        have := num_ch _ _ (δ t) hle (hδ0 t) h0 hc.2.2
        exact ⟨by linarith, fun _ => this⟩
    obtain ⟨w₁, w₂, hne, he⟩ := nbr_src s hs
    obtain ⟨t0, ht0V, hst0, hδt0⟩ := hch s hs
    have ht0 : t0 ∈ K.nbr s := by
      simp only [TG.nbr, mem_filter]
      exact ⟨ht0V, hst0⟩
    have h1 := hb w₁ (by rw [he]; exact mem_insert_self _ _)
    have h2 := hb w₂ (by rw [he]; exact mem_insert_of_mem (mem_singleton_self _))
    have hc := hb t0 ht0
    rw [he, sum_pair hne]
    rw [he, mem_insert, mem_singleton] at ht0
    rcases ht0 with rfl | rfl
    · linarith [h1.1, h2.1, hc.2 hδt0]
    · linarith [h1.1, h2.1, hc.2 hδt0]
  -- the targets
  have hT : S.biUnion K.nbr ⊆ K.V \ S := by
    intro t ht
    rw [mem_biUnion] at ht
    obtain ⟨s, hs, ht⟩ := ht
    simp only [TG.nbr, mem_filter] at ht
    exact mem_sdiff.mpr ⟨ht.1, tgt_notS s hs t ht.1 ht.2⟩
  have hdisj : (S : Set (Fin 3 × α)).PairwiseDisjoint K.nbr := by
    intro s hs s' hs' hne
    show Disjoint (K.nbr s) (K.nbr s')
    rw [disjoint_left]
    intro t ht ht'
    simp only [TG.nbr, mem_filter] at ht ht'
    exact hne (tgt_uniq s hs t ht.1 ht.2 s' hs' ht'.2).symm
  have hout : ∀ v ∈ (K.V \ S) \ S.biUnion K.nbr, gq K S δ v ≤ 0 := by
    intro v hv
    rw [mem_sdiff, mem_sdiff, mem_biUnion] at hv
    obtain ⟨⟨hvV, _⟩, hvT⟩ := hv
    have hnot : ∀ s ∈ S, ¬ K.adj s v := by
      intro s hs h
      apply hvT
      refine ⟨s, hs, ?_⟩
      simp only [TG.nbr, mem_filter]
      exact ⟨hvV, h⟩
    have hδv : δ v = 0 := by
      by_contra h
      obtain ⟨-, ⟨s, hs, hsv⟩, -⟩ := hδ v h
      exact hnot s hs hsv
    have hd : K.nbr v \ S = K.nbr v := by
      apply sdiff_eq_self_of_disjoint
      rw [disjoint_left]
      intro w hw hwS
      simp only [TG.nbr, mem_filter] at hw
      exact hnot w hwS (hG.symm _ _ hw.2)
    unfold gq
    rw [hδv, hd]
    unfold TG.deg
    split_ifs <;> norm_num
  have key : ∑ v ∈ K.V \ S, gq K S δ v ≤ ∑ s ∈ S, (1/6 + psi K S s.1) := by
    rw [← sum_sdiff hT]
    have h1 : ∑ v ∈ (K.V \ S) \ S.biUnion K.nbr, gq K S δ v ≤ 0 := sum_nonpos hout
    have h2 : ∑ v ∈ S.biUnion K.nbr, gq K S δ v ≤ ∑ s ∈ S, (1/6 + psi K S s.1) := by
      rw [sum_biUnion hdisj]
      exact sum_le_sum key1
    linarith
  have key2 : ∑ s ∈ S, psi K S s.1 = ∑ i, psi K S i := by
    rw [← Finset.sum_image (f := psi K S) (g := Prod.fst)
      (by intro x hx y hy h; exact hinj x hx y hy h)]
    apply Finset.sum_subset (subset_univ _)
    intro i _ hi
    have : K.part i \ S = K.part i := by
      apply sdiff_eq_self_of_disjoint
      rw [disjoint_left]
      intro w hw hwS
      apply hi
      rw [mem_image]
      simp only [TG.part, mem_filter] at hw
      exact ⟨w, hwS, hw.2⟩
    unfold psi
    rw [this, sub_self]
  -- assemble
  have hL := hLT3 (K.restrict (K.V \ S)) (good_restrict hG _ sdiff_subset)
    (fun i => by rw [restrict_part]; exact hpart i)
  have hΦ : K.Φ = ∑ i, 1/(((K.part i).card:ℚ)+1) + 1/2 * ∑ v ∈ K.V, 1/((K.deg v:ℚ)+1) := rfl
  have hΦ' : (K.restrict (K.V \ S)).Φ = ∑ i, 1/(((K.part i \ S).card:ℚ)+1) +
      1/2 * ∑ v ∈ K.V \ S, 1/(((K.nbr v \ S).card:ℚ)+1) := by
    unfold TG.Φ TG.deg
    simp only [restrict_part, restrict_nbr]
    rfl
  have hiso : ((K.restrict (K.V \ S)).isoCount : ℚ) =
      ∑ v ∈ K.V \ S, (if (K.nbr v \ S).card = 0 then (1:ℚ) else 0) := by
    rw [Finset.sum_boole]
    congr 1
    unfold TG.isoCount
    apply congrArg Finset.card
    ext v
    simp only [mem_filter, TG.deg, restrict_nbr]
    rfl
  rw [hΦ', hiso] at hL
  have hg : ∑ v ∈ K.V \ S, gq K S δ v = ∑ v ∈ K.V \ S, δ v -
      (∑ v ∈ K.V \ S, (if (K.nbr v \ S).card = 0 then (1:ℚ) else 0))/6 -
      1/2 * (∑ v ∈ K.V \ S, 1/((K.deg v:ℚ)+1) -
        ∑ v ∈ K.V \ S, 1/(((K.nbr v \ S).card:ℚ)+1)) := by
    unfold gq
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hS3 : ∑ v ∈ S, 1/((K.deg v:ℚ)+1) = S.card * (1/3) := by
    rw [Finset.sum_congr rfl (fun v hv => show (1:ℚ)/((K.deg v:ℚ)+1) = 1/3 by
      rw [src_deg v hv]; norm_num), sum_const, nsmul_eq_mul]
  have hkey2 : ∑ s ∈ S, (1/6 + psi K S s.1) = S.card * (1/6) +
      (∑ i, 1/(((K.part i).card:ℚ)+1) - ∑ i, 1/(((K.part i \ S).card:ℚ)+1)) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, key2]
    unfold psi
    rw [sum_sub_distrib]
  have hδV : ∑ t ∈ K.V, δ t = ∑ t ∈ K.V \ S, δ t := by
    have := sum_sdiff hSV (f := δ)
    rw [sum_eq_zero δS, add_zero] at this
    exact this.symm
  have hFV := (sum_sdiff hSV (f := fun v => 1/((K.deg v:ℚ)+1))).symm
  rw [hδV, hΦ]
  linarith

end E643Z.TB



namespace E643Z.DH

open Finset

lemma fin3_cases (i j k m : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    m = i ∨ m = j ∨ m = k := by
  revert i j k m; decide

lemma fin3_third (i j k m : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : m ≠ i) (h2 : m ≠ j) : m = k := by
  rcases fin3_cases i j k m hij hik hjk with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

section Lit
variable {α : Type} [DecidableEq α]

lemma erase1 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset α).erase a = {b, c} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2 | h2 | h2⟩
    · exact absurd h2 h1
    · exact Or.inl h2
    · exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨fun h => hab h.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨fun h => hac h.symm, Or.inr (Or.inr rfl)⟩

lemma erase2 {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2 | h2 | h2⟩
    · exact Or.inl h2
    · exact absurd h2 h1
    · exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨fun h => hbc h.symm, Or.inr (Or.inr rfl)⟩

lemma erase3 {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2 | h2 | h2⟩
    · exact Or.inl h2
    · exact Or.inr h2
    · exact absurd h2 h1
  · rintro (rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩

lemma perm_last (a b c : α) : ({a, b, c} : Finset α) = {b, c, a} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

lemma perm_first (a b c : α) : ({a, b, c} : Finset α) = {b, a, c} := insert_comm a b _

lemma card3 {a b c : α} (h : ({a, b, c} : Finset α).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h1 : ({b, c} : Finset α).card ≤ 2 := card_le_two
  have key : a ∉ ({b, c} : Finset α) := by
    intro ha; rw [insert_eq_of_mem ha] at h; omega
  have hbc : b ≠ c := by
    intro hbc
    rw [hbc, insert_eq_of_mem (mem_singleton_self c)] at h
    have h2 : ({a, c} : Finset α).card ≤ 2 := card_le_two
    omega
  refine ⟨fun hab => key ?_, fun hac => key ?_, hbc⟩
  · rw [hab]; exact mem_insert_self _ _
  · rw [hac]; exact mem_insert_of_mem (mem_singleton_self _)

end Lit

lemma codeg_erase {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α))
    (hU : IsUniform H 3) (E : Finset α) (hE : E ∈ H) (a : α) (ha : a ∈ E) :
    codeg H (E.erase a) =
      (univ.filter (fun s => s ∉ E ∧ insert s (E.erase a) ∈ H)).card + 1 := by
  unfold codeg
  have hset : H.filter (fun f => E.erase a ⊆ f) =
      insert E ((univ.filter (fun s => s ∉ E ∧ insert s (E.erase a) ∈ H)).image
        (fun s => insert s (E.erase a))) := by
    ext f
    simp only [mem_filter, mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hf, hsub⟩
      have hcf : f.card = 3 := hU f hf
      have hcE : (E.erase a).card = 2 := by rw [card_erase_of_mem ha, hU E hE]
      have h1 : (f \ E.erase a).card = 1 := by rw [card_sdiff_of_subset hsub]; omega
      obtain ⟨s, hs⟩ := card_eq_one.mp h1
      have hsin : s ∈ f \ E.erase a := by rw [hs]; exact mem_singleton_self s
      have hfs : f = insert s (E.erase a) := by
        ext z; constructor
        · intro hz
          by_cases hz' : z ∈ E.erase a
          · exact mem_insert_of_mem hz'
          · have hz2 : z ∈ f \ E.erase a := mem_sdiff.mpr ⟨hz, hz'⟩
            rw [hs, mem_singleton] at hz2
            rw [hz2]; exact mem_insert_self _ _
        · intro hz
          rcases mem_insert.mp hz with h | h
          · rw [h]; exact (mem_sdiff.mp hsin).1
          · exact hsub h
      have hsn : s ∉ E.erase a := (mem_sdiff.mp hsin).2
      by_cases hsE : s ∈ E
      · left
        have hsa : s = a := by
          by_contra hne; exact hsn (mem_erase.mpr ⟨hne, hsE⟩)
        rw [hfs, hsa, insert_erase ha]
      · right
        exact ⟨s, ⟨hsE, hfs ▸ hf⟩, hfs.symm⟩
    · rintro (h | ⟨s, ⟨_, hs⟩, h⟩)
      · rw [h]; exact ⟨hE, erase_subset a E⟩
      · rw [← h]; exact ⟨hs, subset_insert _ _⟩
  rw [hset, card_insert_of_notMem, card_image_of_injOn]
  · intro s hs t ht hst
    have hs' : s ∉ E := (mem_filter.mp (mem_coe.mp hs)).2.1
    have hmem : s ∈ insert t (E.erase a) := by
      have : s ∈ insert s (E.erase a) := mem_insert_self _ _
      simpa only [hst] using this
    rcases mem_insert.mp hmem with h | h
    · exact h
    · exact absurd (mem_of_mem_erase h) hs'
  · intro hmem
    obtain ⟨s, hs, heq⟩ := mem_image.mp hmem
    have hs' : s ∉ E := (mem_filter.mp hs).2.1
    exact hs' (heq ▸ mem_insert_self s _)

lemma part_card {α : Type} [DecidableEq α] [Fintype α] (H : Finset (Finset α))
    (e : Fin 3 → α) (m : Fin 3) :
    ((KE H e).part m).card = (univ.filter (fun s => s ∉ univ.image e ∧
      insert s ((univ.image e).erase (e m)) ∈ H)).card := by
  have h : (KE H e).part m = (univ.filter (fun s => s ∉ univ.image e ∧
      insert s ((univ.image e).erase (e m)) ∈ H)).image (fun s => (m, s)) := by
    ext ⟨a, s⟩
    simp only [TG.part, KE, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨s, h, rfl, rfl⟩
    · rintro ⟨t, h, rfl, rfl⟩; exact ⟨h, rfl⟩
  rw [h, card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]

theorem main : HBasic → LT2 → DefH := by
  intro hB hL α _ _ H hU hR E hE hch
  obtain ⟨a, b, c, hab, hac, hbc, hEabc⟩ := card_eq_three.mp (hU E hE)
  obtain ⟨e, hinj, himg⟩ : ∃ e : Fin 3 → α, Function.Injective e ∧ univ.image e = E := by
    refine ⟨![a, b, c], ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [hEabc]; ext z
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
  have hEH : univ.image e ∈ H := himg ▸ hE
  obtain ⟨hG, hC⟩ := hB H e hU hR hinj hEH
  rw [himg] at hC
  have hΦ : (KE H e).Φ < 2 := hC ▸ hch
  obtain ⟨i, j, k, x, y, hij, hik, hjk, hix, hjy, hky, haij, haik, hpk, hpj, hsw, hdef⟩ :=
    hL (KE H e) hG hΦ
  have hmemV : ∀ (m : Fin 3) (s : α), (m, s) ∈ (KE H e).V ↔
      s ∉ E ∧ insert s (E.erase (e m)) ∈ H := by
    intro m s; simp only [KE, mem_filter, mem_univ, true_and, himg]
  have hex : ∀ z ∈ E, ∃ m, e m = z := by
    intro z hz; rw [← himg] at hz; simpa using hz
  have hE3 : E = {e i, e j, e k} := by
    rw [← himg]; ext z; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨m, rfl⟩
      rcases fin3_cases i j k m hij hik hjk with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hij' : e i ≠ e j := hinj.ne hij
  have hik' : e i ≠ e k := hinj.ne hik
  have hjk' : e j ≠ e k := hinj.ne hjk
  have hEi : E.erase (e i) = {e j, e k} := by rw [hE3]; exact erase1 hij' hik'
  have hEj : E.erase (e j) = {e i, e k} := by rw [hE3]; exact erase2 hij' hjk'
  have hEk : E.erase (e k) = {e i, e j} := by rw [hE3]; exact erase3 hik' hjk'
  obtain ⟨hxE, hxH⟩ := (hmemV _ _).mp hix
  obtain ⟨hyE, hyjH⟩ := (hmemV _ _).mp hjy
  obtain ⟨_, hykH⟩ := (hmemV _ _).mp hky
  simp only [hEi] at hxH
  simp only [hEj] at hyjH
  simp only [hEk] at hykH
  obtain ⟨_, hxy, k1, hk1i, hk1j, hk1H⟩ := haij
  obtain ⟨_, _, k2, hk2i, hk2k, hk2H⟩ := haik
  have hk1 : k1 = k := fin3_third i j k k1 hij hik hjk hk1i hk1j
  have hk2 : k2 = j := by
    rcases fin3_cases i j k k2 hij hik hjk with h | h | h
    · exact absurd h hk2i
    · exact h
    · exact absurd h hk2k
  rw [hk1] at hk1H
  rw [hk2] at hk2H
  -- the triangle
  have hT1 : ({e i, e j, e k} : Finset α) ∈ H := hE3 ▸ hE
  have hT2 : ({x, e j, e k} : Finset α) ∈ H := hxH
  have hT3 : ({e i, e j, y} : Finset α) ∈ H := by
    rw [perm_last y (e i) (e j)] at hykH; exact hykH
  have hT4 : ({x, e j, y} : Finset α) ∈ H := by rw [perm_first]; exact hk2H
  have hT5 : ({e i, e k, y} : Finset α) ∈ H := by
    rw [perm_last y (e i) (e k)] at hyjH; exact hyjH
  have hT6 : ({x, e k, y} : Finset α) ∈ H := by rw [perm_first]; exact hk1H
  -- codegrees
  have hcodeg : ∀ m : Fin 3, codeg H (E.erase (e m)) = ((KE H e).part m).card + 1 := by
    intro m
    rw [codeg_erase H hU E hE (e m) (by rw [← himg]; exact mem_image_of_mem e (mem_univ m)),
      part_card, himg]
  have hcup : codeg H {e i, e j} = 2 := by
    rw [← hEk, hcodeg k, hpk, card_singleton]
  have hcuq : 3 ≤ codeg H {e i, e k} := by
    rw [← hEj, hcodeg j]; omega
  -- degree of (j, y)
  have hdeg : (KE H e).deg (j, y) = (univ.filter (fun s =>
      s ∉ ({e i, e j, e k, y} : Finset α) ∧ ({e k, y, s} : Finset α) ∈ H ∧
        ({e j, e k, s} : Finset α) ∈ H)).card := by
    unfold TG.deg
    have hn : (KE H e).nbr (j, y) = (univ.filter (fun s =>
        s ∉ ({e i, e j, e k, y} : Finset α) ∧ ({e k, y, s} : Finset α) ∈ H ∧
          ({e j, e k, s} : Finset α) ∈ H)).image (fun s => (i, s)) := by
      ext ⟨a, s⟩
      simp only [TG.nbr, mem_filter, mem_image]
      constructor
      · rintro ⟨hV, hja, hys, k3, hk3j, hk3a, hk3H⟩
        dsimp only at hja hys hk3j hk3a hk3H
        obtain ⟨hsE, hsH⟩ := (hmemV _ _).mp hV
        have hsE' : s ≠ e i ∧ s ≠ e j ∧ s ≠ e k := by
          rw [hE3] at hsE
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hsE (by simp)
        rcases fin3_cases i j k a hij hik hjk with ha | ha | ha
        · subst ha
          have hk3 : k3 = k := fin3_third _ j k k3 hij hik hjk hk3a hk3j
          rw [hk3] at hk3H
          rw [hEi, perm_last s (e j) (e k)] at hsH
          refine ⟨s, ?_, rfl⟩
          refine ⟨mem_univ _, ?_, hk3H, hsH⟩
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hsE'.1, hsE'.2.1, hsE'.2.2, fun h => hys h.symm⟩
        · exact absurd ha.symm hja
        · subst ha
          have hmem : ((a, s) : Fin 3 × α) ∈ (KE H e).part a := by
            rw [TG.part, mem_filter]; exact ⟨hV, rfl⟩
          rw [hpk, mem_singleton, Prod.mk.injEq] at hmem
          exact absurd hmem.2.symm hys
      · rintro ⟨t, ht, hta⟩
        rw [Prod.mk.injEq] at hta
        obtain ⟨rfl, rfl⟩ := hta
        obtain ⟨_, htn, htH1, htH2⟩ := ht
        simp only [mem_insert, mem_singleton, not_or] at htn
        refine ⟨(hmemV _ _).mpr ⟨?_, ?_⟩, hij.symm, ?_, k, hjk.symm, hik.symm, htH1⟩
        · rw [hE3]; simp only [mem_insert, mem_singleton, not_or]
          exact ⟨htn.1, htn.2.1, htn.2.2.1⟩
        · rw [hEi, perm_last _ (e j) (e k)]; exact htH2
        · exact fun h => htn.2.2.2 h.symm
    rw [hn, card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  refine ⟨e i, e j, e k, x, y, hE3, hij', hik', hjk', hxE, hyE, hxy,
    ⟨hT1, hT2, hT3, hT4, hT5, hT6⟩, hcup, hcuq, ?_, ?_⟩
  · intro u' p' q' x' y' hE' hx' hy' hxy' hT
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hT
    obtain ⟨i', rfl⟩ := hex u' (by rw [hE']; simp)
    obtain ⟨j', rfl⟩ := hex p' (by rw [hE']; simp)
    obtain ⟨k', rfl⟩ := hex q' (by rw [hE']; simp)
    have hc3 : ({e i', e j', e k'} : Finset α).card = 3 := by rw [← hE']; exact hU E hE
    obtain ⟨hd1', hd2', hd3'⟩ := card3 hc3
    have hd1 : i' ≠ j' := fun h => hd1' (congrArg e h)
    have hd2 : i' ≠ k' := fun h => hd2' (congrArg e h)
    have hd3 : j' ≠ k' := fun h => hd3' (congrArg e h)
    have hEi' : E.erase (e i') = {e j', e k'} := by
      rw [hE']; exact erase1 (hinj.ne hd1) (hinj.ne hd2)
    have hEj' : E.erase (e j') = {e i', e k'} := by
      rw [hE']; exact erase2 (hinj.ne hd1) (hinj.ne hd3)
    have hEk' : E.erase (e k') = {e i', e j'} := by
      rw [hE']; exact erase3 (hinj.ne hd2) (hinj.ne hd3)
    have hV1 : ((i', x') : Fin 3 × α) ∈ (KE H e).V := by
      rw [hmemV]; refine ⟨hx', ?_⟩; rw [hEi']; exact t2
    have hV2 : ((j', y') : Fin 3 × α) ∈ (KE H e).V := by
      rw [hmemV]; refine ⟨hy', ?_⟩; rw [hEj', perm_last y' (e i') (e k')]; exact t5
    have hV3 : ((k', y') : Fin 3 × α) ∈ (KE H e).V := by
      rw [hmemV]; refine ⟨hy', ?_⟩; rw [hEk', perm_last y' (e i') (e j')]; exact t3
    have hA1 : (KE H e).adj (i', x') (j', y') :=
      ⟨hd1, hxy', k', hd2.symm, hd3.symm, by rw [perm_first]; exact t6⟩
    have hA2 : (KE H e).adj (i', x') (k', y') :=
      ⟨hd2, hxy', j', hd1.symm, hd3, by rw [perm_first]; exact t4⟩
    have hs := hsw (i', x') ⟨hV1, (j', y'), hV2, (k', y'), hV3, hA1, hA2, hd3⟩
    rw [Prod.mk.injEq] at hs
    rw [hs.1]
    exact ⟨rfl, hs.2⟩
  · rw [hC]
    rw [hdeg] at hdef
    exact hdef

end E643Z.DH



namespace E643Z.TRA

open Finset
open Classical

section Aux
variable {α : Type} [DecidableEq α]

lemma pair_sub {a b : α} {S : Finset α} : ({a, b} : Finset α) ⊆ S ↔ a ∈ S ∧ b ∈ S := by
  simp [Finset.insert_subset_iff]

/-- In a codegree-2 pair {a,b} with edges {a,b,c} and {a,b,d}, any new third vertex is d. -/
lemma memb_pair {H : Finset (Finset α)} {a b c d : α} (hc : codeg H {a, b} = 2)
    (hS : ({a, b, c} : Finset α) ∈ H) (hT : ({a, b, d} : Finset α) ∈ H)
    (hcT : c ∉ ({a, b, d} : Finset α)) {R : Finset α} (hR : R ∈ H) (haR : a ∈ R) (hbR : b ∈ R)
    {z : α} (hz : z ∈ R) (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) : z = d := by
  unfold codeg at hc
  obtain ⟨X, Y, hXY, hXYe⟩ := Finset.card_eq_two.mp hc
  have mem : ∀ W ∈ H, a ∈ W → b ∈ W → W = X ∨ W = Y := by
    intro W hW haW hbW
    have : W ∈ H.filter (fun e => ({a, b} : Finset α) ⊆ e) :=
      Finset.mem_filter.mpr ⟨hW, pair_sub.mpr ⟨haW, hbW⟩⟩
    rw [hXYe] at this
    simpa using this
  have hST : ({a, b, c} : Finset α) ≠ {a, b, d} := by
    intro h; apply hcT; rw [← h]; simp
  have h1 := mem _ hS (by simp) (by simp)
  have h2 := mem _ hT (by simp) (by simp)
  have h3 := mem R hR haR hbR
  have key : R = {a, b, c} ∨ R = {a, b, d} := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals first
      | exact absurd (h1.trans h2.symm) hST
      | exact Or.inl (h3.trans h1.symm)
      | exact Or.inr (h3.trans h2.symm)
  rcases key with h | h
  · rw [h] at hz; simp at hz; tauto
  · rw [h] at hz; simp at hz; tauto

lemma fin3_1 : ∀ k : Fin 3, k ≠ 0 → k ≠ 2 → k = 1 := by decide
lemma fin3_2 : ∀ k : Fin 3, k ≠ 0 → k ≠ 1 → k = 2 := by decide
lemma fin3_0 : ∀ k : Fin 3, k ≠ 1 → k ≠ 2 → k = 0 := by decide

lemma inj3 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> tauto

lemma img3 (a b c : α) [Fintype α] :
    (Finset.univ.image ![a, b, c]) = ({a, b, c} : Finset α) := by
  ext z; simp [Fin.exists_fin_succ, eq_comm]

lemma g1 (a : ℕ) : (2 : ℚ) / 3 - a / 6 ≤ 1 / ((a : ℚ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  rcases (show a ≤ 2 ∨ 3 ≤ a by omega) with h | h
  · interval_cases a <;> norm_num
  · have : (3 : ℚ) ≤ a := by exact_mod_cast h
    nlinarith

lemma g2 (M : ℕ) (hM : 1 ≤ M) : (5 : ℚ) / 6 - M / 6 ≤ 1 / (M : ℚ) := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM']
  rcases (show M ≤ 2 ∨ 3 ≤ M by omega) with h | h
  · interval_cases M <;> norm_num
  · have : (3 : ℚ) ≤ M := by exact_mod_cast h
    nlinarith

lemma num_ineq (a b m : ℕ) (hab : a + b ≤ m + 1) (S0 da db : ℚ)
    (hS : (m : ℚ) - b / 2 - a / 2 + 1 / 3 ≤ S0) (hda : 1 / ((a : ℚ) + 1) ≤ da)
    (hdb : 1 / ((b : ℚ) + 1) ≤ db) :
    13 / 6 ≤ 1 / ((m : ℚ) + 1) + 1 / ((1 : ℚ) + 1) + 1 / ((1 : ℚ) + 1) +
      1 / 2 * (S0 + db + da) := by
  have ga := g1 a
  have gb := g1 b
  have gm := g2 (m + 1) (by omega)
  push_cast at gm
  have hab' : (a : ℚ) + b ≤ m + 1 := by exact_mod_cast hab
  nlinarith

end Aux

section Main
variable {α : Type} [DecidableEq α] [Fintype α]

/-- The two codegree-2 spokes of F = {u,p,y}. -/
lemma spokes {H : Finset (Finset α)} {u p q x y : α} (hD : DefData H {u, p, q} u p q x y)
    (hcuy : codeg H {u, y} = 2) (hF : ({u, p, y} : Finset α) ∈ H) :
    (∀ R ∈ H, u ∈ R → p ∈ R → ∀ z ∈ R, z ≠ u → z ≠ p → z ≠ y → z = q) ∧
    (∀ R ∈ H, u ∈ R → y ∈ R → ∀ z ∈ R, z ≠ u → z ≠ y → z ≠ p → z = q) := by
  obtain ⟨-, hup, huq, hpq, hxE, hyE, hxy, ⟨t1, t2, t3, t4, t5, t6⟩, hcup, hcuq, -, -⟩ := hD
  have hy' : y ≠ u ∧ y ≠ p ∧ y ≠ q := by simpa using hyE
  refine ⟨fun R hR ha hb z hz h1 h2 h3 => memb_pair hcup hF t1 hyE hR ha hb hz h1 h2 h3,
    fun R hR ha hb z hz h1 h2 h3 => ?_⟩
  have hS : ({u, y, p} : Finset α) ∈ H := by rw [Finset.pair_comm]; exact hF
  have hT : ({u, y, q} : Finset α) ∈ H := by rw [Finset.pair_comm]; exact t5
  refine memb_pair hcuy hS hT ?_ hR ha hb hz h1 h2 h3
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨Ne.symm hup, fun h => hy'.2.1 h.symm, hpq⟩

/-- Every request to F = {u,p,y} comes from E = {u,p,q} or {u,q,y}. -/
lemma req_mem {H : Finset (Finset α)} {u p q x y : α} (hD : DefData H {u, p, q} u p q x y)
    (hcuy : codeg H {u, y} = 2) (hF : ({u, p, y} : Finset α) ∈ H) (E' : Finset α)
    (hR : ReqA H E' {u, p, y} ∨ ReqB H E' {u, p, y}) :
    E' = {u, p, q} ∨ E' = {u, q, y} := by
  obtain ⟨hmup, hmuy⟩ := spokes hD hcuy hF
  have hcup : codeg H {u, p} = 2 := hD.2.2.2.2.2.2.2.2.1
  rcases hR with ⟨-, -, u', p', q', x', y', hD', hc', hF'⟩ | ⟨-, -, u', p', q', x', y', hD', hc', hF'⟩
  · obtain ⟨hE', hu'p', hu'q', hp'q', hx'E', hy'E', hx'y', ⟨s1, s2, s3, s4, s5, s6⟩, hc'up, -, -, -⟩ :=
      hD'
    subst hE'
    have hy'' : y' ≠ u' ∧ y' ≠ p' ∧ y' ≠ q' := by simpa using hy'E'
    have hx'' : x' ≠ u' ∧ x' ≠ p' ∧ x' ≠ q' := by simpa using hx'E'
    have hu' : u' = u ∨ u' = p ∨ u' = y := by
      have : u' ∈ ({u, p, y} : Finset α) := by rw [hF']; simp
      simpa using this
    have hp' : p' = u ∨ p' = p ∨ p' = y := by
      have : p' ∈ ({u, p, y} : Finset α) := by rw [hF']; simp
      simpa using this
    have hyy : y' = u ∨ y' = p ∨ y' = y := by
      have : y' ∈ ({u, p, y} : Finset α) := by rw [hF']; simp
      simpa using this
    have hq : q' ≠ u ∧ q' ≠ p ∧ q' ≠ y := by
      have : q' ∉ ({u, p, y} : Finset α) := by
        rw [hF']; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm hu'q', Ne.symm hp'q', fun h => hy''.2.2 h.symm⟩
      simpa using this
    have hx : x' ≠ u ∧ x' ≠ p ∧ x' ≠ y := by
      have : x' ∉ ({u, p, y} : Finset α) := by
        rw [hF']; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hx''.1, hx''.2.1, hx'y'⟩
      simpa using this
    obtain ⟨hq1, hq2, hq3⟩ := hq
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy''
    rcases hu' with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;>
      rcases hyy with rfl | rfl | rfl
    all_goals first | contradiction | skip
    · -- (u, p, y)
      left; rw [hmup _ s1 (by simp) (by simp) q' (by simp) hq1 hq2 hq3]
    · -- (u, y, p)
      right; rw [hmuy _ s1 (by simp) (by simp) q' (by simp) hq1 hq3 hq2, Finset.pair_comm]
    · -- (p, u, y)
      exfalso
      have e1 := hmuy _ s4 (by simp) (by simp) x' (by simp) hx1 hx3 hx2
      have e2 := hmup _ s1 (by simp) (by simp) q' (by simp) hq1 hq2 hq3
      exact hx''.2.2 (e1.trans e2.symm)
    · -- (p, y, u)
      exfalso
      have e1 := hmuy _ s4 (by simp) (by simp) x' (by simp) hx1 hx3 hx2
      have e2 := hmup _ s5 (by simp) (by simp) q' (by simp) hq1 hq2 hq3
      exact hx''.2.2 (e1.trans e2.symm)
    · -- (y, u, p)
      exfalso
      have e1 := hmup _ s4 (by simp) (by simp) x' (by simp) hx1 hx2 hx3
      have e2 := hmuy _ s1 (by simp) (by simp) q' (by simp) hq1 hq3 hq2
      exact hx''.2.2 (e1.trans e2.symm)
    · -- (y, p, u)
      exfalso
      have e1 := hmup _ s4 (by simp) (by simp) x' (by simp) hx1 hx2 hx3
      have e2 := hmuy _ s5 (by simp) (by simp) q' (by simp) hq1 hq3 hq2
      exact hx''.2.2 (e1.trans e2.symm)
  · exfalso
    obtain ⟨hE', hu'p', hu'q', hp'q', hx'E', hy'E', hx'y', -, -, hc'uq, -, -⟩ := hD'
    subst hE'
    have hy'' : y' ≠ u' ∧ y' ≠ p' ∧ y' ≠ q' := by simpa using hy'E'
    have hu' : u' = u ∨ u' = p ∨ u' = y := by
      have : u' ∈ ({u, p, y} : Finset α) := by rw [hF']; simp
      simpa using this
    have hq' : q' = u ∨ q' = p ∨ q' = y := by
      have : q' ∈ ({u, p, y} : Finset α) := by rw [hF']; simp
      simpa using this
    have hyy : y' = u ∨ y' = p ∨ y' = y := by
      have : y' ∈ ({u, p, y} : Finset α) := by rw [hF']; simp
      simpa using this
    obtain ⟨hy1, hy2, hy3⟩ := hy''
    rcases hu' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;>
      rcases hyy with rfl | rfl | rfl
    all_goals first
      | contradiction
      | omega
      | (rw [Finset.pair_comm] at hc'uq; omega)
      | (rw [Finset.pair_comm] at hc'; omega)

lemma perm_mem {H : Finset (Finset α)} {S T : Finset α} (h : S ∈ H) (hST : S = T) : T ∈ H :=
  hST ▸ h

omit [Fintype α] in
lemma sw12 {a b c : α} : ({a, b, c} : Finset α) = {b, a, c} := Finset.insert_comm a b {c}

omit [Fintype α] in
lemma sw23 {a b c : α} : ({a, b, c} : Finset α) = {a, c, b} := by rw [Finset.pair_comm]

omit [Fintype α] in
lemma rot3 {a b c : α} : ({a, b, c} : Finset α) = {b, c, a} := sw12.trans sw23

lemma fin3_12 : ∀ k : Fin 3, (0 : Fin 3) ≠ k → k = 1 ∨ k = 2 := by decide

set_option maxHeartbeats 1000000 in
/-- Step 1: C(F) ≥ 13/6 for a type A receiver F = {u,p,y}. -/
lemma charge_ge (hB : HBasic) {H : Finset (Finset α)} (hU : IsUniform H 3) (hRDU : ¬ HasRDU H)
    {u p q x y : α} (hD : DefData H {u, p, q} u p q x y)
    (hcuy : codeg H {u, y} = 2) (hF : ({u, p, y} : Finset α) ∈ H) :
    13 / 6 ≤ charge H {u, p, y} := by
  obtain ⟨hmup, hmuy⟩ := spokes hD hcuy hF
  obtain ⟨-, hup, huq, hpq, hxE, hyE, hxy, ⟨t1, t2, t3, t4, t5, t6⟩, hcup, hcuq, huniq, -⟩ := hD
  have hy' : y ≠ u ∧ y ≠ p ∧ y ≠ q := by simpa using hyE
  have hx' : x ≠ u ∧ x ≠ p ∧ x ≠ q := by simpa using hxE
  obtain ⟨hyu, hyp, hyq⟩ := hy'
  obtain ⟨hxu, hxp, hxq⟩ := hx'
  set e : Fin 3 → α := ![u, p, y] with he
  have he0 : e 0 = u := rfl
  have he1 : e 1 = p := rfl
  have he2 : e 2 = y := rfl
  have hIm : Finset.univ.image e = ({u, p, y} : Finset α) := img3 u p y
  obtain ⟨hG, hch⟩ := hB H e hU hRDU (inj3 hup (Ne.symm hyu) (Ne.symm hyp))
    (by rw [hIm]; exact hF)
  rw [← hIm, hch]
  set K := KE H e with hK
  have memV : ∀ i z, (i, z) ∈ K.V ↔ z ∉ ({u, p, y} : Finset α) ∧
      insert z (({u, p, y} : Finset α).erase (e i)) ∈ H := by
    intro i z
    simp only [hK, KE, Finset.mem_filter, Finset.mem_univ, true_and, hIm]
  have hFmem : ∀ z, z ∉ ({u, p, y} : Finset α) ↔ z ≠ u ∧ z ≠ p ∧ z ≠ y := by intro z; simp
  have er0 : ({u, p, y} : Finset α).erase u = {p, y} := by
    rw [Finset.erase_insert]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hup, fun h => hyu h.symm⟩
  have er1 : ({u, p, y} : Finset α).erase p = {u, y} := by
    rw [Finset.erase_insert_of_ne hup, Finset.erase_insert]
    simp only [mem_singleton]
    exact fun h => hyp h.symm
  have er2 : ({u, p, y} : Finset α).erase y = {u, p} := by
    rw [Finset.erase_insert_of_ne (Ne.symm hyu), Finset.erase_insert_of_ne (Ne.symm hyp),
      Finset.erase_singleton, Finset.insert_empty]
  have hV0 : ∀ z, (0, z) ∈ K.V ↔ (z ≠ u ∧ z ≠ p ∧ z ≠ y) ∧ ({z, p, y} : Finset α) ∈ H := by
    intro z; rw [memV, he0, hFmem, er0]
  have hV1 : ∀ z, (1, z) ∈ K.V ↔ (z ≠ u ∧ z ≠ p ∧ z ≠ y) ∧ ({z, u, y} : Finset α) ∈ H := by
    intro z; rw [memV, he1, hFmem, er1]
  have hV2 : ∀ z, (2, z) ∈ K.V ↔ (z ≠ u ∧ z ≠ p ∧ z ≠ y) ∧ ({z, u, p} : Finset α) ∈ H := by
    intro z; rw [memV, he2, hFmem, er2]
  have hadj : ∀ v w, K.adj v w ↔ v.1 ≠ w.1 ∧ v.2 ≠ w.2 ∧
      ∃ k : Fin 3, k ≠ v.1 ∧ k ≠ w.1 ∧ ({e k, v.2, w.2} : Finset α) ∈ H := fun v w => Iff.rfl
  have hA02 : ∀ z, K.adj (0, z) (2, q) ↔ z ≠ q ∧ ({p, z, q} : Finset α) ∈ H := by
    intro z; rw [hadj]; constructor
    · rintro ⟨-, h2, k, hk0, hk2, hk⟩
      rw [fin3_1 k hk0 hk2, he1] at hk; exact ⟨h2, hk⟩
    · rintro ⟨h2, hk⟩; exact ⟨by simp, h2, 1, by simp, by simp, by rw [he1]; exact hk⟩
  have hA01 : ∀ z, K.adj (0, z) (1, q) ↔ z ≠ q ∧ ({y, z, q} : Finset α) ∈ H := by
    intro z; rw [hadj]; constructor
    · rintro ⟨-, h2, k, hk0, hk1, hk⟩
      rw [fin3_2 k hk0 hk1, he2] at hk; exact ⟨h2, hk⟩
    · rintro ⟨h2, hk⟩; exact ⟨by simp, h2, 2, by simp, by simp, by rw [he2]; exact hk⟩
  have hmemP : ∀ v i, v ∈ K.part i ↔ v ∈ K.V ∧ v.1 = i := by intro v i; simp [TG.part]
  have hP1 : K.part 1 = {(1, q)} := by
    ext ⟨i, z⟩; rw [hmemP, mem_singleton]; constructor
    · rintro ⟨hv, hi⟩; simp only at hi; subst hi
      obtain ⟨⟨h1, h2, h3⟩, hH⟩ := (hV1 z).mp hv
      have := hmuy _ hH (by simp) (by simp) z (by simp) h1 h3 h2
      rw [this]
    · intro h; rw [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [h2]
      exact ⟨(hV1 q).mpr ⟨⟨Ne.symm huq, Ne.symm hpq, Ne.symm hyq⟩,
        perm_mem t5 sw12⟩, rfl⟩
  have hP2 : K.part 2 = {(2, q)} := by
    ext ⟨i, z⟩; rw [hmemP, mem_singleton]; constructor
    · rintro ⟨hv, hi⟩; simp only at hi; subst hi
      obtain ⟨⟨h1, h2, h3⟩, hH⟩ := (hV2 z).mp hv
      have := hmup _ hH (by simp) (by simp) z (by simp) h1 h2 h3
      rw [this]
    · intro h; rw [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [h2]
      exact ⟨(hV2 q).mpr ⟨⟨Ne.symm huq, Ne.symm hpq, Ne.symm hyq⟩,
        perm_mem t1 (rot3.trans rot3)⟩, rfl⟩
  have hx0 : (0, x) ∈ K.V := (hV0 x).mpr ⟨⟨hxu, hxp, hxy⟩, t4⟩
  have hx2 : K.adj (0, x) (2, q) := (hA02 x).mpr ⟨hxq, perm_mem t2 sw12⟩
  have hx1 : K.adj (0, x) (1, q) := (hA01 x).mpr ⟨hxq, perm_mem t6 (rot3.trans rot3)⟩
  have hAB : ∀ v ∈ K.part 0, K.adj v (2, q) → K.adj v (1, q) → v = (0, x) := by
    rintro ⟨i, r⟩ hv h2 h1
    rw [hmemP] at hv; obtain ⟨hv, hi⟩ := hv; simp only at hi; subst hi
    obtain ⟨⟨r1, r2, r3⟩, hr⟩ := (hV0 r).mp hv
    obtain ⟨rq, hpr⟩ := (hA02 r).mp h2
    obtain ⟨-, hyr⟩ := (hA01 r).mp h1
    have := huniq u p q r y rfl
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨r1, r2, rq⟩) hyE r3
      ⟨t1, perm_mem hpr sw12, t3, hr, t5, perm_mem hyr rot3⟩
    rw [this.2]
  set A := (K.part 0).filter (fun v => K.adj v (2, q)) with hA
  set B := (K.part 0).filter (fun v => K.adj v (1, q)) with hBdef
  have hx0P : (0, x) ∈ K.part 0 := (hmemP _ _).mpr ⟨hx0, rfl⟩
  have hcardAB : A.card + B.card ≤ (K.part 0).card + 1 := by
    rw [← Finset.card_union_add_card_inter]
    have h1 : (A ∪ B).card ≤ (K.part 0).card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h2 : (A ∩ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [mem_inter, mem_filter, mem_filter] at ha hb
      rw [hAB a ha.1.1 ha.1.2 ha.2.2, hAB b hb.1.1 hb.1.2 hb.2.2]
    omega
  have hnbr : ∀ v w, w ∈ K.nbr v ↔ w ∈ K.V ∧ K.adj v w := by intro v w; simp [TG.nbr]
  have hdeg2 : K.deg (2, q) ≤ A.card := by
    unfold TG.deg
    apply card_le_card; intro w hw; rw [hnbr] at hw; obtain ⟨hwV, hadjw⟩ := hw
    obtain ⟨i, z⟩ := w
    have hsym := hG.symm _ _ hadjw
    rw [hadj] at hadjw; obtain ⟨hi, hz, -⟩ := hadjw
    simp only at hi hz
    have hi1 : i ≠ 1 := by
      rintro rfl
      have : (1, z) ∈ K.part 1 := (hmemP _ _).mpr ⟨hwV, rfl⟩
      rw [hP1, mem_singleton, Prod.mk.injEq] at this; exact hz this.2.symm
    have hi0 := fin3_0 i hi1 (Ne.symm hi)
    subst hi0
    exact mem_filter.mpr ⟨(hmemP _ _).mpr ⟨hwV, rfl⟩, hsym⟩
  have hdeg1 : K.deg (1, q) ≤ B.card := by
    unfold TG.deg
    apply card_le_card; intro w hw; rw [hnbr] at hw; obtain ⟨hwV, hadjw⟩ := hw
    obtain ⟨i, z⟩ := w
    have hsym := hG.symm _ _ hadjw
    rw [hadj] at hadjw; obtain ⟨hi, hz, -⟩ := hadjw
    simp only at hi hz
    have hi2 : i ≠ 2 := by
      rintro rfl
      have : (2, z) ∈ K.part 2 := (hmemP _ _).mpr ⟨hwV, rfl⟩
      rw [hP2, mem_singleton, Prod.mk.injEq] at this; exact hz this.2.symm
    have hi0 := fin3_0 i (Ne.symm hi) hi2
    subst hi0
    exact mem_filter.mpr ⟨(hmemP _ _).mpr ⟨hwV, rfl⟩, hsym⟩
  have hnb0 : ∀ v ∈ K.part 0, ∀ w ∈ K.nbr v,
      (w = (1, q) ∧ K.adj v (1, q)) ∨ (w = (2, q) ∧ K.adj v (2, q)) := by
    intro v hv w hw
    rw [hmemP] at hv; rw [hnbr] at hw; obtain ⟨hwV, hvw⟩ := hw
    have hne := hG.ne_part _ _ hvw
    rw [hv.2] at hne
    obtain ⟨i, z⟩ := w
    simp only at hne
    have hw' : (i, z) ∈ K.part i := (hmemP _ _).mpr ⟨hwV, rfl⟩
    rcases fin3_12 i hne with rfl | rfl
    · rw [hP1, mem_singleton] at hw'; left; exact ⟨hw', by rw [← hw']; exact hvw⟩
    · rw [hP2, mem_singleton] at hw'; right; exact ⟨hw', by rw [← hw']; exact hvw⟩
  have hpv : ∀ v ∈ K.part 0, (1 : ℚ) - (if K.adj v (1, q) then 1 else 0) / 2 -
      (if K.adj v (2, q) then 1 else 0) / 2 + (if v = (0, x) then 1 / 3 else 0) ≤
      1 / ((K.deg v : ℚ) + 1) := by
    intro v hv
    have hsub := hnb0 v hv
    by_cases h1 : K.adj v (1, q) <;> by_cases h2 : K.adj v (2, q)
    · have hvx := hAB v hv h2 h1
      rw [if_pos h1, if_pos h2, if_pos hvx]
      have hd : K.deg v ≤ 2 := by
        unfold TG.deg
        calc (K.nbr v).card ≤ ({(1, q), (2, q)} : Finset (Fin 3 × α)).card :=
              card_le_card (fun w hw => by
                rcases hsub w hw with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
          _ ≤ 2 := card_le_two
      have hd' : (K.deg v : ℚ) + 1 ≤ 3 := by
        have : (K.deg v : ℚ) ≤ 2 := by exact_mod_cast hd
        linarith
      calc (1 : ℚ) - 1 / 2 - 1 / 2 + 1 / 3 = 1 / 3 := by norm_num
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) hd'
    · have hvx : v ≠ (0, x) := by rintro rfl; exact h2 hx2
      rw [if_pos h1, if_neg h2, if_neg hvx]
      have hd : K.deg v ≤ 1 := by
        unfold TG.deg
        calc (K.nbr v).card ≤ ({(1, q)} : Finset (Fin 3 × α)).card :=
              card_le_card (fun w hw => by
                rcases hsub w hw with ⟨h, -⟩ | ⟨-, h⟩ <;> first | exact absurd h h2 | simp [h])
          _ = 1 := card_singleton _
      have hd' : (K.deg v : ℚ) + 1 ≤ 2 := by
        have : (K.deg v : ℚ) ≤ 1 := by exact_mod_cast hd
        linarith
      calc (1 : ℚ) - 1 / 2 - 0 / 2 + 0 = 1 / 2 := by norm_num
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) hd'
    · have hvx : v ≠ (0, x) := by rintro rfl; exact h1 hx1
      rw [if_neg h1, if_pos h2, if_neg hvx]
      have hd : K.deg v ≤ 1 := by
        unfold TG.deg
        calc (K.nbr v).card ≤ ({(2, q)} : Finset (Fin 3 × α)).card :=
              card_le_card (fun w hw => by
                rcases hsub w hw with ⟨-, h⟩ | ⟨h, -⟩ <;> first | exact absurd h h1 | simp [h])
          _ = 1 := card_singleton _
      have hd' : (K.deg v : ℚ) + 1 ≤ 2 := by
        have : (K.deg v : ℚ) ≤ 1 := by exact_mod_cast hd
        linarith
      calc (1 : ℚ) - 0 / 2 - 1 / 2 + 0 = 1 / 2 := by norm_num
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) hd'
    · have hvx : v ≠ (0, x) := by rintro rfl; exact h1 hx1
      rw [if_neg h1, if_neg h2, if_neg hvx]
      have hd : K.deg v = 0 := by
        unfold TG.deg
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro w hw
        rcases hsub w hw with ⟨-, h⟩ | ⟨-, h⟩
        · exact h1 h
        · exact h2 h
      rw [hd]; norm_num
  have hS0 : ((K.part 0).card : ℚ) - B.card / 2 - A.card / 2 + 1 / 3 ≤
      ∑ v ∈ K.part 0, 1 / ((K.deg v : ℚ) + 1) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hpv)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_div, Finset.sum_boole, Finset.sum_boole, Finset.sum_ite_eq', if_pos hx0P]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    first
      | rfl
      | (simp only [hA, hBdef, Finset.filter_congr_decidable])
  have hsplit : ∀ f : Fin 3 × α → ℚ, ∑ v ∈ K.V, f v =
      ∑ v ∈ K.part 0, f v + ∑ v ∈ K.part 1, f v + ∑ v ∈ K.part 2, f v := by
    intro f; rw [← Finset.sum_fiberwise K.V Prod.fst f, Fin.sum_univ_three]; rfl
  have hda : 1 / ((A.card : ℚ) + 1) ≤ 1 / ((K.deg (2, q) : ℚ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := (Nat.cast_le (α := ℚ)).mpr hdeg2
    linarith
  have hdb : 1 / ((B.card : ℚ) + 1) ≤ 1 / ((K.deg (1, q) : ℚ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := (Nat.cast_le (α := ℚ)).mpr hdeg1
    linarith
  have key := num_ineq A.card B.card (K.part 0).card hcardAB _ _ _ hS0 hda hdb
  unfold TG.Φ
  rw [Fin.sum_univ_three, hsplit, hP1, hP2, sum_singleton, sum_singleton, card_singleton,
    card_singleton]
  push_cast at key ⊢
  linarith

lemma lt_aux (a : ℚ) (N : ℕ) (h : a < 1 / 12 - 1 / (2 * ((N : ℚ) + 1))) : a ≤ 1 / 12 := by
  have : (0 : ℚ) ≤ 1 / (2 * ((N : ℚ) + 1)) := by positivity
  linarith

theorem main : HBasic → DefH → TAH := by
  intro hB _
  unfold TAH
  intro α _ _ H hU hRDU F hF hex
  obtain ⟨E, hE, hlt, u, p, q, x, y, hD, hcuy, hFeq⟩ := hex
  subst hFeq
  have hEeq := hD.1
  subst hEeq
  have h13 := charge_ge hB hU hRDU hD hcuy hF
  have hsub : H.filter (fun E => ReqA H E {u, p, y} ∨ ReqB H E {u, p, y}) ⊆
      {{u, p, q}, {u, q, y}} := by
    intro E' hE'
    rw [mem_filter] at hE'
    rcases req_mem hD hcuy hF E' hE'.2 with h | h <;> simp [h]
  have hbound : ∀ E' ∈ H.filter (fun E => ReqA H E {u, p, y} ∨ ReqB H E {u, p, y}),
      2 - charge H E' ≤ 1 / 12 := by
    intro E' hE'
    rw [mem_filter] at hE'
    rcases hE'.2 with ⟨-, -, u', p', q', x', y', hD', -⟩ | ⟨-, -, u', p', q', x', y', hD', -⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hdef⟩ := hD'
      exact lt_aux _ _ hdef
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hdef⟩ := hD'
      exact lt_aux _ _ hdef
  have hcard := (card_le_card hsub).trans card_le_two
  calc ∑ E' ∈ H.filter (fun E => ReqA H E {u, p, y} ∨ ReqB H E {u, p, y}), (2 - charge H E')
      ≤ ∑ E' ∈ H.filter (fun E => ReqA H E {u, p, y} ∨ ReqB H E {u, p, y}), (1 / 12 : ℚ) :=
        Finset.sum_le_sum hbound
    _ = (H.filter (fun E => ReqA H E {u, p, y} ∨ ReqB H E {u, p, y})).card * (1 / 12 : ℚ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (1 / 12) := by
        have : ((H.filter (fun E => ReqA H E {u, p, y} ∨ ReqB H E {u, p, y})).card : ℚ) ≤ 2 := by
          exact_mod_cast hcard
        linarith
    _ ≤ charge H {u, p, y} - 2 := by linarith

end Main

end E643Z.TRA



/-! # Block TRB: Lemma 4.1 for type B receivers (H-level part) -/

namespace E643Z.TRB

open Finset

section Aux
variable {α : Type} [DecidableEq α]

lemma fin3_third (a b c k : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hkb : k ≠ b) (hkc : k ≠ c) : k = a := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := k.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma eq_of_perm {a b c a' b' c' : α}
    (hp : ∀ z, (z = a ∨ z = b ∨ z = c) ↔ (z = a' ∨ z = b' ∨ z = c')) :
    ({a, b, c} : Finset α) = {a', b', c'} := by
  ext z; simp only [mem_insert, mem_singleton]; exact hp z

lemma mem_of_perm {H : Finset (Finset α)} {a b c a' b' c' : α} (h : ({a, b, c} : Finset α) ∈ H)
    (hp : ∀ z, (z = a ∨ z = b ∨ z = c) ↔ (z = a' ∨ z = b' ∨ z = c')) :
    ({a', b', c'} : Finset α) ∈ H := by
  rwa [← eq_of_perm hp]

lemma erase_fst {u q y : α} (h1 : u ≠ q) (h2 : u ≠ y) :
    ({u, q, y} : Finset α).erase u = {q, y} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz, h | h | h⟩
    · exact absurd h hz
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨fun h => h1 h.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨fun h => h2 h.symm, Or.inr (Or.inr rfl)⟩

lemma erase_snd {u q y : α} (h1 : q ≠ u) (h2 : q ≠ y) :
    ({u, q, y} : Finset α).erase q = {u, y} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz, h | h | h⟩
    · exact Or.inl h
    · exact absurd h hz
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨fun h => h1 h.symm, Or.inl rfl⟩
    · exact ⟨fun h => h2 h.symm, Or.inr (Or.inr rfl)⟩

lemma erase_thd {u q y : α} (h1 : y ≠ u) (h2 : y ≠ q) :
    ({u, q, y} : Finset α).erase y = {u, q} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hz
  · rintro (rfl | rfl)
    · exact ⟨fun h => h1 h.symm, Or.inl rfl⟩
    · exact ⟨fun h => h2 h.symm, Or.inr (Or.inl rfl)⟩

lemma ne3 {a b c d : α} (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) :
    ({a, b, c} : Finset α) ≠ {a, b, d} := by
  intro h
  have : c ∈ ({a, b, d} : Finset α) := by rw [← h]; simp
  simp only [mem_insert, mem_singleton] at this
  rcases this with h' | h' | h' <;> contradiction

lemma pair_sub (a b c : α) : ({a, b} : Finset α) ⊆ {a, b, c} := by
  intro z hz
  simp only [mem_insert, mem_singleton] at hz ⊢
  tauto

lemma two_le_codeg {H : Finset (Finset α)} {a b c d : α} (hc : ({a, b, c} : Finset α) ∈ H)
    (hd : ({a, b, d} : Finset α) ∈ H) (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) :
    2 ≤ codeg H {a, b} := by
  unfold codeg
  have : 1 < (H.filter (fun e => ({a, b} : Finset α) ⊆ e)).card := by
    rw [one_lt_card]
    exact ⟨_, mem_filter.mpr ⟨hc, pair_sub a b c⟩, _, mem_filter.mpr ⟨hd, pair_sub a b d⟩,
      ne3 hca hcb hcd⟩
  omega

lemma three_le_codeg {H : Finset (Finset α)} {a b c d f : α} (hc : ({a, b, c} : Finset α) ∈ H)
    (hd : ({a, b, d} : Finset α) ∈ H) (hf : ({a, b, f} : Finset α) ∈ H)
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hcf : c ≠ f) (hda : d ≠ a) (hdb : d ≠ b)
    (hdf : d ≠ f) : 3 ≤ codeg H {a, b} := by
  unfold codeg
  have : 2 < (H.filter (fun e => ({a, b} : Finset α) ⊆ e)).card := by
    rw [two_lt_card]
    exact ⟨_, mem_filter.mpr ⟨hc, pair_sub a b c⟩, _, mem_filter.mpr ⟨hd, pair_sub a b d⟩,
      _, mem_filter.mpr ⟨hf, pair_sub a b f⟩, ne3 hca hcb hcd, ne3 hca hcb hcf, ne3 hda hdb hdf⟩
  omega

lemma triwing_swap {H : Finset (Finset α)} {u p q x y : α} (h : TriWing H u p q x y) :
    TriWing H u p y x q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h3, h4, h1, h2, mem_of_perm h5 (by intro z; simp only [or_comm, or_left_comm]), mem_of_perm h6 (by intro z; simp only [or_comm, or_left_comm])⟩

lemma six_le {m : ℕ} {d : ℚ} (h0 : 0 < d) (h : d < 1 / 12 - 1 / (2 * ((m : ℚ) + 1))) :
    6 ≤ m := by
  by_contra hm
  have hm5 : (m : ℚ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
  have : (1 : ℚ) / 12 ≤ 1 / (2 * ((m : ℚ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

end Aux

section ReqSec
variable {α : Type} [DecidableEq α] [Fintype α]

lemma exists_e {G : Finset α} (hG : G.card = 3) :
    ∃ e : Fin 3 → α, Function.Injective e ∧ univ.image e = G := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hG
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · ext z
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

lemma mem_V {H : Finset (Finset α)} {e : Fin 3 → α} {j : Fin 3} {z : α} :
    (j, z) ∈ (KE H e).V ↔ z ∉ univ.image e ∧ insert z ((univ.image e).erase (e j)) ∈ H := by
  simp only [KE, mem_filter, mem_univ, true_and]

lemma codeg_le {H : Finset (Finset α)} {e : Fin 3 → α} (hH : IsUniform H 3)
    (hc : (univ.image e).card = 3) (i : Fin 3) :
    codeg H ((univ.image e).erase (e i)) ≤ ((KE H e).part i).card + 1 := by
  have hei : e i ∈ univ.image e := mem_image_of_mem e (mem_univ i)
  have hPc : ((univ.image e).erase (e i)).card = 2 := by
    rw [card_erase_of_mem hei, hc]
  have hsub : H.filter (fun f => (univ.image e).erase (e i) ⊆ f) ⊆
      insert (univ.image e)
        (((KE H e).part i).image (fun v => insert v.2 ((univ.image e).erase (e i)))) := by
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨a, haP, rfl⟩ := exists_eq_insert_iff.mpr ⟨hf.2, by rw [hPc, hH _ hf.1]⟩
    rw [mem_insert, mem_image]
    by_cases haG : a ∈ univ.image e
    · left
      have : a = e i := by
        by_contra hne; exact haP (mem_erase.mpr ⟨hne, haG⟩)
      rw [this, insert_erase hei]
    · right
      refine ⟨(i, a), ?_, rfl⟩
      rw [TG.part, mem_filter]
      exact ⟨mem_V.mpr ⟨haG, hf.1⟩, rfl⟩
  unfold codeg
  have h1 := card_le_card hsub
  have h2 := card_insert_le (univ.image e)
    (((KE H e).part i).image (fun v => insert v.2 ((univ.image e).erase (e i))))
  have h3 := card_image_le (s := (KE H e).part i)
    (f := fun v => insert v.2 ((univ.image e).erase (e i)))
  omega

/-- One type B request `E` to `G = univ.image e`, with its data and the indices of its vertices. -/
structure Req (H : Finset (Finset α)) (e : Fin 3 → α) (E : Finset α) (u p q x y : α)
    (iu iq iy : Fin 3) : Prop where
  D : DefData H E u p q x y
  cy : codeg H {u, y} ≠ 2
  G : univ.image e = {u, q, y}
  eu : e iu = u
  eqq : e iq = q
  ey : e iy = y

variable {H : Finset (Finset α)} {e : Fin 3 → α} {E : Finset α} {u p q x y : α}
  {iu iq iy : Fin 3}

namespace Req
variable (h : Req H e E u p q x y iu iq iy)
include h

lemma E_eq : E = {u, p, q} := h.D.1

lemma T : TriWing H u p q x y := h.D.2.2.2.2.2.2.2.1

lemma cp : codeg H {u, p} = 2 := h.D.2.2.2.2.2.2.2.2.1

lemma cq : 3 ≤ codeg H {u, q} := h.D.2.2.2.2.2.2.2.2.2.1

lemma uniq : ∀ u' p' q' x' y' : α, E = {u', p', q'} → x' ∉ E → y' ∉ E → x' ≠ y' →
    TriWing H u' p' q' x' y' → u' = u ∧ x' = x := h.D.2.2.2.2.2.2.2.2.2.2.1

lemma bound : 2 - charge H E < 1 / 12 - 1 / (2 * ((((Finset.univ : Finset α).filter (fun s =>
    s ∉ ({u, p, q, y} : Finset α) ∧ ({q, y, s} : Finset α) ∈ H ∧
      ({p, q, s} : Finset α) ∈ H)).card : ℚ) + 1)) := h.D.2.2.2.2.2.2.2.2.2.2.2

lemma nes : u ≠ p ∧ u ≠ q ∧ p ≠ q ∧ x ≠ u ∧ x ≠ p ∧ x ≠ q ∧ y ≠ u ∧ y ≠ p ∧ y ≠ q ∧ x ≠ y := by
  have hx : x ∉ E := h.D.2.2.2.2.1
  have hy : y ∉ E := h.D.2.2.2.2.2.1
  rw [h.E_eq] at hx hy
  simp only [mem_insert, mem_singleton, not_or] at hx hy
  exact ⟨h.D.2.1, h.D.2.2.1, h.D.2.2.2.1, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2,
    h.D.2.2.2.2.2.2.1⟩

lemma idx_ne : iu ≠ iq ∧ iu ≠ iy ∧ iq ≠ iy := by
  obtain ⟨-, h2, -, -, -, -, h7, -, h9, -⟩ := h.nes
  refine ⟨fun hh => h2 ?_, fun hh => h7 ?_, fun hh => h9 ?_⟩
  · rw [← h.eu, ← h.eqq, hh]
  · rw [← h.eu, ← h.ey, hh]
  · rw [← h.eqq, ← h.ey, hh]

lemma er_u : (univ.image e).erase (e iu) = {q, y} := by
  obtain ⟨-, h2, -, -, -, -, h7, -, -, -⟩ := h.nes
  rw [h.G, h.eu]; exact erase_fst h2 (Ne.symm h7)

lemma er_q : (univ.image e).erase (e iq) = {u, y} := by
  obtain ⟨-, h2, -, -, -, -, -, -, h9, -⟩ := h.nes
  rw [h.G, h.eqq]; exact erase_snd (Ne.symm h2) (Ne.symm h9)

lemma er_y : (univ.image e).erase (e iy) = {u, q} := by
  obtain ⟨-, -, -, -, -, -, h7, -, h9, -⟩ := h.nes
  rw [h.G, h.ey]; exact erase_thd h7 h9

lemma xG : x ∉ univ.image e := by
  obtain ⟨-, -, -, h4, -, h6, -, -, -, h10⟩ := h.nes
  rw [h.G]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨h4, h6, h10⟩

lemma pG : p ∉ univ.image e := by
  obtain ⟨h1, -, h3, -, -, -, -, h8, -, -⟩ := h.nes
  rw [h.G]; simp only [mem_insert, mem_singleton, not_or]
  exact ⟨Ne.symm h1, h3, Ne.symm h8⟩

lemma src_mem : (iu, x) ∈ (KE H e).V := by
  rw [mem_V, h.er_u]
  obtain ⟨-, -, -, -, -, A6⟩ := h.T
  exact ⟨h.xG, A6⟩

lemma tgt_mem : (iy, p) ∈ (KE H e).V := by
  rw [mem_V, h.er_y]
  obtain ⟨A1, -⟩ := h.T
  exact ⟨h.pG, mem_of_perm A1 (by intro z; simp only [or_comm, or_left_comm])⟩

lemma tgt2_mem : (iq, p) ∈ (KE H e).V := by
  rw [mem_V, h.er_q]
  obtain ⟨-, -, A3, -⟩ := h.T
  exact ⟨h.pG, mem_of_perm A3 (by intro z; simp only [or_comm, or_left_comm])⟩

lemma adj1 : (KE H e).adj (iu, x) (iy, p) := by
  obtain ⟨n1, n2, n3⟩ := h.idx_ne
  obtain ⟨-, A2, -⟩ := h.T
  refine ⟨n2, h.nes.2.2.2.2.1, iq, Ne.symm n1, n3, ?_⟩
  show ({e iq, x, p} : Finset α) ∈ H
  rw [h.eqq]; exact mem_of_perm A2 (by intro z; simp only [or_comm, or_left_comm])

lemma adj2 : (KE H e).adj (iu, x) (iq, p) := by
  obtain ⟨n1, n2, n3⟩ := h.idx_ne
  obtain ⟨-, -, -, A4, -⟩ := h.T
  refine ⟨n1, h.nes.2.2.2.2.1, iy, Ne.symm n2, Ne.symm n3, ?_⟩
  show ({e iy, x, p} : Finset α) ∈ H
  rw [h.ey]; exact mem_of_perm A4 (by intro z; simp only [or_comm, or_left_comm])

lemma no_up (z : α) (hz : z ∉ univ.image e) (hk : ({u, p, z} : Finset α) ∈ H) : False := by
  obtain ⟨-, huq, hpq, -, -, -, hyu, hyp, hyq, -⟩ := h.nes
  rw [h.G] at hz
  simp only [mem_insert, mem_singleton, not_or] at hz
  obtain ⟨A1, -, A3, -⟩ := h.T
  have := three_le_codeg A1 A3 hk (Ne.symm huq) (Ne.symm hpq) (Ne.symm hyq) (Ne.symm hz.2.1)
    hyu hyp (Ne.symm hz.2.2)
  rw [h.cp] at this; omega

lemma tgt_ord : ∀ w ∈ (KE H e).V, (KE H e).adj (iy, p) w → w.1 = iu := by
  rintro ⟨j, z⟩ hw ⟨hj, hpz, k, hk1, hk2, hk⟩
  obtain ⟨hne1, hne2, hne3⟩ := h.idx_ne
  simp only at hj hpz hk1 hk2 hk ⊢
  by_contra hju
  have hjq : j = iq := fin3_third iq iu iy j (Ne.symm hne1) hne3 hne2 hju (Ne.symm hj)
  rw [hjq] at hk2
  have hku : k = iu := fin3_third iu iq iy k hne1 hne2 hne3 hk2 hk1
  rw [hku, h.eu] at hk
  exact h.no_up z (mem_V.mp hw).1 hk

lemma tgt2_ord : ∀ w ∈ (KE H e).V, (KE H e).adj (iq, p) w → w.1 = iu := by
  rintro ⟨j, z⟩ hw ⟨hj, hpz, k, hk1, hk2, hk⟩
  obtain ⟨hne1, hne2, hne3⟩ := h.idx_ne
  simp only at hj hpz hk1 hk2 hk ⊢
  by_contra hju
  have hjy : j = iy := fin3_third iy iu iq j (Ne.symm hne2) (Ne.symm hne3) hne1 hju (Ne.symm hj)
  rw [hjy] at hk2
  have hku : k = iu := fin3_third iu iq iy k hne1 hne2 hne3 hk1 hk2
  rw [hku, h.eu] at hk
  exact h.no_up z (mem_V.mp hw).1 hk

lemma deg_tgt : (KE H e).deg (iy, p) = ((Finset.univ : Finset α).filter (fun s =>
    s ∉ ({u, p, q, y} : Finset α) ∧ ({q, y, s} : Finset α) ∈ H ∧
      ({p, q, s} : Finset α) ∈ H)).card := by
  classical
  obtain ⟨hne1, hne2, hne3⟩ := h.idx_ne
  obtain ⟨-, -, -, -, -, -, -, -, -, -⟩ := h.nes
  have key : (KE H e).nbr (iy, p) = ((Finset.univ : Finset α).filter (fun s =>
      s ∉ ({u, p, q, y} : Finset α) ∧ ({q, y, s} : Finset α) ∈ H ∧
        ({p, q, s} : Finset α) ∈ H)).image (fun z => (iu, z)) := by
    ext ⟨j, z⟩
    rw [TG.nbr, mem_filter, mem_image]
    constructor
    · rintro ⟨hw, hadj⟩
      have hj : j = iu := h.tgt_ord (j, z) hw hadj
      obtain ⟨-, hpz, k, hk1, hk2, hk⟩ := hadj
      simp only at hpz hk1 hk2 hk
      rw [hj] at hk2
      have hkq : k = iq := fin3_third iq iu iy k (Ne.symm hne1) hne3 hne2 hk2 hk1
      rw [hkq, h.eqq] at hk
      rw [hj, mem_V, h.er_u] at hw
      obtain ⟨hzG, hzH⟩ := hw
      refine ⟨z, ?_, by rw [hj]⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, mem_of_perm hzH (by intro w; simp only [or_comm, or_left_comm]),
        mem_of_perm hk (by intro w; simp only [or_comm, or_left_comm])⟩
      rw [h.G] at hzG
      simp only [mem_insert, mem_singleton, not_or] at hzG ⊢
      exact ⟨hzG.1, Ne.symm hpz, hzG.2.1, hzG.2.2⟩
    · rintro ⟨w, hw, hwe⟩
      simp only [Prod.mk.injEq] at hwe
      obtain ⟨rfl, rfl⟩ := hwe
      rw [mem_filter] at hw
      obtain ⟨-, hwM, hqy, hpq⟩ := hw
      simp only [mem_insert, mem_singleton, not_or] at hwM
      refine ⟨?_, ?_⟩
      · rw [mem_V, h.er_u, h.G]
        refine ⟨?_, mem_of_perm hqy (by intro z; simp only [or_comm, or_left_comm])⟩
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hwM.1, hwM.2.2.1, hwM.2.2.2⟩
      · refine ⟨Ne.symm hne2, Ne.symm hwM.2.1, iq, hne3, Ne.symm hne1, ?_⟩
        show ({e iq, p, w} : Finset α) ∈ H
        rw [h.eqq]; exact mem_of_perm hpq (by intro z; simp only [or_comm, or_left_comm])
  rw [TG.deg, key, card_image_of_injective _ (fun a b hab => by simpa using hab)]

lemma bound_tgt : 2 - charge H E < 1 / 12 - 1 / (2 * (((KE H e).deg (iy, p) : ℚ) + 1)) := by
  rw [h.deg_tgt]; exact h.bound

lemma E_rec : insert p ((univ.image e).erase (e iy)) = E := by
  rw [h.er_y, h.E_eq]; exact eq_of_perm (by intro z; simp only [or_comm, or_left_comm])

lemma cy3 : 3 ≤ codeg H {u, y} := by
  obtain ⟨hup, -, hpq, -, -, -, -, hyp, -, -⟩ := h.nes
  obtain ⟨-, -, A3, -, A5, -⟩ := h.T
  have := two_le_codeg (mem_of_perm A3 (by intro z; simp only [or_comm, or_left_comm]) : ({u, y, p} : Finset α) ∈ H)
    (mem_of_perm A5 (by intro z; simp only [or_comm, or_left_comm]) : ({u, y, q} : Finset α) ∈ H)
    (Ne.symm hup) (Ne.symm hyp) hpq
  have := h.cy
  omega

end Req

/-- Two requests whose sources lie in the same part, sharing the pair `{q, y}` (paper p.15). -/
lemma core (hK : (KE H e).Good) {p₁ x₁ : α} (h : Req H e E u p₁ q x₁ y iu iq iy) {p₂ x₂ : α}
    (hT : TriWing H u p₂ q x₂ y) (hpu : p₂ ≠ u) (hpq : p₂ ≠ q) (hpy : p₂ ≠ y)
    (hxu : x₂ ≠ u) (hxq : x₂ ≠ q) (hxp : x₂ ≠ p₂) (hxy : x₂ ≠ y) : x₁ = x₂ := by
  obtain ⟨hup, huq, hpq1, hx1u, hx1p, hx1q, hyu, hyp, hyq, hx1y⟩ := h.nes
  have hp2G : p₂ ∉ univ.image e := by
    rw [h.G]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hpu, hpq, hpy⟩
  obtain ⟨B1, B2, B3, B4, B5, B6⟩ := hT
  have hV1 : (iy, p₂) ∈ (KE H e).V := by
    rw [mem_V, h.er_y]; exact ⟨hp2G, mem_of_perm B1 (by intro z; simp only [or_comm, or_left_comm])⟩
  have hV2 : (iq, p₂) ∈ (KE H e).V := by
    rw [mem_V, h.er_q]; exact ⟨hp2G, mem_of_perm B3 (by intro z; simp only [or_comm, or_left_comm])⟩
  have hl := hK.label (iu, x₁) h.src_mem (iy, p₁) h.tgt_mem (iq, p₁) h.tgt2_mem h.adj1 h.adj2
    (Ne.symm h.idx_ne.2.2) p₂ hV1 hV2
  simp only at hl
  have hE := h.E_eq
  have hyE : y ∉ E := by
    rw [hE]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hyu, hyp, hyq⟩
  rcases hl with h21 | h21
  · exfalso
    have hx1E : x₁ ∉ E := by
      rw [hE]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hx1u, hx1p, hx1q⟩
    rw [h21] at B1 B3
    obtain ⟨A1, A2, A3, A4, -, -⟩ := h.T
    have tw : TriWing H q u p₁ y x₁ := by
      unfold TriWing
      exact ⟨mem_of_perm A1 (by intro z; simp only [or_comm, or_left_comm]), mem_of_perm A3 (by intro z; simp only [or_comm, or_left_comm]),
        mem_of_perm B1 (by intro z; simp only [or_comm, or_left_comm]), mem_of_perm B3 (by intro z; simp only [or_comm, or_left_comm]),
        mem_of_perm A2 (by intro z; simp only [or_comm, or_left_comm]), mem_of_perm A4 (by intro z; simp only [or_comm, or_left_comm])⟩
    have := h.uniq q u p₁ y x₁ (by rw [hE]; exact eq_of_perm (by intro z; simp only [or_comm, or_left_comm])) hyE hx1E
      (Ne.symm hx1y) tw
    exact huq this.1.symm
  · rw [h21] at B1 B2 B3 B4 hxp
    have hx2E : x₂ ∉ E := by
      rw [hE]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxu, hxp, hxq⟩
    exact (h.uniq u p₁ q x₂ y hE hx2E hyE hxy ⟨B1, B2, B3, B4, B5, B6⟩).2.symm

lemma two (hK : (KE H e).Good) {E₁ E₂ : Finset α} {p₁ q₁ x₁ y₁ p₂ q₂ x₂ y₂ : α}
    {iq₁ iy₁ ju jq jy : Fin 3}
    (h1 : Req H e E₁ u p₁ q₁ x₁ y₁ iu iq₁ iy₁) (h2 : Req H e E₂ u p₂ q₂ x₂ y₂ ju jq jy) :
    x₁ = x₂ := by
  obtain ⟨hup, huq, hpq, hxu, hxp, hxq, hyu, hyp, hyq, hxy⟩ := h2.nes
  have hG : ({u, q₁, y₁} : Finset α) = {u, q₂, y₂} := h1.G.symm.trans h2.G
  have hq2 : q₂ ∈ ({u, q₁, y₁} : Finset α) := by rw [hG]; simp
  have hy2 : y₂ ∈ ({u, q₁, y₁} : Finset α) := by rw [hG]; simp
  simp only [mem_insert, mem_singleton] at hq2 hy2
  have T2 := h2.T
  rcases hq2 with hq2 | hq2 | hq2
  · exact absurd hq2.symm huq
  · rcases hy2 with hy2 | hy2 | hy2
    · exact absurd hy2 hyu
    · exact absurd (hy2.trans hq2.symm) hyq
    · subst hq2; subst hy2
      exact core hK h1 T2 (Ne.symm hup) hpq (Ne.symm hyp) hxu hxq hxp hxy
  · rcases hy2 with hy2 | hy2 | hy2
    · exact absurd hy2 hyu
    · subst hq2; subst hy2
      exact core hK h1 (triwing_swap T2) (Ne.symm hup) (Ne.symm hyp) hpq hxu hxy hxp hxq
    · exact absurd (hy2.trans hq2.symm) hyq

end ReqSec

theorem main : HBasic → DefH → TypeBAbs → TBH := by
  intro hB _ hAbs α _ _ H hH hRDU G hGH _ hex
  classical
  obtain ⟨e, he, rfl⟩ := exists_e (hH G hGH)
  obtain ⟨hgood, hcharge⟩ := hB H e hH hRDU he hGH
  obtain ⟨E0, hE0⟩ := hex
  have hdat : ∀ E, ∃ u p q x y : α, ReqB H E (univ.image e) →
      DefData H E u p q x y ∧ codeg H {u, y} ≠ 2 ∧ univ.image e = {u, q, y} := by
    intro E
    by_cases hE : ReqB H E (univ.image e)
    · obtain ⟨-, -, u, p, q, x, y, h⟩ := hE
      exact ⟨u, p, q, x, y, fun _ => h⟩
    · exact ⟨e 0, e 0, e 0, e 0, e 0, fun h => absurd h hE⟩
  choose u p q x y hd using hdat
  have hidx : ∀ v, ∃ i : Fin 3, v ∈ univ.image e → e i = v := by
    intro v
    by_cases hv : v ∈ univ.image e
    · obtain ⟨i, -, hi⟩ := mem_image.mp hv
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose idx hidx using hidx
  have hReq : ∀ E, ReqB H E (univ.image e) → Req H e E (u E) (p E) (q E) (x E) (y E)
      (idx (u E)) (idx (q E)) (idx (y E)) := by
    intro E hE
    obtain ⟨h1, h2, h3⟩ := hd E hE
    exact ⟨h1, h2, h3, hidx _ (by rw [h3]; simp), hidx _ (by rw [h3]; simp),
      hidx _ (by rw [h3]; simp)⟩
  set R := H.filter (fun E => ReqB H E (univ.image e)) with hRdef
  have hmemR : ∀ E, E ∈ R ↔ ReqB H E (univ.image e) := fun E => by
    rw [hRdef, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  set K := KE H e with hK
  let src : Finset α → Fin 3 × α := fun E => (idx (u E), x E)
  let tgt : Finset α → Fin 3 × α := fun E => (idx (y E), p E)
  set S := R.image src with hS
  let δ : Fin 3 × α → ℚ := fun t => ∑ E ∈ R, if tgt E = t then 2 - charge H E else 0
  have hpos : ∀ E ∈ R, 0 < 2 - charge H E := fun E hE => by
    have := ((hmemR E).mp hE).2.1; linarith
  have htinj : ∀ E₁ ∈ R, ∀ E₂ ∈ R, tgt E₁ = tgt E₂ → E₁ = E₂ := by
    intro E₁ h₁ E₂ h₂ heq
    have r1 := hReq E₁ ((hmemR _).mp h₁)
    have r2 := hReq E₂ ((hmemR _).mp h₂)
    rw [← r1.E_rec, ← r2.E_rec]
    simp only [tgt, Prod.mk.injEq] at heq
    rw [heq.1, heq.2]
  have hδE : ∀ E ∈ R, δ (tgt E) = 2 - charge H E := by
    intro E hE
    show (∑ E' ∈ R, if tgt E' = tgt E then 2 - charge H E' else 0) = 2 - charge H E
    rw [sum_eq_single_of_mem E hE]
    · simp
    · intro E' hE' hne
      rw [if_neg]
      intro hh; exact hne (htinj E' hE' E hE hh)
  have hδsupp : ∀ t, δ t ≠ 0 → ∃ E ∈ R, tgt E = t := by
    intro t ht
    obtain ⟨E, hE, hne⟩ := exists_ne_zero_of_sum_ne_zero ht
    refine ⟨E, hE, ?_⟩
    by_contra hc; exact hne (if_neg hc)
  have hpart : ∀ s ∈ S, ∀ s' ∈ S, s.1 = s'.1 → s = s' := by
    intro s hs s' hs' hh
    obtain ⟨E₁, h₁, rfl⟩ := mem_image.mp hs
    obtain ⟨E₂, h₂, rfl⟩ := mem_image.mp hs'
    have r1 := hReq E₁ ((hmemR _).mp h₁)
    have r2 := hReq E₂ ((hmemR _).mp h₂)
    simp only [src] at hh ⊢
    have hu : u E₁ = u E₂ := by rw [← r1.eu, ← r2.eu, hh]
    rw [← hu] at r2
    exact Prod.ext hh (two hgood r1 r2)
  have hsw : ∀ s ∈ S, K.IsSwitch s := by
    intro s hs
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hs
    have r := hReq E ((hmemR _).mp hE)
    exact ⟨r.src_mem, _, r.tgt_mem, _, r.tgt2_mem, r.adj1, r.adj2, Ne.symm r.idx_ne.2.2⟩
  have hnsw : ∀ s ∈ S, ∀ t ∈ K.V, K.adj s t → ¬ K.IsSwitch t := by
    intro s hs t ht hadj hts
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hs
    have r := hReq E ((hmemR _).mp hE)
    have := (hgood.switch _ r.src_mem _ r.tgt_mem _ r.tgt2_mem r.adj1 r.adj2
      (Ne.symm r.idx_ne.2.2)).2 t ht hadj
    obtain ⟨-, w₁, hw₁, w₂, hw₂, a₁, a₂, hne⟩ := hts
    rcases this with rfl | rfl
    · exact hne ((r.tgt_ord w₁ hw₁ a₁).trans (r.tgt_ord w₂ hw₂ a₂).symm)
    · exact hne ((r.tgt2_ord w₁ hw₁ a₁).trans (r.tgt2_ord w₂ hw₂ a₂).symm)
  have hsize : ∀ i, 2 ≤ ((K.part i) \ S).card := by
    intro i
    by_cases hi : ∃ E ∈ R, idx (u E) = i
    · obtain ⟨E, hE, rfl⟩ := hi
      have r := hReq E ((hmemR _).mp hE)
      have h6 : 6 ≤ K.deg (tgt E) := six_le (hpos E hE) r.bound_tgt
      have hsub : K.nbr (tgt E) ⊆ ((K.part (idx (u E))) \ S) ∪ {src E} := by
        intro w hw
        rw [TG.nbr, mem_filter] at hw
        have hw1 := r.tgt_ord w hw.1 hw.2
        rw [mem_union, mem_sdiff, mem_singleton, TG.part, mem_filter]
        by_cases hwS : w ∈ S
        · right; exact hpart w hwS (src E) (mem_image_of_mem src hE) hw1
        · left; exact ⟨⟨hw.1, hw1⟩, hwS⟩
      have c1 := card_le_card hsub
      have c2 := card_union_le ((K.part (idx (u E))) \ S) {src E}
      rw [card_singleton] at c2
      unfold TG.deg at h6
      omega
    · push_neg at hi
      have hsub : K.part i ⊆ (K.part i) \ S := by
        intro w hw
        rw [mem_sdiff]
        refine ⟨hw, fun hwS => ?_⟩
        obtain ⟨E, hE, rfl⟩ := mem_image.mp hwS
        rw [TG.part, mem_filter] at hw
        exact hi E hE hw.2
      refine le_trans ?_ (card_le_card hsub)
      have hE0R : E0 ∈ R := (hmemR _).mpr hE0
      have r := hReq E0 hE0
      have hc3 := r.cq
      have hcy := r.cy3
      have hle := codeg_le hH (hH _ hGH) i
      rw [← hK] at hle
      have hei : e i ∈ ({u E0, q E0, y E0} : Finset α) := by
        rw [← r.G]; exact mem_image_of_mem e (mem_univ i)
      simp only [mem_insert, mem_singleton] at hei
      rcases hei with h' | h' | h'
      · exact absurd (he (h'.trans r.eu.symm)).symm (hi E0 hE0R)
      · have hii : i = idx (q E0) := he (h'.trans r.eqq.symm)
        rw [hii, r.er_q] at hle
        rw [hii]; omega
      · have hii : i = idx (y E0) := he (h'.trans r.ey.symm)
        rw [hii, r.er_y] at hle
        rw [hii]; omega
  have hδnn : ∀ t, 0 ≤ δ t := by
    intro t
    apply sum_nonneg
    intro E hE
    split_ifs
    · exact (hpos E hE).le
    · exact le_refl 0
  have hδ6 : ∀ t, δ t ≠ 0 → t ∈ K.V ∧ (∃ s ∈ S, K.adj s t) ∧
      δ t < 1 / 12 - 1 / (2 * ((K.deg t : ℚ) + 1)) := by
    intro t ht
    obtain ⟨E, hE, rfl⟩ := hδsupp t ht
    have r := hReq E ((hmemR _).mp hE)
    refine ⟨r.tgt_mem, ⟨src E, mem_image_of_mem src hE, r.adj1⟩, ?_⟩
    rw [hδE E hE]; exact r.bound_tgt
  have hδ7 : ∀ s ∈ S, ∃ t ∈ K.V, K.adj s t ∧ δ t ≠ 0 := by
    intro s hs
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hs
    have r := hReq E ((hmemR _).mp hE)
    exact ⟨tgt E, r.tgt_mem, r.adj1, by rw [hδE E hE]; exact (hpos E hE).ne'⟩
  have key := hAbs K hgood S δ hsw hpart hnsw hsize hδnn hδ6 hδ7
  have hsum : ∑ t ∈ K.V, δ t = ∑ E ∈ R, (2 - charge H E) := by
    show (∑ t ∈ K.V, ∑ E ∈ R, if tgt E = t then 2 - charge H E else 0) = _
    rw [sum_comm]
    apply sum_congr rfl
    intro E hE
    rw [sum_ite_eq, if_pos (hReq E ((hmemR _).mp hE)).tgt_mem]
  rw [hcharge, ← hsum]
  linarith

end E643Z.TRB



/-! # Block TRS: the final summation (proof of Theorem 1.3, p.17 of Zhang) -/

namespace E643Z.TRS

open Finset

section General
variable {α : Type} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- The third vertex y of the triangle is determined: N(u p) has only two elements. -/
lemma y_unique {H : Finset (Finset α)} {u p q y y' : α} (hcp : codeg H {u, p} = 2)
    (h1 : ({u, p, q} : Finset α) ∈ H) (h2 : ({u, p, y} : Finset α) ∈ H)
    (h3 : ({u, p, y'} : Finset α) ∈ H) (hy : y ∉ ({u, p, q} : Finset α))
    (hy' : y' ∉ ({u, p, q} : Finset α)) (huq : u ≠ q) (hpq : p ≠ q) : y = y' := by
  by_contra hne
  simp only [mem_insert, mem_singleton, not_or] at hy hy'
  obtain ⟨hyu, hyp, hyq⟩ := hy
  obtain ⟨hy'u, hy'p, hy'q⟩ := hy'
  have hsub : ({{u, p, q}, {u, p, y}, {u, p, y'}} : Finset (Finset α)) ⊆
      H.filter (fun e => {u, p} ⊆ e) := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rw [mem_filter]
    rcases he with rfl | rfl | rfl
    · refine ⟨h1, ?_⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
    · refine ⟨h2, ?_⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
    · refine ⟨h3, ?_⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
  have hcard : ({{u, p, q}, {u, p, y}, {u, p, y'}} : Finset (Finset α)).card = 3 := by
    rw [card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have hq : q ∈ ({u, p, q} : Finset α) := by simp
      rw [h] at hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with h | h | h
      exacts [huq h.symm, hpq h.symm, hyq h.symm]
    · intro h
      have hq : q ∈ ({u, p, q} : Finset α) := by simp
      rw [h] at hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with h | h | h
      exacts [huq h.symm, hpq h.symm, hy'q h.symm]
    · intro h
      have hq : y ∈ ({u, p, y} : Finset α) := by simp
      rw [h] at hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with h | h | h
      exacts [hyu h, hyp h, hne h]
  have := card_le_card hsub
  unfold codeg at hcp
  omega

/-- Uniqueness of the data of a deficient edge (apex, low spoke, high spoke, triangle vertex). -/
lemma data_unique {H : Finset (Finset α)} {E : Finset α} {u p q x y u' p' q' x' y' : α}
    (h : DefData H E u p q x y) (h' : DefData H E u' p' q' x' y') :
    u' = u ∧ p' = p ∧ q' = q ∧ y' = y := by
  obtain ⟨hE, hup, huq, hpq, hx, hy, hxy, hT, hcp, hcq, huniq, -⟩ := h
  obtain ⟨hE', hup', huq', hpq', hx', hy', hxy', hT', hcp', hcq', -, -⟩ := h'
  have hu : u' = u := (huniq u' p' q' x' y' hE' hx' hy' hxy' hT').1
  subst hu
  have hp'E : p' ∈ ({u', p, q} : Finset α) := by rw [← hE, hE']; simp
  simp only [mem_insert, mem_singleton] at hp'E
  have hp : p' = p := by
    rcases hp'E with h | h | h
    · exact absurd h.symm hup'
    · exact h
    · rw [h] at hcp'; omega
  subst hp
  have hq'E : q' ∈ ({u', p', q} : Finset α) := by rw [← hE, hE']; simp
  simp only [mem_insert, mem_singleton] at hq'E
  have hq : q' = q := by
    rcases hq'E with h | h | h
    · exact absurd h.symm huq'
    · exact absurd h.symm hpq'
    · exact h
  subst hq
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨hT1, -, hT3, -⟩ := hT
  obtain ⟨-, -, hT3', -⟩ := hT'
  have hy0 : y ∉ ({u', p', q'} : Finset α) := by rw [← hE]; exact hy
  have hy0' : y' ∉ ({u', p', q'} : Finset α) := by rw [← hE]; exact hy'
  exact (y_unique hcp hT1 hT3 hT3' hy0 hy0' huq hpq).symm

/-- A deficient edge sends its deficit to at most one receiver. -/
lemma req_unique {H : Finset (Finset α)} {E F F' : Finset α}
    (h : ReqA H E F ∨ ReqB H E F) (h' : ReqA H E F' ∨ ReqB H E F') : F = F' := by
  rcases h with ⟨-, -, u, p, q, x, y, hd, hc, rfl⟩ | ⟨-, -, u, p, q, x, y, hd, hc, rfl⟩ <;>
  rcases h' with ⟨-, -, u', p', q', x', y', hd', hc', rfl⟩ |
    ⟨-, -, u', p', q', x', y', hd', hc', rfl⟩ <;>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := data_unique hd hd'
  · rfl
  · exact absurd hc hc'
  · exact absurd hc' hc
  · rfl

/-- Receivers are edges. -/
lemma req_mem {H : Finset (Finset α)} {E F : Finset α}
    (h : ReqA H E F ∨ ReqB H E F) : F ∈ H := by
  rcases h with ⟨-, -, u, p, q, x, y, hd, -, rfl⟩ | ⟨-, -, u, p, q, x, y, hd, -, rfl⟩
  · obtain ⟨-, -, -, -, -, -, -, ⟨-, -, h3, -⟩, -⟩ := hd
    exact h3
  · obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, -, h5, -⟩, -⟩ := hd
    exact h5

open Classical in
theorem sum_ge (H : Finset (Finset α)) (hU : IsUniform H 3) (hR : ¬ HasRDU H)
    (hD : DefH) (hA : TAH) (hB : TBH) : 2 * (H.card : ℚ) ≤ ∑ E ∈ H, charge H E := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = H.filter (fun E => charge H E < 2) := ⟨_, rfl⟩
  have hex : ∀ E ∈ D, ∃ F, ReqA H E F ∨ ReqB H E F := by
    intro E hE
    rw [hDdef, mem_filter] at hE
    obtain ⟨u, p, q, x, y, hd⟩ := hD H hU hR E hE.1 hE.2
    by_cases hc : codeg H {u, y} = 2
    · exact ⟨_, Or.inl ⟨hE.1, hE.2, u, p, q, x, y, hd, hc, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hE.1, hE.2, u, p, q, x, y, hd, hc, rfl⟩⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Finset α → Finset α, ∀ E ∈ D, ReqA H E (ρ E) ∨ ReqB H E (ρ E) := by
    refine ⟨fun E => if h : ∃ F, ReqA H E F ∨ ReqB H E F then h.choose else ∅, ?_⟩
    intro E hE
    have h := hex E hE
    simp only [dif_pos h]
    exact h.choose_spec
  have hfib : ∀ F, D.filter (fun E => ρ E = F) =
      H.filter (fun E => ReqA H E F ∨ ReqB H E F) := by
    intro F
    ext E
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hED, rfl⟩
      refine ⟨?_, hρ E hED⟩
      rw [hDdef, mem_filter] at hED
      exact hED.1
    · rintro ⟨hEH, hr⟩
      have hED : E ∈ D := by
        rw [hDdef, mem_filter]
        refine ⟨hEH, ?_⟩
        rcases hr with h | h
        exacts [h.2.1, h.2.1]
      exact ⟨hED, req_unique (hρ E hED) hr⟩
  have hbound : ∀ F ∈ D.image ρ, F ∈ H ∧
      ∑ E ∈ D.filter (fun E => ρ E = F), (2 - charge H E) ≤ charge H F - 2 := by
    intro F hF
    obtain ⟨E0, hE0, rfl⟩ := mem_image.1 hF
    have hFH : ρ E0 ∈ H := req_mem (hρ E0 hE0)
    refine ⟨hFH, ?_⟩
    rw [hfib]
    by_cases hAex : ∃ E, ReqA H E (ρ E0)
    · exact hA H hU hR _ hFH hAex
    · have hcongr : H.filter (fun E => ReqA H E (ρ E0) ∨ ReqB H E (ρ E0)) =
          H.filter (fun E => ReqB H E (ρ E0)) := by
        apply filter_congr
        intro E _
        constructor
        · rintro (h | h)
          · exact absurd ⟨E, h⟩ hAex
          · exact h
        · exact Or.inr
      rw [hcongr]
      have hBex : ∃ E, ReqB H E (ρ E0) := by
        rcases hρ E0 hE0 with h | h
        · exact absurd ⟨E0, h⟩ hAex
        · exact ⟨E0, h⟩
      exact hB H hU hR _ hFH hAex hBex
  have hsplit := sum_filter_add_sum_filter_not H (fun E => charge H E < 2)
    (fun E => charge H E - 2)
  rw [← hDdef] at hsplit
  have himg_sub : D.image ρ ⊆ H.filter (fun E => ¬ charge H E < 2) := by
    intro F hF
    obtain ⟨hFH, hb⟩ := hbound F hF
    rw [mem_filter]
    refine ⟨hFH, ?_⟩
    obtain ⟨E0, hE0, rfl⟩ := mem_image.1 hF
    have hpos : 0 < 2 - charge H E0 := by
      rw [hDdef, mem_filter] at hE0
      linarith [hE0.2]
    have hle : 2 - charge H E0 ≤ ∑ E ∈ D.filter (fun E => ρ E = ρ E0), (2 - charge H E) := by
      apply single_le_sum (f := fun E => 2 - charge H E)
      · intro E hE
        rw [mem_filter, hDdef, mem_filter] at hE
        linarith [hE.1.2]
      · rw [mem_filter]
        exact ⟨hE0, rfl⟩
    rw [not_lt]
    linarith
  have h1 : ∑ F ∈ D.image ρ, (charge H F - 2) ≤
      ∑ E ∈ H.filter (fun E => ¬ charge H E < 2), (charge H E - 2) := by
    apply sum_le_sum_of_subset_of_nonneg himg_sub
    intro E hE _
    rw [mem_filter, not_lt] at hE
    linarith [hE.2]
  have hfw := sum_fiberwise_of_maps_to (s := D) (t := D.image ρ) (g := ρ)
    (fun E hE => mem_image_of_mem ρ hE) (fun E => 2 - charge H E)
  have h2 : ∑ E ∈ D, (2 - charge H E) ≤ ∑ F ∈ D.image ρ, (charge H F - 2) := by
    rw [← hfw]
    apply sum_le_sum
    intro F hF
    exact (hbound F hF).2
  have h3 : ∑ E ∈ D, (charge H E - 2) = - ∑ E ∈ D, (2 - charge H E) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro E _
    ring
  have h4 : ∑ E ∈ H, (charge H E - 2) = ∑ E ∈ H, charge H E - 2 * (H.card : ℚ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  linarith

end General

theorem main : HBasic → DefH → TAH → TBH → Target := by
  intro _ hD hA hB n H hU hR
  exact sum_ge H hU hR hD hA hB

end E643Z.TRS


/-! ## Final assembly -/

namespace E643Z.FIN

theorem lts : LT1 ∧ LT2 ∧ LT3 :=
  E643Z.AS.main E643Z.L22.main (E643Z.C0.main E643Z.L22.main) (E643Z.C1.main E643Z.L22.main)
    (E643Z.C2.main E643Z.L22.main)

theorem target : Target :=
  E643Z.TRS.main E643Z.A.main (E643Z.DH.main E643Z.A.main lts.2.1)
    (E643Z.TRA.main E643Z.A.main (E643Z.DH.main E643Z.A.main lts.2.1))
    (E643Z.TRB.main E643Z.A.main (E643Z.DH.main E643Z.A.main lts.2.1)
      (E643Z.TB.main lts.2.2))

end E643Z.FIN

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R3_H2_R1.H2 := by
  intro n H hU hF
  exact E643Z.FIN.target n H hU hF

