import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/-! A finite search for the double-centre grid of order ten.

Index the 72 two-secants by the nonattacking pairs of cells in the 4 by 4 grid.
Private points become six perfect matchings on the twelve cells outside each
heavy line. The five tail points become perfect matchings on all sixteen cells.
An independent permutation of each coordinate puts the marked secant at
(0,0)--(1,1). This only normalizes the marked secant; it requires no canonical
choice of the other heavy blocks.

On each of rows 2 and 3 the private point through the pivot has one other
secant between rows 0 and 1. Four matching vertices in each of the three
eligible rows force exactly two edges between any two of them. Call the
other secant the companion. Use the transposed definition on columns 2 and 3.
The three steps correspond to the two companion secants intersecting in
neither, exactly one, or both coordinate directions. Counting up to pivot
symmetries gives 27,884, 48,571 and 20,089 candidate four-point choices.

The matching formulation credits @rickmanelius. -/
-- uses note #92482
-- Credit: @liquidk


namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

theorem count_grid_edge_pairs : Fintype.card {q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // q.1.1 < q.2.1 ∧ q.1.2 ≠ q.2.2} = 72 := by decide

set_option maxHeartbeats 500000 in
open Classical in
theorem canonical_of_counterexample (h : ¬ OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2) :
  let G := Fin 4 × Fin 4
  let L := Fin 4 ⊕ Fin 4
  let E := {p : G × G // p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2}
  let M := (L × Fin 6) ⊕ Fin 5
  let pivot : E := ⟨((0,0),(1,1)), by decide⟩
  let incident (e : E) (u : G) := u = e.val.1 ∨ u = e.val.2
  let onAxis (d : L) (u : G) := d.elim (fun a => decide (a=u.1)) (fun b => decide (b=u.2))
  let bags (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) (m : M) :=
    m.elim (fun p => A p.1 p.2) T
  let good (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) : Prop :=
    (∀ d k, (A d k).card = 6 ∧ ∀ u : G,
      ((A d k).filter (fun e => incident e u)).card = if onAxis d u then 0 else 1) ∧
    (∀ k, (T k).card = 8 ∧ ∀ u : G, ((T k).filter (fun e => incident e u)).card = 1) ∧
    (∀ d e, (Finset.univ.filter (fun k : Fin 6 => e ∈ A d k)).card =
      if ∃ u : G, incident e u ∧ onAxis d u = true then 0 else 1) ∧
    (∀ k, pivot ∈ T k) ∧
    (∀ a b : M, a ≠ b → ((bags A T a) ∩ (bags A T b)).card ≤ 1)
  ∃ A T, good A T := by
  classical
  intro G L Pair Mark rootPair edgeHas onDir canonicalBag CanonicalModel
  let grid (u : (Fin 4 × Fin 4)) : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) := .inl (.inl u)
  let privatePoint (d : (Fin 4 ⊕ Fin 4)) (k : Fin 6) : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) := .inl (.inr (.inr (d,k)))
  let tailPoint (k : Fin 5) : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) := .inr k
  let endpoint (E : Fin 72 ≃ {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) (i : Fin 72) (u : (Fin 4 × Fin 4)) :=
    u=(E i).val.1 ∨ u=(E i).val.2
  let centre (z : Fin 2) : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) := .inl (.inr (.inl z))
  let pointOf : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5) → (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) := fun
    | .inl (d,k) => privatePoint d k
    | .inr k => tailPoint k
  let bitsOf (M : (Fin 4 ⊕ Fin 4) ⊕ Fin 72 → (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) → Bool) (i : Fin 72) (a : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) := M (.inr i) (pointOf a)
  let BitTable := Fin 72 → (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5) → Bool
  let AxisBags := (Fin 4 ⊕ Fin 4) → Fin 6 → Finset {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}
  let TailBags := Fin 5 → Finset {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}
  let GridSearch (E : Fin 72 ≃ {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) (F : BitTable) : Prop :=
    let bag (a : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) := univ.filter fun i => F i a = true
    (∀ d k, (bag (.inl (d,k))).card = 6 ∧ ∀ u,
      ((bag (.inl (d,k))).filter (fun i ↦ endpoint E i u)).card =
        if onDir d u then 0 else 1) ∧
    (∀ k, (bag (.inr k)).card = 8 ∧ ∀ u,
      ((bag (.inr k)).filter (fun i ↦ endpoint E i u)).card = 1) ∧
    (∀ d i, (univ.filter (fun k : Fin 6 ↦ F i (.inl (d,k)) = true)).card =
      if ∃ u, endpoint E i u ∧ onDir d u = true then 0 else 1) ∧
    (∀ a b : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5), a ≠ b → ∀ i j, F i a = true → F i b = true →
      F j a = true → F j b = true → i=j) ∧
    (∀ k : Fin 5, F 0 (.inr k) = true) ∧ True
  have count_pairs : Fintype.card {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2} = 72 := count_grid_edge_pairs
  have grid_pair_equiv (M : (Fin 4 ⊕ Fin 4) ⊕ Fin 72 → (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) → Bool)
      (hcount : ∀ b : Fin 72, ((univ.filter fun x : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) ↦ ∃ a c : Fin 4, x = grid (a,c)).filter
        fun x ↦ M (.inr b) x = true).card = 2)
      (unique : ∀ x y : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5), x ≠ y → ∀ l m : (Fin 4 ⊕ Fin 4) ⊕ Fin 72, M l x = true → M l y = true →
        M m x = true → M m y = true → l = m)
      (hrow : ∀ a b j : Fin 4, M (.inl (.inl a)) (grid (b,j)) = decide (a=b))
      (hcol : ∀ a b j : Fin 4, M (.inl (.inr a)) (grid (j,b)) = decide (a=b)) :
      ∃ E : Fin 72 ≃ {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}, ∀ i u, M (.inr i) (grid u) = true ↔
        u = (E i).val.1 ∨ u = (E i).val.2 := by
    classical
    let emb : (Fin 4 × Fin 4) ↪ (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) := ⟨grid, fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
    have hU : (univ.filter fun x : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) ↦ ∃ a c : Fin 4, x = grid (a,c)) = univ.map emb := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨a,c,rfl⟩; exact ⟨(a,c),rfl⟩
      · rintro ⟨⟨a,c⟩,rfl⟩; exact ⟨a,c,rfl⟩
    let hit (i : Fin 72) (u : (Fin 4 × Fin 4)) := M (.inr i) (grid u) = true
    have two (i : Fin 72) : (univ.filter (hit i)).card = 2 := by
      have h := hcount i
      rw [hU, filter_map, card_map] at h
      exact h
    have apart (i : Fin 72) (u v : (Fin 4 × Fin 4)) (hne : u ≠ v) (hu : hit i u) (hv : hit i v) :
        u.1 ≠ v.1 ∧ u.2 ≠ v.2 := by
      have hg : grid u ≠ grid v := fun h => hne (emb.injective h)
      constructor
      · intro h
        have e := unique _ _ hg (.inl (.inl u.1)) (.inr i) (by simp [hrow])
          (by simp [hrow,h]) hu hv
        contradiction
      · intro h
        have e := unique _ _ hg (.inl (.inr u.2)) (.inr i) (by simp [hcol])
          (by simp [hcol,h]) hu hv
        contradiction
    have rep (i : Fin 72) : ∃ q : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}, ∀ u, hit i u ↔ u=q.val.1 ∨ u=q.val.2 := by
      obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (two i)
      have mem (u : (Fin 4 × Fin 4)) : hit i u ↔ u=a ∨ u=b := by
        have eq := Finset.ext_iff.mp he u
        simpa using eq
      obtain ⟨r,c⟩ := apart i a b hab ((mem a).2 (Or.inl rfl)) ((mem b).2 (Or.inr rfl))
      rcases lt_or_gt_of_ne r with lo | hi
      · exact ⟨⟨(a,b),lo,c⟩,mem⟩
      · exact ⟨⟨(b,a),hi,Ne.symm c⟩, fun u => (mem u).trans or_comm⟩
    choose F hF using rep
    have inj : Function.Injective F := by
      intro i j eq
      let u := (F i).val.1
      let v := (F i).val.2
      have hne : u ≠ v := by
        intro h
        exact (ne_of_lt (F i).property.1) (congrArg Prod.fst h)
      have hi : hit i u := (hF i u).2 (Or.inl rfl)
      have hi' : hit i v := (hF i v).2 (Or.inr rfl)
      have hj : hit j u := (hF j u).2 (Or.inl (congrArg (fun q : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2} ↦ q.val.1) eq))
      have hj' : hit j v := (hF j v).2 (Or.inr (congrArg (fun q : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2} ↦ q.val.2) eq))
      exact Sum.inr.inj (unique (grid u) (grid v) (fun h => hne (emb.injective h))
        (.inr i) (.inr j) hi hi' hj hj')
    have bij := (Fintype.bijective_iff_injective_and_card F).mpr
      ⟨inj, (Fintype.card_fin _).trans count_pairs.symm⟩
    exact ⟨Equiv.ofBijective F bij,hF⟩
  have matchings (M : (Fin 4 ⊕ Fin 4) ⊕ Fin 72 → (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) → Bool) (E : Fin 72 ≃ {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2})
      (hE : ∀ i u, M (.inr i) (grid u) = true ↔ endpoint E i u)
      (hoff : ∀ p ∉ (univ.filter fun x : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) ↦ ∃ a b : Fin 4, x=grid (a,b)),
        2*(univ.filter fun a : (Fin 4 ⊕ Fin 4) ↦ M (.inl a) p = true).card +
          (univ.filter fun i : Fin 72 ↦ M (.inr i) p = true).card = 8)
      (hmarks : ∀ a b i, M (.inl a) (privatePoint b i) = decide (a=b))
      (htail : ∀ a i, M (.inl a) (tailPoint i) = false)
      (joins : ∀ u : (Fin 4 × Fin 4), ∀ x : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5), grid u ≠ x →
        ∃! l : (Fin 4 ⊕ Fin 4) ⊕ Fin 72, M l (grid u) = true ∧ M l x = true) :
      let edges (x : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5)) := univ.filter fun i : Fin 72 ↦ M (.inr i) x = true
      (∀ d k, (edges (privatePoint d k)).card = 6 ∧ ∀ u : (Fin 4 × Fin 4),
          ((edges (privatePoint d k)).filter (fun i ↦ endpoint E i u)).card =
            if M (.inl d) (grid u) then 0 else 1) ∧
      (∀ k, (edges (tailPoint k)).card = 8 ∧ ∀ u : (Fin 4 × Fin 4),
          ((edges (tailPoint k)).filter (fun i ↦ endpoint E i u)).card = 1) := by
    classical
    intro edges
    have deg (x : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5)) (u : (Fin 4 × Fin 4)) (hx : grid u ≠ x) :
        ((edges x).filter (fun i ↦ endpoint E i u)).card =
        if ∃ d : (Fin 4 ⊕ Fin 4), M (.inl d) (grid u) = true ∧ M (.inl d) x = true then 0 else 1 := by
      let s := (edges x).filter fun i ↦ endpoint E i u
      have mem (i : Fin 72) : i ∈ s ↔ M (.inr i) (grid u) = true ∧ M (.inr i) x = true := by
        simp [s, edges, hE, and_comm]
      obtain ⟨l,hl,only⟩ := joins u x hx
      split_ifs with heavy
      · obtain ⟨d,hd⟩ := heavy
        have hd' := only (.inl d) hd
        change s.card = 0
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have absurd := (only (.inr i) ((mem i).1 hi)).trans hd'.symm
        cases absurd
      · cases l with
        | inl d => exact False.elim (heavy ⟨d,hl⟩)
        | inr i =>
          apply card_eq_one.mpr
          refine ⟨i, ?_⟩
          ext j
          change j ∈ s ↔ _
          rw [mem_singleton, mem]
          exact ⟨fun hj ↦ Sum.inr.inj (only (.inr j) hj), fun e ↦ e ▸ hl⟩
    constructor
    · intro d k
      have h := hoff (privatePoint d k) (by simp [privatePoint, grid])
      have onlyd : (univ.filter fun a : (Fin 4 ⊕ Fin 4) ↦ a=d) = {d} := by ext a; simp
      simp [hmarks, onlyd] at h
      constructor
      · change (univ.filter fun i : Fin 72 ↦ M (.inr i) (privatePoint d k) = true).card = 6
        omega
      · intro u
        rw [deg _ _ (by simp [grid, privatePoint])]
        simp [hmarks]
    · intro k
      have h := hoff (tailPoint k) (by simp [tailPoint, grid])
      simp [htail] at h
      refine ⟨h,?_⟩
      intro u
      rw [deg _ _ (by simp [grid, tailPoint])]
      simp [htail]
  have pointOf_injective : Function.Injective pointOf := by
    rintro (⟨d,k⟩ | k) (⟨d',k'⟩ | k') h <;> simp [pointOf,privatePoint,tailPoint] at h ⊢ <;> exact h
  have no_centre (M : (Fin 4 ⊕ Fin 4) ⊕ Fin 72 → (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) → Bool) (E : Fin 72 ≃ {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2})
      (hE : ∀ i u, M (.inr i) (grid u) = true ↔ endpoint E i u)
      (unique : ∀ x y : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5), x ≠ y → ∀ l m : (Fin 4 ⊕ Fin 4) ⊕ Fin 72, M l x = true → M l y = true →
        M m x = true → M m y = true → l = m)
      (hr : ∀ d u, M (.inl d) (grid u) = onDir d u)
      (hc : ∀ a : Fin 4, ∀ i : Fin 2, M (.inl (.inl a)) (centre i) = decide (i=0) ∧
        M (.inl (.inr a)) (centre i) = decide (i=1)) :
      ∀ i z, M (.inr i) (centre z) = false := by
    intro i z
    apply Bool.eq_false_iff.mpr
    intro h
    let a := (E i).val.1
    have ha := (hE i a).mpr (Or.inl rfl)
    have bad (d : (Fin 4 ⊕ Fin 4)) (h1 : M (.inl d) (grid a) = true) (h2 : M (.inl d) (centre z) = true) :
        False := by
      have e := unique (grid a) (centre z) (by simp [grid,centre]) (.inl d) (.inr i) h1 h2 ha h
      cases e
    fin_cases z
    · exact bad (.inl a.1) (by simp [hr,onDir]) (by simpa using (hc a.1 0).1)
    · exact bad (.inr a.2) (by simp [hr,onDir]) (by simpa using (hc a.2 1).2)
  have partition (M : (Fin 4 ⊕ Fin 4) ⊕ Fin 72 → (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) → Bool) (E : Fin 72 ≃ {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2})
      (hE : ∀ i u, M (.inr i) (grid u) = true ↔ endpoint E i u)
      (hr : ∀ d u, M (.inl d) (grid u) = onDir d u)
      (hc : ∀ i k, M (.inr i) (centre k) = false)
      (hmarks : ∀ a b i, M (.inl a) (privatePoint b i) = decide (a=b))
      (htail : ∀ a i, M (.inl a) (tailPoint i) = false)
      (meet : ∀ d : (Fin 4 ⊕ Fin 4), ∀ l : (Fin 4 ⊕ Fin 4) ⊕ Fin 72, .inl d ≠ l →
        ∃! p, M (.inl d) p = true ∧ M l p = true) (d : (Fin 4 ⊕ Fin 4)) (i : Fin 72) :
      (univ.filter (fun k : Fin 6 ↦ bitsOf M i (.inl (d,k)) = true)).card =
        if ∃ u, endpoint E i u ∧ onDir d u = true then 0 else 1 := by
    classical
    obtain ⟨x,hx,only⟩ := meet d (.inr i) (by simp)
    have priv (k : Fin 6) (hm : bitsOf M i (.inl (d,k)) = true) :
        privatePoint d k = x := only _ ⟨by simp [hmarks],hm⟩
    split_ifs with hit
    · obtain ⟨u,hu,hd⟩ := hit
      have he : grid u = x := only _ ⟨(hr d u).trans hd,(hE i u).mpr hu⟩
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have e := (priv k (mem_filter.mp hk).2).trans he.symm
      cases e
    · rcases x with ((u | (k | ⟨a,k⟩)) | k)
      · exact False.elim (hit ⟨u,(hE i u).mp hx.2,(hr d u).symm.trans hx.1⟩)
      · exact False.elim (by simpa [hc i k] using (show M (.inr i) (centre k) = true from hx.2))
      · have eq : d=a := of_decide_eq_true ((hmarks d a k).symm.trans hx.1)
        subst a
        apply card_eq_one.mpr
        refine ⟨k, ?_⟩
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          simpa [privatePoint] using priv z h
        · rintro rfl; exact hx.2
      · exact False.elim (by simpa [htail d k] using (show M (.inl d) (tailPoint k) = true from hx.1))
  have bags_linear (M : (Fin 4 ⊕ Fin 4) ⊕ Fin 72 → (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5) → Bool)
      (unique : ∀ x y : (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 5), x ≠ y → ∀ l m : (Fin 4 ⊕ Fin 4) ⊕ Fin 72, M l x = true → M l y = true →
        M m x = true → M m y = true → l = m) :
      ∀ a b : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5), a ≠ b → ∀ i j, bitsOf M i a = true → bitsOf M i b = true →
        bitsOf M j a = true → bitsOf M j b = true → i=j :=
    fun a b hab i j h1 h2 h3 h4 ↦ Sum.inr.inj (unique _ _
      (fun e => hab (pointOf_injective e)) (.inr i) (.inr j) h1 h2 h3 h4)
  have model_of_counterexample
      (h : ¬ OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2) :
      ∃ E F, GridSearch E F := by
    classical
    unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 at h
    dsimp only at h
    obtain ⟨M,_,cnt,_,hoff,meet,unique,hrow,hcol,hcent,hmarks,htail,hpivot,through,joins⟩ :=
      Classical.not_not.mp h
    obtain ⟨E,hE⟩ := grid_pair_equiv M cnt unique hrow hcol
    have dir (d : (Fin 4 ⊕ Fin 4)) (u : (Fin 4 × Fin 4)) : M (.inl d) (grid u) = onDir d u := by
      cases d with
      | inl d => exact hrow d u.1 u.2
      | inr d => exact hcol d u.2 u.1
    have cen := no_centre M E hE unique dir hcent
    have deg := matchings M E hE hoff hmarks htail joins
    let F := bitsOf M
    refine ⟨E,F, ?_, deg.2, partition M E hE dir cen hmarks htail meet,
      bags_linear M unique, hpivot, ?_⟩
    · intro d k
      simpa only [dir,F,bitsOf,pointOf] using deg.1 d k
    · trivial
  let pinTwo (a b : Fin 4) : Equiv.Perm (Fin 4) :=
    (Equiv.swap a 0).trans (Equiv.swap (Equiv.swap a 0 b) 1)
  have pinTwo_left (a b : Fin 4) (h : a ≠ b) : pinTwo a b a = 0 := by
    have hb : Equiv.swap a 0 b ≠ 0 := by
      intro e
      apply h
      exact (Equiv.swap a 0).injective ((Equiv.swap_apply_left a 0).trans e.symm)
    simp [pinTwo, Equiv.swap_apply_of_ne_of_ne hb.symm (by decide : (0 : Fin 4) ≠ 1)]
  have pinTwo_right (a b : Fin 4) : pinTwo a b b = 1 := by simp [pinTwo]
  let sameEdge (e : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) (u v : (Fin 4 × Fin 4)) : Prop :=
    (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)
  have edge_ext {e f : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}} {u v : (Fin 4 × Fin 4)} (he : sameEdge e u v) (hf : sameEdge f u v) :
      e = f := by
    obtain ⟨⟨x,y⟩, h⟩ := e
    obtain ⟨⟨z,w⟩, k⟩ := f
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | rfl | exact False.elim (lt_asymm h.1 k.1)
  let mapPair (R C : Equiv.Perm (Fin 4)) (e : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2} :=
    let u := (R e.val.1.1, C e.val.1.2)
    let v := (R e.val.2.1, C e.val.2.2)
    if lt : u.1 < v.1 then ⟨(u,v),lt, C.injective.ne e.property.2⟩
    else ⟨(v,u),lt_of_le_of_ne (le_of_not_gt lt) ((R.injective.ne (ne_of_lt e.property.1)).symm),
       (C.injective.ne e.property.2).symm⟩
  have mapPair_spec (R C : Equiv.Perm (Fin 4)) (e : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) :
      sameEdge (mapPair R C e) ((R.prodCongr C) e.val.1) ((R.prodCongr C) e.val.2) := by
    by_cases lt : R e.val.1.1 < R e.val.2.1 <;> simp [mapPair,sameEdge,lt,Equiv.prodCongr_apply,Prod.map]
  have mapPair_inv (R C : Equiv.Perm (Fin 4)) (e : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) :
      mapPair R.symm C.symm (mapPair R C e) = e := by
    apply edge_ext (u:=e.val.1) (v:=e.val.2) _ (Or.inl ⟨rfl,rfl⟩)
    have f := mapPair_spec R.symm C.symm (mapPair R C e)
    rcases mapPair_spec R C e with ⟨h,k⟩ | ⟨h,k⟩
    · simpa only [h,k, Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply, Prod.mk.eta] using f
    · have g : sameEdge (mapPair R.symm C.symm (mapPair R C e)) e.val.2 e.val.1 := by
        simpa only [h,k,Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply, Prod.mk.eta] using f
      exact g.symm
  let pairPerm (R C : Equiv.Perm (Fin 4)) : Equiv.Perm {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2} :=
    ⟨mapPair R C, mapPair R.symm C.symm, mapPair_inv R C, mapPair_inv R.symm C.symm⟩
  have normalizeMarked (e : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) :
      ∃ R C : Equiv.Perm (Fin 4), pairPerm R C e = rootPair := by
    let R := pinTwo e.val.1.1 e.val.2.1
    let C := pinTwo e.val.1.2 e.val.2.2
    have a := pinTwo_left _ _ (ne_of_lt e.property.1)
    have b := pinTwo_left _ _ e.property.2
    refine ⟨R, C, edge_ext (u:=(0,0)) (v:=(1,1)) ?_ (Or.inl ⟨rfl,rfl⟩)⟩
    change sameEdge (mapPair R C e) (0,0) (1,1)
    have h := mapPair_spec R C e
    simpa only [R,C,Equiv.prodCongr_apply, Prod.map, a,b,pinTwo_right] using h
  have edgeHas_mapPair (R C : Equiv.Perm (Fin 4)) (e : {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}) (u : (Fin 4 × Fin 4)) :
      edgeHas (pairPerm R C e) ((R.prodCongr C) u) ↔ edgeHas e u := by
    change edgeHas (mapPair R C e) _ ↔ _
    rcases mapPair_spec R C e with ⟨he,hf⟩ | ⟨he,hf⟩
    · simp only [edgeHas, he, hf, EmbeddingLike.apply_eq_iff_eq]
    · simp only [edgeHas, he, hf, EmbeddingLike.apply_eq_iff_eq]
      exact or_comm
  have onDir_transport (R C : Equiv.Perm (Fin 4)) (d : (Fin 4 ⊕ Fin 4)) (u : (Fin 4 × Fin 4)) :
      onDir ((R.sumCongr C) d) ((R.prodCongr C) u) = onDir d u := by
    cases d <;> simp [onDir, Equiv.prodCongr_apply, Prod.map]
  have canonical_of_search {E : Fin 72 ≃ {z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2}} {F : BitTable} (h : GridSearch E F) :
      ∃ A T, CanonicalModel A T := by
    classical
    obtain ⟨slot,tail,part,linear,pivot,_⟩ := h
    obtain ⟨R,C,pin⟩ := normalizeMarked (E 0)
    let D := R.sumCongr C
    let U := R.prodCongr C
    let W := E.trans (pairPerm R C)
    let bag (a : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) := univ.filter fun i : Fin 72 => F i a = true
    let moved (a : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) := (bag a).map W.toEmbedding
    let A : AxisBags := fun d k => moved (.inl (D.symm d,k))
    let T : TailBags := fun k => moved (.inr k)
    have cardMoved (a : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) : (moved a).card = (bag a).card := card_map _
    have memMoved (a : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) (i : Fin 72) : W i ∈ moved a ↔ F i a = true := by
      change W.toEmbedding i ∈ (bag a).map W.toEmbedding ↔ _
      simp [bag]
    have degree (a : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) (u : (Fin 4 × Fin 4)) :
        ((moved a).filter (fun e => edgeHas e (U u))).card =
        ((bag a).filter (fun i => endpoint E i u)).card := by
      change (((bag a).map W.toEmbedding).filter _).card = _
      rw [filter_map, card_map]
      apply congrArg Finset.card
      apply filter_congr
      intro i _
      exact edgeHas_mapPair R C (E i) u
    have movedSlot (d : (Fin 4 ⊕ Fin 4)) (k : Fin 6) : A (D d) k = moved (.inl (d,k)) := by
      simp only [A, Equiv.symm_apply_apply]
    refine ⟨A,T,?_⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro d k
      obtain ⟨d,rfl⟩ := D.surjective d
      rw [movedSlot, cardMoved]
      refine ⟨(slot d k).1, ?_⟩
      intro u
      obtain ⟨u,rfl⟩ := U.surjective u
      rw [degree, onDir_transport]
      exact (slot d k).2 u
    · intro k
      refine ⟨(cardMoved (.inr k)).trans (tail k).1, ?_⟩
      intro u
      obtain ⟨u,rfl⟩ := U.surjective u
      exact (degree (.inr k) u).trans ((tail k).2 u)
    · intro d e
      obtain ⟨d,rfl⟩ := D.surjective d
      obtain ⟨i,rfl⟩ := W.surjective e
      have contact : (∃ v, edgeHas (W i) v ∧ onDir (D d) v = true) ↔
          ∃ u, endpoint E i u ∧ onDir d u = true := by
        constructor
        · rintro ⟨v,hv,hd⟩
          obtain ⟨u,rfl⟩ := U.surjective v
          exact ⟨u,(edgeHas_mapPair R C (E i) u).mp hv,(onDir_transport R C d u).symm ▸ hd⟩
        · rintro ⟨u,hu,hd⟩
          exact ⟨U u,(edgeHas_mapPair R C (E i) u).mpr hu,(onDir_transport R C d u) ▸ hd⟩
      simpa only [movedSlot, memMoved, contact] using part d i
    · intro k
      change rootPair ∈ moved (.inr k)
      rw [← pin]
      exact (memMoved _ 0).mpr (pivot k)
    · intro a b ne
      let back : Equiv.Perm (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5) :=
        ((D.symm.prodCongr (Equiv.refl (Fin 6))).sumCongr (Equiv.refl (Fin 5)))
      have get (m : (((Fin 4 ⊕ Fin 4) × Fin 6) ⊕ Fin 5)) : canonicalBag A T m = moved (back m) := by
        rcases m with ⟨d,k⟩ | k <;> rfl
      rw [get, get, card_le_one]
      intro e he f hf
      obtain ⟨i,rfl⟩ := W.surjective e
      obtain ⟨j,rfl⟩ := W.surjective f
      rw [mem_inter, memMoved, memMoved] at he hf
      exact congrArg W (linear _ _ (back.injective.ne ne) i j he.1 he.2 hf.1 hf.2)
  obtain ⟨E,F,hF⟩ := model_of_counterexample h
  exact canonical_of_search hF

open Classical in
/-- Exclude matching completions when companions share a grid point in neither of the two directions. -/
def H1 : Prop :=
  let G := Fin 4 × Fin 4
  let L := Fin 4 ⊕ Fin 4
  let E := {p : G × G // p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2}
  let M := (L × Fin 6) ⊕ Fin 5
  let pivot : E := ⟨((0,0),(1,1)), by decide⟩
  let incident (e : E) (u : G) := u = e.val.1 ∨ u = e.val.2
  let onAxis (d : L) (u : G) := d.elim (fun a => decide (a=u.1)) (fun b => decide (b=u.2))
  let bags (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) (m : M) :=
    m.elim (fun p => A p.1 p.2) T
  let good (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) : Prop :=
    (∀ d k, (A d k).card = 6 ∧ ∀ u : G,
      ((A d k).filter (fun e => incident e u)).card = if onAxis d u then 0 else 1) ∧
    (∀ k, (T k).card = 8 ∧ ∀ u : G, ((T k).filter (fun e => incident e u)).card = 1) ∧
    (∀ d e, (Finset.univ.filter (fun k : Fin 6 => e ∈ A d k)).card =
      if ∃ u : G, incident e u ∧ onAxis d u = true then 0 else 1) ∧
    (∀ k, pivot ∈ T k) ∧
    (∀ a b : M, a ≠ b → ((bags A T a) ∩ (bags A T b)).card ≤ 1)
  let links (dir : G → Fin 4) (e : E) :=
    (dir e.val.1 = 0 ∧ dir e.val.2 = 1) ∨ (dir e.val.1 = 1 ∧ dir e.val.2 = 0)
  let shares (A : L → Fin 6 → Finset E) (d₁ d₂ : L) (dir : G → Fin 4) :=
    ∃ i j : Fin 6, pivot ∈ A d₁ i ∧ pivot ∈ A d₂ j ∧
    ∃ e ∈ A d₁ i, ∃ f ∈ A d₂ j, e ≠ pivot ∧ f ≠ pivot ∧ links dir e ∧ links dir f ∧
      ∃ u : G, incident e u ∧ incident f u
  let rows (A : L → Fin 6 → Finset E) := shares A (.inl 2) (.inl 3) Prod.fst
  let cols (A : L → Fin 6 → Finset E) := shares A (.inr 2) (.inr 3) Prod.snd
  ¬ ∃ A T, good A T ∧ (¬rows A ∧ ¬cols A)

open Classical in
/-- Exclude matching completions when companions share a grid point in exactly one of the two directions. -/
def H2 : Prop :=
  let G := Fin 4 × Fin 4
  let L := Fin 4 ⊕ Fin 4
  let E := {p : G × G // p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2}
  let M := (L × Fin 6) ⊕ Fin 5
  let pivot : E := ⟨((0,0),(1,1)), by decide⟩
  let incident (e : E) (u : G) := u = e.val.1 ∨ u = e.val.2
  let onAxis (d : L) (u : G) := d.elim (fun a => decide (a=u.1)) (fun b => decide (b=u.2))
  let bags (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) (m : M) :=
    m.elim (fun p => A p.1 p.2) T
  let good (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) : Prop :=
    (∀ d k, (A d k).card = 6 ∧ ∀ u : G,
      ((A d k).filter (fun e => incident e u)).card = if onAxis d u then 0 else 1) ∧
    (∀ k, (T k).card = 8 ∧ ∀ u : G, ((T k).filter (fun e => incident e u)).card = 1) ∧
    (∀ d e, (Finset.univ.filter (fun k : Fin 6 => e ∈ A d k)).card =
      if ∃ u : G, incident e u ∧ onAxis d u = true then 0 else 1) ∧
    (∀ k, pivot ∈ T k) ∧
    (∀ a b : M, a ≠ b → ((bags A T a) ∩ (bags A T b)).card ≤ 1)
  let links (dir : G → Fin 4) (e : E) :=
    (dir e.val.1 = 0 ∧ dir e.val.2 = 1) ∨ (dir e.val.1 = 1 ∧ dir e.val.2 = 0)
  let shares (A : L → Fin 6 → Finset E) (d₁ d₂ : L) (dir : G → Fin 4) :=
    ∃ i j : Fin 6, pivot ∈ A d₁ i ∧ pivot ∈ A d₂ j ∧
    ∃ e ∈ A d₁ i, ∃ f ∈ A d₂ j, e ≠ pivot ∧ f ≠ pivot ∧ links dir e ∧ links dir f ∧
      ∃ u : G, incident e u ∧ incident f u
  let rows (A : L → Fin 6 → Finset E) := shares A (.inl 2) (.inl 3) Prod.fst
  let cols (A : L → Fin 6 → Finset E) := shares A (.inr 2) (.inr 3) Prod.snd
  ¬ ∃ A T, good A T ∧ ((rows A ∧ ¬cols A) ∨ (¬rows A ∧ cols A))

open Classical in
/-- Exclude matching completions when companions share a grid point in both of the two directions. -/
def H3 : Prop :=
  let G := Fin 4 × Fin 4
  let L := Fin 4 ⊕ Fin 4
  let E := {p : G × G // p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2}
  let M := (L × Fin 6) ⊕ Fin 5
  let pivot : E := ⟨((0,0),(1,1)), by decide⟩
  let incident (e : E) (u : G) := u = e.val.1 ∨ u = e.val.2
  let onAxis (d : L) (u : G) := d.elim (fun a => decide (a=u.1)) (fun b => decide (b=u.2))
  let bags (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) (m : M) :=
    m.elim (fun p => A p.1 p.2) T
  let good (A : L → Fin 6 → Finset E) (T : Fin 5 → Finset E) : Prop :=
    (∀ d k, (A d k).card = 6 ∧ ∀ u : G,
      ((A d k).filter (fun e => incident e u)).card = if onAxis d u then 0 else 1) ∧
    (∀ k, (T k).card = 8 ∧ ∀ u : G, ((T k).filter (fun e => incident e u)).card = 1) ∧
    (∀ d e, (Finset.univ.filter (fun k : Fin 6 => e ∈ A d k)).card =
      if ∃ u : G, incident e u ∧ onAxis d u = true then 0 else 1) ∧
    (∀ k, pivot ∈ T k) ∧
    (∀ a b : M, a ≠ b → ((bags A T a) ∩ (bags A T b)).card ≤ 1)
  let links (dir : G → Fin 4) (e : E) :=
    (dir e.val.1 = 0 ∧ dir e.val.2 = 1) ∨ (dir e.val.1 = 1 ∧ dir e.val.2 = 0)
  let shares (A : L → Fin 6 → Finset E) (d₁ d₂ : L) (dir : G → Fin 4) :=
    ∃ i j : Fin 6, pivot ∈ A d₁ i ∧ pivot ∈ A d₂ j ∧
    ∃ e ∈ A d₁ i, ∃ f ∈ A d₂ j, e ≠ pivot ∧ f ≠ pivot ∧ links dir e ∧ links dir f ∧
      ∃ u : G, incident e u ∧ incident f u
  let rows (A : L → Fin 6 → Finset E) := shares A (.inl 2) (.inl 3) Prod.fst
  let cols (A : L → Fin 6 → Finset E) := shares A (.inr 2) (.inr 3) Prod.snd
  ¬ ∃ A T, good A T ∧ (rows A ∧ cols A)

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ h₃
  by_contra h
  obtain ⟨A, T, valid⟩ := canonical_of_counterexample h
  let G := Fin 4 × Fin 4
  let L := Fin 4 ⊕ Fin 4
  let E := {p : G × G // p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2}
  let pivot : E := ⟨((0,0),(1,1)), by decide⟩
  let incident (e : E) (u : G) := u = e.val.1 ∨ u = e.val.2
  let links (dir : G → Fin 4) (e : E) :=
    (dir e.val.1 = 0 ∧ dir e.val.2 = 1) ∨ (dir e.val.1 = 1 ∧ dir e.val.2 = 0)
  let shares (A : L → Fin 6 → Finset E) (d₁ d₂ : L) (dir : G → Fin 4) :=
    ∃ i j : Fin 6, pivot ∈ A d₁ i ∧ pivot ∈ A d₂ j ∧
    ∃ e ∈ A d₁ i, ∃ f ∈ A d₂ j, e ≠ pivot ∧ f ≠ pivot ∧ links dir e ∧ links dir f ∧
      ∃ u : G, incident e u ∧ incident f u
  let rows (A : L → Fin 6 → Finset E) := shares A (.inl 2) (.inl 3) Prod.fst
  let cols (A : L → Fin 6 → Finset E) := shares A (.inr 2) (.inr 3) Prod.snd
  by_cases hr : rows A
  · by_cases hc : cols A
    · exact h₃ ⟨A,T,valid,hr,hc⟩
    · exact h₂ ⟨A,T,valid,Or.inl ⟨hr,hc⟩⟩
  · by_cases hc : cols A
    · exact h₂ ⟨A,T,valid,Or.inr ⟨hr,hc⟩⟩
    · exact h₁ ⟨A,T,valid,hr,hc⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
