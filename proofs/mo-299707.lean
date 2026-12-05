import OMAStatements.S_mo_299707
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Proof of `mo-299707`: Planarization by legal edge rewiring.

Two self-contained parts:
1. Any two simple graphs `G, H` on `Fin n` with `G.card = H.card` are connected by a finite
   sequence of legal edge rewirings (`Relation.ReflTransGen Rewire G H`). Indeed, whenever
   `e ∈ G \ H` and `f ∈ H \ G`, either `e` and `f` share a vertex (1 rewire) or they are
   disjoint (`e = s(u,v)`, `f = s(x,y)`), in which case using the cross edge `g = s(u,x)`
   executes `(e ↦ g, g ↦ f)` if `g ∉ G`, or `(g ↦ f, e ↦ g)` if `g ∈ G` (2 rewires),
   always strictly decreasing `(G \ H).card`.
2. For `n ≥ 3`, we construct an explicit maximal planar triangulation `H0` on `Fin n` with
   `3 * n - 6` edges and an explicit straight-line `ProperDrawing H0 p0`:
   `p0 0 = (-1, 0)`, `p0 1 = (1, 0)`, `p0 k = (0, k)` for `k ≥ 2`, with edges `{0, 1}`,
   `{0, k}`, `{1, k}` (`k ≥ 2`), and `{k, k + 1}` (`2 ≤ k ≤ n - 2`). Taking any subset
   `H ⊆ H0` of cardinality `G.card ≤ 3 * n - 6` yields the desired graph and drawing.
-/

namespace OMA.P_mo_299707

open OMA.S_mo_299707

private lemma card_sdiff_eq {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : A.card = B.card) : (A \ B).card = (B \ A).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private lemma swap_sdiff_card {α : Type*} [DecidableEq α] {G H : Finset α} {e f : α}
    (heG : e ∈ G) (heH : e ∉ H) (hfH : f ∈ H) (hfG : f ∉ G) :
    ((insert f (G.erase e)) \ H).card + 1 = (G \ H).card := by
  have hsub : (insert f (G.erase e)) \ H = (G \ H).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hne, hxG⟩, hxH⟩
      · exact absurd hfH hxH
      · exact ⟨hne, hxG, hxH⟩
    · rintro ⟨hne, hxG, hxH⟩
      exact ⟨Or.inr ⟨hne, hxG⟩, hxH⟩
  rw [hsub]
  have heGH : e ∈ G \ H := Finset.mem_sdiff.mpr ⟨heG, heH⟩
  exact Finset.card_erase_add_one heGH

private lemma swap_card {α : Type*} [DecidableEq α] {G : Finset α} {e f : α}
    (heG : e ∈ G) (hfG : f ∉ G) : (insert f (G.erase e)).card = G.card := by
  have hf_not : f ∉ G.erase e := fun h => hfG (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hf_not, Finset.card_erase_add_one heG]

private lemma rewire_swap {n : ℕ} {G : Graph n} {e f : Edge n}
    (heG : e ∈ G) (hfG : f ∉ G) :
    Relation.ReflTransGen Rewire G (insert f (G.erase e)) := by
  classical
  by_cases hsh : ∃ v, v ∈ e.val ∧ v ∈ f.val
  · exact Relation.ReflTransGen.single ⟨e, heG, f, hfG, hsh, rfl⟩
  · push Not at hsh
    rcases e with ⟨ee, hee⟩
    rcases f with ⟨ff, hff⟩
    induction ee using Sym2.ind with
    | _ u v =>
      induction ff using Sym2.ind with
      | _ x y =>
        have hux : u ≠ x := fun h => by
          subst h
          exact hsh u (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u y)
        let g : Edge n := ⟨s(u, x), by simp [hux]⟩
        have hge : g ≠ ⟨s(u, v), hee⟩ := by
          intro h
          have hval : s(u, x) = s(u, v) := congrArg Subtype.val h
          have hmem : x ∈ s(u, v) := hval ▸ Sym2.mem_mk_right u x
          exact hsh x hmem (Sym2.mem_mk_left x y)
        have hgf : g ≠ ⟨s(x, y), hff⟩ := by
          intro h
          have hval : s(u, x) = s(x, y) := congrArg Subtype.val h
          have hmem : u ∈ s(x, y) := hval ▸ Sym2.mem_mk_left u x
          exact hsh u (Sym2.mem_mk_left u v) hmem
        have hef : (⟨s(u, v), hee⟩ : Edge n) ≠ ⟨s(x, y), hff⟩ := fun h => hfG (h ▸ heG)
        by_cases hgG : g ∈ G
        · let G1 : Graph n := insert ⟨s(x, y), hff⟩ (G.erase g)
          have hstep1 : Rewire G G1 :=
            ⟨g, hgG, ⟨s(x, y), hff⟩, hfG, ⟨x, Sym2.mem_mk_right u x, Sym2.mem_mk_left x y⟩, rfl⟩
          have heG1 : (⟨s(u, v), hee⟩ : Edge n) ∈ G1 := by
            simp only [G1, Finset.mem_insert, Finset.mem_erase]
            exact Or.inr ⟨hge.symm, heG⟩
          have hgG1 : g ∉ G1 := by
            simp only [G1, Finset.mem_insert, Finset.mem_erase]
            rintro (h | ⟨h, _⟩)
            · exact hgf h
            · exact h rfl
          have hG2 : insert g (G1.erase ⟨s(u, v), hee⟩) = insert ⟨s(x, y), hff⟩ (G.erase ⟨s(u, v), hee⟩) := by
            ext z
            simp only [G1, Finset.mem_insert, Finset.mem_erase]
            by_cases hzg : z = g
            · subst hzg
              simp [hgf, hge, hgG]
            · by_cases hzf : z = ⟨s(x, y), hff⟩
              · subst hzf
                simp [hef.symm]
              · by_cases hze : z = ⟨s(u, v), hee⟩
                · subst hze
                  simp [hge.symm, hef]
                · simp [hzg, hzf, hze]
          have hstep2 : Rewire G1 (insert ⟨s(x, y), hff⟩ (G.erase ⟨s(u, v), hee⟩)) :=
            ⟨⟨s(u, v), hee⟩, heG1, g, hgG1, ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u x⟩, hG2.symm⟩
          exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2
        · let G1 : Graph n := insert g (G.erase ⟨s(u, v), hee⟩)
          have hstep1 : Rewire G G1 :=
            ⟨⟨s(u, v), hee⟩, heG, g, hgG, ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u x⟩, rfl⟩
          have hgG1 : g ∈ G1 := Finset.mem_insert_self g _
          have hfG1 : (⟨s(x, y), hff⟩ : Edge n) ∉ G1 := by
            simp only [G1, Finset.mem_insert, Finset.mem_erase]
            rintro (h | ⟨_, h⟩)
            · exact hgf h.symm
            · exact hfG h
          have hG2 : insert ⟨s(x, y), hff⟩ (G1.erase g) = insert ⟨s(x, y), hff⟩ (G.erase ⟨s(u, v), hee⟩) := by
            ext z
            simp only [G1, Finset.mem_insert, Finset.mem_erase]
            by_cases hzg : z = g
            · subst hzg
              simp [hgf, hgG]
            · by_cases hzf : z = ⟨s(x, y), hff⟩
              · subst hzf
                simp
              · by_cases hze : z = ⟨s(u, v), hee⟩
                · subst hze
                  simp [hef]
                · simp [hzg, hzf, hze]
          have hstep2 : Rewire G1 (insert ⟨s(x, y), hff⟩ (G.erase ⟨s(u, v), hee⟩)) :=
            ⟨g, hgG1, ⟨s(x, y), hff⟩, hfG1, ⟨x, Sym2.mem_mk_right u x, Sym2.mem_mk_left x y⟩, hG2.symm⟩
          exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2

private lemma rewire_of_card_eq {n : ℕ} :
    ∀ k : ℕ, ∀ G H : Graph n, G.card = H.card → (G \ H).card = k →
      Relation.ReflTransGen Rewire G H := by
  intro k
  induction k with
  | zero =>
    intro G H hcard h0
    have hsub : G ⊆ H := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : G = H := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    rw [heq]
  | succ k ih =>
    intro G H hcard hk
    have hne1 : (G \ H).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne1
    have hne2 : (H \ G).Nonempty := Finset.card_pos.mp (by rw [← card_sdiff_eq hcard]; omega)
    obtain ⟨f, hf⟩ := hne2
    rw [Finset.mem_sdiff] at he hf
    let G' : Graph n := insert f (G.erase e)
    have h1 : Relation.ReflTransGen Rewire G G' := rewire_swap he.1 hf.2
    have hcard' : G'.card = H.card := by
      rw [swap_card he.1 hf.2, hcard]
    have hk' : (G' \ H).card = k := by
      have := swap_sdiff_card he.1 he.2 hf.1 hf.2
      dsimp only [G']
      omega
    exact h1.trans (ih G' H hcard' hk')

-- Explicit planar triangulation for n >= 3.
private def p0 {n : ℕ} (i : Fin n) : ℝ × ℝ :=
  if i.val = 0 then (-1, 0)
  else if i.val = 1 then (1, 0)
  else (0, (i.val : ℝ))

private lemma p0_inj {n : ℕ} : Function.Injective (@p0 n) := by
  intro a b h
  simp only [p0] at h
  split_ifs at h with ha0 hb0 hb1 ha1 hb0' hb1'
  · exact Fin.ext (by omega)
  · simp [Prod.mk.injEq] at h; norm_num at h
  · simp [Prod.mk.injEq] at h
  · simp [Prod.mk.injEq] at h; norm_num at h
  · exact Fin.ext (by omega)
  · simp [Prod.mk.injEq] at h
  · simp [Prod.mk.injEq] at h
  · simp [Prod.mk.injEq] at h
  · simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Fin.ext h.2

private def IsTriEdge {n : ℕ} (a b : Fin n) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
  (a.val = 0 ∧ 2 ≤ b.val) ∨ (2 ≤ a.val ∧ b.val = 0) ∨
  (a.val = 1 ∧ 2 ≤ b.val) ∨ (2 ≤ a.val ∧ b.val = 1) ∨
  (2 ≤ a.val ∧ b.val = a.val + 1) ∨ (2 ≤ b.val ∧ a.val = b.val + 1)

private def isTriSym2 {n : ℕ} (e : Sym2 (Fin n)) : Prop :=
  Sym2.lift ⟨fun a b => IsTriEdge a b, fun a b => by
    apply propext
    simp only [IsTriEdge]
    tauto⟩ e

private lemma isTriSym2_mk {n : ℕ} (a b : Fin n) : isTriSym2 s(a, b) ↔ IsTriEdge a b := Iff.rfl

private lemma isTriSym2_not_diag {n : ℕ} {e : Sym2 (Fin n)} (h : isTriSym2 e) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [isTriSym2_mk] at h
    rw [Sym2.mk_isDiag_iff]
    intro heq
    subst heq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private noncomputable def H0 (n : ℕ) : Graph n := by
  classical
  exact Finset.univ.filter (fun e : Edge n => isTriSym2 e.val)

private lemma adj_H0_iff {n : ℕ} (a b : Fin n) : Adjacent (H0 n) a b ↔ IsTriEdge a b := by
  classical
  constructor
  · rintro ⟨e, he, hval⟩
    simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rwa [hval, isTriSym2_mk] at he
  · intro h
    have hnd : ¬ (s(a, b) : Sym2 (Fin n)).IsDiag := isTriSym2_not_diag (isTriSym2_mk a b |>.mpr h)
    refine ⟨⟨s(a, b), hnd⟩, ?_, rfl⟩
    simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and, isTriSym2_mk]
    exact h

private lemma H0_card {n : ℕ} (hn : 3 ≤ n) : (H0 n).card = 3 * n - 6 := by
  classical
  let sBase : Finset (Edge n) :=
    {⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩}
  let sLeft : Finset (Edge n) :=
    (Finset.Ico 2 n).attach.image fun k =>
      ⟨s(⟨0, by omega⟩, ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩), by
        have hk := (Finset.mem_Ico.mp k.2).1
        simp [Fin.ext_iff]; omega⟩
  let sRight : Finset (Edge n) :=
    (Finset.Ico 2 n).attach.image fun k =>
      ⟨s(⟨1, by omega⟩, ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩), by
        have hk := (Finset.mem_Ico.mp k.2).1
        simp [Fin.ext_iff]; omega⟩
  let sSpine : Finset (Edge n) :=
    (Finset.Ico 2 (n - 1)).attach.image fun k =>
      ⟨s(⟨k.1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩,
         ⟨k.1 + 1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩), by
        simp [Fin.ext_iff]⟩
  have hEq : H0 n = sBase ∪ sLeft ∪ sRight ∪ sSpine := by
    ext e
    rcases e with ⟨ee, hee⟩
    induction ee using Sym2.ind with
    | _ a b =>
      simp only [H0, sBase, sLeft, sRight, sSpine, Finset.mem_filter, Finset.mem_univ, true_and,
        isTriSym2_mk, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_Ico, Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨b.val, ⟨h2, b.isLt⟩, Or.inl ⟨h1.symm, rfl⟩⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨a.val, ⟨h1, a.isLt⟩, Or.inr ⟨h2.symm, rfl⟩⟩))
        · exact Or.inl (Or.inr ⟨b.val, ⟨h2, b.isLt⟩, Or.inl ⟨h1.symm, rfl⟩⟩)
        · exact Or.inl (Or.inr ⟨a.val, ⟨h1, a.isLt⟩, Or.inr ⟨h2.symm, rfl⟩⟩)
        · exact Or.inr ⟨a.val, ⟨h1, by omega⟩, Or.inl ⟨rfl, h2.symm⟩⟩
        · exact Or.inr ⟨b.val, ⟨h1, by omega⟩, Or.inr ⟨rfl, h2.symm⟩⟩
      · rintro (((h | ⟨k, ⟨hk1, hk2⟩, h⟩) | ⟨k, ⟨hk1, hk2⟩, h⟩) | ⟨k, ⟨hk1, hk2⟩, h⟩)
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h1.symm⟩)))
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, by omega⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h1.symm⟩)))))
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
  have hcBase : sBase.card = 1 := Finset.card_singleton _
  have hcLeft : sLeft.card = n - 2 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]
    · intro x y h
      simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h
      have hx := (Finset.mem_Ico.mp x.2).1
      have hy := (Finset.mem_Ico.mp y.2).1
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · omega
  have hcRight : sRight.card = n - 2 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]
    · intro x y h
      simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h
      have hx := (Finset.mem_Ico.mp x.2).1
      have hy := (Finset.mem_Ico.mp y.2).1
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · omega
  have hcSpine : sSpine.card = n - 3 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]; omega
    · intro x y h
      simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · omega
  have hd1 : Disjoint sBase sLeft := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [sBase, sLeft, Finset.mem_singleton, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_Ico] at he1 he2
    rcases he2 with ⟨k, ⟨hk1, _⟩, rfl⟩
    simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at he1
    omega
  have hd2 : Disjoint (sBase ∪ sLeft) sRight := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [sBase, sLeft, sRight, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico] at he1 he2
    rcases he2 with ⟨k, ⟨hk1, _⟩, rfl⟩
    rcases he1 with h | ⟨j, ⟨hj1, _⟩, h⟩
    · simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h; omega
    · simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h; omega
  have hd3 : Disjoint (sBase ∪ sLeft ∪ sRight) sSpine := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [sBase, sLeft, sRight, sSpine, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico] at he1 he2
    rcases he2 with ⟨k, ⟨hk1, _⟩, rfl⟩
    rcases he1 with (h | ⟨j, ⟨hj1, _⟩, h⟩) | ⟨j, ⟨hj1, _⟩, h⟩
    · simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h; omega
    · simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h; omega
    · simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h; omega
  rw [hEq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hcBase, hcLeft, hcRight, hcSpine]
  omega

-- Geometry of segments for the 4 edge types.
private lemma seg_coords {p q x : ℝ × ℝ} (hx : x ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      x.1 = (1 - t) * p.1 + t * q.1 ∧ x.2 = (1 - t) * p.2 + t * q.2 := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact ⟨t, ht0, ht1, by simp, by simp⟩

private lemma seg_base {n : ℕ} {a b : Fin n} {x : ℝ × ℝ}
    (hab : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0))
    (hx : x ∈ segment ℝ (p0 a) (p0 b)) :
    -1 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.2 = 0 := by
  rcases seg_coords hx with ⟨t, ht0, ht1, hx1, hx2⟩
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [p0, ha, hb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hx1 hx2 <;>
    refine ⟨by linarith, by linarith, by linarith⟩

private lemma seg_left {n : ℕ} {a b : Fin n} {k : ℕ} {x : ℝ × ℝ}
    (hk : 2 ≤ k) (hab : (a.val = 0 ∧ b.val = k) ∨ (a.val = k ∧ b.val = 0))
    (hx : x ∈ segment ℝ (p0 a) (p0 b)) :
    -1 ≤ x.1 ∧ x.1 ≤ 0 ∧ x.2 = (k : ℝ) * (x.1 + 1) := by
  rcases seg_coords hx with ⟨t, ht0, ht1, hx1, hx2⟩
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [p0, ha, hb, hk0, hk1, ↓reduceIte] at hx1 hx2 <;>
    refine ⟨by linarith, by linarith, by rw [hx1, hx2]; ring⟩

private lemma seg_right {n : ℕ} {a b : Fin n} {k : ℕ} {x : ℝ × ℝ}
    (hk : 2 ≤ k) (hab : (a.val = 1 ∧ b.val = k) ∨ (a.val = k ∧ b.val = 1))
    (hx : x ∈ segment ℝ (p0 a) (p0 b)) :
    0 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.2 = (k : ℝ) * (1 - x.1) := by
  rcases seg_coords hx with ⟨t, ht0, ht1, hx1, hx2⟩
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [p0, ha, hb, hk0, hk1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hx1 hx2 <;>
    refine ⟨by linarith, by linarith, by rw [hx1, hx2]; ring⟩

private lemma seg_spine {n : ℕ} {a b : Fin n} {k : ℕ} {x : ℝ × ℝ}
    (hk : 2 ≤ k) (hab : (a.val = k ∧ b.val = k + 1) ∨ (a.val = k + 1 ∧ b.val = k))
    (hx : x ∈ segment ℝ (p0 a) (p0 b)) :
    x.1 = 0 ∧ (k : ℝ) ≤ x.2 ∧ x.2 ≤ (k : ℝ) + 1 := by
  rcases seg_coords hx with ⟨t, ht0, ht1, hx1, hx2⟩
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hks0 : k + 1 ≠ 0 := by omega
  have hks1 : k + 1 ≠ 1 := by omega
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [p0, ha, hb, hk0, hk1, hks0, hks1, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hx1 hx2 <;>
    refine ⟨by linarith, by linarith, by linarith⟩

private lemma properDrawing_H0 (n : ℕ) : ProperDrawing (H0 n) (@p0 n) := by
  refine ⟨p0_inj, ?_, ?_⟩
  · -- No interior vertex lies on any edge.
    intro a b hab v hv
    rw [adj_H0_iff] at hab
    have hcases :
        ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) ∨
        (∃ k, 2 ≤ k ∧ ((a.val = 0 ∧ b.val = k) ∨ (a.val = k ∧ b.val = 0))) ∨
        (∃ k, 2 ≤ k ∧ ((a.val = 1 ∧ b.val = k) ∨ (a.val = k ∧ b.val = 1))) ∨
        (∃ k, 2 ≤ k ∧ ((a.val = k ∧ b.val = k + 1) ∨ (a.val = k + 1 ∧ b.val = k))) := by
      rcases hab with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨b.val, h2, Or.inl ⟨h1, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨a.val, h1, Or.inr ⟨rfl, h2⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨b.val, h2, Or.inl ⟨h1, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a.val, h1, Or.inr ⟨rfl, h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a.val, h1, Or.inl ⟨rfl, h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b.val, h1, Or.inr ⟨h2, rfl⟩⟩))
    by_cases hv0 : v.val = 0
    · have hpv : p0 v = (-1, 0) := by simp [p0, hv0]
      rw [hpv] at hv
      rcases hcases with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
      · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
      · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
      · have h1 := (seg_right hk h hv).1; norm_num at h1
      · have h1 := (seg_spine hk h hv).1; norm_num at h1
    · by_cases hv1 : v.val = 1
      · have hpv : p0 v = (1, 0) := by simp [p0, hv1]
        rw [hpv] at hv
        rcases hcases with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
        · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr (Fin.ext (by omega))
          · exact Or.inl (Fin.ext (by omega))
        · have h1 := (seg_left hk h hv).2.1; norm_num at h1
        · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext (by omega))
        · have h1 := (seg_spine hk h hv).1; norm_num at h1
      · have hv2 : 2 ≤ v.val := by omega
        have hpv : p0 v = (0, (v.val : ℝ)) := by simp [p0, hv0, hv1]
        rw [hpv] at hv
        rcases hcases with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
        · have h2 := (seg_base h hv).2.2
          have hvpos : (2 : ℝ) ≤ (v.val : ℝ) := by exact_mod_cast hv2
          linarith
        · have h2 := (seg_left hk h hv).2.2
          simp only [zero_add, mul_one] at h2
          have hvk : v.val = k := by exact_mod_cast h2
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr (Fin.ext (by omega))
          · exact Or.inl (Fin.ext (by omega))
        · have h2 := (seg_right hk h hv).2.2
          simp only [sub_zero, mul_one] at h2
          have hvk : v.val = k := by exact_mod_cast h2
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr (Fin.ext (by omega))
          · exact Or.inl (Fin.ext (by omega))
        · have h2 := (seg_spine hk h hv).2
          dsimp only at h2
          have hlo : k ≤ v.val := by exact_mod_cast h2.1
          have hhi : v.val ≤ k + 1 := by exact_mod_cast h2.2
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            (by_cases hveq : v.val = k
             · first | exact Or.inl (Fin.ext (by omega)) | exact Or.inr (Fin.ext (by omega))
             · first | exact Or.inr (Fin.ext (by omega)) | exact Or.inl (Fin.ext (by omega)))
  · -- Any two distinct edges intersect only at a shared endpoint.
    intro a b c d hab hcd hne x hx1 hx2
    rw [adj_H0_iff] at hab hcd
    have classify {u w : Fin n} (h : IsTriEdge u w) :
        ((u.val = 0 ∧ w.val = 1) ∨ (u.val = 1 ∧ w.val = 0)) ∨
        (∃ k, 2 ≤ k ∧ ((u.val = 0 ∧ w.val = k) ∨ (u.val = k ∧ w.val = 0))) ∨
        (∃ k, 2 ≤ k ∧ ((u.val = 1 ∧ w.val = k) ∨ (u.val = k ∧ w.val = 1))) ∨
        (∃ k, 2 ≤ k ∧ ((u.val = k ∧ w.val = k + 1) ∨ (u.val = k + 1 ∧ w.val = k))) := by
      rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨w.val, h2, Or.inl ⟨h1, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨u.val, h1, Or.inr ⟨rfl, h2⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨w.val, h2, Or.inl ⟨h1, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨u.val, h1, Or.inr ⟨rfl, h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u.val, h1, Or.inl ⟨rfl, h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨w.val, h1, Or.inr ⟨h2, rfl⟩⟩))
    have finish (k : ℕ) (hk : k < n) (h1 : k = a.val ∨ k = b.val)
        (h2 : k = c.val ∨ k = d.val) (hx : x = p0 ⟨k, hk⟩) :
        ∃ w, (w = a ∨ w = b) ∧ (w = c ∨ w = d) ∧ x = p0 w :=
      ⟨⟨k, hk⟩, h1.imp Fin.ext Fin.ext, h2.imp Fin.ext Fin.ext, hx⟩
    have mkEq {u1 w1 u2 w2 : Fin n} (h : (u1.val = u2.val ∧ w1.val = w2.val) ∨ (u1.val = w2.val ∧ w1.val = u2.val)) :
        s(u1, w1) = s(u2, w2) := by
      rw [Sym2.eq_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    rcases classify hab with hA | ⟨k1, hk1, hA⟩ | ⟨k1, hk1, hA⟩ | ⟨k1, hk1, hA⟩ <;>
    rcases classify hcd with hB | ⟨k2, hk2, hB⟩ | ⟨k2, hk2, hB⟩ | ⟨k2, hk2, hB⟩
    · -- Base vs Base: impossible since distinct
      exfalso; apply hne; apply mkEq
      rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · -- Base vs Left k2
      have hb := seg_base hA hx1
      have hl := seg_left hk2 hB hx2
      have hk2pos : (0 : ℝ) < (k2 : ℝ) := by positivity
      have hx1eq : x.1 = -1 := by nlinarith
      have hx_eq : x = (-1, 0) := Prod.ext hx1eq hb.2.2
      exact finish 0 (by omega) (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) (by rw [hx_eq]; simp [p0])
    · -- Base vs Right k2
      have hb := seg_base hA hx1
      have hr := seg_right hk2 hB hx2
      have hk2pos : (0 : ℝ) < (k2 : ℝ) := by positivity
      have hx1eq : x.1 = 1 := by nlinarith
      have hx_eq : x = (1, 0) := Prod.ext hx1eq hb.2.2
      exact finish 1 (by rcases hA with ⟨_, h⟩ | ⟨h, _⟩ <;> omega)
        (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) (by rw [hx_eq]; simp [p0])
    · -- Base vs Spine k2: impossible
      have hb := seg_base hA hx1
      have hs := seg_spine hk2 hB hx2
      have hk2ge : (2 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk2
      linarith
    · -- Left k1 vs Base
      have hl := seg_left hk1 hA hx1
      have hb := seg_base hB hx2
      have hk1pos : (0 : ℝ) < (k1 : ℝ) := by positivity
      have hx1eq : x.1 = -1 := by nlinarith
      have hx_eq : x = (-1, 0) := Prod.ext hx1eq hb.2.2
      refine finish 0 (by omega) (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) (by rw [hx_eq]; simp [p0])
    · -- Left k1 vs Left k2
      have hl1 := seg_left hk1 hA hx1
      have hl2 := seg_left hk2 hB hx2
      have hk12 : k1 ≠ k2 := by
        intro heq; subst heq; apply hne; apply mkEq
        rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      have hk12r : (k1 : ℝ) ≠ (k2 : ℝ) := by exact_mod_cast hk12
      have hx1eq : x.1 = -1 := by
        have hmul : ((k1 : ℝ) - (k2 : ℝ)) * (x.1 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd (sub_eq_zero.mp h) hk12r
        · linarith
      have hx_eq : x = (-1, 0) := Prod.ext hx1eq (by rw [hl1.2.2, hx1eq]; ring)
      refine finish 0 (by omega) (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) (by rw [hx_eq]; simp [p0])
    · -- Left k1 vs Right k2
      have hl := seg_left hk1 hA hx1
      have hr := seg_right hk2 hB hx2
      have hx1eq : x.1 = 0 := by linarith
      have hx2eq1 : x.2 = (k1 : ℝ) := by rw [hl.2.2, hx1eq]; ring
      have hx2eq2 : x.2 = (k2 : ℝ) := by rw [hr.2.2, hx1eq]; ring
      have hk12 : k1 = k2 := by exact_mod_cast (hx2eq1.symm.trans hx2eq2)
      subst hk12
      have hlt : k1 < n := by rcases hA with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have hx_eq : x = (0, (k1 : ℝ)) := Prod.ext hx1eq hx2eq1
      refine finish k1 hlt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rw [hx_eq]; simp [p0, show k1 ≠ 0 by omega, show k1 ≠ 1 by omega])
    · -- Left k1 vs Spine k2
      have hl := seg_left hk1 hA hx1
      have hs := seg_spine hk2 hB hx2
      have hx2eq : x.2 = (k1 : ℝ) := by rw [hl.2.2, hs.1]; ring
      have hlo : k2 ≤ k1 := by exact_mod_cast (hx2eq ▸ hs.2.1)
      have hhi : k1 ≤ k2 + 1 := by exact_mod_cast (hx2eq ▸ hs.2.2)
      have hlt : k1 < n := by rcases hA with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have hx_eq : x = (0, (k1 : ℝ)) := Prod.ext hs.1 hx2eq
      refine finish k1 hlt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rw [hx_eq]; simp [p0, show k1 ≠ 0 by omega, show k1 ≠ 1 by omega])
    · -- Right k1 vs Base
      have hr := seg_right hk1 hA hx1
      have hb := seg_base hB hx2
      have hk1pos : (0 : ℝ) < (k1 : ℝ) := by positivity
      have hx1eq : x.1 = 1 := by nlinarith
      have hx_eq : x = (1, 0) := Prod.ext hx1eq hb.2.2
      refine finish 1 (by rcases hB with ⟨_, h⟩ | ⟨h, _⟩ <;> omega)
        (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) (by rw [hx_eq]; simp [p0])
    · -- Right k1 vs Left k2
      have hr := seg_right hk1 hA hx1
      have hl := seg_left hk2 hB hx2
      have hx1eq : x.1 = 0 := by linarith
      have hx2eq1 : x.2 = (k1 : ℝ) := by rw [hr.2.2, hx1eq]; ring
      have hx2eq2 : x.2 = (k2 : ℝ) := by rw [hl.2.2, hx1eq]; ring
      have hk12 : k1 = k2 := by exact_mod_cast (hx2eq1.symm.trans hx2eq2)
      subst hk12
      have hlt : k1 < n := by rcases hA with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have hx_eq : x = (0, (k1 : ℝ)) := Prod.ext hx1eq hx2eq1
      refine finish k1 hlt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rw [hx_eq]; simp [p0, show k1 ≠ 0 by omega, show k1 ≠ 1 by omega])
    · -- Right k1 vs Right k2
      have hr1 := seg_right hk1 hA hx1
      have hr2 := seg_right hk2 hB hx2
      have hk12 : k1 ≠ k2 := by
        intro heq; subst heq; apply hne; apply mkEq
        rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      have hk12r : (k1 : ℝ) ≠ (k2 : ℝ) := by exact_mod_cast hk12
      have hx1eq : x.1 = 1 := by
        have hmul : ((k1 : ℝ) - (k2 : ℝ)) * (1 - x.1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd (sub_eq_zero.mp h) hk12r
        · linarith
      have hx_eq : x = (1, 0) := Prod.ext hx1eq (by rw [hr1.2.2, hx1eq]; ring)
      refine finish 1 (by rcases hA with ⟨h, _⟩ | ⟨_, h⟩ <;> omega)
        (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) (by rw [hx_eq]; simp [p0])
    · -- Right k1 vs Spine k2
      have hr := seg_right hk1 hA hx1
      have hs := seg_spine hk2 hB hx2
      have hx2eq : x.2 = (k1 : ℝ) := by rw [hr.2.2, hs.1]; ring
      have hlo : k2 ≤ k1 := by exact_mod_cast (hx2eq ▸ hs.2.1)
      have hhi : k1 ≤ k2 + 1 := by exact_mod_cast (hx2eq ▸ hs.2.2)
      have hlt : k1 < n := by rcases hA with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have hx_eq : x = (0, (k1 : ℝ)) := Prod.ext hs.1 hx2eq
      refine finish k1 hlt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rw [hx_eq]; simp [p0, show k1 ≠ 0 by omega, show k1 ≠ 1 by omega])
    · -- Spine k1 vs Base: impossible
      have hs := seg_spine hk1 hA hx1
      have hb := seg_base hB hx2
      have hk1ge : (2 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hk1
      linarith
    · -- Spine k1 vs Left k2
      have hs := seg_spine hk1 hA hx1
      have hl := seg_left hk2 hB hx2
      have hx2eq : x.2 = (k2 : ℝ) := by rw [hl.2.2, hs.1]; ring
      have hlo : k1 ≤ k2 := by exact_mod_cast (hx2eq ▸ hs.2.1)
      have hhi : k2 ≤ k1 + 1 := by exact_mod_cast (hx2eq ▸ hs.2.2)
      have hlt : k2 < n := by rcases hB with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have hx_eq : x = (0, (k2 : ℝ)) := Prod.ext hs.1 hx2eq
      refine finish k2 hlt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rw [hx_eq]; simp [p0, show k2 ≠ 0 by omega, show k2 ≠ 1 by omega])
    · -- Spine k1 vs Right k2
      have hs := seg_spine hk1 hA hx1
      have hr := seg_right hk2 hB hx2
      have hx2eq : x.2 = (k2 : ℝ) := by rw [hr.2.2, hs.1]; ring
      have hlo : k1 ≤ k2 := by exact_mod_cast (hx2eq ▸ hs.2.1)
      have hhi : k2 ≤ k1 + 1 := by exact_mod_cast (hx2eq ▸ hs.2.2)
      have hlt : k2 < n := by rcases hB with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have hx_eq : x = (0, (k2 : ℝ)) := Prod.ext hs.1 hx2eq
      refine finish k2 hlt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rw [hx_eq]; simp [p0, show k2 ≠ 0 by omega, show k2 ≠ 1 by omega])
    · -- Spine k1 vs Spine k2
      have hs1 := seg_spine hk1 hA hx1
      have hs2 := seg_spine hk2 hB hx2
      have hk12 : k1 ≠ k2 := by
        intro heq; subst heq; apply hne; apply mkEq
        rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      have h1le : k1 ≤ k2 + 1 := by exact_mod_cast (hs1.2.1.trans hs2.2.2)
      have h2le : k2 ≤ k1 + 1 := by exact_mod_cast (hs2.2.1.trans hs1.2.2)
      by_cases hlt : k1 < k2
      · have hkeq : k2 = k1 + 1 := by omega
        have hx2eq : x.2 = (k2 : ℝ) := by
          have : (k1 : ℝ) + 1 = (k2 : ℝ) := by exact_mod_cast hkeq.symm
          linarith [hs1.2.2, hs2.2.1]
        have hk2lt : k2 < n := by rcases hB with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        have hx_eq : x = (0, (k2 : ℝ)) := Prod.ext hs1.1 hx2eq
        refine finish k2 hk2lt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
          (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
          (by rw [hx_eq]; simp [p0, show k2 ≠ 0 by omega, show k2 ≠ 1 by omega])
      · have hkeq : k1 = k2 + 1 := by omega
        have hx2eq : x.2 = (k1 : ℝ) := by
          have : (k2 : ℝ) + 1 = (k1 : ℝ) := by exact_mod_cast hkeq.symm
          linarith [hs2.2.2, hs1.2.1]
        have hk1lt : k1 < n := by rcases hA with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        have hx_eq : x = (0, (k1 : ℝ)) := Prod.ext hs1.1 hx2eq
        refine finish k1 hk1lt (by rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
          (by rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
          (by rw [hx_eq]; simp [p0, show k1 ≠ 0 by omega, show k1 ≠ 1 by omega])

private lemma properDrawing_mono {n : ℕ} {H1 H2 : Graph n} {p : Fin n → ℝ × ℝ}
    (hsub : H1 ⊆ H2) (hp : ProperDrawing H2 p) : ProperDrawing H1 p := by
  have hadj : ∀ a b, Adjacent H1 a b → Adjacent H2 a b := fun a b ⟨e, he, hv⟩ => ⟨e, hsub he, hv⟩
  exact ⟨hp.1, fun a b h => hp.2.1 a b (hadj a b h),
    fun a b c d h1 h2 => hp.2.2 a b c d (hadj a b h1) (hadj c d h2)⟩

end OMA.P_mo_299707

theorem OMA.solution : type_of% @OMA.S_mo_299707.main := by
  intro n G hbound
  by_cases hn : 3 ≤ n
  · have hle : G.card ≤ (OMA.P_mo_299707.H0 n).card := by
      rw [OMA.P_mo_299707.H0_card hn]; omega
    obtain ⟨H, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨H, hcard, OMA.P_mo_299707.rewire_of_card_eq (G \ H).card G H hcard.symm rfl,
      OMA.P_mo_299707.p0, OMA.P_mo_299707.properDrawing_mono hsub (OMA.P_mo_299707.properDrawing_H0 n)⟩
  · have hG0 : G.card = 0 := by omega
    have hGe : G = ∅ := Finset.card_eq_zero.mp hG0
    refine ⟨∅, by rw [Finset.card_empty, hG0], by rw [hGe], OMA.P_mo_299707.p0, ?_⟩
    refine ⟨OMA.P_mo_299707.p0_inj, ?_, ?_⟩
    · intro a b ⟨e, he, _⟩; exact absurd he (Finset.notMem_empty e)
    · intro a b c d ⟨e, he, _⟩; exact absurd he (Finset.notMem_empty e)
