import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-! # The two probabilistic stages preceding deterministic completion

Molloy–Reed (1998), Sections 2–6 construct a proper partial vertex coloring
with bounded incoming rejects and a linear reserve of colors. Section 7.1
extends it until every distance-two neighborhood has few uncolored vertices.
At that point, greedy choices suffice for Section 7.2: each earlier vertex can
rule out at most two colors. The argument below formalizes that last step.
-/

namespace MolloyReedGreedy

open Finset SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An incident reject either comes from the other endpoint or is an edge of
the vertex's own color. Proper edge coloring allows at most one of the latter. -/
private theorem reject_count_le_incoming_add_one (e : G.edgeSet → P)
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b)
    (label : V → V → P)
    (hLabel : ∀ u v (h : G.Adj u v), label u v = e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)
    (k : V → P) (u : V) :
    {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, k v = e ⟨a, ha⟩}.ncard ≤
      ((G.neighborFinset u).filter fun v => k v = label u v).card + 1 := by
  classical
  let own : Set (Sym2 V) := {a | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, k u = e ⟨a, ha⟩}
  let incoming := (G.neighborFinset u).filter fun v => k v = label u v
  let others : Set (Sym2 V) := (fun v => s(u, v)) '' (incoming : Set V)
  have hOwn : own.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff).mpr
    rintro a b ⟨ha, haEdge, haColor⟩ ⟨hb, hbEdge, hbColor⟩
    by_contra hab
    exact he ⟨a, haEdge⟩ ⟨b, hbEdge⟩ (fun h => hab (congrArg Subtype.val h))
      ⟨u, ha, hb⟩ (haColor.symm.trans hbColor)
  have hOthers : others.ncard = incoming.card := by
    change ((fun v => s(u, v)) '' (incoming : Set V)).ncard = _
    rw [Set.ncard_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h), Set.ncard_coe_finset]
  have hSub : {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, k v = e ⟨a, ha⟩} ⊆
      others ∪ own := by
    rintro a ⟨hu, ha, v, hv, hColor⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
    rcases Sym2.mem_iff.mp hv with huv | hwv
    · subst v
      exact Or.inr ⟨hu, ha, hColor⟩
    · subst v
      have hAdj := (G.mem_edgeSet).mp ha
      apply Or.inl
      refine ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hAdj, ?_⟩, rfl⟩
      exact hColor.trans (hLabel u w hAdj).symm
  exact (Set.ncard_le_ncard hSub).trans <|
    (Set.ncard_union_le _ _).trans (Nat.add_le_add hOthers.le hOwn)

omit [Fintype V] in
private theorem choose_compatible [Inhabited P] (active : Finset V)
    (available : V → Finset P) (near : V → Finset V) (blocked : V → V → P → Finset P)
    (hSymm : ∀ v w a b, a ∈ blocked v w b ↔ b ∈ blocked w v a)
    (hFar : ∀ v ∈ active, ∀ w ∈ active, v ≠ w → ∀ a, w ∉ near v → blocked v w a = ∅)
    (hPair : ∀ v w a, (blocked v w a).card ≤ 2)
    (hAvailable : ∀ v ∈ active, 2 * (near v).card < (available v).card) :
    ∃ k : V → P, (∀ v ∈ active, k v ∈ available v) ∧
      ∀ v ∈ active, ∀ w ∈ active, v ≠ w → k v ∉ blocked v w (k w) := by
  classical
  suffices ∀ s : Finset V, s ⊆ active → ∃ k : V → P, (∀ v ∈ s, k v ∈ available v) ∧
      ∀ v ∈ s, ∀ w ∈ s, v ≠ w → k v ∉ blocked v w (k w) from this active (fun _ h => h)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    intro hSub
    obtain ⟨k, hkAvailable, hkCompatible⟩ := ih (fun _ hx => hSub (mem_insert_of_mem hx))
    let forbidden := (s ∩ near v).biUnion fun w => blocked v w (k w)
    have hBound : forbidden.card ≤ 2 * (near v).card := by
      rw [Nat.mul_comm 2]
      exact (Finset.card_biUnion_le_card_mul _ _ 2 fun w _ => hPair v w (k w)).trans
        (Nat.mul_le_mul_right 2 (Finset.card_le_card inter_subset_right))
    obtain ⟨a, ha, haFresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (hBound.trans_lt (hAvailable v (hSub (mem_insert_self v s))))
    have haWorks (w : V) (hw : w ∈ s) : a ∉ blocked v w (k w) := by
      by_cases hNear : w ∈ near v
      · intro h
        exact haFresh (Finset.mem_biUnion.mpr ⟨w, mem_inter.mpr ⟨hw, hNear⟩, h⟩)
      · have hne : v ≠ w := fun h => hv (h.symm ▸ hw)
        rw [hFar v (hSub (mem_insert_self v s)) w (hSub (mem_insert_of_mem hw)) hne _ hNear]
        exact Finset.notMem_empty _
    refine ⟨Function.update k v a, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · simpa using ha
      · have hne : w ≠ v := fun h => hv (h ▸ hw)
        simpa [Function.update_of_ne hne] using hkAvailable w hw
    · intro w hw x hx hne
      rcases mem_insert.mp hw with hw | hw
      · subst w
        rcases mem_insert.mp hx with hx | hx
        · exact (hne hx.symm).elim
        · simpa [Function.update_of_ne hne.symm] using haWorks x hx
      · have hwne : w ≠ v := fun h => hv (h ▸ hw)
        rcases mem_insert.mp hx with hx | hx
        · subst x
          simpa [Function.update_of_ne hwne] using mt (hSymm w v (k w) a).mp (haWorks w hw)
        · have hxne : x ≠ v := fun h => hv (h ▸ hx)
          simpa [Function.update_of_ne hwne, Function.update_of_ne hxne] using
            hkCompatible w hw x hx hne

/-- A deterministic variant of the last step of Molloy–Reed. An already chosen
color can forbid at most two colors at another vertex: its own color if the
vertices are adjacent, and one color from a common neighbor. The latter uses
proper edge coloring, since at most one edge into the earlier vertex matches
its chosen color. -/
private theorem complete_from_available_colors [Inhabited P] (e : G.edgeSet → P)
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b)
    (label : V → V → P)
    (hLabel : ∀ u v (h : G.Adj u v), label u v = e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)
    (c : V → Option P) (available : V → Finset P) (B : ℕ)
    (proper : ∀ v w a, G.Adj v w → c v = some a → c w ≠ some a)
    (bounded : ∀ u, ((G.neighborFinset u).filter fun v => c v = some (label u v)).card ≤ B)
    (hFresh : ∀ v, c v = none → ∀ a ∈ available v, ∀ w, G.Adj v w → c w ≠ some a)
    (hAvailable : ∀ v, c v = none →
      2 * ((open Classical in ((Finset.univ : Finset V).filter fun w => c w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)))).card < (available v).card) :
    ∃ k : V → P, (∀ u v, G.Adj u v → k u ≠ k v) ∧
      ∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, k v = e ⟨a, ha⟩}.ncard ≤
        B + 2 := by
  classical
  let active := Finset.univ.filter fun v => c v = none
  let centers (v w : V) (b : P) := (G.neighborFinset w).filter fun u =>
    G.Adj u v ∧ b = label u w
  let blocked (v w : V) (b : P) :=
    (if G.Adj v w then {b} else ∅) ∪ (centers v w b).image fun u => label u v
  have hBlocked (v w : V) (a b : P) : a ∈ blocked v w b ↔
      (G.Adj v w ∧ a = b) ∨
        ∃ u, G.Adj u v ∧ G.Adj u w ∧ a = label u v ∧ b = label u w := by
    simp only [blocked, Finset.mem_union, Finset.mem_image, centers, Finset.mem_filter,
      G.mem_neighborFinset]
    rw [show a ∈ (if G.Adj v w then {b} else ∅ : Finset P) ↔ G.Adj v w ∧ a = b by
      by_cases h : G.Adj v w <;> simp [h]]
    rw [or_congr_right]
    constructor
    · rintro ⟨u, ⟨hwu, huv, hb⟩, ha⟩
      exact ⟨u, huv, hwu.symm, ha.symm, hb⟩
    · rintro ⟨u, huv, huw, ha, hb⟩
      exact ⟨u, ⟨huw.symm, huv, hb⟩, ha.symm⟩
  have hSymm (v w : V) (a b : P) : a ∈ blocked v w b ↔ b ∈ blocked w v a := by
    rw [hBlocked, hBlocked]
    constructor <;> rintro (⟨hvw, hab⟩ | ⟨u, huv, huw, ha, hb⟩)
    all_goals first | exact Or.inl ⟨hvw.symm, hab.symm⟩ |
      exact Or.inr ⟨u, huw, huv, hb, ha⟩
  have hCenters (v w : V) (b : P) : (centers v w b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu u' hu'
    obtain ⟨hwu, _, hb⟩ := Finset.mem_filter.mp hu
    obtain ⟨hwu', _, hb'⟩ := Finset.mem_filter.mp hu'
    have hAdj := ((G.mem_neighborFinset w u).mp hwu).symm
    have hAdj' := ((G.mem_neighborFinset w u').mp hwu').symm
    by_contra hne
    exact he ⟨s(u, w), (G.mem_edgeSet).mpr hAdj⟩ ⟨s(u', w), (G.mem_edgeSet).mpr hAdj'⟩
      (fun h => hne (Sym2.congr_left.mp (congrArg Subtype.val h)))
      ⟨w, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inr rfl)⟩
      ((hLabel u w hAdj).symm.trans ((hb.symm.trans hb').trans (hLabel u' w hAdj')))
  have hPair (v w : V) (b : P) : (blocked v w b).card ≤ 2 := by
    have hSingle : (if G.Adj v w then {b} else ∅ : Finset P).card ≤ 1 := by
      by_cases hAdj : G.Adj v w <;> simp [hAdj]
    have hImage : ((centers v w b).image fun u => label u v).card ≤ 1 :=
      Finset.card_image_le.trans (hCenters v w b)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hSingle hImage)
  obtain ⟨k, hkAvailable, hkCompatible⟩ := choose_compatible active available
    (fun v => ((Finset.univ : Finset V).filter fun w => c w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w))) blocked hSymm
    (by
      intro v _ w hw hne b hNotNear
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a hMem
      apply hNotNear
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(Finset.mem_filter.mp hw).2, hne.symm, ?_⟩
      rcases (hBlocked v w a b).mp hMem with ⟨hAdj, _⟩ | ⟨u, huv, huw, _, _⟩
      · exact Or.inl hAdj
      · exact Or.inr ⟨u, huv, huw⟩)
    hPair (by intro v hv; exact hAvailable v (Finset.mem_filter.mp hv).2)
  let final (v : V) := (c v).getD (k v)
  have hActive (v : V) : v ∈ active ↔ c v = none := by simp [active]
  refine ⟨final, ?_, ?_⟩
  · intro v w hvw hEqual
    cases hv : c v with
    | some a =>
      cases hw : c w with
      | some b =>
        have hab : a = b := by simpa [final, hv, hw] using hEqual
        exact proper v w a hvw hv (hw.trans (congrArg some hab.symm))
      | none =>
        have ha : a = k w := by simpa [final, hv, hw] using hEqual
        exact hFresh w hw (k w) (hkAvailable w ((hActive w).mpr hw)) v hvw.symm
          (hv.trans (congrArg some ha))
    | none =>
      cases hw : c w with
      | some b =>
        have hb : k v = b := by simpa [final, hv, hw] using hEqual
        exact hFresh v hv (k v) (hkAvailable v ((hActive v).mpr hv)) w hvw
          (hw.trans (congrArg some hb.symm))
      | none =>
        have hk : k v = k w := by simpa [final, hv, hw] using hEqual
        exact hkCompatible v ((hActive v).mpr hv) w ((hActive w).mpr hw) hvw.ne
          ((hBlocked v w _ _).mpr (Or.inl ⟨hvw, hk⟩))
  · intro u
    let old := (G.neighborFinset u).filter fun v => c v = some (label u v)
    let fresh := (G.neighborFinset u).filter fun v => c v = none ∧ k v = label u v
    have hFreshCount : fresh.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro v hv w hw
      by_contra hne
      obtain ⟨hvAdj, hvNone, hvEdge⟩ := Finset.mem_filter.mp hv
      obtain ⟨hwAdj, hwNone, hwEdge⟩ := Finset.mem_filter.mp hw
      rw [G.mem_neighborFinset] at hvAdj hwAdj
      exact hkCompatible v ((hActive v).mpr hvNone) w ((hActive w).mpr hwNone) hne
        ((hBlocked v w _ _).mpr (Or.inr ⟨u, hvAdj, hwAdj, hvEdge, hwEdge⟩))
    have hSub : ((G.neighborFinset u).filter fun v => final v = label u v) ⊆ old ∪ fresh := by
      intro v hv
      obtain ⟨hvAdj, hMatch⟩ := Finset.mem_filter.mp hv
      apply Finset.mem_union.mpr
      cases hc : c v with
      | none =>
        exact Or.inr (Finset.mem_filter.mpr ⟨hvAdj, hc, by simpa [final, hc] using hMatch⟩)
      | some a =>
        have ha : a = label u v := by simpa [final, hc] using hMatch
        exact Or.inl (Finset.mem_filter.mpr ⟨hvAdj, hc.trans (congrArg some ha)⟩)
    have hIncoming := (Finset.card_le_card hSub).trans <|
      (Finset.card_union_le _ _).trans (Nat.add_le_add (bounded u) hFreshCount)
    exact (reject_count_le_incoming_add_one G e he label hLabel final u).trans
      (Nat.add_le_add_right hIncoming 1)

end MolloyReedGreedy

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1

open SimpleGraph Finset

/-- The first three phases supply a partial coloring with bounded incoming
rejects. Repeated colors in the neighborhoods give a reserve of unused colors
that survives any extension of the partial coloring. -/
def H1 : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
    ∃ c : V → Option (Fin (d + 1)),
      (∀ v w a, G.Adj v w → c v = some a → c w ≠ some a) ∧
      (∀ u, {v | ∃ h : G.Adj u v, c v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard ≤ B) ∧
      ∀ p : V → Option (Fin (d + 1)), (∀ v a, c v = some a → p v = some a) →
        ∀ v, p v = none → d / 1024 ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard

/-- Phase 4, Step 1 extends a partial coloring with a lasting reserve. The
number of uncolored vertices in any distance-two neighborhood drops below
half the reserve, and the increase in incoming rejects stays bounded. -/
def H2 : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
    ∀ c : V → Option (Fin (d + 1)),
      (∀ v w a, G.Adj v w → c v = some a → c w ≠ some a) →
      (∀ p : V → Option (Fin (d + 1)), (∀ v a, c v = some a → p v = some a) →
        ∀ v, p v = none → d / 1024 ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard) →
      ∃ p : V → Option (Fin (d + 1)),
        (∀ v a, c v = some a → p v = some a) ∧
        (∀ v w a, G.Adj v w → p v = some a → p w ≠ some a) ∧
        (∀ u, {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard ≤
          {v | ∃ h : G.Adj u v, c v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard + B) ∧
        ∀ v, p v = none →
          2 * {w | p w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)}.ncard < d / 1024

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H2 := by
  classical
  rintro ⟨D₁, B₁, h₁⟩ ⟨D₂, B₂, h₂⟩
  refine ⟨max D₁ D₂, B₁ + B₂ + 2, ?_⟩
  intro V hV hEq G hAdj d hD hReg e he
  obtain ⟨c, hc, hIncoming, hReserve⟩ := h₁ G d ((le_max_left _ _).trans hD) hReg e he
  obtain ⟨p, hpExt, hp, hpIncoming, hpNear⟩ :=
    h₂ G d ((le_max_right _ _).trans hD) hReg e he c hc hReserve
  let available (v : V) : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun a => ∀ w, G.Adj v w → p w ≠ some a
  let label (u v : V) : Fin (d + 1) :=
    if h : G.Adj u v then e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ else default
  have hLabel (u v : V) (h : G.Adj u v) : label u v = e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ := by
    simp [label, h]
  apply MolloyReedGreedy.complete_from_available_colors G e he label hLabel p available (B₁ + B₂) hp
  · intro u
    let s := (G.neighborFinset u).filter fun v => p v = some (label u v)
    change s.card ≤ _
    have hSet : (s : Set V) =
        {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)} := by
      ext v
      by_cases huv : G.Adj u v <;> simp [s, G.mem_neighborFinset, huv, label]
    rw [← Set.ncard_coe_finset, hSet]
    exact (hpIncoming u).trans (Nat.add_le_add_right (hIncoming u) B₂)
  · intro v _ a ha
    exact (Finset.mem_filter.mp ha).2
  · intro v hv
    let nearby := (Finset.univ : Finset V).filter fun w => p w = none ∧ w ≠ v ∧
      (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)
    change 2 * nearby.card < (available v).card
    have hNear : (nearby : Set V) =
        {w | p w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)} := by
      ext w
      simp [nearby]
    have hAvail : (available v : Set (Fin (d + 1))) =
        {a | ∀ w, G.Adj v w → p w ≠ some a} := by
      ext a
      simp [available]
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hNear, hAvail]
    exact (hpNear v hv).trans_le (hReserve p hpExt v hv)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1
