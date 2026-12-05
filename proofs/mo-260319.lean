import OMAStatements.S_mo_260319

/-!
Proof of MO 260319: intersections of vertex cut sets in bipartite graphs with c(S) = |S| + 1.

Outline:
1. From (∀ S, IsCutSet G S → c G S = S.card + 1), deduce c G W ≤ W.card + 1 for all W,
   and IsCutSet G W ↔ c G W = W.card + 1.
2. No-cross-edge supermodularity: if no edge joins X \ Y and Y \ X, then
   c G X + c G Y ≤ c G (X ∪ Y) + c G (X ∩ Y).
3. Color-side cutset theorem: for any 2-coloring col and cutset S, each monochromatic part
   S ∩ A and S ∩ B is also a cutset.
4. Cross-side submodularity: if col a ≠ col b and a, b ∉ W, then
   c G (insert a (insert b W)) + c G W ≤ c G (insert a W) + c G (insert b W),
   telescoping to W ∪ D_A ∪ D_B.
5. Combining (2)-(4) shows S ∩ T is a cutset whenever S and T are cutsets.
-/

namespace MO260319Proof

open Classical
open SimpleGraph
open OMA.S_mo_260319

section Helpers

/-- Connected components of `G - S`. -/
abbrev Comp {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Type :=
  (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent

/-- Canonical component of vertex `v ∉ S` in `G - S`. -/
noncomputable def mkComp {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) (hv : v ∉ S) : Comp G S :=
  (G.induce ((S : Set (Fin n))ᶜ)).connectedComponentMk ⟨v, hv⟩

lemma mkComp_adj {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S) (h : G.Adj u v) :
    mkComp G S u hu = mkComp G S v hv :=
  SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Adj.reachable (show (G.induce ((S : Set (Fin n))ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h))

lemma walk_const {V : Type*} {H : SimpleGraph V} {β : Type*} (f : V → β)
    (hf : ∀ u v, H.Adj u v → f u = f v) {u v : V} (w : H.Walk u v) : f u = f v := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

lemma walk_closed {V : Type*} {H : SimpleGraph V} (P : V → Prop)
    (hP : ∀ x y, H.Adj x y → P x → P y) {u v : V} (w : H.Walk u v) : P u → P v := by
  induction w with
  | nil => exact id
  | cons hadj _ ih => exact fun h => ih (hP _ _ hadj h)

lemma natCard_le_of_inj {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

lemma natCard_le_of_surj {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Surjective f) : Nat.card β ≤ Nat.card α := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective f hf

lemma natCard_lt_of_surj_not_inj {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hs : Function.Surjective f) {x y : α} (hxy : x ≠ y)
    (hfx : f x = f y) : Nat.card β < Nat.card α := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Nat.lt_of_le_of_ne (Fintype.card_le_of_surjective f hs) ?_
  intro hcard
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, hcard.symm⟩
  exact hxy (hbij.1 hfx)

lemma natCard_eq_of_bij {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Bijective f) : Nat.card α = Nat.card β :=
  le_antisymm (natCard_le_of_inj f hf.1) (natCard_le_of_surj f hf.2)

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma fin2_eq_of_ne {x y z : Fin 2} (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

lemma fin2_eq_or_eq_of_ne {a b : Fin 2} (hab : a ≠ b) (x : Fin 2) : x = a ∨ x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all

lemma mkComp_congr {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (hST : S = T)
    {u v : Fin n} (huS : u ∉ S) (hvS : v ∉ S) (huT : u ∉ T) (hvT : v ∉ T)
    (h : mkComp G S u huS = mkComp G S v hvS) :
    mkComp G T u huT = mkComp G T v hvT := by
  subst hST
  exact h

lemma mkComp_empty_eq_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u v : Fin n) :
    mkComp G ∅ u (Finset.notMem_empty u) = mkComp G ∅ v (Finset.notMem_empty v) := by
  obtain ⟨w⟩ := hconn.preconnected u v
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (mkComp_adj _ _ hadj).trans ih

lemma comp_eq_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S) :
    mkComp G S u hu = mkComp G S v hv ↔
      (G.induce ((S : Set (Fin n))ᶜ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.ConnectedComponent.eq

lemma reach_const_of_closed {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop)
    (hP : ∀ x y, x ∉ S → y ∉ S → G.Adj x y → P x → P y)
    {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S)
    (hcomp : mkComp G S u hu = mkComp G S v hv) : P u → P v := by
  obtain ⟨w⟩ := (comp_eq_iff G S hu hv).mp hcomp
  exact walk_closed (fun x : {z : Fin n // z ∉ S} => P x.1)
    (fun x y hadj => hP x.1 y.1 x.2 y.2 hadj) w

lemma reach_mono {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (hST : S ⊆ T)
    {u v : {z : Fin n // z ∉ T}}
    (hreach : (G.induce ((T : Set (Fin n))ᶜ)).Reachable u v) :
    (G.induce ((S : Set (Fin n))ᶜ)).Reachable
      ⟨u.1, fun h => u.2 (hST h)⟩ ⟨v.1, fun h => v.2 (hST h)⟩ := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
      exact (SimpleGraph.Adj.reachable
        (show (G.induce ((S : Set (Fin n))ᶜ)).Adj
          ⟨a.1, fun h => a.2 (hST h)⟩ ⟨b.1, fun h => b.2 (hST h)⟩ from hadj)).trans ih

lemma comp_mono {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (hST : S ⊆ T)
    {u v : Fin n} (hu : u ∉ T) (hv : v ∉ T)
    (hcomp : mkComp G T u hu = mkComp G T v hv) :
    mkComp G S u (fun h => hu (hST h)) = mkComp G S v (fun h => hv (hST h)) :=
  SimpleGraph.ConnectedComponent.sound (reach_mono G hST ((comp_eq_iff G T hu hv).mp hcomp))

noncomputable def mapComp {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (hST : S ⊆ T) : Comp G T → Comp G S :=
  Quot.lift (fun x => mkComp G S x.1 (fun h => x.2 (hST h)))
    (fun _ _ h => SimpleGraph.ConnectedComponent.sound (reach_mono G hST h))

@[simp]
lemma mapComp_mk {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (v : Fin n) (hv : v ∉ T) :
    mapComp G hST (mkComp G T v hv) = mkComp G S v (fun h => hv (hST h)) :=
  rfl

lemma exists_rep_comp {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (K : Comp G S) : ∃ v, ∃ hv : v ∉ S, mkComp G S v hv = K := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep K
  exact ⟨v, hv, rfl⟩

lemma c_erase_le_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {v u : Fin n}
    (hv : v ∈ S) (hu : u ∉ S) (hadj : G.Adj v u) :
    c G (S.erase v) ≤ c G S := by
  refine natCard_le_of_surj (mapComp G (Finset.erase_subset v S)) ?_
  intro K
  obtain ⟨w, hw, rfl⟩ := exists_rep_comp G (S.erase v) K
  by_cases hwS : w ∈ S
  · have hwv : w = v := by
      by_contra hne
      exact hw (Finset.mem_erase.mpr ⟨hne, hwS⟩)
    subst hwv
    refine ⟨mkComp G S u hu, ?_⟩
    rw [mapComp_mk]
    exact mkComp_adj _ _ hadj.symm
  · exact ⟨mkComp G S w hwS, rfl⟩

lemma c_erase_lt_of_two_comps {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {v u1 u2 : Fin n} (hv : v ∈ S) (hu1 : u1 ∉ S) (hu2 : u2 ∉ S)
    (hadj1 : G.Adj v u1) (hadj2 : G.Adj v u2)
    (hne : mkComp G S u1 hu1 ≠ mkComp G S u2 hu2) :
    c G (S.erase v) < c G S := by
  let f := mapComp G (Finset.erase_subset v S)
  refine natCard_lt_of_surj_not_inj f ?_ hne ?_
  · intro K
    obtain ⟨w, hw, rfl⟩ := exists_rep_comp G (S.erase v) K
    by_cases hwS : w ∈ S
    · have hwv : w = v := by
        by_contra hne'
        exact hw (Finset.mem_erase.mpr ⟨hne', hwS⟩)
      subst hwv
      refine ⟨mkComp G S u1 hu1, ?_⟩
      dsimp only [f]
      rw [mapComp_mk]
      exact mkComp_adj _ _ hadj1.symm
    · exact ⟨mkComp G S w hwS, rfl⟩
  · have h1 : f (mkComp G S u1 hu1) = mkComp G (S.erase v) v (Finset.notMem_erase v S) := by
      dsimp only [f]; rw [mapComp_mk]; exact mkComp_adj _ _ hadj1.symm
    have h2 : f (mkComp G S u2 hu2) = mkComp G (S.erase v) v (Finset.notMem_erase v S) := by
      dsimp only [f]; rw [mapComp_mk]; exact mkComp_adj _ _ hadj2.symm
    exact h1.trans h2.symm

lemma c_le_c_erase_of_one_comp {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {v u0 : Fin n} (hv : v ∈ S) (hu0 : u0 ∉ S) (hadj0 : G.Adj v u0)
    (huniq : ∀ u (hu : u ∉ S), G.Adj v u → mkComp G S u hu = mkComp G S u0 hu0) :
    c G S ≤ c G (S.erase v) := by
  let g0 : { x : Fin n // x ∉ S.erase v } → Comp G S := fun x =>
    if hx : x.1 ∈ S then mkComp G S u0 hu0 else mkComp G S x.1 hx
  have hg0 : ∀ x y : { x : Fin n // x ∉ S.erase v },
      (G.induce ((S.erase v : Set (Fin n))ᶜ)).Adj x y → g0 x = g0 y := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    change G.Adj x y at hxy
    dsimp only [g0]
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · simp [hxS, hyS]
    · have hxv : x = v := by
        by_contra hne
        exact hx (Finset.mem_erase.mpr ⟨hne, hxS⟩)
      subst hxv
      simp only [hxS, ↓reduceDIte, hyS]
      exact (huniq y hyS hxy).symm
    · have hyv : y = v := by
        by_contra hne
        exact hy (Finset.mem_erase.mpr ⟨hne, hyS⟩)
      subst hyv
      simp only [hxS, ↓reduceDIte, hyS]
      exact huniq x hxS hxy.symm
    · simp only [hxS, ↓reduceDIte, hyS]
      exact mkComp_adj _ _ hxy
  let g : Comp G (S.erase v) → Comp G S := Quot.lift g0 (fun _ _ ⟨w⟩ => walk_const g0 hg0 w)
  refine natCard_le_of_surj g ?_
  intro K
  obtain ⟨w, hw, rfl⟩ := exists_rep_comp G S K
  refine ⟨mkComp G (S.erase v) w (fun h => hw (Finset.erase_subset v S h)), ?_⟩
  change g0 ⟨w, _⟩ = mkComp G S w hw
  simp [g0, hw]

lemma c_erase_eq_add_one_of_no_adj {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) (hno : ∀ u, u ∉ S → ¬ G.Adj v u) :
    c G (S.erase v) = c G S + 1 := by
  let f0 : { x : Fin n // x ∉ S.erase v } → Option (Comp G S) := fun x =>
    if hx : x.1 ∈ S then none else some (mkComp G S x.1 hx)
  have hf0 : ∀ a b : { x : Fin n // x ∉ S.erase v },
      (G.induce ((S.erase v : Set (Fin n))ᶜ)).Adj a b → f0 a = f0 b := by
    intro a b hadj
    change G.Adj a.1 b.1 at hadj
    dsimp only [f0]
    by_cases ha : a.1 ∈ S <;> by_cases hb : b.1 ∈ S
    · simp [ha, hb]
    · have hav : a.1 = v := by
        by_contra hne
        exact a.2 (Finset.mem_erase.mpr ⟨hne, ha⟩)
      rw [hav] at hadj
      exact absurd hadj (hno b.1 hb)
    · have hbv : b.1 = v := by
        by_contra hne
        exact b.2 (Finset.mem_erase.mpr ⟨hne, hb⟩)
      rw [hbv] at hadj
      exact absurd hadj.symm (hno a.1 ha)
    · simp only [ha, ↓reduceDIte, hb]
      congr 1
      exact mkComp_adj _ _ hadj
  let f : Comp G (S.erase v) → Option (Comp G S) := Quot.lift f0 (fun _ _ ⟨w⟩ => walk_const f0 hf0 w)
  have hbij : Function.Bijective f := by
    constructor
    · intro K1 K2 h12
      obtain ⟨u1, hu1, rfl⟩ := exists_rep_comp G (S.erase v) K1
      obtain ⟨u2, hu2, rfl⟩ := exists_rep_comp G (S.erase v) K2
      change f0 ⟨u1, hu1⟩ = f0 ⟨u2, hu2⟩ at h12
      dsimp only [f0] at h12
      by_cases h1 : u1 ∈ S <;> by_cases h2 : u2 ∈ S
      · have e1 : u1 = v := by by_contra hne; exact hu1 (Finset.mem_erase.mpr ⟨hne, h1⟩)
        have e2 : u2 = v := by by_contra hne; exact hu2 (Finset.mem_erase.mpr ⟨hne, h2⟩)
        subst e1; subst e2; rfl
      · simp [h1, h2] at h12
      · simp [h1, h2] at h12
      · simp only [h1, ↓reduceDIte, h2, Option.some.injEq] at h12
        exact comp_mono G (Finset.erase_subset v S) h1 h2 h12
    · intro opt
      cases opt with
      | none =>
          refine ⟨mkComp G (S.erase v) v (Finset.notMem_erase v S), ?_⟩
          change f0 ⟨v, _⟩ = none
          simp [f0, hv]
      | some K =>
          obtain ⟨w, hw, rfl⟩ := exists_rep_comp G S K
          refine ⟨mkComp G (S.erase v) w (fun h => hw (Finset.erase_subset v S h)), ?_⟩
          change f0 ⟨w, _⟩ = some (mkComp G S w hw)
          simp [f0, hw]
  have hcard : Nat.card (Comp G (S.erase v)) = Nat.card (Option (Comp G S)) :=
    natCard_eq_of_bij f hbij
  let _ := Fintype.ofFinite (Comp G S)
  rw [c, c, hcard, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

lemma two_comps_of_c_erase_lt {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) (hlt : c G (S.erase v) < c G S) :
    ∃ u1 u2, ∃ (hu1 : u1 ∉ S) (hu2 : u2 ∉ S),
      G.Adj v u1 ∧ G.Adj v u2 ∧ mkComp G S u1 hu1 ≠ mkComp G S u2 hu2 := by
  by_cases hadj : ∃ u, u ∉ S ∧ G.Adj v u
  · obtain ⟨u0, hu0, hadj0⟩ := hadj
    by_contra hnone
    push Not at hnone
    have hle : c G S ≤ c G (S.erase v) :=
      c_le_c_erase_of_one_comp G hv hu0 hadj0 (fun u hu h => hnone u u0 hu hu0 h hadj0)
    omega
  · push Not at hadj
    have heq := c_erase_eq_add_one_of_no_adj G hv hadj
    omega

end Helpers

section BasicCutSet

lemma card_le_of_forall_cutSet {n : ℕ} (G : SimpleGraph (Fin n))
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1) :
    ∀ W : Finset (Fin n), c G W ≤ W.card + 1 := by
  intro W
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | h k ih =>
      by_cases hW : IsCutSet G W
      · rw [hcut W hW, hcard]
      · simp only [IsCutSet, not_forall, not_lt] at hW
        obtain ⟨i, hi, hle⟩ := hW
        have hlt : (W.erase i).card < k := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hi
        have hrec := ih (W.erase i).card hlt (W.erase i) rfl
        have herase : (W.erase i).card + 1 = W.card := by
          rw [Finset.card_erase_of_mem hi]
          have hpos : 0 < W.card := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        omega

lemma isCutSet_iff_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1)
    (W : Finset (Fin n)) : IsCutSet G W ↔ c G W = W.card + 1 := by
  constructor
  · exact hcut W
  · intro heq i hi
    have hle := card_le_of_forall_cutSet G hcut (W.erase i)
    have hlt := Finset.card_erase_lt_of_mem hi
    omega

lemma isCutSet_empty {n : ℕ} (G : SimpleGraph (Fin n)) : IsCutSet G ∅ := by
  intro i hi
  simp at hi

lemma c_empty_eq_one {n : ℕ} (G : SimpleGraph (Fin n))
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1) :
    c G ∅ = 1 := by
  simpa using hcut ∅ (isCutSet_empty G)

lemma connected_of_cutSet {n : ℕ} (G : SimpleGraph (Fin n))
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1) :
    0 < n ∧ G.Connected := by
  have h1 : c G ∅ = 1 := c_empty_eq_one G hcut
  let _ := Fintype.ofFinite (Comp G ∅)
  have hcard : Fintype.card (Comp G ∅) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact h1
  have hne_comp : Nonempty (Comp G ∅) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, _, _⟩ := exists_rep_comp G ∅ (Classical.choice hne_comp)
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v.1) v.isLt
  have hsub : Subsingleton (Comp G ∅) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  refine ⟨hpos, ⟨?_⟩⟩
  intro x y
  have heq : mkComp G ∅ x (Finset.notMem_empty x) = mkComp G ∅ y (Finset.notMem_empty y) :=
    Subsingleton.elim _ _
  obtain ⟨w⟩ := (comp_eq_iff G ∅ (Finset.notMem_empty x) (Finset.notMem_empty y)).mp heq
  have walk_to_G : ∀ {a b : { z : Fin n // z ∉ (∅ : Finset (Fin n)) }},
      (G.induce ((↑(∅ : Finset (Fin n)) : Set (Fin n))ᶜ)).Walk a b → G.Reachable a.1 b.1 := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ u _ hadj _ ih =>
        exact (SimpleGraph.Adj.reachable (show G.Adj _ u.1 from hadj)).trans ih
  exact walk_to_G w

end BasicCutSet

section Supermodularity

def eqvSetoid {V : Type*} (r : V → V → Prop) : Setoid V where
  r := Relation.EqvGen r
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩

lemma eqvGen_cons_cases {V : Type*} (L : List (V × V)) (p : V × V) {u v : V}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ p :: L) u v) :
    Relation.EqvGen (fun x y => (x, y) ∈ L) u v ∨
      ((Relation.EqvGen (fun x y => (x, y) ∈ L) u p.1 ∨
        Relation.EqvGen (fun x y => (x, y) ∈ L) u p.2) ∧
       (Relation.EqvGen (fun x y => (x, y) ∈ L) v p.1 ∨
        Relation.EqvGen (fun x y => (x, y) ∈ L) v p.2)) := by
  induction h with
  | rel x y hxy =>
      simp only [List.mem_cons] at hxy
      rcases hxy with rfl | hL
      · exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
      · exact Or.inl (Relation.EqvGen.rel x y hL)
  | refl x => exact Or.inl (Relation.EqvGen.refl x)
  | symm x y _ ih =>
      rcases ih with hL | ⟨hx, hy⟩
      · exact Or.inl (Relation.EqvGen.symm x y hL)
      · exact Or.inr ⟨hy, hx⟩
  | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨hx, hy⟩ <;> rcases ih2 with h2 | ⟨hy2, hz⟩
      · exact Or.inl (Relation.EqvGen.trans x y z h1 h2)
      · refine Or.inr ⟨?_, hz⟩
        rcases hy2 with h | h
        · exact Or.inl (Relation.EqvGen.trans x y p.1 h1 h)
        · exact Or.inr (Relation.EqvGen.trans x y p.2 h1 h)
      · refine Or.inr ⟨hx, ?_⟩
        rcases hy with h | h
        · exact Or.inl (Relation.EqvGen.trans z y p.1 (Relation.EqvGen.symm _ _ h2) h)
        · exact Or.inr (Relation.EqvGen.trans z y p.2 (Relation.EqvGen.symm _ _ h2) h)
      · exact Or.inr ⟨hx, hz⟩

lemma natCard_quot_eqvGen_le {V : Type*} [Finite V] (L : List (V × V)) :
    Nat.card V ≤ L.length + Nat.card (Quotient (eqvSetoid (fun x y => (x, y) ∈ L))) := by
  induction L with
  | nil =>
      simp only [List.length_nil, zero_add]
      refine natCard_le_of_surj (Quotient.lift id (fun a b (h : Relation.EqvGen _ a b) => by
        induction h with
        | rel _ _ hr => simp at hr
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)) ?_
      intro v
      exact ⟨Quotient.mk _ v, rfl⟩
  | cons p L ih =>
      have hstep : Nat.card (Quotient (eqvSetoid (fun x y => (x, y) ∈ L))) ≤
          1 + Nat.card (Quotient (eqvSetoid (fun x y => (x, y) ∈ p :: L))) := by
        let s' := eqvSetoid (fun x y : V => (x, y) ∈ L)
        let s := eqvSetoid (fun x y : V => (x, y) ∈ p :: L)
        let qstep : Quotient s' → Quotient s :=
          Quotient.lift (Quotient.mk s) (fun x y (h : Relation.EqvGen _ x y) => by
            apply Quotient.sound
            change Relation.EqvGen (fun x y => (x, y) ∈ p :: L) x y
            induction h with
            | rel a b hab => exact Relation.EqvGen.rel a b (List.mem_cons_of_mem p hab)
            | refl a => exact Relation.EqvGen.refl a
            | symm a b _ ih' => exact Relation.EqvGen.symm a b ih'
            | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2)
        by_cases hp : Relation.EqvGen (fun x y : V => (x, y) ∈ L) p.1 p.2
        · have hsurj : Function.Surjective (Quotient.lift (Quotient.mk s')
              (fun x y (h : Relation.EqvGen _ x y) => by
                apply Quotient.sound
                change Relation.EqvGen (fun x y => (x, y) ∈ L) x y
                induction h with
                | rel a b hab =>
                    rcases List.mem_cons.mp hab with h_eq | hL
                    · have ha : a = p.1 := congrArg Prod.fst h_eq
                      have hb : b = p.2 := congrArg Prod.snd h_eq
                      subst ha; subst hb
                      exact hp
                    · exact Relation.EqvGen.rel a b hL
                | refl a => exact Relation.EqvGen.refl a
                | symm a b _ ih' => exact Relation.EqvGen.symm a b ih'
                | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2) :
              Quotient s → Quotient s') := by
            intro q
            obtain ⟨v, rfl⟩ := Quotient.exists_rep q
            exact ⟨Quotient.mk s v, rfl⟩
          have hle := natCard_le_of_surj _ hsurj
          dsimp only [s, s'] at hle
          omega
        · let f : Quotient s' → Option (Quotient s) := fun q =>
            if q = Quotient.mk s' p.1 then none else some (qstep q)
          have hinj : Function.Injective f := by
            intro q1 q2 h12
            by_cases hq1 : q1 = Quotient.mk s' p.1 <;>
              by_cases hq2 : q2 = Quotient.mk s' p.1
            · exact hq1.trans hq2.symm
            · simp [f, hq1, hq2] at h12
            · simp [f, hq1, hq2] at h12
            · simp only [f, hq1, ↓reduceIte, hq2, Option.some.injEq] at h12
              obtain ⟨u, rfl⟩ := Quotient.exists_rep q1
              obtain ⟨v, rfl⟩ := Quotient.exists_rep q2
              have heqv : Relation.EqvGen (fun x y : V => (x, y) ∈ p :: L) u v :=
                Quotient.exact h12
              rcases eqvGen_cons_cases L p heqv with hL | ⟨hu, hv⟩
              · exact Quotient.sound hL
              · have hu2 : Relation.EqvGen (fun x y : V => (x, y) ∈ L) u p.2 := by
                  rcases hu with h | h
                  · exact absurd (Quotient.sound h) hq1
                  · exact h
                have hv2 : Relation.EqvGen (fun x y : V => (x, y) ∈ L) v p.2 := by
                  rcases hv with h | h
                  · exact absurd (Quotient.sound h) hq2
                  · exact h
                exact Quotient.sound (Relation.EqvGen.trans u p.2 v hu2 (Relation.EqvGen.symm _ _ hv2))
          have hle := natCard_le_of_inj f hinj
          let _ := Fintype.ofFinite (Quotient s)
          let _ := Fintype.ofFinite (Quotient s')
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option,
            ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
          dsimp only [s, s'] at hle
          omega
      simp only [List.length_cons]
      omega

lemma c_union_add_c_inter_ge {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n))
    (hno : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, ¬ G.Adj x y) :
    c G X + c G Y ≤ c G (X ∪ Y) + c G (X ∩ Y) := by
  let V := Comp G X ⊕ Comp G Y
  let _ := Fintype.ofFinite (Comp G (X ∪ Y))
  let L : List (V × V) :=
    (Finset.univ : Finset (Comp G (X ∪ Y))).toList.map
      (fun C => (Sum.inl (mapComp G Finset.subset_union_left C),
                 Sum.inr (mapComp G Finset.subset_union_right C)))
  let s := eqvSetoid (fun p q : V => (p, q) ∈ L)
  have hle_sum : Nat.card V ≤ L.length + Nat.card (Quotient s) :=
    natCard_quot_eqvGen_le L
  have hcardV : Nat.card V = c G X + c G Y := by
    let _ := Fintype.ofFinite (Comp G X)
    let _ := Fintype.ofFinite (Comp G Y)
    rw [c, c, Nat.card_eq_fintype_card, Fintype.card_sum,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hlenL : L.length = c G (X ∪ Y) := by
    rw [c, Nat.card_eq_fintype_card, List.length_map, Finset.length_toList, Finset.card_univ]
  let ψ0 : { v : Fin n // v ∉ X ∩ Y } → Quotient s := fun ⟨v, hv⟩ =>
    if hvX : v ∈ X then
      Quotient.mk s (Sum.inr (mkComp G Y v (fun hvY => hv (Finset.mem_inter.mpr ⟨hvX, hvY⟩))))
    else
      Quotient.mk s (Sum.inl (mkComp G X v hvX))
  have memL_of_nmem : ∀ v (hvX : v ∉ X) (hvY : v ∉ Y) (hvU : v ∉ X ∪ Y),
      Quotient.mk s (Sum.inl (mkComp G X v hvX)) =
      Quotient.mk s (Sum.inr (mkComp G Y v hvY)) := by
    intro v hvX hvY hvU
    apply Quotient.sound
    apply Relation.EqvGen.rel
    rw [List.mem_map]
    refine ⟨mkComp G (X ∪ Y) v hvU, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have hψ0 : ∀ u v : { v : Fin n // v ∉ X ∩ Y },
      (G.induce ((↑(X ∩ Y) : Set (Fin n))ᶜ)).Adj u v → ψ0 u = ψ0 v := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    change G.Adj u v at hadj
    dsimp only [ψ0]
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · simp only [huX, ↓reduceDIte, hvX]
      exact congrArg (Quotient.mk s ∘ Sum.inr) (mkComp_adj _ _ hadj)
    · have huY : u ∉ Y := fun h => hu (Finset.mem_inter.mpr ⟨huX, h⟩)
      by_cases hvY : v ∈ Y
      · exact absurd hadj (hno u (Finset.mem_sdiff.mpr ⟨huX, huY⟩) v (Finset.mem_sdiff.mpr ⟨hvY, hvX⟩))
      · have hvU : v ∉ X ∪ Y := fun h => by
          rcases Finset.mem_union.mp h with h | h <;> contradiction
        simp only [huX, ↓reduceDIte, hvX]
        rw [memL_of_nmem v hvX hvY hvU]
        exact congrArg (Quotient.mk s ∘ Sum.inr) (mkComp_adj _ _ hadj)
    · have hvY : v ∉ Y := fun h => hv (Finset.mem_inter.mpr ⟨hvX, h⟩)
      by_cases huY : u ∈ Y
      · exact absurd hadj.symm
          (hno v (Finset.mem_sdiff.mpr ⟨hvX, hvY⟩) u (Finset.mem_sdiff.mpr ⟨huY, huX⟩))
      · have huU : u ∉ X ∪ Y := fun h => by
          rcases Finset.mem_union.mp h with h | h <;> contradiction
        simp only [huX, ↓reduceDIte, hvX]
        rw [memL_of_nmem u huX huY huU]
        exact congrArg (Quotient.mk s ∘ Sum.inr) (mkComp_adj _ _ hadj)
    · simp only [huX, ↓reduceDIte, hvX]
      exact congrArg (Quotient.mk s ∘ Sum.inl) (mkComp_adj _ _ hadj)
  let ψ : Comp G (X ∩ Y) → Quotient s :=
    Quot.lift ψ0 (fun _ _ ⟨w⟩ => walk_const ψ0 hψ0 w)
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨v_rep, rfl⟩ := Quotient.exists_rep q
    cases v_rep with
    | inl K =>
        obtain ⟨v, hvX, rfl⟩ := exists_rep_comp G X K
        have hv : v ∉ X ∩ Y := fun h => hvX (Finset.inter_subset_left h)
        refine ⟨mkComp G (X ∩ Y) v hv, ?_⟩
        change ψ0 ⟨v, hv⟩ = _
        simp [ψ0, hvX]
    | inr K =>
        obtain ⟨v, hvY, rfl⟩ := exists_rep_comp G Y K
        have hv : v ∉ X ∩ Y := fun h => hvY (Finset.inter_subset_right h)
        refine ⟨mkComp G (X ∩ Y) v hv, ?_⟩
        change ψ0 ⟨v, hv⟩ = _
        by_cases hvX : v ∈ X
        · simp [ψ0, hvX]
        · have hvU : v ∉ X ∪ Y := fun h => by
            rcases Finset.mem_union.mp h with h | h <;> contradiction
          simp only [ψ0, hvX, ↓reduceDIte]
          exact memL_of_nmem v hvX hvY hvU
  have hle_Q : Nat.card (Quotient s) ≤ c G (X ∩ Y) := natCard_le_of_surj ψ hsurj
  dsimp only [s] at hle_sum hle_Q
  omega

end Supermodularity

section ColorSideCutSet

/-- At most one neighbor in `G`. -/
def AtMostOneNbr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ u w, G.Adj v u → G.Adj v w → u = w

lemma conjecture1_side {n : ℕ} (G : SimpleGraph (Fin n))
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1)
    (col : G.Coloring (Fin 2)) (S : Finset (Fin n)) (hS : IsCutSet G S) (b0 : Fin 2) :
    IsCutSet G (S.filter (fun v => col v = b0)) := by
  by_contra hnot
  let SA : Finset (Fin n) := S.filter (fun v => col v ≠ b0)
  let SB : Finset (Fin n) := S.filter (fun v => col v = b0)
  change ¬ IsCutSet G SB at hnot
  have hSB_le : c G SB ≤ SB.card := by
    have hle := card_le_of_forall_cutSet G hcut SB
    have hne : c G SB ≠ SB.card + 1 := fun h => hnot ((isCutSet_iff_eq G hcut SB).mpr h)
    omega
  let adjSA : Comp G S → Prop := fun C =>
    ∃ a ∈ SA, ∃ v, ∃ hv : v ∉ S, mkComp G S v hv = C ∧ G.Adj a v
  let adjSB : Comp G S → Prop := fun C =>
    ∃ b ∈ SB, ∃ v, ∃ hv : v ∉ S, mkComp G S v hv = C ∧ G.Adj b v
  let CAB : Finset (Comp G S) := Finset.univ.filter (fun C => adjSA C ∧ adjSB C)
  let Bstar : Comp G S → Finset (Fin n) := fun C =>
    Finset.univ.filter (fun v => col v = b0 ∧ ∃ hv : v ∉ S, mkComp G S v hv = C ∧ ¬ AtMostOneNbr G v)
  let W : Finset (Comp G S) → Finset (Fin n) := fun K => SB ∪ K.biUnion Bstar
  have hW_col : ∀ K, ∀ v ∈ W K, col v = b0 := by
    intro K v hv
    rcases Finset.mem_union.mp hv with hvSB | hvU
    · exact (Finset.mem_filter.mp hvSB).2
    · obtain ⟨C, _, hvC⟩ := Finset.mem_biUnion.mp hvU
      exact (Finset.mem_filter.mp hvC).2.1
  have hW_empty : W ∅ = SB := by simp [W]
  let goodK : Finset (Finset (Comp G S)) :=
    CAB.powerset.filter (fun K => c G (W K) ≤ (W K).card)
  have hempty_mem : ∅ ∈ goodK := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    rw [hW_empty]
    exact hSB_le
  obtain ⟨K, hK_mem, hK_max⟩ := Finset.exists_max_image goodK Finset.card ⟨∅, hempty_mem⟩
  have hK_sub : K ⊆ CAB := Finset.mem_powerset.mp (Finset.mem_filter.mp hK_mem).1
  have hWK_le : c G (W K) ≤ (W K).card := (Finset.mem_filter.mp hK_mem).2
  have hBstar_nmem_S : ∀ C, ∀ v ∈ Bstar C, v ∉ S := by
    intro C v hv
    exact (Finset.mem_filter.mp hv).2.2.choose
  have hBstar_comp : ∀ C, ∀ v (hv : v ∈ Bstar C),
      mkComp G S v (hBstar_nmem_S C v hv) = C := by
    intro C v hv
    exact (Finset.mem_filter.mp hv).2.2.choose_spec.1
  have hW_disj : ∀ K' C, C ∉ K' → Disjoint (W K') (Bstar C) := by
    intro K' C hCK'
    rw [Finset.disjoint_left]
    intro v hvW hvB
    have hv_nmem : v ∉ S := hBstar_nmem_S C v hvB
    rcases Finset.mem_union.mp hvW with hvSB | hvU
    · exact hv_nmem (Finset.mem_filter.mp hvSB).1
    · obtain ⟨C', hC'K, hvB'⟩ := Finset.mem_biUnion.mp hvU
      have hCC' : C' = C := by
        calc C' = mkComp G S v (hBstar_nmem_S C' v hvB') := (hBstar_comp C' v hvB').symm
          _ = mkComp G S v hv_nmem := rfl
          _ = C := hBstar_comp C v hvB
      exact hCK' (hCC' ▸ hC'K)
  have hW_insert : ∀ K' C, W (insert C K') = W K' ∪ Bstar C := by
    intro K' C
    ext v
    simp only [W, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro (hvSB | ⟨C', rfl | hC'K', hvB⟩)
      · exact Or.inl (Or.inl hvSB)
      · exact Or.inr hvB
      · exact Or.inl (Or.inr ⟨C', hC'K', hvB⟩)
    · rintro ((hvSB | ⟨C', hC'K', hvB⟩) | hvB)
      · exact Or.inl hvSB
      · exact Or.inr ⟨C', Or.inr hC'K', hvB⟩
      · exact Or.inr ⟨C, Or.inl rfl, hvB⟩
  have hrem_le_one : (CAB \ K).card ≤ 1 := by
    by_contra hgt
    have htwo : 1 < (CAB \ K).card := by omega
    obtain ⟨C1, hC1, C2, hC2, hne⟩ := Finset.one_lt_card.mp htwo
    have hC1_CAB : C1 ∈ CAB := (Finset.mem_sdiff.mp hC1).1
    have hC1_nK : C1 ∉ K := (Finset.mem_sdiff.mp hC1).2
    have hC2_CAB : C2 ∈ CAB := (Finset.mem_sdiff.mp hC2).1
    have hC2_nK : C2 ∉ K := (Finset.mem_sdiff.mp hC2).2
    have hc1 : c G (W (insert C1 K)) = (W (insert C1 K)).card + 1 := by
      have hle := card_le_of_forall_cutSet G hcut (W (insert C1 K))
      have hnmem : insert C1 K ∉ goodK := fun hm => by
        have := hK_max _ hm
        rw [Finset.card_insert_of_notMem hC1_nK] at this
        omega
      have hgt' : (W (insert C1 K)).card < c G (W (insert C1 K)) := by
        by_contra hle'
        push Not at hle'
        exact hnmem (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hC1_CAB hK_sub), hle'⟩)
      omega
    have hc2 : c G (W (insert C2 K)) = (W (insert C2 K)).card + 1 := by
      have hle := card_le_of_forall_cutSet G hcut (W (insert C2 K))
      have hnmem : insert C2 K ∉ goodK := fun hm => by
        have := hK_max _ hm
        rw [Finset.card_insert_of_notMem hC2_nK] at this
        omega
      have hgt' : (W (insert C2 K)).card < c G (W (insert C2 K)) := by
        by_contra hle'
        push Not at hle'
        exact hnmem (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hC2_CAB hK_sub), hle'⟩)
      omega
    have hno : ∀ x ∈ W (insert C1 K) \ W (insert C2 K),
        ∀ y ∈ W (insert C2 K) \ W (insert C1 K), ¬ G.Adj x y := by
      intro x hx y hy hadj
      have hx_col := hW_col (insert C1 K) x (Finset.mem_sdiff.mp hx).1
      have hy_col := hW_col (insert C2 K) y (Finset.mem_sdiff.mp hy).1
      exact col.valid hadj (hx_col.trans hy_col.symm)
    have hsup := c_union_add_c_inter_ge G (W (insert C1 K)) (W (insert C2 K)) hno
    have hinter : W (insert C1 K) ∩ W (insert C2 K) = W K := by
      ext v
      simp only [hW_insert, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hv1 | hvB1, hv2 | hvB2⟩
        · exact hv1
        · exact hv1
        · exact hv2
        · exfalso
          have e1 : C1 = mkComp G S v (hBstar_nmem_S C1 v hvB1) := (hBstar_comp C1 v hvB1).symm
          have e2 : C2 = mkComp G S v (hBstar_nmem_S C2 v hvB2) := (hBstar_comp C2 v hvB2).symm
          exact hne (e1.trans e2.symm)
      · intro hv
        exact ⟨Or.inl hv, Or.inl hv⟩
    have hunion : W (insert C1 K) ∪ W (insert C2 K) = W (insert C1 (insert C2 K)) := by
      rw [hW_insert, hW_insert, hW_insert, hW_insert]
      ac_rfl
    have hcard_un : (W (insert C1 (insert C2 K))).card =
        (W K).card + (Bstar C1).card + (Bstar C2).card := by
      rw [hW_insert, Finset.card_union_of_disjoint (hW_disj (insert C2 K) C1 (by
        simp [Finset.mem_insert, hne, hC1_nK])),
        hW_insert, Finset.card_union_of_disjoint (hW_disj K C2 hC2_nK)]
      omega
    have hcard_1 : (W (insert C1 K)).card = (W K).card + (Bstar C1).card := by
      rw [hW_insert, Finset.card_union_of_disjoint (hW_disj K C1 hC1_nK)]
    have hcard_2 : (W (insert C2 K)).card = (W K).card + (Bstar C2).card := by
      rw [hW_insert, Finset.card_union_of_disjoint (hW_disj K C2 hC2_nK)]
    have hbad : (W (insert C1 (insert C2 K))).card + 1 < c G (W (insert C1 (insert C2 K))) := by
      rw [hinter, hunion] at hsup
      omega
    have hle_all := card_le_of_forall_cutSet G hcut (W (insert C1 (insert C2 K)))
    omega
  have hclosed_nbr : ∀ (C : Comp G S) (_ : C ∈ K) (a0 : Fin n) (ha0S : a0 ∉ S)
      (_ : mkComp G S a0 ha0S = C) (ha0col : col a0 ≠ b0)
      {z : Fin n} (hz : z ∉ W K)
      (hreach : mkComp G (W K) a0 (fun h => ha0col (hW_col K a0 h)) = mkComp G (W K) z hz),
      z = a0 ∨ (col z = b0 ∧ AtMostOneNbr G z ∧ G.Adj a0 z) := by
    intro C hCK a0 ha0S hCa0 ha0col z hz hreach
    let P : Fin n → Prop := fun x => x = a0 ∨ (col x = b0 ∧ AtMostOneNbr G x ∧ G.Adj a0 x)
    refine reach_const_of_closed G (W K) P ?_ _ hz hreach (Or.inl rfl)
    intro x y hxW hyW hxy hPx
    rcases hPx with rfl | ⟨_, hxdeg, hxa0⟩
    · have hycol : col y = b0 := fin2_eq_of_ne (col.valid hxy) ha0col
      by_cases hyS : y ∈ S
      · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, hycol⟩)) hyW
      · have hCy : mkComp G S y hyS = C := by
          rw [← hCa0]
          exact mkComp_adj _ _ hxy.symm
        have hydeg : AtMostOneNbr G y := by
          by_contra hnot_deg
          have hyB : y ∈ Bstar C :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hycol, hyS, hCy, hnot_deg⟩
          exact hyW (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCK, hyB⟩))
        exact Or.inr ⟨hycol, hydeg, hxy⟩
    · exact Or.inl (hxdeg y a0 hxy hxa0.symm)
  have hWK_cut : IsCutSet G (W K) := by
    intro b hbW
    rcases Finset.mem_union.mp hbW with hbSB | hbU
    · have hbS : b ∈ S := (Finset.mem_filter.mp hbSB).1
      have hbcol : col b = b0 := (Finset.mem_filter.mp hbSB).2
      obtain ⟨x1, x2, hx1S, hx2S, hadj1, hadj2, hne_comp⟩ :=
        two_comps_of_c_erase_lt G hbS (hS b hbS)
      have hx1col : col x1 ≠ b0 := fun h => col.valid hadj1 (hbcol.trans h.symm)
      have hx2col : col x2 ≠ b0 := fun h => col.valid hadj2 (hbcol.trans h.symm)
      have hx1W : x1 ∉ W K := fun h => hx1col (hW_col K x1 h)
      have hx2W : x2 ∉ W K := fun h => hx2col (hW_col K x2 h)
      refine c_erase_lt_of_two_comps G hbW hx1W hx2W hadj1 hadj2 ?_
      intro heq_W
      let C1 := mkComp G S x1 hx1S
      let C2 := mkComp G S x2 hx2S
      have hadjSB1 : adjSB C1 := ⟨b, hbSB, x1, hx1S, rfl, hadj1⟩
      have hadjSB2 : adjSB C2 := ⟨b, hbSB, x2, hx2S, rfl, hadj2⟩
      by_cases hC1K : C1 ∈ K
      · have hx2P := hclosed_nbr C1 hC1K x1 hx1S rfl hx1col hx2W heq_W
        rcases hx2P with rfl | ⟨hx2b, _, _⟩
        · exact hne_comp rfl
        · exact hx2col hx2b
      · by_cases hC2K : C2 ∈ K
        · have hx1P := hclosed_nbr C2 hC2K x2 hx2S rfl hx2col hx1W heq_W.symm
          rcases hx1P with rfl | ⟨hx1b, _, _⟩
          · exact hne_comp rfl
          · exact hx1col hx1b
        · have hadjSA1 : adjSA C1 := by
            by_contra hnoSA
            let Q : Fin n → Prop := fun z => ∃ hz : z ∉ S, mkComp G S z hz = C1
            have hQ2 : Q x2 := by
              refine reach_const_of_closed G (W K) Q ?_ hx1W hx2W heq_W ⟨hx1S, rfl⟩
              intro u v huW hvW huv ⟨huS, hCu⟩
              by_cases hvS : v ∈ S
              · by_cases hvcol : col v = b0
                · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvS, hvcol⟩)) hvW
                · exact absurd ⟨v, Finset.mem_filter.mpr ⟨hvS, hvcol⟩, u, huS, hCu, huv.symm⟩ hnoSA
              · refine ⟨hvS, ?_⟩
                rw [← hCu]
                exact mkComp_adj _ _ huv.symm
            obtain ⟨hx2S', hC12⟩ := hQ2
            exact hne_comp hC12.symm
          have hadjSA2 : adjSA C2 := by
            by_contra hnoSA
            let Q : Fin n → Prop := fun z => ∃ hz : z ∉ S, mkComp G S z hz = C2
            have hQ1 : Q x1 := by
              refine reach_const_of_closed G (W K) Q ?_ hx2W hx1W heq_W.symm ⟨hx2S, rfl⟩
              intro u v huW hvW huv ⟨huS, hCu⟩
              by_cases hvS : v ∈ S
              · by_cases hvcol : col v = b0
                · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvS, hvcol⟩)) hvW
                · exact absurd ⟨v, Finset.mem_filter.mpr ⟨hvS, hvcol⟩, u, huS, hCu, huv.symm⟩ hnoSA
              · refine ⟨hvS, ?_⟩
                rw [← hCu]
                exact mkComp_adj _ _ huv.symm
            obtain ⟨hx1S', hC21⟩ := hQ1
            exact hne_comp hC21
          have hC1_diff : C1 ∈ CAB \ K :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjSA1, hadjSB1⟩, hC1K⟩
          have hC2_diff : C2 ∈ CAB \ K :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjSA2, hadjSB2⟩, hC2K⟩
          have htwo_diff : 1 < (CAB \ K).card := Finset.one_lt_card.mpr ⟨C1, hC1_diff, C2, hC2_diff, hne_comp⟩
          omega
    · obtain ⟨C, hCK, hbB⟩ := Finset.mem_biUnion.mp hbU
      have hbcol : col b = b0 := (Finset.mem_filter.mp hbB).2.1
      have hbS : b ∉ S := hBstar_nmem_S C b hbB
      have hCb : mkComp G S b hbS = C := hBstar_comp C b hbB
      have hbdeg : ¬ AtMostOneNbr G b := (Finset.mem_filter.mp hbB).2.2.choose_spec.2
      have hCCAB : C ∈ CAB := hK_sub hCK
      have hadjSB_C : adjSB C := (Finset.mem_filter.mp hCCAB).2.2
      obtain ⟨sb, hsbSB, v, hvS, hCv, hadj_sb_v⟩ := hadjSB_C
      have hsbcol : col sb = b0 := (Finset.mem_filter.mp hsbSB).2
      have hvcol : col v ≠ b0 := fun h => col.valid hadj_sb_v (hsbcol.trans h.symm)
      have hbv_ne : b ≠ v := fun h => hvcol (h ▸ hbcol)
      have hbv_comp : mkComp G S b hbS = mkComp G S v hvS := hCb.trans hCv.symm
      obtain ⟨w⟩ := (comp_eq_iff G S hbS hvS).mp hbv_comp
      have ha0 : ∃ a0, ∃ ha0S : a0 ∉ S, G.Adj b a0 ∧ mkComp G S a0 ha0S = C := by
        cases w with
        | nil => exact absurd rfl hbv_ne
        | @cons _ a0 _ hadj_ba0 _ =>
            refine ⟨a0.1, a0.2, hadj_ba0, ?_⟩
            rw [← hCb]
            exact mkComp_adj _ _ hadj_ba0.symm
      obtain ⟨a0, ha0S, hadj_ba0, hCa0⟩ := ha0
      have ha0col : col a0 ≠ b0 := fun h => col.valid hadj_ba0 (hbcol.trans h.symm)
      have ha0W : a0 ∉ W K := fun h => ha0col (hW_col K a0 h)
      simp only [AtMostOneNbr, not_forall] at hbdeg
      obtain ⟨u1, u2, hbu1, hbu2, hu12⟩ := hbdeg
      have hu : ∃ u, G.Adj b u ∧ u ≠ a0 := by
        by_cases h1 : u1 = a0
        · exact ⟨u2, hbu2, fun h2 => hu12 (h1.trans h2.symm)⟩
        · exact ⟨u1, hbu1, h1⟩
      obtain ⟨u, hbu, hua0⟩ := hu
      have hucol : col u ≠ b0 := fun h => col.valid hbu (hbcol.trans h.symm)
      have huW : u ∉ W K := fun h => hucol (hW_col K u h)
      refine c_erase_lt_of_two_comps G hbW ha0W huW hadj_ba0 hbu ?_
      intro heq_W
      have huP := hclosed_nbr C hCK a0 ha0S hCa0 ha0col huW heq_W
      rcases huP with rfl | ⟨hub, _, _⟩
      · exact hua0 rfl
      · exact hucol hub
  have hWK_eq : c G (W K) = (W K).card + 1 := hcut (W K) hWK_cut
  omega

end ColorSideCutSet

section CrossSideSubmodularity

lemma card_filter_comp_eq_of_closed {n : ℕ} (G : SimpleGraph (Fin n)) {Z1 Z2 : Finset (Fin n)}
    (hZ : Z1 ⊆ Z2) (P : Fin n → Prop)
    (hP_closed : ∀ x y, x ∉ Z1 → y ∉ Z1 → G.Adj x y → (P x ↔ P y))
    (hZ_diff : ∀ z ∈ Z2 \ Z1, ¬ P z) :
    Nat.card { K : Comp G Z1 // ∃ u, ∃ hu : u ∉ Z1, mkComp G Z1 u hu = K ∧ P u } =
    Nat.card { K : Comp G Z2 // ∃ u, ∃ hu : u ∉ Z2, mkComp G Z2 u hu = K ∧ P u } := by
  let f : { K : Comp G Z2 // ∃ u, ∃ hu : u ∉ Z2, mkComp G Z2 u hu = K ∧ P u } →
      { K : Comp G Z1 // ∃ u, ∃ hu : u ∉ Z1, mkComp G Z1 u hu = K ∧ P u } :=
    fun ⟨K, hK⟩ =>
      ⟨mapComp G hZ K, by
        obtain ⟨u, hu2, rfl, hPu⟩ := hK
        exact ⟨u, fun h => hu2 (hZ h), rfl, hPu⟩⟩
  refine (natCard_eq_of_bij f ?_).symm
  constructor
  · rintro ⟨K1, u1, hu1, rfl, hPu1⟩ ⟨K2, u2, hu2, rfl, hPu2⟩ heq
    have hcomp : mkComp G Z1 u1 (fun h => hu1 (hZ h)) = mkComp G Z1 u2 (fun h => hu2 (hZ h)) :=
      congrArg Subtype.val heq
    let Q : Fin n → Prop := fun z =>
      P z ∧ ∃ hz : z ∉ Z2, mkComp G Z2 z hz = mkComp G Z2 u1 hu1
    have hQ2 : Q u2 := by
      refine reach_const_of_closed G Z1 Q ?_ (fun h => hu1 (hZ h)) (fun h => hu2 (hZ h))
        hcomp ⟨hPu1, hu1, rfl⟩
      intro x y hx1 hy1 hxy ⟨hPx, hx2, hCx⟩
      have hPy : P y := (hP_closed x y hx1 hy1 hxy).mp hPx
      have hy2 : y ∉ Z2 := fun h => hZ_diff y (Finset.mem_sdiff.mpr ⟨h, hy1⟩) hPy
      refine ⟨hPy, hy2, ?_⟩
      rw [← hCx]
      exact mkComp_adj _ _ hxy.symm
    exact Subtype.ext hQ2.2.choose_spec.symm
  · rintro ⟨K1, u, hu1, rfl, hPu⟩
    have hu2 : u ∉ Z2 := fun h => hZ_diff u (Finset.mem_sdiff.mpr ⟨h, hu1⟩) hPu
    exact ⟨⟨mkComp G Z2 u hu2, u, hu2, rfl, hPu⟩, rfl⟩

lemma card_hitsOut_eq {n : ℕ} (G : SimpleGraph (Fin n)) {Z UA : Finset (Fin n)} (a : Fin n)
    (M' : Fin n → Prop) (B' : Finset (Fin n))
    (haZ : a ∉ Z) (hUA : UA ⊆ insert a Z) (_hB'Z : B' ⊆ Z) (hB'M : ∀ z ∈ B', M' z)
    (hM'_nUA : ∀ z, M' z → z ∉ UA)
    (hM'_closed : ∀ x y, x ∉ UA → y ∉ UA → G.Adj x y → (M' x ↔ M' y)) :
    Nat.card { K : Comp G Z // ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ ¬ M' u } =
    Nat.card { K : Comp G (Z \ B') // ∃ u, ∃ hu : u ∉ Z \ B', mkComp G (Z \ B') u hu = K ∧ ¬ M' u } := by
  let Z' := Z \ B'
  let f : { K : Comp G Z // ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ ¬ M' u } →
      { K : Comp G Z' // ∃ u, ∃ hu : u ∉ Z', mkComp G Z' u hu = K ∧ ¬ M' u } :=
    fun ⟨K, hK⟩ =>
      ⟨mapComp G Finset.sdiff_subset K, by
        obtain ⟨u, huZ, rfl, hnM⟩ := hK
        exact ⟨u, fun h => huZ (Finset.sdiff_subset h), rfl, hnM⟩⟩
  refine natCard_eq_of_bij f ?_
  constructor
  · rintro ⟨K1, u1, hu1, rfl, hnM1⟩ ⟨K2, u2, hu2, rfl, hnM2⟩ heq
    have hcomp : mkComp G Z' u1 (fun h => hu1 (Finset.sdiff_subset h)) =
        mkComp G Z' u2 (fun h => hu2 (Finset.sdiff_subset h)) :=
      congrArg Subtype.val heq
    let Q : Fin n → Prop := fun z =>
      (¬ M' z ∧ ∃ hz : z ∉ Z, mkComp G Z z hz = mkComp G Z u1 hu1) ∨
      (M' z ∧ mkComp G Z a haZ = mkComp G Z u1 hu1)
    have hQ2 : Q u2 := by
      refine reach_const_of_closed G Z' Q ?_
        (fun h => hu1 (Finset.sdiff_subset h)) (fun h => hu2 (Finset.sdiff_subset h))
        hcomp (Or.inl ⟨hnM1, hu1, rfl⟩)
      intro x y hxZ' hyZ' hxy hQx
      have nmem_Z_of_nM : ∀ {z}, z ∉ Z' → ¬ M' z → z ∉ Z := fun {z} hz' hnMz hzZ =>
        hnMz (hB'M z (by_contra fun hB => hz' (Finset.mem_sdiff.mpr ⟨hzZ, hB⟩)))
      rcases hQx with ⟨hnMx, hxZ, hCx⟩ | ⟨hMx, hCa⟩
      · by_cases hMy : M' y
        · have hyUA : y ∉ UA := hM'_nUA y hMy
          have hxa : x = a := by
            by_contra hxna
            have hxUA : x ∉ UA := fun h => by
              rcases Finset.mem_insert.mp (hUA h) with rfl | hx'
              · exact hxna rfl
              · exact hxZ hx'
            exact hnMx ((hM'_closed x y hxUA hyUA hxy).mpr hMy)
          subst hxa
          exact Or.inr ⟨hMy, hCx⟩
        · have hyZ : y ∉ Z := nmem_Z_of_nM hyZ' hMy
          refine Or.inl ⟨hMy, hyZ, ?_⟩
          rw [← hCx]
          exact mkComp_adj _ _ hxy.symm
      · by_cases hMy : M' y
        · exact Or.inr ⟨hMy, hCa⟩
        · have hyZ : y ∉ Z := nmem_Z_of_nM hyZ' hMy
          have hxUA : x ∉ UA := hM'_nUA x hMx
          have hya : y = a := by
            by_contra hyna
            have hyUA : y ∉ UA := fun h => by
              rcases Finset.mem_insert.mp (hUA h) with rfl | hy'
              · exact hyna rfl
              · exact hyZ hy'
            exact hMy ((hM'_closed x y hxUA hyUA hxy).mp hMx)
          subst hya
          exact Or.inl ⟨hMy, haZ, hCa⟩
    rcases hQ2 with ⟨_, _, hC2⟩ | ⟨hM2, _⟩
    · exact Subtype.ext hC2.symm
    · exact absurd hM2 hnM2
  · rintro ⟨K', u, huZ', rfl, hnM⟩
    have huZ : u ∉ Z := fun h =>
      hnM (hB'M u (by_contra fun hB => huZ' (Finset.mem_sdiff.mpr ⟨h, hB⟩)))
    exact ⟨⟨mkComp G Z u huZ, u, huZ, rfl, hnM⟩, rfl⟩

lemma card_not_hitsOut_eq {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) (b : Fin n)
    (M' : Fin n → Prop) (hbZ : b ∉ Z) (hbnM : ¬ M' b)
    (hM'_nb : ∀ x, M' x → ¬ G.Adj x b) :
    Nat.card { K : Comp G Z // ¬ ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ ¬ M' u } =
    Nat.card { K : Comp G (insert b Z) //
      ¬ ∃ u, ∃ hu : u ∉ insert b Z, mkComp G (insert b Z) u hu = K ∧ ¬ M' u } := by
  let f : { K : Comp G (insert b Z) //
        ¬ ∃ u, ∃ hu : u ∉ insert b Z, mkComp G (insert b Z) u hu = K ∧ ¬ M' u } →
      { K : Comp G Z // ¬ ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ ¬ M' u } :=
    fun ⟨K, hK⟩ =>
      ⟨mapComp G (Finset.subset_insert b Z) K, by
        rintro ⟨u, huZ, hCu, hnMu⟩
        obtain ⟨v, hv, rfl⟩ := exists_rep_comp G (insert b Z) K
        dsimp only [mapComp_mk] at hCu
        let P : Fin n → Prop := fun z =>
          ∃ hz : z ∉ insert b Z, mkComp G (insert b Z) z hz = mkComp G (insert b Z) v hv
        have hPu : P u := by
          refine reach_const_of_closed G Z P ?_
            (fun h => hv (Finset.subset_insert b Z h)) huZ hCu.symm ⟨hv, rfl⟩
          intro x y hxZ hyZ hxy ⟨hxins, hCx⟩
          have hMx : M' x := by
            by_contra hnMx
            exact hK ⟨x, hxins, hCx, hnMx⟩
          have hyb : y ≠ b := fun hy => hM'_nb x hMx (hy ▸ hxy)
          have hyins : y ∉ insert b Z := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hyZ'
            · exact hyb rfl
            · exact hyZ hyZ'
          refine ⟨hyins, ?_⟩
          rw [← hCx]
          exact mkComp_adj _ _ hxy.symm
        exact hK ⟨u, hPu.choose, hPu.choose_spec, hnMu⟩⟩
  refine (natCard_eq_of_bij f ?_).symm
  constructor
  · rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ heq
    obtain ⟨v1, hv1, rfl⟩ := exists_rep_comp G (insert b Z) K1
    obtain ⟨v2, hv2, rfl⟩ := exists_rep_comp G (insert b Z) K2
    have hcomp : mkComp G Z v1 (fun h => hv1 (Finset.subset_insert b Z h)) =
        mkComp G Z v2 (fun h => hv2 (Finset.subset_insert b Z h)) :=
      congrArg Subtype.val heq
    let P : Fin n → Prop := fun z =>
      ∃ hz : z ∉ insert b Z, mkComp G (insert b Z) z hz = mkComp G (insert b Z) v1 hv1
    have hP2 : P v2 := by
      refine reach_const_of_closed G Z P ?_
        (fun h => hv1 (Finset.subset_insert b Z h)) (fun h => hv2 (Finset.subset_insert b Z h))
        hcomp ⟨hv1, rfl⟩
      intro x y hxZ hyZ hxy ⟨hxins, hCx⟩
      have hMx : M' x := by
        by_contra hnMx
        exact hK1 ⟨x, hxins, hCx, hnMx⟩
      have hyb : y ≠ b := fun hy => hM'_nb x hMx (hy ▸ hxy)
      have hyins : y ∉ insert b Z := fun h => by
        rcases Finset.mem_insert.mp h with rfl | hyZ'
        · exact hyb rfl
        · exact hyZ hyZ'
      refine ⟨hyins, ?_⟩
      rw [← hCx]
      exact mkComp_adj _ _ hxy.symm
    exact Subtype.ext hP2.choose_spec.symm
  · rintro ⟨K, hK⟩
    obtain ⟨v, hvZ, rfl⟩ := exists_rep_comp G Z K
    have hMv : M' v := by
      by_contra hnMv
      exact hK ⟨v, hvZ, rfl, hnMv⟩
    have hvb : v ≠ b := fun h => hbnM (h ▸ hMv)
    have hvins : v ∉ insert b Z := fun h => by
      rcases Finset.mem_insert.mp h with rfl | hvZ'
      · exact hvb rfl
      · exact hvZ hvZ'
    have hK' : ¬ ∃ u, ∃ hu : u ∉ insert b Z,
        mkComp G (insert b Z) u hu = mkComp G (insert b Z) v hvins ∧ ¬ M' u := by
      rintro ⟨u, huins, hCu, hnMu⟩
      have huZ : u ∉ Z := fun h => huins (Finset.mem_insert_of_mem h)
      exact hK ⟨u, huZ, comp_mono G (Finset.subset_insert b Z) huins hvins hCu, hnMu⟩
    exact ⟨⟨mkComp G (insert b Z) v hvins, hK'⟩, rfl⟩

lemma card_comp_ex_congr {n : ℕ} (G : SimpleGraph (Fin n)) {Z1 Z2 : Finset (Fin n)}
    (hZ : Z1 = Z2) (P : Fin n → Prop) :
    Nat.card { K : Comp G Z1 // ∃ u, ∃ hu : u ∉ Z1, mkComp G Z1 u hu = K ∧ P u } =
    Nat.card { K : Comp G Z2 // ∃ u, ∃ hu : u ∉ Z2, mkComp G Z2 u hu = K ∧ P u } := by
  subst hZ
  rfl

lemma all_side_in_same_comp {n : ℕ} (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (W : Finset (Fin n)) (a b : Fin n)
    (hcol_ab : col a ≠ col b) (haW : a ∉ W) (hbW : b ∉ W)
    (hmin : ∀ W' : Finset (Fin n), W'.card < W.card → ∀ a' b',
      col a' ≠ col b' → a' ∉ W' → b' ∉ W' →
      c G (insert a' (insert b' W')) + c G W' ≤ c G (insert a' W') + c G (insert b' W'))
    (hviol : c G (insert a W) + c G (insert b W) < c G (insert a (insert b W)) + c G W) :
    ∀ b' (hb' : b' ∈ (insert a (insert b W)).filter (fun v => col v = col b)),
      mkComp G ((insert a (insert b W)).filter (fun v => col v = col a)) b'
        (fun h => hcol_ab ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hb').2)) =
      mkComp G ((insert a (insert b W)).filter (fun v => col v = col a)) b
        (fun h => hcol_ab (Finset.mem_filter.mp h).2.symm) := by
  intro b' hb'
  let U := insert a (insert b W)
  let UA := U.filter (fun v => col v = col a)
  have hab : a ≠ b := fun h => hcol_ab (h ▸ rfl)
  have hb_nUA : b ∉ UA := fun h => hcol_ab (Finset.mem_filter.mp h).2.symm
  have hb'_nUA : b' ∉ UA :=
    fun h => hcol_ab ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hb').2)
  by_contra hne_comp
  let M' : Fin n → Prop := fun z => ∃ hz : z ∉ UA, mkComp G UA z hz = mkComp G UA b' hb'_nUA
  let B' : Finset (Fin n) := W.filter (fun z => col z = col b ∧ M' z)
  let W' : Finset (Fin n) := W \ B'
  have hb'_M' : M' b' := ⟨hb'_nUA, rfl⟩
  have hb_nM' : ¬ M' b := fun ⟨_, h⟩ => hne_comp h.symm
  have hb'_ne_b : b' ≠ b := fun h => hb_nM' (h ▸ hb'_M')
  have hb'_in_W : b' ∈ W := by
    have hb'U := (Finset.mem_filter.mp hb').1
    rcases Finset.mem_insert.mp hb'U with rfl | h1
    · exact absurd (Finset.mem_filter.mp hb').2 hcol_ab
    · rcases Finset.mem_insert.mp h1 with h | hw
      · exact absurd h hb'_ne_b
      · exact hw
  have hb'_in_B' : b' ∈ B' := Finset.mem_filter.mpr ⟨hb'_in_W, (Finset.mem_filter.mp hb').2, hb'_M'⟩
  have hW'_lt : W'.card < W.card := by
    have hsub : W' ⊆ W := Finset.sdiff_subset
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
      have := heq ▸ hb'_in_W
      exact (Finset.mem_sdiff.mp this).2 hb'_in_B'⟩)
  have haW' : a ∉ W' := fun h => haW (Finset.sdiff_subset h)
  have hbW' : b ∉ W' := fun h => hbW (Finset.sdiff_subset h)
  have hmin_W' := hmin W' hW'_lt a b hcol_ab haW' hbW'
  have hB'_sub_M' : ∀ z ∈ B', M' z := fun z hz => (Finset.mem_filter.mp hz).2.2
  have hM'_nUA : ∀ z, M' z → z ∉ UA := fun _ h => h.choose
  have hM'_closed_UA : ∀ x y, x ∉ UA → y ∉ UA → G.Adj x y → (M' x ↔ M' y) := by
    have hdir : ∀ x y, x ∉ UA → y ∉ UA → G.Adj x y → M' x → M' y := by
      intro x y hxUA hyUA hxy ⟨_, hxcomp⟩
      refine ⟨hyUA, ?_⟩
      rw [← hxcomp]
      exact mkComp_adj _ _ hxy.symm
    intro x y hxUA hyUA hxy
    exact ⟨hdir x y hxUA hyUA hxy, hdir y x hyUA hxUA hxy.symm⟩
  have hM'_nb : ∀ x, M' x → ¬ G.Adj x b := fun x hx hadj =>
    hb_nM' ((hM'_closed_UA x b (hM'_nUA x hx) hb_nUA hadj).mp hx)
  have hWA_sub_W' : W.filter (fun z => col z = col a) ⊆ W' := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, fun hzB => ?_⟩
    exact hcol_ab ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hzB).2.1)
  have hUA_sub : ∀ Z : Finset (Fin n), W' ⊆ Z → a ∈ Z → UA ⊆ Z := by
    intro Z hW'Z haZ z hz
    have hzU := (Finset.mem_filter.mp hz).1
    have hzcol := (Finset.mem_filter.mp hz).2
    rcases Finset.mem_insert.mp hzU with rfl | hz1
    · exact haZ
    · rcases Finset.mem_insert.mp hz1 with rfl | hzW
      · exact absurd hzcol hcol_ab.symm
      · exact hW'Z (hWA_sub_W' (Finset.mem_filter.mpr ⟨hzW, hzcol⟩))
  have hUA_iaW' : UA ⊆ insert a W' := hUA_sub _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
  have hUA_iaW : UA ⊆ insert a W := hUA_sub _
    (Finset.Subset.trans Finset.sdiff_subset (Finset.subset_insert _ _)) (Finset.mem_insert_self _ _)
  have hsplit : ∀ Z : Finset (Fin n), ∀ (P : Fin n → Prop),
      c G Z = Nat.card { K : Comp G Z // ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ P u } +
              Nat.card { K : Comp G Z // ¬ ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ P u } := by
    intro Z P
    let _ := Fintype.ofFinite (Comp G Z)
    rw [c, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun K : Comp G Z => ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ P u)).symm
  have hc1_M' := card_filter_comp_eq_of_closed G
    (show insert a W' ⊆ insert a (insert b W') from fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hw
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
    M' (fun x y hx hy hxy => hM'_closed_UA x y (fun h => hx (hUA_iaW' h)) (fun h => hy (hUA_iaW' h)) hxy)
    (fun z hz => by
      have hz1 := (Finset.mem_sdiff.mp hz).1
      have hz2 := (Finset.mem_sdiff.mp hz).2
      rcases Finset.mem_insert.mp hz1 with rfl | hz'
      · exact absurd (Finset.mem_insert_self _ _) hz2
      · rcases Finset.mem_insert.mp hz' with rfl | hzw
        · exact hb_nM'
        · exact absurd (Finset.mem_insert_of_mem hzw) hz2)
  have hc2_M' := card_filter_comp_eq_of_closed G
    (show insert a W ⊆ insert a (insert b W) from fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hw
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
    M' (fun x y hx hy hxy => hM'_closed_UA x y (fun h => hx (hUA_iaW h)) (fun h => hy (hUA_iaW h)) hxy)
    (fun z hz => by
      have hz1 := (Finset.mem_sdiff.mp hz).1
      have hz2 := (Finset.mem_sdiff.mp hz).2
      rcases Finset.mem_insert.mp hz1 with rfl | hz'
      · exact absurd (Finset.mem_insert_self _ _) hz2
      · rcases Finset.mem_insert.mp hz' with rfl | hzw
        · exact hb_nM'
        · exact absurd (Finset.mem_insert_of_mem hzw) hz2)
  have hia_W'W : insert a W' ⊆ insert a W := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hw
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.sdiff_subset hw)
  have hiab_W'W : insert a (insert b W') ⊆ insert a (insert b W) := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | h1
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp h1 with rfl | hw
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.sdiff_subset hw))
  have hc1_nM' := card_filter_comp_eq_of_closed G hia_W'W (fun z => ¬ M' z)
    (fun x y hx hy hxy => not_congr (hM'_closed_UA x y (fun h => hx (hUA_iaW' h)) (fun h => hy (hUA_iaW' h)) hxy))
    (fun z hz => by
      have hz1 := (Finset.mem_sdiff.mp hz).1
      have hz2 := (Finset.mem_sdiff.mp hz).2
      rcases Finset.mem_insert.mp hz1 with rfl | hzw
      · exact absurd (Finset.mem_insert_self _ _) hz2
      · have hzB : z ∈ B' := by
          by_contra hnB
          exact hz2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzw, hnB⟩))
        exact not_not.mpr (hB'_sub_M' z hzB))
  have hUA_iabW' : UA ⊆ insert a (insert b W') :=
    Finset.Subset.trans hUA_iaW' (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hw
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
  have hc2_nM' := card_filter_comp_eq_of_closed G hiab_W'W (fun z => ¬ M' z)
    (fun x y hx hy hxy => not_congr (hM'_closed_UA x y (fun h => hx (hUA_iabW' h)) (fun h => hy (hUA_iabW' h)) hxy))
    (fun z hz => by
      have hz1 := (Finset.mem_sdiff.mp hz).1
      have hz2 := (Finset.mem_sdiff.mp hz).2
      rcases Finset.mem_insert.mp hz1 with rfl | h1
      · exact absurd (Finset.mem_insert_self _ _) hz2
      · rcases Finset.mem_insert.mp h1 with rfl | hzw
        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hz2
        · have hzB : z ∈ B' := by
            by_contra hnB
            exact hz2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzw, hnB⟩)))
          exact not_not.mpr (hB'_sub_M' z hzB))
  have heq_a : c G (insert a (insert b W')) + c G (insert a W) =
      c G (insert a W') + c G (insert a (insert b W)) := by
    have h_not_equiv : ∀ Z : Finset (Fin n), UA ⊆ Z →
        Nat.card { K : Comp G Z // ¬ ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ M' u } =
        Nat.card { K : Comp G Z // ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ ¬ M' u } := by
      intro Z hZ
      let g : { K : Comp G Z // ¬ ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ M' u } →
          { K : Comp G Z // ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ ¬ M' u } :=
        fun x => ⟨x.1, by
          obtain ⟨u, hu, hC⟩ := exists_rep_comp G Z x.1
          exact ⟨u, hu, hC, fun hM => x.2 ⟨u, hu, hC, hM⟩⟩⟩
      refine natCard_eq_of_bij g ?_
      constructor
      · intro x1 x2 h
        exact Subtype.ext (congrArg
          (Subtype.val : { K : Comp G Z // ∃ u, ∃ hu : u ∉ Z, mkComp G Z u hu = K ∧ ¬ M' u } → Comp G Z) h)
      · rintro ⟨K, u, hu, rfl, hnM⟩
        refine ⟨⟨mkComp G Z u hu, ?_⟩, rfl⟩
        rintro ⟨v, hv, hC, hMv⟩
        have hMu : M' u := reach_const_of_closed G Z M' (fun x y hx hy hxy hMx =>
          (hM'_closed_UA x y (fun h => hx (hZ h)) (fun h => hy (hZ h)) hxy).mp hMx)
          hv hu hC hMv
        exact hnM hMu
    rw [hsplit (insert a (insert b W')) M', hsplit (insert a W) M',
      hsplit (insert a W') M', hsplit (insert a (insert b W)) M',
      h_not_equiv _ hUA_iabW', h_not_equiv _ hUA_iaW,
      h_not_equiv _ hUA_iaW',
      h_not_equiv _ (Finset.Subset.trans hUA_iabW' hiab_W'W)]
    omega
  have hB'W_eq : W \ B' = W' := rfl
  have hB'ibW_eq : insert b W \ B' = insert b W' := by
    ext z
    simp only [W', Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hzb | hzW, hnz⟩
      · exact Or.inl hzb
      · exact Or.inr ⟨hzW, hnz⟩
    · rintro (hzb | ⟨hzW, hnz⟩)
      · refine ⟨Or.inl hzb, fun hbB => ?_⟩
        rw [hzb] at hbB
        exact hb_nM' (hB'_sub_M' b hbB)
      · exact ⟨Or.inr hzW, hnz⟩
  have hUA_ibW : UA ⊆ insert a (insert b W) := Finset.Subset.trans hUA_iabW' hiab_W'W
  have hB'W : B' ⊆ W := Finset.filter_subset _ _
  have hB'ibW : B' ⊆ insert b W := Finset.Subset.trans hB'W (Finset.subset_insert _ _)
  have hhits1 : Nat.card { K : Comp G W // ∃ u, ∃ hu : u ∉ W, mkComp G W u hu = K ∧ ¬ M' u } =
      Nat.card { K : Comp G W' // ∃ u, ∃ hu : u ∉ W', mkComp G W' u hu = K ∧ ¬ M' u } :=
    (card_hitsOut_eq G a M' B' haW hUA_iaW hB'W hB'_sub_M' hM'_nUA hM'_closed_UA).trans
      (card_comp_ex_congr G hB'W_eq (fun z => ¬ M' z))
  have ha_ibW : a ∉ insert b W := by
    simp only [Finset.mem_insert, hab, haW, or_self, not_false_eq_true]
  have hhits2 : Nat.card { K : Comp G (insert b W) //
        ∃ u, ∃ hu : u ∉ insert b W, mkComp G (insert b W) u hu = K ∧ ¬ M' u } =
      Nat.card { K : Comp G (insert b W') //
        ∃ u, ∃ hu : u ∉ insert b W', mkComp G (insert b W') u hu = K ∧ ¬ M' u } :=
    (card_hitsOut_eq G a M' B' ha_ibW hUA_ibW hB'ibW hB'_sub_M' hM'_nUA hM'_closed_UA).trans
      (card_comp_ex_congr G hB'ibW_eq (fun z => ¬ M' z))
  have hnot1 := card_not_hitsOut_eq G W b M' hbW hb_nM' hM'_nb
  have hnot2 := card_not_hitsOut_eq G W' b M' hbW' hb_nM' hM'_nb
  have heq_b : c G (insert b W') + c G W = c G W' + c G (insert b W) := by
    rw [hsplit (insert b W') (fun z => ¬ M' z), hsplit W (fun z => ¬ M' z),
      hsplit W' (fun z => ¬ M' z), hsplit (insert b W) (fun z => ¬ M' z)]
    omega
  omega

lemma cross_side_erase_mem {n : ℕ} (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (W : Finset (Fin n)) (a b i : Fin n)
    (hi : i ∈ W) (ha : a ∉ W) (hb : b ∉ W) (hcol_ab : col a ≠ col b)
    (hcol_ia : col i = col a)
    (hmin : c G (insert a (insert b (W.erase i))) + c G (W.erase i) ≤
      c G (insert a (W.erase i)) + c G (insert b (W.erase i)))
    (hviol : c G (insert a W) + c G (insert b W) <
      c G (insert a (insert b W)) + c G W) :
    c G ((insert a (insert b W)).erase i) < c G (insert a (insert b W)) := by
  let W' := W.erase i
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have hhab : a ≠ b := fun h => hcol_ab (h ▸ rfl)
  have hno_ia : ∀ x ∈ W \ insert a W', ∀ y ∈ insert a W' \ W, ¬ G.Adj x y := by
    intro x hx y hy hadj
    have hx_eq : x = i := by
      have hxW := (Finset.mem_sdiff.mp hx).1
      have hxn := (Finset.mem_sdiff.mp hx).2
      by_contra hxi
      exact hxn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxW⟩))
    have hy_eq : y = a := by
      have hy1 := (Finset.mem_sdiff.mp hy).1
      have hyn := (Finset.mem_sdiff.mp hy).2
      rcases Finset.mem_insert.mp hy1 with rfl | hyW'
      · rfl
      · exact absurd (Finset.erase_subset i W hyW') hyn
    subst hx_eq; subst hy_eq
    exact col.valid hadj hcol_ia
  have hsup := c_union_add_c_inter_ge G W (insert a W') hno_ia
  have hun : W ∪ insert a W' = insert a W := by
    ext z
    simp only [W', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (hzW | rfl | ⟨_, hzW⟩) <;> [exact Or.inr hzW; exact Or.inl rfl; exact Or.inr hzW]
    · rintro (rfl | hzW)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hzW
  have hint : W ∩ insert a W' = W' := by
    ext z
    simp only [W', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hzW, rfl | ⟨hzni, _⟩⟩
      · exact absurd hzW ha
      · exact ⟨hzni, hzW⟩
    · rintro ⟨hzni, hzW⟩
      exact ⟨hzW, Or.inr ⟨hzni, hzW⟩⟩
  rw [hun, hint] at hsup
  have herase_U : (insert a (insert b W)).erase i = insert a (insert b W') := by
    ext z
    simp only [W', Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hzi, hza | hzb | hzW⟩
      · exact Or.inl hza
      · exact Or.inr (Or.inl hzb)
      · exact Or.inr (Or.inr ⟨hzi, hzW⟩)
    · rintro (hza | hzb | ⟨hzi, hzW⟩)
      · refine ⟨fun h => ha ((hza ▸ h) ▸ hi), Or.inl hza⟩
      · refine ⟨fun h => hb ((hzb ▸ h) ▸ hi), Or.inr (Or.inl hzb)⟩
      · exact ⟨hzi, Or.inr (Or.inr hzW)⟩
  rw [herase_U]
  by_cases hcb : c G (insert b W') ≤ c G (insert b W)
  · dsimp only [W'] at hcb hsup ⊢
    omega
  · have hib_mem : i ∈ insert b W := Finset.mem_insert_of_mem hi
    have hib_erase : (insert b W).erase i = insert b W' := by
      ext z
      simp only [W', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hzi, hzb | hzW⟩
        · exact Or.inl hzb
        · exact Or.inr ⟨hzi, hzW⟩
      · rintro (hzb | ⟨hzi, hzW⟩)
        · exact ⟨fun h => hb ((hzb ▸ h) ▸ hi), Or.inl hzb⟩
        · exact ⟨hzi, Or.inr hzW⟩
    have hno_adj_b : ∀ u, u ∉ insert b W → ¬ G.Adj i u := by
      intro u hu hadj
      have hle := c_erase_le_of_adj G hib_mem hu hadj
      rw [hib_erase] at hle
      omega
    have hc_ib : c G (insert b W') = c G (insert b W) + 1 := by
      have h := c_erase_eq_add_one_of_no_adj G hib_mem hno_adj_b
      rw [hib_erase] at h
      exact h
    have hia_mem : i ∈ insert a (insert b W) := Finset.mem_insert_of_mem hib_mem
    have hc_iab : c G (insert a (insert b W')) = c G (insert a (insert b W)) + 1 := by
      have h := c_erase_eq_add_one_of_no_adj G hia_mem (fun u hu hadj =>
        hno_adj_b u (fun h => hu (Finset.mem_insert_of_mem h)) hadj)
      rw [herase_U] at h
      exact h
    by_cases hadj_ib : G.Adj i b
    · have hcw : c G W' = c G W := by
        refine le_antisymm ?_ ?_
        · exact c_erase_le_of_adj G hi hb hadj_ib
        · refine c_le_c_erase_of_one_comp G hi hb hadj_ib ?_
          intro u hu hadj
          by_cases hub : u = b
          · subst hub; rfl
          · exfalso
            exact hno_adj_b u (fun h => by
              rcases Finset.mem_insert.mp h with h1 | h2 <;> contradiction) hadj
      have hc_ia : c G (insert a W') = c G (insert a W) := by
        have hia_mem2 : i ∈ insert a W := Finset.mem_insert_of_mem hi
        have hia_erase : (insert a W).erase i = insert a W' := by
          ext z
          simp only [W', Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hzi, hza | hzW⟩
            · exact Or.inl hza
            · exact Or.inr ⟨hzi, hzW⟩
          · rintro (hza | ⟨hzi, hzW⟩)
            · exact ⟨fun h => ha ((hza ▸ h) ▸ hi), Or.inl hza⟩
            · exact ⟨hzi, Or.inr hzW⟩
        have hb_n_iaW : b ∉ insert a W := by
          simp only [Finset.mem_insert, hhab.symm, hb, or_self, not_false_eq_true]
        refine le_antisymm ?_ ?_
        · have h := c_erase_le_of_adj G hia_mem2 hb_n_iaW hadj_ib
          rw [hia_erase] at h
          exact h
        · have h := c_le_c_erase_of_one_comp G hia_mem2 hb_n_iaW hadj_ib (fun u hu hadj => by
            by_cases hub : u = b
            · subst hub; rfl
            · exfalso
              exact hno_adj_b u (fun h => by
                rcases Finset.mem_insert.mp h with rfl | h'
                · exact hub rfl
                · exact hu (Finset.mem_insert_of_mem h')) hadj)
          rw [hia_erase] at h
          exact h
      dsimp only [W'] at hcb hsup hc_ib hc_iab hcw hc_ia ⊢
      omega
    · have hno_adj_empty : ∀ u, u ∉ W → ¬ G.Adj i u := by
        intro u hu hadj
        by_cases hub : u = b
        · exact hadj_ib (hub ▸ hadj)
        · exact hno_adj_b u (fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2 <;> contradiction) hadj
      have hcw : c G W' = c G W + 1 := c_erase_eq_add_one_of_no_adj G hi hno_adj_empty
      have hia_mem2 : i ∈ insert a W := Finset.mem_insert_of_mem hi
      have hia_erase : (insert a W).erase i = insert a W' := by
        ext z
        simp only [W', Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzi, hza | hzW⟩
          · exact Or.inl hza
          · exact Or.inr ⟨hzi, hzW⟩
        · rintro (hza | ⟨hzi, hzW⟩)
          · exact ⟨fun h => ha ((hza ▸ h) ▸ hi), Or.inl hza⟩
          · exact ⟨hzi, Or.inr hzW⟩
      have hc_ia : c G (insert a W') = c G (insert a W) + 1 := by
        have h := c_erase_eq_add_one_of_no_adj G hia_mem2
          (fun u hu hadj => hno_adj_empty u (fun h => hu (Finset.mem_insert_of_mem h)) hadj)
        rw [hia_erase] at h
        exact h
      dsimp only [W'] at hcb hsup hc_ib hc_iab hcw hc_ia ⊢
      omega

lemma c_U_add_one_le {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (a b : Fin n)
    (hab : a ≠ b) (haW : a ∉ W) :
    c G (insert a (insert b W)) + 1 ≤ c G (insert b W) +
      (Finset.univ.filter (fun C : Comp G (insert a (insert b W)) =>
        ∃ u, ∃ hu : u ∉ insert a (insert b W), mkComp G (insert a (insert b W)) u hu = C ∧ G.Adj a u)).card := by
  let U := insert a (insert b W)
  let N_a := Finset.univ.filter (fun C : Comp G U => ∃ u, ∃ hu : u ∉ U, mkComp G U u hu = C ∧ G.Adj a u)
  have hUa_erase : U.erase a = insert b W := by
    ext z
    simp only [U, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hza, rfl | h2⟩
      · exact absurd rfl hza
      · exact h2
    · intro h
      refine ⟨fun hza => ?_, Or.inr h⟩
      rcases hza ▸ h with rfl | hw
      · exact hab rfl
      · exact haW hw
  let S1 := Finset.univ.filter (fun C : Comp G U =>
    ¬ ∃ u, ∃ hu : u ∉ U, mkComp G U u hu = C ∧ G.Adj a u)
  have hpart : S1.card + N_a.card = c G U := by
    let _ := Fintype.ofFinite (Comp G U)
    rw [c, Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hdisj : Disjoint S1 N_a := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S1 ∪ N_a = Finset.univ := by
      ext C
      simp only [S1, N_a, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro
        (Classical.em (∃ u, ∃ hu : u ∉ U, mkComp G U u hu = C ∧ G.Adj a u)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let f : S1 ⊕ Unit → Comp G (U.erase a) := fun x =>
    match x with
    | Sum.inl ⟨C, _⟩ => mapComp G (Finset.erase_subset a U) C
    | Sum.inr () => mkComp G (U.erase a) a (Finset.notMem_erase a U)
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl C1 =>
        cases y with
        | inl C2 =>
            obtain ⟨C1, hC1⟩ := C1
            obtain ⟨C2, hC2⟩ := C2
            have hC1n : C1 ∉ N_a :=
              fun hm => (Finset.mem_filter.mp hC1).2 (Finset.mem_filter.mp hm).2
            obtain ⟨v1, hv1, rfl⟩ := exists_rep_comp G U C1
            obtain ⟨v2, hv2, rfl⟩ := exists_rep_comp G U C2
            dsimp only [f, mapComp_mk] at hxy
            let P : Fin n → Prop := fun z => ∃ hz : z ∉ U, mkComp G U z hz = mkComp G U v1 hv1
            have hP2 : P v2 := by
              refine reach_const_of_closed G (U.erase a) P ?_
                (fun h => hv1 (Finset.erase_subset a U h))
                (fun h => hv2 (Finset.erase_subset a U h)) hxy ⟨hv1, rfl⟩
              intro x' y' hx' hy' hadj' ⟨hx'U, hCx'⟩
              by_cases hy'U : y' ∈ U
              · have hy'a : y' = a := by
                  by_contra hne
                  exact hy' (Finset.mem_erase.mpr ⟨hne, hy'U⟩)
                subst hy'a
                exfalso
                exact hC1n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hx'U, hCx', hadj'.symm⟩)
              · refine ⟨hy'U, ?_⟩
                rw [← hCx']
                exact mkComp_adj _ _ hadj'.symm
            obtain ⟨_, heqC⟩ := hP2
            congr 1
            exact Subtype.ext heqC.symm
        | inr _ =>
            obtain ⟨C1, hC1⟩ := C1
            have hC1n : C1 ∉ N_a :=
              fun hm => (Finset.mem_filter.mp hC1).2 (Finset.mem_filter.mp hm).2
            obtain ⟨v1, hv1, rfl⟩ := exists_rep_comp G U C1
            dsimp only [f, mapComp_mk] at hxy
            let P : Fin n → Prop := fun z => ∃ hz : z ∉ U, mkComp G U z hz = mkComp G U v1 hv1
            have hPa : P a := by
              refine reach_const_of_closed G (U.erase a) P ?_
                (fun h => hv1 (Finset.erase_subset a U h)) (Finset.notMem_erase a U) hxy ⟨hv1, rfl⟩
              intro x' y' hx' hy' hadj' ⟨hx'U, hCx'⟩
              by_cases hy'U : y' ∈ U
              · have hy'a : y' = a := by
                  by_contra hne
                  exact hy' (Finset.mem_erase.mpr ⟨hne, hy'U⟩)
                subst hy'a
                exfalso
                exact hC1n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hx'U, hCx', hadj'.symm⟩)
              · refine ⟨hy'U, ?_⟩
                rw [← hCx']
                exact mkComp_adj _ _ hadj'.symm
            exact absurd (Finset.mem_insert_self a (insert b W)) hPa.choose
    | inr _ =>
        cases y with
        | inl C2 =>
            obtain ⟨C2, hC2⟩ := C2
            have hC2n : C2 ∉ N_a :=
              fun hm => (Finset.mem_filter.mp hC2).2 (Finset.mem_filter.mp hm).2
            obtain ⟨v2, hv2, rfl⟩ := exists_rep_comp G U C2
            dsimp only [f, mapComp_mk] at hxy
            let P : Fin n → Prop := fun z => ∃ hz : z ∉ U, mkComp G U z hz = mkComp G U v2 hv2
            have hPa : P a := by
              refine reach_const_of_closed G (U.erase a) P ?_
                (fun h => hv2 (Finset.erase_subset a U h)) (Finset.notMem_erase a U) hxy.symm ⟨hv2, rfl⟩
              intro x' y' hx' hy' hadj' ⟨hx'U, hCx'⟩
              by_cases hy'U : y' ∈ U
              · have hy'a : y' = a := by
                  by_contra hne
                  exact hy' (Finset.mem_erase.mpr ⟨hne, hy'U⟩)
                subst hy'a
                exfalso
                exact hC2n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hx'U, hCx', hadj'.symm⟩)
              · refine ⟨hy'U, ?_⟩
                rw [← hCx']
                exact mkComp_adj _ _ hadj'.symm
            exact absurd (Finset.mem_insert_self a (insert b W)) hPa.choose
        | inr _ => rfl
  have hle := natCard_le_of_inj f hinj
  rw [Nat.card_eq_fintype_card (α := S1 ⊕ Unit), Fintype.card_sum, Fintype.card_coe,
    Fintype.card_unique] at hle
  change S1.card + 1 ≤ c G (U.erase a) at hle
  rw [hUa_erase] at hle
  dsimp only [U, N_a] at hpart
  omega

lemma c_U_add_one_congr {n : ℕ} (G : SimpleGraph (Fin n)) {U1 U2 : Finset (Fin n)}
    (hU : U1 = U2) (v : Fin n) {K : ℕ}
    (h : c G U1 + 1 ≤ K + (Finset.univ.filter (fun C : Comp G U1 =>
      ∃ u, ∃ hu : u ∉ U1, mkComp G U1 u hu = C ∧ G.Adj v u)).card) :
    c G U2 + 1 ≤ K + (Finset.univ.filter (fun C : Comp G U2 =>
      ∃ u, ∃ hu : u ∉ U2, mkComp G U2 u hu = C ∧ G.Adj v u)).card := by
  subst hU
  exact h

lemma two_common_nbr_comps {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (a b : Fin n)
    (hab : a ≠ b) (haW : a ∉ W) (hbW : b ∉ W)
    (hviol : c G (insert a W) + c G (insert b W) < c G (insert a (insert b W)) + c G W) :
    2 ≤ (Finset.univ.filter (fun C : Comp G (insert a (insert b W)) =>
        ∃ u, ∃ hu : u ∉ insert a (insert b W), mkComp G (insert a (insert b W)) u hu = C ∧ G.Adj a u) ∩
      Finset.univ.filter (fun C : Comp G (insert a (insert b W)) =>
        ∃ u, ∃ hu : u ∉ insert a (insert b W), mkComp G (insert a (insert b W)) u hu = C ∧ G.Adj b u)).card := by
  let U := insert a (insert b W)
  let N_a := Finset.univ.filter (fun C : Comp G U => ∃ u, ∃ hu : u ∉ U, mkComp G U u hu = C ∧ G.Adj a u)
  let N_b := Finset.univ.filter (fun C : Comp G U => ∃ u, ∃ hu : u ∉ U, mkComp G U u hu = C ∧ G.Adj b u)
  have hba : b ≠ a := hab.symm
  have h1 : c G U + 1 ≤ c G (insert b W) + N_a.card := c_U_add_one_le G W a b hab haW
  have h2 : c G U + 1 ≤ c G (insert a W) + N_b.card := by
    have hswap : insert b (insert a W) = insert a (insert b W) := by
      ext z
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)
      · rintro (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)
    exact c_U_add_one_congr G hswap b (c_U_add_one_le G W b a hba hbW)
  by_contra hlt1
  have hle1 : (N_a ∩ N_b).card ≤ 1 := by
    dsimp only [N_a, N_b, U]
    omega
  let S0 := Finset.univ.filter (fun C : Comp G U => C ∉ N_a ∪ N_b)
  have hpart0 : S0.card + (N_a ∪ N_b).card = c G U := by
    let _ := Fintype.ofFinite (Comp G U)
    rw [c, Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hdisj : Disjoint S0 (N_a ∪ N_b) := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      exact (Finset.mem_filter.mp h1).2 h2
    have hunion : S0 ∪ (N_a ∪ N_b) = Finset.univ := by
      ext C
      simp only [S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Classical.em (C ∈ N_a ∨ C ∈ N_b)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have huni := Finset.card_union_add_card_inter N_a N_b
  have hW_bound : c G W + N_a.card + N_b.card ≤ c G U + 2 := by
    by_cases hne_inter : (N_a ∩ N_b).Nonempty
    · obtain ⟨C0, hC0⟩ := hne_inter
      have hC0a : C0 ∈ N_a := (Finset.mem_inter.mp hC0).1
      have hC0b : C0 ∈ N_b := (Finset.mem_inter.mp hC0).2
      obtain ⟨ua, huaU, hCua, hadj_a⟩ := (Finset.mem_filter.mp hC0a).2
      obtain ⟨ub, hubU, hCub, hadj_b⟩ := (Finset.mem_filter.mp hC0b).2
      have huaW : ua ∉ W := fun h => huaU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have hubW : ub ∉ W := fun h => hubU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have hab_comp : mkComp G W a haW = mkComp G W b hbW := by
        have h1' : mkComp G W a haW = mkComp G W ua huaW := mkComp_adj _ _ hadj_a
        have h2' : mkComp G W ua huaW = mkComp G W ub hubW :=
          comp_mono G (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)) huaU hubU
            (hCua.trans hCub.symm)
        have h3' : mkComp G W ub hubW = mkComp G W b hbW := mkComp_adj _ _ hadj_b.symm
        exact h1'.trans (h2'.trans h3')
      let f : Comp G W → S0 ⊕ Unit := fun K =>
        if hK : K = mkComp G W a haW then Sum.inr ()
        else
          let v := (exists_rep_comp G W K).choose
          let hvW : v ∉ W := (exists_rep_comp G W K).choose_spec.choose
          have hvK : mkComp G W v hvW = K := (exists_rep_comp G W K).choose_spec.choose_spec
          have hva : v ≠ a := fun h => hK (by rw [← hvK]; subst h; rfl)
          have hvb : v ≠ b := fun h => hK (by rw [← hvK, hab_comp]; subst h; rfl)
          have hvU : v ∉ U := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hva rfl
            · rcases Finset.mem_insert.mp h' with rfl | hw
              · exact hvb rfl
              · exact hvW hw
          have hC_nmem : mkComp G U v hvU ∉ N_a ∪ N_b := by
            intro hmem
            rcases Finset.mem_union.mp hmem with ha' | hb'
            · obtain ⟨u, huU, hCu, hadj_au⟩ := (Finset.mem_filter.mp ha').2
              have huW : u ∉ W := fun h => huU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
              have hvm : mkComp G W v hvW = mkComp G W u huW :=
                comp_mono G (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
                  hvU huU hCu.symm
              have hua : mkComp G W u huW = mkComp G W a haW := mkComp_adj _ _ hadj_au.symm
              exact hK (hvK.symm.trans (hvm.trans hua))
            · obtain ⟨u, huU, hCu, hadj_bu⟩ := (Finset.mem_filter.mp hb').2
              have huW : u ∉ W := fun h => huU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
              have hvm : mkComp G W v hvW = mkComp G W u huW :=
                comp_mono G (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
                  hvU huU hCu.symm
              have hub : mkComp G W u huW = mkComp G W b hbW := mkComp_adj _ _ hadj_bu.symm
              exact hK (hvK.symm.trans (hvm.trans (hub.trans hab_comp.symm)))
          Sum.inl ⟨mkComp G U v hvU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_nmem⟩⟩
      have hinj : Function.Injective f := by
        intro K1 K2 h12
        by_cases h1' : K1 = mkComp G W a haW <;> by_cases h2' : K2 = mkComp G W a haW
        · exact h1'.trans h2'.symm
        · simp [f, h1', h2'] at h12
        · simp [f, h1', h2'] at h12
        · simp only [f, h1', ↓reduceDIte, h2', Sum.inl.injEq, Subtype.mk.injEq] at h12
          have h1K := (exists_rep_comp G W K1).choose_spec.choose_spec
          have h2K := (exists_rep_comp G W K2).choose_spec.choose_spec
          rw [← h1K, ← h2K]
          exact comp_mono G (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
            _ _ h12
      have hle_W := natCard_le_of_inj f hinj
      rw [Nat.card_eq_fintype_card (α := S0 ⊕ Unit), Fintype.card_sum, Fintype.card_coe,
        Fintype.card_unique] at hle_W
      change c G W ≤ S0.card + 1 at hle_W
      have hinter_eq : (N_a ∩ N_b).card = 1 :=
        le_antisymm hle1 (Finset.card_pos.mpr ⟨C0, hC0⟩)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_inter
      rw [hne_inter, Finset.card_empty] at huni
      let f : Comp G W → S0 ⊕ Fin 2 := fun K =>
        if hKa : K = mkComp G W a haW then Sum.inr 0
        else if hKb : K = mkComp G W b hbW then Sum.inr 1
        else
          let v := (exists_rep_comp G W K).choose
          let hvW : v ∉ W := (exists_rep_comp G W K).choose_spec.choose
          have hvK : mkComp G W v hvW = K := (exists_rep_comp G W K).choose_spec.choose_spec
          have hva : v ≠ a := fun h => hKa (by rw [← hvK]; subst h; rfl)
          have hvb : v ≠ b := fun h => hKb (by rw [← hvK]; subst h; rfl)
          have hvU : v ∉ U := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hva rfl
            · rcases Finset.mem_insert.mp h' with rfl | hw
              · exact hvb rfl
              · exact hvW hw
          have hC_nmem : mkComp G U v hvU ∉ N_a ∪ N_b := by
            intro hmem
            rcases Finset.mem_union.mp hmem with ha' | hb'
            · obtain ⟨u, huU, hCu, hadj_au⟩ := (Finset.mem_filter.mp ha').2
              have huW : u ∉ W := fun h => huU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
              have hvm := comp_mono G (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
                hvU huU hCu.symm
              have hua : mkComp G W u huW = mkComp G W a haW := mkComp_adj _ _ hadj_au.symm
              exact hKa (hvK.symm.trans (hvm.trans hua))
            · obtain ⟨u, huU, hCu, hadj_bu⟩ := (Finset.mem_filter.mp hb').2
              have huW : u ∉ W := fun h => huU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
              have hvm := comp_mono G (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
                hvU huU hCu.symm
              have hub : mkComp G W u huW = mkComp G W b hbW := mkComp_adj _ _ hadj_bu.symm
              exact hKb (hvK.symm.trans (hvm.trans hub))
          Sum.inl ⟨mkComp G U v hvU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_nmem⟩⟩
      have hinj : Function.Injective f := by
        intro K1 K2 h12
        by_cases h1a : K1 = mkComp G W a haW <;> by_cases h2a : K2 = mkComp G W a haW
        · exact h1a.trans h2a.symm
        · simp only [f, h1a, h2a, ↓reduceDIte] at h12
          by_cases h2b : K2 = mkComp G W b hbW <;> simp [h2b] at h12
        · simp only [f, h1a, h2a, ↓reduceDIte] at h12
          by_cases h1b : K1 = mkComp G W b hbW <;> simp [h1b] at h12
        · by_cases h1b : K1 = mkComp G W b hbW <;> by_cases h2b : K2 = mkComp G W b hbW
          · exact h1b.trans h2b.symm
          · simp only [f, h1a, h2a, ↓reduceDIte] at h12
            simp [h1b, h2b] at h12
          · simp only [f, h1a, h2a, ↓reduceDIte] at h12
            simp [h1b, h2b] at h12
          · simp only [f, h1a, h2a, ↓reduceDIte] at h12
            simp only [h1b, h2b, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at h12
            have h1K := (exists_rep_comp G W K1).choose_spec.choose_spec
            have h2K := (exists_rep_comp G W K2).choose_spec.choose_spec
            rw [← h1K, ← h2K]
            exact comp_mono G (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
              _ _ h12
      have hle_W := natCard_le_of_inj f hinj
      rw [Nat.card_eq_fintype_card (α := S0 ⊕ Fin 2), Fintype.card_sum, Fintype.card_coe,
        Fintype.card_fin] at hle_W
      change c G W ≤ S0.card + 2 at hle_W
      omega
  dsimp only [U] at h1 h2 hpart0 hW_bound
  omega

lemma cross_side_submod_step {n : ℕ} (G : SimpleGraph (Fin n)) (_hn : 2 ≤ n)
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1)
    (col : G.Coloring (Fin 2)) (W : Finset (Fin n)) (a b : Fin n)
    (hcol_ab : col a ≠ col b) (haW : a ∉ W) (hbW : b ∉ W)
    (hmin : ∀ W' : Finset (Fin n), W'.card < W.card → ∀ a' b',
      col a' ≠ col b' → a' ∉ W' → b' ∉ W' →
      c G (insert a' (insert b' W')) + c G W' ≤ c G (insert a' W') + c G (insert b' W')) :
    c G (insert a (insert b W)) + c G W ≤ c G (insert a W) + c G (insert b W) := by
  have hconn : G.Connected := (connected_of_cutSet G hcut).2
  by_contra hviol
  push Not at hviol
  let U : Finset (Fin n) := insert a (insert b W)
  have hab : a ≠ b := fun h => hcol_ab (h ▸ rfl)
  have hUa_erase : U.erase a = insert b W := by
    ext z; simp only [U, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hza, rfl | h2⟩
      · exact absurd rfl hza
      · exact h2
    · intro h
      refine ⟨fun hza => ?_, Or.inr h⟩
      rcases hza ▸ h with rfl | hw
      · exact hab rfl
      · exact haW hw
  have hUb_erase : U.erase b = insert a W := by
    ext z; simp only [U, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hzb, rfl | rfl | hw⟩
      · exact Or.inl rfl
      · exact absurd rfl hzb
      · exact Or.inr hw
    · rintro (rfl | hw)
      · exact ⟨hab, Or.inl rfl⟩
      · exact ⟨fun hzb => hbW (hzb ▸ hw), Or.inr (Or.inr hw)⟩
  have ha_le : c G W ≤ c G (insert a W) := by
    by_cases hadj : ∃ u, u ∉ insert a W ∧ G.Adj a u
    · obtain ⟨u, hu, h⟩ := hadj
      have hle := c_erase_le_of_adj G (Finset.mem_insert_self a W) hu h
      rwa [Finset.erase_insert haW] at hle
    · push Not at hadj
      have h1 := c_erase_eq_add_one_of_no_adj G (Finset.mem_insert_self a W) hadj
      rw [Finset.erase_insert haW] at h1
      have h2 := c_erase_eq_add_one_of_no_adj G (Finset.mem_insert_self a (insert b W)) (fun u hu h =>
        hadj u (fun h' => hu (Finset.mem_insert.mpr (by
          rcases Finset.mem_insert.mp h' with rfl | hw
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_insert_of_mem hw)))) h)
      change c G (U.erase a) = c G U + 1 at h2
      rw [hUa_erase] at h2
      dsimp only [U] at h2
      omega
  have hb_le : c G W ≤ c G (insert b W) := by
    by_cases hadj : ∃ u, u ∉ insert b W ∧ G.Adj b u
    · obtain ⟨u, hu, h⟩ := hadj
      have hle := c_erase_le_of_adj G (Finset.mem_insert_self b W) hu h
      rwa [Finset.erase_insert hbW] at hle
    · push Not at hadj
      have h1 := c_erase_eq_add_one_of_no_adj G (Finset.mem_insert_self b W) hadj
      rw [Finset.erase_insert hbW] at h1
      have h2 := c_erase_eq_add_one_of_no_adj G
        (Finset.mem_insert_of_mem (Finset.mem_insert_self b W) : b ∈ U) (fun u hu h =>
        hadj u (fun h' => hu (Finset.mem_insert.mpr (by
          rcases Finset.mem_insert.mp h' with hub | hw
          · rw [hub]; exact Or.inr (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_insert_of_mem hw)))) h)
      rw [hUb_erase] at h2
      omega
  have hU_cut : IsCutSet G U := by
    intro i hiU
    rcases Finset.mem_insert.mp hiU with rfl | hi2
    · rw [hUa_erase]; dsimp only [U]; omega
    · rcases Finset.mem_insert.mp hi2 with rfl | hiW
      · rw [hUb_erase]; dsimp only [U]; omega
      · have hlt_i : (W.erase i).card < W.card := Finset.card_erase_lt_of_mem hiW
        have hmin_i := hmin (W.erase i) hlt_i a b hcol_ab
          (fun h => haW (Finset.erase_subset i W h)) (fun h => hbW (Finset.erase_subset i W h))
        by_cases hia : col i = col a
        · exact cross_side_erase_mem G col W a b i hiW haW hbW hcol_ab hia hmin_i hviol
        · have hib : col i = col b :=
            Or.resolve_left (fin2_eq_or_eq_of_ne hcol_ab (col i)) hia
          have hmin_swap := hmin (W.erase i) hlt_i b a hcol_ab.symm
            (fun h => hbW (Finset.erase_subset i W h)) (fun h => haW (Finset.erase_subset i W h))
          have hswap2 : insert b (insert a W) = insert a (insert b W) := by
            ext z; simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | rfl | hw)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hw)
            · rintro (rfl | rfl | hw)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hw)
          have hviol' : c G (insert b W) + c G (insert a W) <
              c G (insert b (insert a W)) + c G W := by
            rw [hswap2, add_comm (c G (insert b W))]
            exact hviol
          have hres := cross_side_erase_mem G col W b a i hiW hbW haW hcol_ab.symm hib
            hmin_swap hviol'
          rwa [hswap2] at hres
  let UA : Finset (Fin n) := U.filter (fun v => col v = col a)
  let UB : Finset (Fin n) := U.filter (fun v => col v = col b)
  have hUA_cut : IsCutSet G UA := conjecture1_side G hcut col U hU_cut (col a)
  have hUB_cut : IsCutSet G UB := conjecture1_side G hcut col U hU_cut (col b)
  have ha_UA : a ∈ UA := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
  have hb_UB : b ∈ UB :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
  have hUA_sub : UA ⊆ U := Finset.filter_subset _ _
  have hUB_sub : UB ⊆ U := Finset.filter_subset _ _
  have hU_part : ∀ v ∈ U, v ∈ UA ∨ v ∈ UB := by
    intro v hv
    rcases fin2_eq_or_eq_of_ne hcol_ab (col v) with hva | hvb
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv, hva⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv, hvb⟩)
  have hU_disj : Disjoint UA UB := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hcol_ab ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hU_card : U.card = UA.card + UB.card := by
    have heq : U = UA ∪ UB := by
      ext v
      simp only [Finset.mem_union]
      exact ⟨fun hv => hU_part v hv, fun h => by rcases h with h1 | h2; exact hUA_sub h1; exact hUB_sub h2⟩
    rw [heq, Finset.card_union_of_disjoint hU_disj]
  have hcU_eq : c G U + 1 = c G UA + c G UB := by
    rw [hcut U hU_cut, hcut UA hUA_cut, hcut UB hUB_cut, hU_card]
    omega
  have hb_nUA : b ∉ UA := fun h => hcol_ab (Finset.mem_filter.mp h).2.symm
  have ha_nUB : a ∉ UB := fun h => hcol_ab (Finset.mem_filter.mp h).2
  have h_all_UB : ∀ b' (hb' : b' ∈ UB),
      mkComp G UA b' (fun h => hcol_ab ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hb').2)) =
      mkComp G UA b hb_nUA :=
    all_side_in_same_comp G col W a b hcol_ab haW hbW hmin hviol
  have h_all_UA : ∀ a' (ha' : a' ∈ UA),
      mkComp G UB a' (fun h => hcol_ab.symm ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp ha').2)) =
      mkComp G UB a ha_nUB := by
    intro a' ha'
    have hswap : insert b (insert a W) = insert a (insert b W) := by
      ext z; simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)
      · rintro (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)
    have hviol' : c G (insert b W) + c G (insert a W) < c G (insert b (insert a W)) + c G W := by
      rw [hswap, add_comm (c G (insert b W))]; exact hviol
    have ha'' : a' ∈ (insert b (insert a W)).filter (fun v => col v = col a) := by
      dsimp only [UA, U] at ha'; rw [hswap]; exact ha'
    have hUB_eq : (insert b (insert a W)).filter (fun v => col v = col b) = UB := by
      dsimp only [UB, U]; rw [hswap]
    have hres := all_side_in_same_comp G col W b a hcol_ab.symm hbW haW hmin hviol' a' ha''
    exact mkComp_congr G hUB_eq _ _ _ _ hres
  have htwo_com := two_common_nbr_comps G W a b hab haW hbW hviol
  let N_a := Finset.univ.filter (fun C : Comp G U => ∃ u, ∃ hu : u ∉ U, mkComp G U u hu = C ∧ G.Adj a u)
  let N_b := Finset.univ.filter (fun C : Comp G U => ∃ u, ∃ hu : u ∉ U, mkComp G U u hu = C ∧ G.Adj b u)
  let adjSA : Comp G U → Prop := fun C =>
    ∃ a' ∈ UA, ∃ v, ∃ hv : v ∉ U, mkComp G U v hv = C ∧ G.Adj a' v
  let adjSB : Comp G U → Prop := fun C =>
    ∃ b' ∈ UB, ∃ v, ∃ hv : v ∉ U, mkComp G U v hv = C ∧ G.Adj b' v
  let SA_comp := Finset.univ.filter (fun C : Comp G U => ¬ adjSB C)
  let SB_comp := Finset.univ.filter (fun C : Comp G U => ¬ adjSA C)
  let SAB_comp := Finset.univ.filter (fun C : Comp G U => adjSA C ∧ adjSB C)
  have h_cov : ∀ C : Comp G U, adjSA C ∨ adjSB C := by
    intro C
    obtain ⟨v0, hv0U, rfl⟩ := exists_rep_comp G U C
    by_contra hneither
    push Not at hneither
    let Q : Fin n → Prop := fun z => ∃ hz : z ∉ U, mkComp G U z hz = mkComp G U v0 hv0U
    have hQa : Q a := by
      refine reach_const_of_closed G ∅ Q ?_ (Finset.notMem_empty v0) (Finset.notMem_empty a)
        (mkComp_empty_eq_of_connected G hconn v0 a) ⟨hv0U, rfl⟩
      intro x y _ _ hxy ⟨hxU, hCx⟩
      by_cases hyU : y ∈ U
      · rcases hU_part y hyU with hyA | hyB
        · exact absurd ⟨y, hyA, x, hxU, hCx, hxy.symm⟩ hneither.1
        · exact absurd ⟨y, hyB, x, hxU, hCx, hxy.symm⟩ hneither.2
      · refine ⟨hyU, ?_⟩
        rw [← hCx]
        exact mkComp_adj _ _ hxy.symm
    exact hQa.choose (Finset.mem_insert_self a _)
  have hcUA_bound : c G UA ≤ SA_comp.card + 1 := by
    let f : Comp G UA → SA_comp ⊕ Unit := fun K =>
      if hK : K = mkComp G UA b hb_nUA then Sum.inr ()
      else
        let v := (exists_rep_comp G UA K).choose
        let hvUA : v ∉ UA := (exists_rep_comp G UA K).choose_spec.choose
        have hvK : mkComp G UA v hvUA = K := (exists_rep_comp G UA K).choose_spec.choose_spec
        have hvUB : v ∉ UB := fun h => hK (by
          rw [← hvK]
          exact h_all_UB v h)
        have hvU : v ∉ U := fun h => by
          rcases hU_part v h with hA | hB
          · exact hvUA hA
          · exact hvUB hB
        have hnSB : ¬ adjSB (mkComp G U v hvU) := by
          rintro ⟨b', hb', w, hwU, hCw, hadj_bw⟩
          have hwUA : w ∉ UA := fun h => hwU (hUA_sub h)
          have hbw : mkComp G UA b' (fun h => hcol_ab ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hb').2)) =
              mkComp G UA w hwUA := mkComp_adj _ _ hadj_bw
          have hwv : mkComp G UA w hwUA = mkComp G UA v hvUA :=
            comp_mono G hUA_sub hwU hvU hCw
          have hb'_eq := h_all_UB b' hb'
          exact hK (hvK.symm.trans (hwv.symm.trans (hbw.symm.trans hb'_eq)))
        Sum.inl ⟨mkComp G U v hvU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnSB⟩⟩
    have hinj : Function.Injective f := by
      intro K1 K2 h12
      by_cases h1 : K1 = mkComp G UA b hb_nUA <;> by_cases h2 : K2 = mkComp G UA b hb_nUA
      · exact h1.trans h2.symm
      · simp [f, h1, h2] at h12
      · simp [f, h1, h2] at h12
      · simp only [f, h1, ↓reduceDIte, h2, Sum.inl.injEq, Subtype.mk.injEq] at h12
        have e1 := (exists_rep_comp G UA K1).choose_spec.choose_spec
        have e2 := (exists_rep_comp G UA K2).choose_spec.choose_spec
        rw [← e1, ← e2]
        exact comp_mono G hUA_sub _ _ h12
    have hle := natCard_le_of_inj f hinj
    rw [Nat.card_eq_fintype_card (α := SA_comp ⊕ Unit), Fintype.card_sum, Fintype.card_coe,
      Fintype.card_unique] at hle
    exact hle
  have hcUB_bound : c G UB ≤ SB_comp.card + 1 := by
    let f : Comp G UB → SB_comp ⊕ Unit := fun K =>
      if hK : K = mkComp G UB a ha_nUB then Sum.inr ()
      else
        let v := (exists_rep_comp G UB K).choose
        let hvUB : v ∉ UB := (exists_rep_comp G UB K).choose_spec.choose
        have hvK : mkComp G UB v hvUB = K := (exists_rep_comp G UB K).choose_spec.choose_spec
        have hvUA : v ∉ UA := fun h => hK (by
          rw [← hvK]
          exact h_all_UA v h)
        have hvU : v ∉ U := fun h => by
          rcases hU_part v h with hA | hB
          · exact hvUA hA
          · exact hvUB hB
        have hnSA : ¬ adjSA (mkComp G U v hvU) := by
          rintro ⟨a', ha', w, hwU, hCw, hadj_aw⟩
          have hwUB : w ∉ UB := fun h => hwU (hUB_sub h)
          have haw : mkComp G UB a' (fun h => hcol_ab.symm ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp ha').2)) =
              mkComp G UB w hwUB := mkComp_adj _ _ hadj_aw
          have hwv : mkComp G UB w hwUB = mkComp G UB v hvUB :=
            comp_mono G hUB_sub hwU hvU hCw
          have ha'_eq := h_all_UA a' ha'
          exact hK (hvK.symm.trans (hwv.symm.trans (haw.symm.trans ha'_eq)))
        Sum.inl ⟨mkComp G U v hvU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnSA⟩⟩
    have hinj : Function.Injective f := by
      intro K1 K2 h12
      by_cases h1 : K1 = mkComp G UB a ha_nUB <;> by_cases h2 : K2 = mkComp G UB a ha_nUB
      · exact h1.trans h2.symm
      · simp [f, h1, h2] at h12
      · simp [f, h1, h2] at h12
      · simp only [f, h1, ↓reduceDIte, h2, Sum.inl.injEq, Subtype.mk.injEq] at h12
        have e1 := (exists_rep_comp G UB K1).choose_spec.choose_spec
        have e2 := (exists_rep_comp G UB K2).choose_spec.choose_spec
        rw [← e1, ← e2]
        exact comp_mono G hUB_sub _ _ h12
    have hle := natCard_le_of_inj f hinj
    rw [Nat.card_eq_fintype_card (α := SB_comp ⊕ Unit), Fintype.card_sum, Fintype.card_coe,
      Fintype.card_unique] at hle
    exact hle
  have hNAB_sub : N_a ∩ N_b ⊆ SAB_comp := by
    intro C hC
    have hCa := (Finset.mem_inter.mp hC).1
    have hCb := (Finset.mem_inter.mp hC).2
    obtain ⟨ua, hua, hCua, hadja⟩ := (Finset.mem_filter.mp hCa).2
    obtain ⟨ub, hub, hCub, hadjb⟩ := (Finset.mem_filter.mp hCb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨a, ha_UA, ua, hua, hCua, hadja⟩, ⟨b, hb_UB, ub, hub, hCub, hadjb⟩⟩
  have hSAB_two : 2 ≤ SAB_comp.card := le_trans htwo_com (Finset.card_le_card hNAB_sub)
  have hd1 : Disjoint SA_comp SB_comp := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    rcases h_cov C with hA | hB
    · exact (Finset.mem_filter.mp h2).2 hA
    · exact (Finset.mem_filter.mp h1).2 hB
  have hd2 : Disjoint (SA_comp ∪ SB_comp) SAB_comp := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    have hA := (Finset.mem_filter.mp h2).2.1
    have hB := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h1' | h1'
    · exact (Finset.mem_filter.mp h1').2 hB
    · exact (Finset.mem_filter.mp h1').2 hA
  have hsum_comp : SA_comp.card + SB_comp.card + SAB_comp.card ≤ c G U := by
    let _ := Fintype.ofFinite (Comp G U)
    rw [c, Nat.card_eq_fintype_card, ← Finset.card_univ (α := Comp G U)]
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

lemma cross_side_submod {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1)
    (col : G.Coloring (Fin 2)) :
    ∀ W : Finset (Fin n), ∀ a b : Fin n, col a ≠ col b → a ∉ W → b ∉ W →
      c G (insert a (insert b W)) + c G W ≤ c G (insert a W) + c G (insert b W) := by
  have hall : ∀ k : ℕ, ∀ W : Finset (Fin n), W.card = k → ∀ a b : Fin n,
      col a ≠ col b → a ∉ W → b ∉ W →
      c G (insert a (insert b W)) + c G W ≤ c G (insert a W) + c G (insert b W) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro W hk a b hcol ha hb
        refine cross_side_submod_step G hn hcut col W a b hcol ha hb ?_
        intro W' hW'lt a' b' hcol' ha' hb'
        exact ih W'.card (hk ▸ hW'lt) W' rfl a' b' hcol' ha' hb'
  intro W a b hcol ha hb
  exact hall W.card W rfl a b hcol ha hb

lemma cross_side_submod_one_side {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1)
    (col : G.Coloring (Fin 2)) :
    ∀ k : ℕ, ∀ DA : Finset (Fin n), DA.card = k → ∀ W : Finset (Fin n), ∀ b : Fin n,
      Disjoint W DA → b ∉ W → b ∉ DA → (∀ a ∈ DA, col a ≠ col b) →
      c G (insert b (W ∪ DA)) + c G W ≤ c G (W ∪ DA) + c G (insert b W) := by
  intro k
  induction k with
  | zero =>
      intro DA hk W b _ _ _ _
      have he : DA = ∅ := Finset.card_eq_zero.mp hk
      subst he
      simp [add_comm]
  | succ k ih =>
      intro DA hk W b hdisj hbW hbDA hcol
      have hne : DA.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haDA⟩ := hne
      let DA' := DA.erase a
      have hcard' : DA'.card = k := by
        rw [Finset.card_erase_of_mem haDA, hk]
        omega
      have hdisj' : Disjoint W DA' := hdisj.mono_right (Finset.erase_subset a DA)
      have hbDA' : b ∉ DA' := fun h => hbDA (Finset.erase_subset a DA h)
      have hcol' : ∀ x ∈ DA', col x ≠ col b := fun x hx => hcol x (Finset.erase_subset a DA hx)
      have hIH := ih DA' hcard' W b hdisj' hbW hbDA' hcol'
      have haW : a ∉ W := Finset.disjoint_right.mp hdisj haDA
      have haDA' : a ∉ DA' := Finset.notMem_erase a DA
      have haWDA' : a ∉ W ∪ DA' := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact haW h1
        · exact haDA' h2
      have hbWDA' : b ∉ W ∪ DA' := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hbW h1
        · exact hbDA' h2
      have hstep := cross_side_submod G hn hcut col (W ∪ DA') a b (hcol a haDA) haWDA' hbWDA'
      have hun1 : insert a (W ∪ DA') = W ∪ DA := by
        ext z
        simp only [DA', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | hzW | ⟨_, hzDA⟩)
          · exact Or.inr haDA
          · exact Or.inl hzW
          · exact Or.inr hzDA
        · rintro (hzW | hzDA)
          · exact Or.inr (Or.inl hzW)
          · by_cases hza : z = a
            · exact Or.inl hza
            · exact Or.inr (Or.inr ⟨hza, hzDA⟩)
      have hun2 : insert a (insert b (W ∪ DA')) = insert b (W ∪ DA) := by
        ext z
        simp only [Finset.mem_insert, ← hun1]
        tauto
      rw [hun1, hun2] at hstep
      omega

lemma cross_side_submod_finsets {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hcut : ∀ S : Finset (Fin n), IsCutSet G S → c G S = S.card + 1)
    (col : G.Coloring (Fin 2)) :
    ∀ k : ℕ, ∀ DB : Finset (Fin n), DB.card = k → ∀ W DA : Finset (Fin n),
      Disjoint W DA → Disjoint W DB → Disjoint DA DB →
      (∀ a ∈ DA, col a = 0) → (∀ b ∈ DB, col b = 1) →
      c G (W ∪ DA ∪ DB) + c G W ≤ c G (W ∪ DA) + c G (W ∪ DB) := by
  intro k
  induction k with
  | zero =>
      intro DB hk W DA _ _ _ _ _
      have he : DB = ∅ := Finset.card_eq_zero.mp hk
      subst he
      simp [add_comm]
  | succ k ih =>
      intro DB hk W DA hWDA hWDB hDADB hcolA hcolB
      have hne : DB.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hbDB⟩ := hne
      let DB' := DB.erase b
      have hcard' : DB'.card = k := by
        rw [Finset.card_erase_of_mem hbDB, hk]
        omega
      have hWDB' : Disjoint W DB' := hWDB.mono_right (Finset.erase_subset b DB)
      have hDADB' : Disjoint DA DB' := hDADB.mono_right (Finset.erase_subset b DB)
      have hcolB' : ∀ y ∈ DB', col y = 1 := fun y hy => hcolB y (Finset.erase_subset b DB hy)
      have hIH := ih DB' hcard' W DA hWDA hWDB' hDADB' hcolA hcolB'
      have hbW : b ∉ W := Finset.disjoint_right.mp hWDB hbDB
      have hbDA : b ∉ DA := Finset.disjoint_right.mp hDADB hbDB
      have hbDB' : b ∉ DB' := Finset.notMem_erase b DB
      have hbWDB' : b ∉ W ∪ DB' := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hbW h1
        · exact hbDB' h2
      have hdisj_WDB'_DA : Disjoint (W ∪ DB') DA := Finset.disjoint_union_left.mpr ⟨hWDA, hDADB'.symm⟩
      have hcol_ab : ∀ a ∈ DA, col a ≠ col b := fun a ha => by
        rw [hcolA a ha, hcolB b hbDB]
        decide
      have hstep := cross_side_submod_one_side G hn hcut col DA.card DA rfl (W ∪ DB') b
        hdisj_WDB'_DA hbWDB' hbDA hcol_ab
      have hun1 : (W ∪ DB') ∪ DA = W ∪ DA ∪ DB' := by
        ext z; simp only [Finset.mem_union]; tauto
      have hun2 : insert b (W ∪ DB') = W ∪ DB := by
        ext z
        simp only [DB', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | hzW | ⟨_, hzDB⟩)
          · exact Or.inr hbDB
          · exact Or.inl hzW
          · exact Or.inr hzDB
        · rintro (hzW | hzDB)
          · exact Or.inr (Or.inl hzW)
          · by_cases hzb : z = b
            · exact Or.inl hzb
            · exact Or.inr (Or.inr ⟨hzb, hzDB⟩)
      have hun3 : insert b ((W ∪ DB') ∪ DA) = W ∪ DA ∪ DB := by
        rw [hun1]
        ext z
        simp only [DB', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | (hzW | hzDA) | ⟨_, hzDB⟩)
          · exact Or.inr hbDB
          · exact Or.inl (Or.inl hzW)
          · exact Or.inl (Or.inr hzDA)
          · exact Or.inr hzDB
        · rintro ((hzW | hzDA) | hzDB)
          · exact Or.inr (Or.inl (Or.inl hzW))
          · exact Or.inr (Or.inl (Or.inr hzDA))
          · by_cases hzb : z = b
            · exact Or.inl hzb
            · exact Or.inr (Or.inr ⟨hzb, hzDB⟩)
      rw [hun3, hun2, hun1] at hstep
      omega

end CrossSideSubmodularity

end MO260319Proof

theorem OMA.solution : type_of% @OMA.S_mo_260319.main := by
  intro n G hcol hcut S T hS hT
  open MO260319Proof in
  open OMA.S_mo_260319 in
  by_cases hn : n ≤ 1
  · have hsub_empty : ∀ R : Finset (Fin n), IsCutSet G R → R = ∅ := by
      intro R hR
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have he_sub : R.erase i = ∅ := by
        ext z
        simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        intro hzi _
        exact hzi (Fin.ext (by have := z.isLt; have := i.isLt; omega))
      have h1 : c G ∅ = 1 := c_empty_eq_one G hcut
      have hlt := hR i hi
      rw [he_sub, h1] at hlt
      have hcardR : c G R = R.card + 1 := hcut R hR
      have hR_univ : ∀ v : Fin n, v ∈ R := fun v => by
        have hv : v = i := Fin.ext (by have := v.isLt; have := i.isLt; omega)
        exact hv ▸ hi
      have hcomp_empty : IsEmpty (Comp G R) := by
        refine ⟨fun K => ?_⟩
        obtain ⟨v, hv, _⟩ := exists_rep_comp G R K
        exact hv (hR_univ v)
      have h0 : c G R = 0 := Nat.card_eq_zero.mpr (Or.inl hcomp_empty)
      omega
    rw [hsub_empty S hS, hsub_empty T hT, Finset.inter_self]
    exact isCutSet_empty G
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨col⟩ := hcol
    let SA := S.filter (fun v => col v = 0)
    let SB := S.filter (fun v => col v = 1)
    let TA := T.filter (fun v => col v = 0)
    let TB := T.filter (fun v => col v = 1)
    have hSA_cut : IsCutSet G SA := conjecture1_side G hcut col S hS 0
    have hSB_cut : IsCutSet G SB := conjecture1_side G hcut col S hS 1
    have hTA_cut : IsCutSet G TA := conjecture1_side G hcut col T hT 0
    have hTB_cut : IsCutSet G TB := conjecture1_side G hcut col T hT 1
    have hnoA : ∀ x ∈ SA \ TA, ∀ y ∈ TA \ SA, ¬ G.Adj x y := fun x hx y hy hadj =>
      col.valid hadj (((Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2).trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.symm)
    have hnoB : ∀ x ∈ SB \ TB, ∀ y ∈ TB \ SB, ¬ G.Adj x y := fun x hx y hy hadj =>
      col.valid hadj (((Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2).trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.symm)
    have hsupA := c_union_add_c_inter_ge G SA TA hnoA
    have hsupB := c_union_add_c_inter_ge G SB TB hnoB
    let X := SA ∩ TA
    let Y := SB ∩ TB
    have hcX : c G X = X.card + 1 := by
      have h1 := hcut SA hSA_cut
      have h2 := hcut TA hTA_cut
      have hle1 := card_le_of_forall_cutSet G hcut (SA ∪ TA)
      have hle2 := card_le_of_forall_cutSet G hcut X
      have huni := Finset.card_union_add_card_inter SA TA
      dsimp only [X] at hle2 ⊢
      omega
    have hcY : c G Y = Y.card + 1 := by
      have h1 := hcut SB hSB_cut
      have h2 := hcut TB hTB_cut
      have hle1 := card_le_of_forall_cutSet G hcut (SB ∪ TB)
      have hle2 := card_le_of_forall_cutSet G hcut Y
      have huni := Finset.card_union_add_card_inter SB TB
      dsimp only [Y] at hle2 ⊢
      omega
    have hS_part : S = SA ∪ SB := by
      ext v
      simp only [SA, SB, Finset.mem_union, Finset.mem_filter]
      have h01 := fin2_eq_zero_or_one (col v)
      constructor
      · intro hv; rcases h01 with h | h; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hDisj_SASB : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h0 := (Finset.mem_filter.mp hvA).2
      have h1 := (Finset.mem_filter.mp hvB).2
      rw [h0] at h1
      omega
    have hX_sub_SA : X ⊆ SA := Finset.inter_subset_left
    have hY_sub_SB : Y ⊆ SB := Finset.inter_subset_left
    have hstep1 := cross_side_submod_finsets G hn2 hcut col SB.card SB rfl X (SA \ X)
      (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
      (hDisj_SASB.mono_left hX_sub_SA)
      (hDisj_SASB.mono_left Finset.sdiff_subset)
      (fun a ha => (Finset.mem_filter.mp (Finset.sdiff_subset ha)).2)
      (fun b hb => (Finset.mem_filter.mp hb).2)
    have hX_un : X ∪ (SA \ X) = SA := Finset.union_sdiff_of_subset hX_sub_SA
    have hX_un_all : X ∪ (SA \ X) ∪ SB = S := by rw [hX_un, ← hS_part]
    rw [hX_un] at hstep1
    rw [← hS_part] at hstep1
    have hcXSB : c G (X ∪ SB) = (X ∪ SB).card + 1 := by
      have hS_eq := hcut S hS
      have hSA_eq := hcut SA hSA_cut
      have hle := card_le_of_forall_cutSet G hcut (X ∪ SB)
      have hc1 : S.card = SA.card + SB.card := by
        rw [hS_part, Finset.card_union_of_disjoint hDisj_SASB]
      have hc2 : (X ∪ SB).card = X.card + SB.card :=
        Finset.card_union_of_disjoint (hDisj_SASB.mono_left hX_sub_SA)
      omega
    have hstep2 := cross_side_submod_finsets G hn2 hcut col (SB \ Y).card (SB \ Y) rfl Y X
      (hDisj_SASB.symm.mono hY_sub_SB hX_sub_SA)
      (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
      (hDisj_SASB.mono hX_sub_SA Finset.sdiff_subset)
      (fun a ha => (Finset.mem_filter.mp (hX_sub_SA ha)).2)
      (fun b hb => (Finset.mem_filter.mp (Finset.sdiff_subset hb)).2)
    have hY_un : Y ∪ (SB \ Y) = SB := Finset.union_sdiff_of_subset hY_sub_SB
    have hY_un_all : Y ∪ X ∪ (SB \ Y) = X ∪ SB := by
      ext z
      simp only [Finset.mem_union]
      have : z ∈ Y ∨ z ∈ SB \ Y ↔ z ∈ SB := by
        rw [← Finset.mem_union, hY_un]
      tauto
    have hST_eq : X ∪ Y = S ∩ T := by
      ext z
      simp only [X, Y, SA, SB, TA, TB, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      have h01 := fin2_eq_zero_or_one (col z)
      tauto
    have hYX_eq : Y ∪ X = S ∩ T := by rw [Finset.union_comm, hST_eq]
    rw [hY_un, hY_un_all, hYX_eq] at hstep2
    have hXY_disj : Disjoint X Y := hDisj_SASB.mono hX_sub_SA hY_sub_SB
    have hXY_card : (S ∩ T).card = X.card + Y.card := by
      rw [← hST_eq, Finset.card_union_of_disjoint hXY_disj]
    have hcXSB_card : (X ∪ SB).card = X.card + SB.card :=
      Finset.card_union_of_disjoint (hDisj_SASB.mono_left hX_sub_SA)
    have hSB_eq := hcut SB hSB_cut
    have hST_le := card_le_of_forall_cutSet G hcut (S ∩ T)
    have hST_eq_card : c G (S ∩ T) = (S ∩ T).card + 1 := by omega
    exact (isCutSet_iff_eq G hcut (S ∩ T)).mpr hST_eq_card
