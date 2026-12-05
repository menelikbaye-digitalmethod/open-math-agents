import OMAStatements.S_mo_37923

/-!
Triangle-free graphs of maximum degree <= 6 are 5-colourable.
Adapted from Gael Meloux Apache-2.0 formalization
(https://github.com/gaelmeloux/five-colouring-triangle-free) for Lean 4.33.1 + Mathlib.
-/

namespace ReedResearch
variable {V : Type*} [Fintype V] [DecidableEq V]
def NoTriangle (G : SimpleGraph V) : Prop :=
  ∀ a b c : V,
    G.Adj a b → G.Adj b c → ¬ G.Adj a c
noncomputable def neighborsIn
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    Finset V := by
  classical
  exact S.filter (fun w => G.Adj v w)
noncomputable def deg
    (G : SimpleGraph V) (v : V) : ℕ :=
  (neighborsIn G Finset.univ v).card
def ColorableOn
    (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) : Prop :=
  ∃ c : V → Fin k,
    ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y → c x ≠ c y
end ReedResearch
namespace ReedR000
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def nbr (S : Finset V) (v : V) : Finset V := S.filter (fun w => G.Adj v w)
def dg (S : Finset V) (v : V) : ℕ := (nbr G S v).card
def Bip (S : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y
def sdeg (S : Finset V) : ℕ := ∑ v ∈ S, dg G S v
def cost (A B : Finset V) : ℕ := sdeg G A + sdeg G B
def Feas (A B : Finset V) : Prop := Disjoint A B ∧ Bip G A ∧ Bip G B
def Opt (A B : Finset V) : Prop :=
  Feas G A B ∧ ∀ A' B', Feas G A' B' →
    A'.card + B'.card ≤ A.card + B.card ∧
      (A'.card + B'.card = A.card + B.card → cost G A B ≤ cost G A' B')
variable {G}
lemma noloop (v : V) : ¬ G.Adj v v := fun a => G.ne_of_adj a rfl
lemma mem_nbr {S : Finset V} {v w : V} : w ∈ nbr G S v ↔ w ∈ S ∧ G.Adj v w := by
  simp [nbr]
lemma nbr_subset (S : Finset V) (v : V) : nbr G S v ⊆ S := filter_subset _ _
lemma nbr_mono {S T : Finset V} (h : S ⊆ T) (v : V) : nbr G S v ⊆ nbr G T v := by
  intro w hw
  rw [mem_nbr] at hw ⊢
  exact ⟨h hw.1, hw.2⟩
lemma nbr_insert_self (S : Finset V) (v : V) : nbr G (insert v S) v = nbr G S v := by
  ext w
  simp only [mem_nbr, mem_insert]
  constructor
  · rintro ⟨rfl | h, a⟩
    · exact absurd a (noloop _)
    · exact ⟨h, a⟩
  · rintro ⟨h, a⟩
    exact ⟨Or.inr h, a⟩
lemma nbr_erase_self (S : Finset V) (v : V) : nbr G (S.erase v) v = nbr G S v := by
  ext w
  simp only [mem_nbr, mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, a⟩
    exact ⟨h, a⟩
  · rintro ⟨h, a⟩
    exact ⟨⟨fun e => noloop _ (e ▸ a), h⟩, a⟩
lemma dg_insert_self (S : Finset V) (v : V) : dg G (insert v S) v = dg G S v := by
  simp [dg, nbr_insert_self]
lemma dg_erase_self (S : Finset V) (v : V) : dg G (S.erase v) v = dg G S v := by
  simp [dg, nbr_erase_self]
lemma dg_mono {S T : Finset V} (h : S ⊆ T) (v : V) : dg G S v ≤ dg G T v :=
  card_le_card (nbr_mono h v)
lemma bip_mono {S T : Finset V} (hS : Bip G S) (h : T ⊆ S) : Bip G T := by
  obtain ⟨c, hc⟩ := hS
  exact ⟨c, fun x hx y hy hxy => hc x (h hx) y (h hy) hxy⟩
lemma bip_insert {S : Finset V} {v : V} (hS : Bip G S) (hd : dg G S v ≤ 1) :
    Bip G (insert v S) := by
  classical
  by_cases hv : v ∈ S
  · simpa [Finset.insert_eq_of_mem hv] using hS
  obtain ⟨c, hc⟩ := hS
  have one : ∀ y ∈ nbr G S v, ∀ z ∈ nbr G S v, y = z := card_le_one.mp hd
  let b : Bool := if h : (nbr G S v).Nonempty then !(c h.choose) else false
  have key : ∀ y ∈ S, G.Adj v y → b ≠ c y := by
    intro y hy a
    have ny : y ∈ nbr G S v := mem_nbr.mpr ⟨hy, a⟩
    have ne : (nbr G S v).Nonempty := ⟨y, ny⟩
    have eq : ne.choose = y := one _ ne.choose_spec _ ny
    simp only [b, dite_cond_eq_true (eq_true ne), eq]
    cases c y <;> simp
  refine ⟨fun x => if x = v then b else c x, ?_⟩
  intro x hx y hy hxy
  have inS : ∀ z ∈ insert v S, z ≠ v → z ∈ S := fun z hz hne => (mem_insert.mp hz).resolve_left hne
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact absurd hxy (by rw [hxv, hyv]; exact noloop v)
  · simp only [if_pos hxv, if_neg hyv]
    exact key y (inS y hy hyv) (by rw [← hxv]; exact hxy)
  · simp only [if_neg hxv, if_pos hyv]
    exact (key x (inS x hx hxv) (by rw [← hyv]; exact hxy.symm)).symm
  · simp only [if_neg hxv, if_neg hyv]
    exact hc x (inS x hx hxv) y (inS y hy hyv) hxy
lemma nbr_insert_other {S : Finset V} {v x : V} :
    nbr G (insert v S) x = if G.Adj x v then insert v (nbr G S x) else nbr G S x := by
  unfold nbr
  rw [filter_insert]
lemma dg_insert_other {S : Finset V} {v x : V} (hv : v ∉ S) :
    dg G (insert v S) x = dg G S x + if G.Adj x v then 1 else 0 := by
  unfold dg
  rw [nbr_insert_other]
  split_ifs with a
  · rw [card_insert_of_notMem (fun m => hv (nbr_subset S x m))]
  · simp
lemma filter_adj_eq_nbr (S : Finset V) (v : V) :
    S.filter (fun x => G.Adj x v) = nbr G S v := by
  unfold nbr
  exact filter_congr (fun x _ => G.adj_comm x v)
lemma sdeg_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    sdeg G (insert v S) = sdeg G S + 2 * dg G S v := by
  unfold sdeg
  rw [sum_insert hv, dg_insert_self]
  have : ∑ x ∈ S, dg G (insert v S) x = ∑ x ∈ S, dg G S x + dg G S v := by
    rw [sum_congr rfl (fun x _ => dg_insert_other (G := G) (x := x) hv), sum_add_distrib, sum_boole,
      filter_adj_eq_nbr]
    rfl
  rw [this]
  ring
lemma sdeg_erase {S : Finset V} {w : V} (hw : w ∈ S) :
    sdeg G S = sdeg G (S.erase w) + 2 * dg G S w := by
  have h := sdeg_insert (G := G) (S := S.erase w) (v := w) (notMem_erase w S)
  rw [insert_erase hw, dg_erase_self] at h
  exact h
lemma swap_identity {S : Finset V} {h w : V} (hh : h ∉ S) (hw : w ∈ insert h S) :
    sdeg G ((insert h S).erase w) + 2 * dg G (insert h S) w = sdeg G S + 2 * dg G S h := by
  rw [← sdeg_erase hw, sdeg_insert hh]
lemma bip_empty : Bip G (∅ : Finset V) := ⟨fun _ => false, by simp⟩
lemma Feas.symm {A B : Finset V} (h : Feas G A B) : Feas G B A :=
  ⟨h.1.symm, h.2.2, h.2.1⟩
lemma Opt.symm {A B : Finset V} (h : Opt G A B) : Opt G B A := by
  refine ⟨h.1.symm, fun A' B' hf => ?_⟩
  have := h.2 B' A' hf.symm
  refine ⟨by omega, fun e => ?_⟩
  have := this.2 (by omega)
  unfold cost at this ⊢
  omega
theorem opt_exists : ∃ A B : Finset V, Opt G A B := by
  classical
  let F : Finset (Finset V × Finset V) := univ.filter (fun p => Feas G p.1 p.2)
  have hne : F.Nonempty := ⟨(∅, ∅), by
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨disjoint_empty_left _, bip_empty, bip_empty⟩⟩
  obtain ⟨p, hp, hmax⟩ := F.exists_max_image (fun p => p.1.card + p.2.card) hne
  let F2 := F.filter (fun q => q.1.card + q.2.card = p.1.card + p.2.card)
  have hne2 : F2.Nonempty := ⟨p, by simp [F2, hp]⟩
  obtain ⟨q, hq, hmin⟩ := F2.exists_min_image (fun q => cost G q.1 q.2) hne2
  have hqF : q ∈ F := (mem_filter.mp hq).1
  have hqc : q.1.card + q.2.card = p.1.card + p.2.card := (mem_filter.mp hq).2
  refine ⟨q.1, q.2, (mem_filter.mp hqF).2, fun A' B' hf => ?_⟩
  have hA'F : (A', B') ∈ F := by simp [F, hf]
  have le := hmax _ hA'F
  refine ⟨by simp only at le; omega, fun e => ?_⟩
  exact hmin _ (by simp only [F2, mem_filter]; exact ⟨hA'F, by simp only; omega⟩)
lemma opt_of_eq {A B A' B' : Finset V} (hO : Opt G A B) (hf : Feas G A' B')
    (hc : A'.card + B'.card = A.card + B.card) (hk : cost G A' B' = cost G A B) :
    Opt G A' B' := by
  refine ⟨hf, fun A'' B'' hf'' => ?_⟩
  have := hO.2 A'' B'' hf''
  exact ⟨by omega, fun e => by have := this.2 (by omega); omega⟩
lemma not_bip_insert_hole {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B) :
    ¬ Bip G (insert h A) := by
  intro hbip
  have hfeas : Feas G (insert h A) B :=
    ⟨disjoint_insert_left.mpr ⟨hB, hO.1.1⟩, hbip, hO.1.2.2⟩
  have := (hO.2 _ _ hfeas).1
  rw [card_insert_of_notMem hA] at this
  omega
lemma two_le_dg_of_hole {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B) :
    2 ≤ dg G A h := by
  by_contra hlt
  push_neg at hlt
  exact not_bip_insert_hole hO hA hB (bip_insert hO.1.2.1 (by omega))
def Reach (X : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => b ∈ X ∧ G.Adj a b)
theorem tight_component {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B)
    (h2 : dg G A h = 2) {w : V} (hw : Reach (G := G) (insert h A) h w) :
    w ∈ insert h A ∧ Opt G ((insert h A).erase w) B ∧ dg G (insert h A) w = 2 := by
  induction hw with
  | refl =>
    refine ⟨mem_insert_self _ _, ?_, ?_⟩
    · rw [erase_insert hA]; exact hO
    · rw [dg_insert_self]; exact h2
  | @tail b c _ step ih =>
    obtain ⟨hbX, hOb, hdb⟩ := ih
    obtain ⟨hcX, hbc⟩ := step
    have hcb : c ≠ b := fun e => noloop b (e ▸ hbc)
    have hdisj : Disjoint ((insert h A).erase c) B :=
      disjoint_of_subset_left (erase_subset _ _) (disjoint_insert_left.mpr ⟨hB, hO.1.1⟩)
    have hbip : Bip G ((insert h A).erase c) := by
      have e1 : (insert h A).erase c = insert b (((insert h A).erase b).erase c) := by
        ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hxc, hx⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · exact Or.inr ⟨hxc, hxb, hx⟩
        · rintro (rfl | ⟨hxc, _, hx⟩)
          · exact ⟨fun e => hcb e.symm, mem_insert.mp hbX⟩
          · exact ⟨hxc, hx⟩
      rw [e1]
      apply bip_insert (bip_mono hOb.1.2.1 (erase_subset _ _))
      have sub : nbr G (((insert h A).erase b).erase c) b ⊆ (nbr G (insert h A) b).erase c := by
        intro x hx
        rw [mem_nbr] at hx
        rw [mem_erase, mem_nbr]
        exact ⟨(mem_erase.mp hx.1).1, (mem_erase.mp (mem_erase.mp hx.1).2).2, hx.2⟩
      have hc_in : c ∈ nbr G (insert h A) b := mem_nbr.mpr ⟨hcX, hbc⟩
      have := card_le_card sub
      rw [card_erase_of_mem hc_in] at this
      unfold dg at hdb ⊢
      omega
    have hfeas : Feas G ((insert h A).erase c) B := ⟨hdisj, hbip, hO.1.2.2⟩
    have hcard : ((insert h A).erase c).card = A.card := by
      rw [card_erase_of_mem hcX, card_insert_of_notMem hA]
      simp
    have hle := (hO.2 _ _ hfeas).2 (by rw [hcard])
    have swap := swap_identity (G := G) hA hcX
    unfold cost at hle
    have hge : 2 ≤ dg G (insert h A) c := by
      by_contra hlt
      push_neg at hlt
      apply not_bip_insert_hole hO hA hB
      rw [← insert_erase hcX]
      apply bip_insert hbip
      rw [dg_erase_self]
      omega
    refine ⟨hcX, opt_of_eq hO hfeas (by rw [hcard]) (by unfold cost; omega), by omega⟩
lemma reach_mem {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ X) : v ∈ X := by
  induction hr with
  | refl => exact hu
  | tail _ st _ => exact st.1
lemma reach_symm {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ X) :
    Reach (G := G) X v u := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hub st ih =>
    have hb : b ∈ X := reach_mem hub hu
    exact Relation.ReflTransGen.head ⟨hb, st.2.symm⟩ ih
lemma reach_trans {X : Finset V} {u v w : V} (h1 : Reach (G := G) X u v) (h2 : Reach (G := G) X v w) :
    Reach (G := G) X u w := Relation.ReflTransGen.trans h1 h2
lemma reach_mono {X Y : Finset V} (hXY : X ⊆ Y) {u v : V} (hr : Reach (G := G) X u v) :
    Reach (G := G) Y u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ st ih => exact Relation.ReflTransGen.tail ih ⟨hXY st.1, st.2⟩
lemma reach_stays {X D : Finset V} (hclosed : ∀ x ∈ D, ∀ y ∈ X, G.Adj x y → y ∈ D)
    {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ D) : v ∈ D := by
  induction hr with
  | refl => exact hu
  | tail _ st ih => exact hclosed _ ih _ st.1 st.2
open Classical in
lemma reach_filter {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) :
    Reach (G := G) (X.filter (fun z => Reach (G := G) X u z)) u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hub st ih =>
    exact Relation.ReflTransGen.tail ih ⟨mem_filter.mpr ⟨st.1, Relation.ReflTransGen.tail hub st⟩, st.2⟩
def IsComp (S P : Finset V) : Prop :=
  P.Nonempty ∧ P ⊆ S ∧ (∀ x ∈ P, ∀ y ∈ S, G.Adj x y → y ∈ P) ∧
    ∀ x ∈ P, ∀ y ∈ P, Reach (G := G) P x y
lemma IsComp.eq_of_mem {S P Q : Finset V} (hP : IsComp (G := G) S P) (hQ : IsComp (G := G) S Q)
    {x : V} (hxP : x ∈ P) (hxQ : x ∈ Q) : P = Q := by
  have sub : ∀ {P Q : Finset V}, IsComp (G := G) S P → IsComp (G := G) S Q → x ∈ P → x ∈ Q → P ⊆ Q := by
    intro P Q hP hQ hxP hxQ y hy
    have r := reach_mono hP.2.1 (hP.2.2.2 x hxP y hy)
    exact reach_stays hQ.2.2.1 r hxQ
  exact Subset.antisymm (sub hP hQ hxP hxQ) (sub hQ hP hxQ hxP)
lemma sdeg_even (S : Finset V) : 2 ∣ sdeg G S := by
  induction S using Finset.induction_on with
  | empty => simp [sdeg]
  | @insert v S hv ih =>
    rw [sdeg_insert hv]
    exact dvd_add ih (dvd_mul_right 2 _)
theorem two_regular_erase_connected {C : Finset V} (hreg : ∀ x ∈ C, dg G C x = 2)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Reach (G := G) C x y) {w : V} (hw : w ∈ C) :
    ∀ x ∈ C.erase w, ∀ y ∈ C.erase w, Reach (G := G) (C.erase w) x y := by
  classical
  have key : ∀ x ∈ C.erase w, nbr G C w ⊆ (C.erase w).filter (fun z => Reach (G := G) (C.erase w) x z) := by
    intro x hx
    set D := (C.erase w).filter (fun z => Reach (G := G) (C.erase w) x z) with hD
    have hDsub : D ⊆ C.erase w := filter_subset _ _
    have hxD : x ∈ D := mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
    have hnb : ∀ y ∈ D, ∀ z ∈ C, G.Adj y z → z ≠ w → z ∈ D := by
      intro y hy z hz a hzw
      have hyr := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzw, hz⟩, Relation.ReflTransGen.tail hyr ⟨mem_erase.mpr ⟨hzw, hz⟩, a⟩⟩
    have hdy : ∀ y ∈ D, dg G C y = dg G D y + if G.Adj y w then 1 else 0 := by
      intro y hy
      have e : nbr G C y = if G.Adj y w then insert w (nbr G D y) else nbr G D y := by
        ext z
        split_ifs with a
        · rw [mem_insert, mem_nbr, mem_nbr]
          constructor
          · rintro ⟨hz, b⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · exact Or.inr ⟨hnb y hy z hz b hzw, b⟩
          · rintro (rfl | ⟨hz, b⟩)
            · exact ⟨hw, a⟩
            · exact ⟨(mem_erase.mp (hDsub hz)).2, b⟩
        · rw [mem_nbr, mem_nbr]
          constructor
          · rintro ⟨hz, b⟩
            have hzw : z ≠ w := fun e => a (e ▸ b)
            exact ⟨hnb y hy z hz b hzw, b⟩
          · rintro ⟨hz, b⟩
            exact ⟨(mem_erase.mp (hDsub hz)).2, b⟩
      unfold dg
      rw [e]
      split_ifs with a
      · rw [card_insert_of_notMem (fun m => (mem_erase.mp (hDsub (nbr_subset D y m))).1 rfl)]
      · simp
    have hsum : 2 * D.card = sdeg G D + dg G D w := by
      have h1 : ∑ y ∈ D, dg G C y = 2 * D.card := by
        rw [sum_congr rfl (fun y hy => hreg y (mem_erase.mp (hDsub hy)).2)]
        simp [mul_comm]
      have h2 : ∑ y ∈ D, dg G C y = sdeg G D + dg G D w := by
        rw [sum_congr rfl hdy, sum_add_distrib, sum_boole, filter_adj_eq_nbr]
        rfl
      omega
    have heven : 2 ∣ dg G D w := by
      have := sdeg_even (G := G) D
      omega
    have hle : dg G D w ≤ 2 := (dg_mono (hDsub.trans (erase_subset _ _)) w).trans (hreg w hw).le
    have hne0 : dg G D w ≠ 0 := by
      intro h0
      have hclosed : ∀ y ∈ D, ∀ z ∈ C, G.Adj y z → z ∈ D := by
        intro y hy z hz a
        by_cases hzw : z = w
        · subst hzw
          have : y ∈ nbr G D z := mem_nbr.mpr ⟨hy, a.symm⟩
          unfold dg at h0
          rw [card_eq_zero] at h0
          rw [h0] at this
          exact absurd this (notMem_empty _)
        · exact hnb y hy z hz a hzw
      have := reach_stays hclosed (hconn x (mem_erase.mp hx).2 w hw) hxD
      exact (mem_erase.mp (hDsub this)).1 rfl
    have h2 : dg G D w = 2 := by omega
    have hsub : nbr G D w ⊆ nbr G C w := nbr_mono (hDsub.trans (erase_subset _ _)) w
    have heq : nbr G D w = nbr G C w :=
      eq_of_subset_of_card_le hsub (by unfold dg at h2; rw [h2, ← hreg w hw]; rfl)
    rw [← heq]
    exact nbr_subset D w
  intro x hx y hy
  have hn : (nbr G C w).Nonempty := by
    rw [← card_pos]
    have := hreg w hw
    unfold dg at this
    omega
  obtain ⟨n, hn⟩ := hn
  have rx := (mem_filter.mp (key x hx hn)).2
  have ry := (mem_filter.mp (key y hy hn)).2
  exact reach_trans rx (reach_symm ry hy)
open Classical in
noncomputable def Cyc (A : Finset V) (h : V) : Finset V :=
  (insert h A).filter (fun w => Reach (G := G) (insert h A) h w)
lemma mem_Cyc {A : Finset V} {h w : V} :
    w ∈ Cyc (G := G) A h ↔ w ∈ insert h A ∧ Reach (G := G) (insert h A) h w := by
  classical
  unfold Cyc
  rw [mem_filter]
lemma self_mem_Cyc (A : Finset V) (h : V) : h ∈ Cyc (G := G) A h :=
  mem_Cyc.mpr ⟨mem_insert_self _ _, Relation.ReflTransGen.refl⟩
lemma Cyc_subset (A : Finset V) (h : V) : Cyc (G := G) A h ⊆ insert h A :=
  fun _ hw => (mem_Cyc.mp hw).1
lemma Cyc_closed {A : Finset V} {h w y : V} (hw : w ∈ Cyc (G := G) A h) (hy : y ∈ insert h A)
    (a : G.Adj w y) : y ∈ Cyc (G := G) A h :=
  mem_Cyc.mpr ⟨hy, Relation.ReflTransGen.tail (mem_Cyc.mp hw).2 ⟨hy, a⟩⟩
lemma nbr_Cyc {A : Finset V} {h w : V} (hw : w ∈ Cyc (G := G) A h) :
    nbr G (Cyc (G := G) A h) w = nbr G (insert h A) w := by
  apply Subset.antisymm (nbr_mono (Cyc_subset A h) w)
  intro y hy
  rw [mem_nbr] at hy ⊢
  exact ⟨Cyc_closed hw hy.1 hy.2, hy.2⟩
lemma Cyc_conn (A : Finset V) (h : V) :
    ∀ x ∈ Cyc (G := G) A h, ∀ y ∈ Cyc (G := G) A h, Reach (G := G) (Cyc (G := G) A h) x y := by
  classical
  have fromh : ∀ y ∈ Cyc (G := G) A h, Reach (G := G) (Cyc (G := G) A h) h y := by
    intro y hy
    have := reach_filter (mem_Cyc.mp hy).2
    unfold Cyc
    convert this using 2
  intro x hx y hy
  exact reach_trans (reach_symm (fromh x hx) (self_mem_Cyc A h)) (fromh y hy)
section tight
variable {A B : Finset V} {h : V}
structure Tight (A B : Finset V) (h : V) : Prop where
  opt : Opt G A B
  notA : h ∉ A
  notB : h ∉ B
  two : dg G A h = 2
lemma Tight.reg (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    dg G (Cyc (G := G) A h) w = 2 := by
  unfold dg
  rw [nbr_Cyc hw]
  exact (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.2
lemma Tight.opt_erase (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    Opt G ((insert h A).erase w) B :=
  (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.1
lemma Tight.comp_erase (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    IsComp (G := G) ((insert h A).erase w) ((Cyc (G := G) A h).erase w) := by
  refine ⟨?_, erase_subset_erase _ (Cyc_subset A h), ?_, ?_⟩
  · have := t.reg hw
    unfold dg at this
    obtain ⟨y, hy⟩ : (nbr G (Cyc (G := G) A h) w).Nonempty := by rw [← card_pos]; omega
    rw [mem_nbr] at hy
    exact ⟨y, mem_erase.mpr ⟨fun e => noloop w (e ▸ hy.2), hy.1⟩⟩
  · intro x hx y hy a
    rw [mem_erase] at hx hy ⊢
    exact ⟨hy.1, Cyc_closed hx.2 hy.2 a⟩
  · exact two_regular_erase_connected (fun x hx => t.reg hx) (Cyc_conn A h) hw
lemma Tight.reverse (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    Tight (G := G) ((insert h A).erase w) B w ∧
      insert w ((insert h A).erase w) = insert h A ∧
      Cyc (G := G) ((insert h A).erase w) w = Cyc (G := G) A h := by
  have hwX := Cyc_subset A h hw
  have hX : insert w ((insert h A).erase w) = insert h A := insert_erase hwX
  have hwB : w ∉ B := fun m =>
    (disjoint_left.mp (disjoint_insert_left.mpr ⟨t.notB, t.opt.1.1⟩)) hwX m
  refine ⟨⟨t.opt_erase hw, notMem_erase w _, hwB, ?_⟩, hX, ?_⟩
  · rw [dg_erase_self]
    exact (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.2
  · ext z
    rw [mem_Cyc, mem_Cyc, hX]
    have hwh : Reach (G := G) (insert h A) h w := (mem_Cyc.mp hw).2
    constructor
    · rintro ⟨hz, r⟩
      exact ⟨hz, reach_trans hwh r⟩
    · rintro ⟨hz, r⟩
      exact ⟨hz, reach_trans (reach_symm hwh (mem_insert_self _ _)) r⟩
end tight
def RotA (A B A' : Finset V) : Prop :=
  ∃ h, Tight (G := G) A B h ∧ ∃ w ∈ Cyc (G := G) A h, w ≠ h ∧ A' = (insert h A).erase w
lemma RotA.reverse {A B A' : Finset V} (r : RotA (G := G) A B A') : RotA (G := G) A' B A := by
  obtain ⟨h, t, w, hw, hwh, rfl⟩ := r
  obtain ⟨t', hX, hC⟩ := t.reverse hw
  refine ⟨w, t', h, ?_, fun e => hwh e.symm, ?_⟩
  · rw [hC]; exact self_mem_Cyc A h
  · rw [hX, erase_insert t.notA]
def Closes (X : Finset V) (h : V) : Prop :=
  h ∉ X ∧ ∀ x ∈ insert h X, dg G (insert h X) x = 2
lemma Tight.closes {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    Closes (G := G) ((Cyc (G := G) A h).erase h) h := by
  refine ⟨notMem_erase _ _, ?_⟩
  rw [insert_erase (self_mem_Cyc A h)]
  exact fun x hx => t.reg hx
lemma Tight.comp_hole {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    IsComp (G := G) A ((Cyc (G := G) A h).erase h) := by
  have := t.comp_erase (self_mem_Cyc A h)
  rwa [erase_insert t.notA] at this
lemma IsComp.untouched {A B X : Finset V} {h w : V} (t : Tight (G := G) A B h)
    (hw : w ∈ Cyc (G := G) A h) (hwh : w ≠ h) (hX : IsComp (G := G) A X)
    (hdisj : Disjoint X ((Cyc (G := G) A h).erase h)) :
    IsComp (G := G) ((insert h A).erase w) X := by
  have hwX : w ∉ X := fun m => disjoint_left.mp hdisj m (mem_erase.mpr ⟨hwh, hw⟩)
  refine ⟨hX.1, fun x hx => mem_erase.mpr ⟨fun e => hwX (e ▸ hx), mem_insert_of_mem (hX.2.1 hx)⟩,
    ?_, hX.2.2.2⟩
  intro x hx y hy a
  rcases mem_insert.mp (mem_erase.mp hy).2 with rfl | hyA
  ·
    have hxC : x ∈ Cyc (G := G) A y :=
      Cyc_closed (self_mem_Cyc A y) (mem_insert_of_mem (hX.2.1 hx)) a.symm
    have hxy : x ≠ y := fun e => t.notA (by rw [← e]; exact hX.2.1 hx)
    exact absurd (mem_erase.mpr ⟨hxy, hxC⟩) (disjoint_left.mp hdisj hx)
  · exact hX.2.2.1 x hx y hyA a
section orbit
variable (s0 : Finset V × Finset V)
def Hole (t : Finset V × Finset V) (v : V) : Prop := v ∉ t.1 ∧ v ∉ t.2
variable {s0}
end orbit
theorem colorable_of_stable_residual {A B : Finset V} (hf : Feas G A B)
    (hU : ∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → ¬ G.Adj x y) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨hd, ⟨cA, hA⟩, ⟨cB, hB⟩⟩ := hf
  refine ⟨fun v => if v ∈ A then (if cA v then 0 else 1)
    else if v ∈ B then (if cB v then 2 else 3) else 4, ?_⟩
  intro x _ y _ a
  by_cases xA : x ∈ A <;> by_cases yA : y ∈ A
  · have := hA x xA y yA a
    simp only [if_pos xA, if_pos yA]
    cases hx : cA x <;> cases hy : cA y <;> simp_all
  · have yB' : True := trivial
    simp only [if_pos xA, if_neg yA]
    split_ifs <;> simp
  · simp only [if_neg xA, if_pos yA]
    split_ifs <;> simp
  · simp only [if_neg xA, if_neg yA]
    by_cases xB : x ∈ B <;> by_cases yB : y ∈ B
    · have := hB x xB y yB a
      simp only [if_pos xB, if_pos yB]
      cases hx : cB x <;> cases hy : cB y <;> simp_all
    · simp only [if_pos xB, if_neg yB]; split_ifs <;> simp
    · simp only [if_neg xB, if_pos yB]; split_ifs <;> simp
    · exact absurd a (hU x y xA xB yA yB)
end ReedR000
namespace ReedR000
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
open Classical in
noncomputable def compOf (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => Reach (G := G) S v w)
lemma mem_compOf {S : Finset V} {v w : V} :
    w ∈ compOf (G := G) S v ↔ w ∈ S ∧ Reach (G := G) S v w := by
  classical
  unfold compOf
  rw [mem_filter]
lemma self_mem_compOf {S : Finset V} {v : V} (hv : v ∈ S) : v ∈ compOf (G := G) S v :=
  mem_compOf.mpr ⟨hv, Relation.ReflTransGen.refl⟩
lemma compOf_isComp {S : Finset V} {v : V} (hv : v ∈ S) :
    IsComp (G := G) S (compOf (G := G) S v) := by
  classical
  refine ⟨⟨v, self_mem_compOf hv⟩, fun w hw => (mem_compOf.mp hw).1, ?_, ?_⟩
  · intro x hx y hy a
    exact mem_compOf.mpr ⟨hy, Relation.ReflTransGen.tail (mem_compOf.mp hx).2 ⟨hy, a⟩⟩
  · have fromv : ∀ y ∈ compOf (G := G) S v, Reach (G := G) (compOf (G := G) S v) v y := by
      intro y hy
      have := reach_filter (mem_compOf.mp hy).2
      unfold compOf
      convert this using 2
    intro x hx y hy
    exact reach_trans (reach_symm (fromv x hx) (self_mem_compOf hv)) (fromv y hy)
end ReedR000
namespace ReedR000
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma hole_swap {t : Finset V × Finset V} {v : V} : Hole t.swap v ↔ Hole t v := by
  simp [Hole, and_comm]
open Classical in
noncomputable def holes (t : Finset V × Finset V) : Finset V := univ.filter (fun v => Hole t v)
lemma mem_holes {t : Finset V × Finset V} {v : V} : v ∈ holes t ↔ Hole t v := by
  classical
  unfold holes
  simp
lemma holes_swap (t : Finset V × Finset V) : holes t.swap = holes t := by
  ext v
  rw [mem_holes, mem_holes, hole_swap]
lemma dg_union {S T : Finset V} (hST : Disjoint S T) (v : V) :
    dg G (S ∪ T) v = dg G S v + dg G T v := by
  unfold dg nbr
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hST)]
lemma dg_univ_split {t : Finset V × Finset V} (hd : Disjoint t.1 t.2) (v : V) :
    dg G univ v = dg G t.1 v + dg G t.2 v + dg G (holes t) v := by
  have hU : (univ : Finset V) = (t.1 ∪ t.2) ∪ holes t := by
    ext x
    simp only [mem_univ, mem_union, mem_holes, Hole, true_iff]
    tauto
  have hd2 : Disjoint (t.1 ∪ t.2) (holes t) := by
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_union.mp hx with m | m
    · exact (mem_holes.mp hx').1 m
    · exact (mem_holes.mp hx').2 m
  rw [hU, dg_union hd2, dg_union hd]
end ReedR000
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable abbrev puncture (G : SimpleGraph V) (A : Finset V) (h : V) := (Cyc (G := G) A h).erase h
lemma closureDegree {P : Finset V} {z : V} (c : Closes (G := G) P z) :
    dg G P z = 2 := by
  simpa only [dg_insert_self] using c.2 z (mem_insert_self _ _)
lemma sameContacts {P : Finset V} {h z : V} (ch : Closes (G := G) P h)
    (cz : Closes (G := G) P z) {v : V} (hv : v ∈ P) : G.Adj v h ↔ G.Adj v z := by
  have a := ch.2 v (mem_insert_of_mem hv)
  have b := cz.2 v (mem_insert_of_mem hv)
  rw [dg_insert_other ch.1] at a
  rw [dg_insert_other cz.1] at b
  by_cases p : G.Adj v h <;> by_cases q : G.Adj v z <;> simp_all
lemma competitorLocation {A B : Finset V} {h z : V}
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z) (ne : h ≠ z) :
    z ∉ A ∧ z ∉ Cyc (G := G) A h ∧ ∃ p ∈ puncture G A h, G.Adj h p ∧ G.Adj z p := by
  have two : dg G (puncture G A h) h = 2 := closureDegree t.closes
  obtain ⟨p, hp⟩ : (nbr G (puncture G A h) h).Nonempty := by
    rw [← card_pos]; exact lt_of_lt_of_eq (by decide : 0 < 2) two.symm
  obtain ⟨hpP, eh⟩ := mem_nbr.mp hp
  have ez := ((sameContacts t.closes c hpP).mp eh.symm).symm
  have outside : z ∉ Cyc (G := G) A h := fun hz => c.1 (mem_erase.mpr ⟨ne.symm, hz⟩)
  exact ⟨fun hz => outside (Cyc_closed (mem_erase.mp hpP).2 (mem_insert_of_mem hz) ez.symm),
    outside, p, hpP, eh, ez⟩
lemma bipInsertOfComponents {S : Finset V} {z : V}
    (localBip : ∀ D, IsComp (G := G) S D → Bip G (insert z D)) :
    Bip G (insert z S) := by
  classical
  let b (D : Finset V) : V → Bool :=
    if hc : IsComp (G := G) S D then (localBip D hc).choose else fun _ => false
  have proper {D : Finset V} (hc : IsComp (G := G) S D) :
      ∀ x ∈ insert z D, ∀ y ∈ insert z D, G.Adj x y → b D x ≠ b D y := by
    simpa only [b, dif_pos hc] using (localBip D hc).choose_spec
  let K := compOf (G := G) S
  let paint (x : V) := decide (b (K x) x ≠ b (K x) z)
  have atZ : paint z = false := by simp [paint]
  have seesZ {x : V} (hx : x ∈ S) (e : G.Adj x z) : paint x = true := by
    have neq := proper (compOf_isComp hx) x (mem_insert_of_mem (self_mem_compOf hx))
      z (mem_insert_self _ _) e
    simpa [paint, K] using neq
  refine ⟨paint, ?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hxS
  · have hyS := (mem_insert.mp hy).resolve_left e.ne.symm
    rw [atZ, seesZ hyS e.symm]; decide
  rcases mem_insert.mp hy with rfl | hy
  · rw [seesZ hxS e, atZ]; decide
  have cx : IsComp (G := G) S (K x) := compOf_isComp hxS
  have cy : IsComp (G := G) S (K y) := compOf_isComp hy
  have yx : y ∈ K x := cx.2.2.1 x (self_mem_compOf hxS) y hy e
  have same := IsComp.eq_of_mem cx cy yx (self_mem_compOf hy)
  have neq := proper cx x (mem_insert_of_mem (self_mem_compOf hxS)) y (mem_insert_of_mem yx) e
  dsimp only [paint]
  rw [← same]
  cases a : b (K x) x <;> cases d : b (K x) y <;> cases f : b (K x) z <;> simp_all
lemma bipInsertOfSparseContacts {S : Finset V} {z : V} (bs : Bip G S)
    (sparse : ∀ D, IsComp (G := G) S D → dg G D z ≤ 1) : Bip G (insert z S) :=
  bipInsertOfComponents fun D hc => bip_insert (bip_mono bs hc.2.1) (sparse D hc)
omit [Fintype V] [DecidableRel G.Adj] in
private lemma bipInsertCopy {D : Finset V} {h z : V} (bd : Bip G D) (hh : h ∈ D)
    (hz : z ∉ D) (copy : ∀ y ∈ D, G.Adj z y → G.Adj h y) : Bip G (insert z D) := by
  obtain ⟨b, hb⟩ := bd
  refine ⟨fun x => if x = z then b h else b x, ?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hxS
  · have ny := e.ne.symm
    have hyD := (mem_insert.mp hy).resolve_left ny
    simpa [ny] using hb h hh y hyD (copy y hyD e)
  have nx : x ≠ z := fun eq => hz (eq ▸ hxS)
  rcases mem_insert.mp hy with rfl | hy
  · simpa [nx] using (hb h hh x hxS (copy x hxS e.symm)).symm
  · have ny : y ≠ z := fun eq => hz (eq ▸ hy)
    simpa [nx, ny] using hb x hxS y hy e
theorem insertBoth {A B : Finset V} {h z w : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (hw : w ∈ puncture G A h) (outside : Bip G (insert z (A \ puncture G A h))) :
    Bip G (insert z ((insert h A).erase w)) := by
  let C := Cyc (G := G) A h
  let S := (insert h A).erase w
  let X := C.erase w
  have wC := (mem_erase.mp hw).2
  have wh := (mem_erase.mp hw).1
  have hc : IsComp (G := G) S X := t.comp_erase wC
  have ⟨_, zC, p, _, eh, ez⟩ := competitorLocation t c ne
  have noEdge : ¬ G.Adj z h := tri z p h ez eh.symm
  apply bipInsertOfComponents
  intro D hd
  by_cases eq : D = X
  · subst D
    apply bipInsertCopy (bip_mono (t.opt_erase wC).1.2.1 hc.2.1)
      (mem_erase.mpr ⟨wh.symm, self_mem_Cyc _ _⟩) (fun m => zC (mem_of_mem_erase m))
    intro y hy e
    have yh : y ≠ h := fun eq => noEdge (eq ▸ e)
    have hyP : y ∈ puncture G A h := mem_erase.mpr ⟨yh, mem_of_mem_erase hy⟩
    exact ((sameContacts t.closes c hyP).mpr e.symm).symm
  · apply bip_mono outside
    apply insert_subset_insert
    intro y hy
    have sy := mem_erase.mp (hd.2.1 hy)
    have yC : y ∉ C := fun m => eq (IsComp.eq_of_mem hd hc hy (mem_erase.mpr ⟨sy.1, m⟩))
    have yh : y ≠ h := fun eq => yC (eq ▸ self_mem_Cyc _ _)
    exact mem_sdiff.mpr ⟨(mem_insert.mp sy.2).resolve_left yh, fun m => yC (mem_of_mem_erase m)⟩
theorem blockedOutside {A B : Finset V} {h z : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z)
    (ne : h ≠ z) (zb : z ∉ B) : ¬ Bip G (insert z (A \ puncture G A h)) := by
  intro ext
  obtain ⟨w, hw⟩ := t.comp_hole.1
  have za := (competitorLocation t c ne).1
  have missing : z ∉ (insert h A).erase w := fun m =>
    ((mem_insert.mp (mem_of_mem_erase m)).elim ne.symm za)
  exact not_bip_insert_hole (t.opt_erase (mem_erase.mp hw).2) missing zb
    (insertBoth tri t c ne hw ext)
theorem blockedOpposite {A B : Finset V} {h z w : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z)
    (ne : h ≠ z) (ext : Bip G (insert z (A \ puncture G A h))) (hw : w ∈ puncture G A h) :
    z ∈ B ∧ ¬ Bip G (insert w (B.erase z)) := by
  classical
  have zb : z ∈ B := by by_contra m; exact blockedOutside tri t c ne m ext
  refine ⟨zb, ?_⟩
  intro other
  let A' := (insert h A).erase w
  have opt := t.opt_erase (mem_erase.mp hw).2
  have wa := t.comp_hole.2.1 hw
  have wb : w ∉ B := disjoint_left.mp t.opt.1.1 wa
  have za : z ∉ A' := fun m => disjoint_left.mp opt.1.1 m zb
  have wz : w ≠ z := fun eq => wb (eq ▸ zb)
  have dis : Disjoint (insert z A') (insert w (B.erase z)) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [Ne.symm wz], notMem_erase _ _, opt.1.1.mono_right (erase_subset _ _)⟩
  have feasible : Feas G (insert z A') (insert w (B.erase z)) :=
    ⟨dis, insertBoth tri t c ne hw ext, other⟩
  have count := (t.opt.2 _ _ feasible).1
  have fresh : w ∉ B.erase z := fun m => wb (mem_of_mem_erase m)
  rw [card_insert_of_notMem za, card_insert_of_notMem fresh] at count
  have c1 := card_erase_add_one (show w ∈ insert h A from mem_insert_of_mem wa)
  have c2 := card_insert_of_notMem t.notA
  have c3 := card_erase_add_one zb
  dsimp only [A'] at count
  omega
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
def AtMostOneEdge (G : SimpleGraph V) (C D : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ D, ∀ x' ∈ C, ∀ y' ∈ D,
    G.Adj x y → G.Adj x' y' → x = x' ∧ y = y'
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma AtMostOneEdge.symm {C D : Finset V} (hs : AtMostOneEdge G C D) : AtMostOneEdge G D C := by
  intro y hy x hx y' hy' x' hx' e e'
  exact (hs x hx y hy x' hx' y' hy' e.symm e'.symm).symm
structure CycleFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (F : Finset (Finset V)) : Prop where
  omission : ∀ K ∈ F, ∃ z ∈ K, z ∉ A ∧
    Closes (G := G) (K.erase z) z ∧ IsComp (G := G) A (K.erase z)
  disjoint : ∀ K ∈ F, ∀ L ∈ F, K ≠ L → Disjoint K L
  sparse : ∀ K ∈ F, ∀ L ∈ F, K ≠ L → AtMostOneEdge G K L
  untouched : ∀ K ∈ F, ∀ x ∈ K, ∀ y ∈ A, (∀ L ∈ F, y ∉ L) → ¬ G.Adj x y
theorem CycleFamily.exteriorBip {A : Finset V} {F : Finset (Finset V)}
    (family : CycleFamily G A F) (ba : Bip G A)
    {K : Finset V} (hK : K ∈ F) {z : V} (hz : z ∈ K) (za : z ∉ A) :
    Bip G (insert z (A \ K.erase z)) := by
  classical
  apply bipInsertOfSparseContacts (bip_mono ba sdiff_subset)
  intro D hd
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xd, ex⟩ := mem_nbr.mp hx
  obtain ⟨yd, ey⟩ := mem_nbr.mp hy
  have xa := mem_sdiff.mp (hd.2.1 xd)
  obtain ⟨L, hL, xl⟩ : ∃ L ∈ F, x ∈ L := by
    by_contra! miss
    exact family.untouched K hK z hz x xa.1 miss ex
  obtain ⟨m, _, ma, _, comp⟩ := family.omission L hL
  have nx : x ≠ m := fun eq => ma (eq ▸ xa.1)
  have da : D ⊆ A := fun _ hv => (mem_sdiff.mp (hd.2.1 hv)).1
  have inL : y ∈ L.erase m := reach_stays comp.2.2.1
    (reach_mono da (hd.2.2.2 x xd y yd)) (mem_erase.mpr ⟨nx, xl⟩)
  have kl : K ≠ L := by
    rintro rfl
    exact xa.2 (mem_erase.mpr ⟨fun eq => za (eq ▸ xa.1), xl⟩)
  exact (family.sparse K hK L hL kl z hz x xl z hz y (mem_of_mem_erase inL) ex ey).2
theorem switchForcesOpposite {A B K : Finset V} {F : Finset (Finset V)} {h z : V}
    (tri : ReedResearch.NoTriangle G) (family : CycleFamily G A F) (hK : K ∈ F)
    (hz : z ∈ K) (za : z ∉ A) (cz : Closes (G := G) (K.erase z) z)
    (t : Tight (G := G) A B h) (eq : puncture G A h = K.erase z) (ne : h ≠ z) :
    z ∈ B ∧ ∀ w ∈ puncture G A h, ¬ Bip G (insert w (B.erase z)) := by
  have c : Closes (G := G) (puncture G A h) z := eq ▸ cz
  have ext : Bip G (insert z (A \ puncture G A h)) := eq ▸ family.exteriorBip t.opt.1.2.1 hK hz za
  obtain ⟨w, hw⟩ := t.comp_hole.1
  exact ⟨(blockedOpposite tri t c ne ext hw).1,
    fun _ hx => (blockedOpposite tri t c ne ext hx).2⟩
private lemma cycleEq {A K : Finset V} {h : V} (mem : h ∈ K)
    (eq : puncture G A h = K.erase h) : Cyc (G := G) A h = K := by
  calc Cyc (G := G) A h = insert h (puncture G A h) := (insert_erase (self_mem_Cyc A h)).symm
       _ = K := by rw [eq, insert_erase mem]
def CompareRecorded (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (h : V) (F : Finset (Finset V)) : Prop :=
  ∀ K ∈ F, ∀ z ∈ K, puncture G A h = K.erase z → z ∈ B →
    Bip G (insert z (A \ puncture G A h)) → h = z
omit [Fintype V] in
private lemma compareWhenDisjoint {A B : Finset V} {h : V} {F : Finset (Finset V)}
    (avoids : ∀ K ∈ F, Disjoint K B) : CompareRecorded G A B h F :=
  fun K hk _ hz _ zb _ => False.elim (disjoint_left.mp (avoids K hk) hz zb)
private lemma existingSupport {A B : Finset V} {F : Finset (Finset V)} {h : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (family : CycleFamily G A F) (guard : CompareRecorded G A B h F)
    {K : Finset V} (hK : K ∈ F) {x : V} (xC : x ∈ Cyc (G := G) A h) (xK : x ∈ K) :
    Cyc (G := G) A h = K := by
  classical
  obtain ⟨z, zK, za, cz, comp⟩ := family.omission K hK
  have together : ∃ y ∈ puncture G A h, y ∈ K.erase z := by
    by_cases xh : x = h
    · subst x
      have zh : z = h := by
        by_contra ne
        exact t.notA (comp.2.1 (mem_erase.mpr ⟨Ne.symm ne, xK⟩))
      subst z
      have deg := closureDegree cz
      obtain ⟨y, hy⟩ : (nbr G (K.erase h) h).Nonempty := by
        rw [← card_pos]; change 0 < dg G _ h; omega
      obtain ⟨yk, e⟩ := mem_nbr.mp hy
      exact ⟨y, mem_erase.mpr ⟨(mem_erase.mp yk).1,
        Cyc_closed (self_mem_Cyc A h) (mem_insert_of_mem (comp.2.1 yk)) e⟩, yk⟩
    · have xp : x ∈ puncture G A h := mem_erase.mpr ⟨xh, xC⟩
      exact ⟨x, xp, mem_erase.mpr ⟨fun eq => za (eq ▸ t.comp_hole.2.1 xp), xK⟩⟩
  obtain ⟨y, yp, yK⟩ := together
  have eq := IsComp.eq_of_mem t.comp_hole comp yp yK
  by_cases hz : h = z
  · subst z; exact cycleEq zK eq
  · exfalso
    change puncture G A h = K.erase z at eq
    exact hz (guard K hK z zK eq (switchForcesOpposite tri family hK zK za cz t eq hz).1
      (by rw [eq]; exact family.exteriorBip t.opt.1.2.1 hK zK za))
lemma startFamily {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    CycleFamily G A {Cyc (G := G) A h} := by
  classical
  let C := Cyc (G := G) A h
  constructor
  · intro K hK
    have eq : K = C := mem_singleton.mp hK
    subst K
    exact ⟨h, self_mem_Cyc _ _, t.notA, t.closes, t.comp_hole⟩
  · intro K hk L hl ne
    exact False.elim (ne ((mem_singleton.mp hk).trans (mem_singleton.mp hl).symm))
  · intro K hk L hl ne
    exact False.elim (ne ((mem_singleton.mp hk).trans (mem_singleton.mp hl).symm))
  · intro K hk x hx y hy miss edge
    obtain rfl := mem_singleton.mp hk
    exact miss _ (mem_singleton_self _) (Cyc_closed hx (mem_insert_of_mem hy) edge)
private lemma cycleAvoids {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    Disjoint (Cyc (G := G) A h) B :=
  (disjoint_insert_left.mpr ⟨t.notB, t.opt.1.1⟩).mono_left (Cyc_subset _ _)
theorem advanceFamily {A B : Finset V} {F : Finset (Finset V)} {h w : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (family : CycleFamily G A F) (guard : CompareRecorded G A B h F)
    (hw : w ∈ Cyc (G := G) A h) (wh : w ≠ h) :
    CycleFamily G ((insert h A).erase w) (insert (Cyc (G := G) A h) F) := by
  classical
  let C := Cyc (G := G) A h
  have self : h ∈ C := self_mem_Cyc _ _
  have apart {K : Finset V} (hK : K ∈ F) (ne : C ≠ K) : Disjoint C K :=
    disjoint_left.mpr fun _ xc xk => ne (existingSupport tri t family guard hK xc xk)
  have oldContact {K : Finset V} (hK : K ∈ F) (ne : C ≠ K) : AtMostOneEdge G C K := by
    by_cases used : C ∈ F
    · exact family.sparse C used K hK ne
    obtain ⟨z, _, _, _, comp⟩ := family.omission K hK
    have onlyEdge {x y : V} (xc : x ∈ C) (yk : y ∈ K) (e : G.Adj x y) : x = h ∧ y = z := by
      have xh : x = h := by
        by_contra different
        have xp : x ∈ puncture G A h := mem_erase.mpr ⟨different, xc⟩
        exact family.untouched K hK y yk x (t.comp_hole.2.1 xp)
          (fun L hl xl => used (show C ∈ F by rw [show C = L from existingSupport tri t family guard hl xc xl]; exact hl)) e.symm
      refine ⟨xh, ?_⟩
      by_contra yz
      have ya := comp.2.1 (mem_erase.mpr ⟨yz, yk⟩)
      exact disjoint_left.mp (apart hK ne) (Cyc_closed xc (mem_insert_of_mem ya) e) yk
    intro x hx y hy x' hx' y' hy' e e'
    have one := onlyEdge hx hy e
    have two := onlyEdge hx' hy' e'
    exact ⟨one.1.trans two.1.symm, one.2.trans two.2.symm⟩
  have reg : Closes (G := G) (C.erase w) w := by
    refine ⟨notMem_erase _ _, ?_⟩
    rw [insert_erase hw]
    exact fun _ hx => t.reg hx
  constructor
  · intro K hk
    rcases mem_insert.mp hk with rfl | old
    · exact ⟨w, hw, notMem_erase _ _, reg, t.comp_erase hw⟩
    · by_cases eq : C = K
      · subst K
        exact ⟨w, hw, notMem_erase _ _, reg, t.comp_erase hw⟩
      obtain ⟨z, zk, za, cz, comp⟩ := family.omission K old
      have znh : z ≠ h := fun eqz => disjoint_left.mp (apart old eq) (eqz ▸ self) zk
      have untouched := IsComp.untouched t hw wh comp
        ((apart old eq).symm.mono (erase_subset _ _) (erase_subset _ _))
      refine ⟨z, zk, ?_, cz, untouched⟩
      exact fun m => (mem_insert.mp (mem_of_mem_erase m)).elim znh za
  · intro K hk L hl ne
    rcases mem_insert.mp hk with rfl | k <;> rcases mem_insert.mp hl with rfl | l
    · exact False.elim (ne rfl)
    · exact apart l ne
    · exact (apart k ne.symm).symm
    · exact family.disjoint K k L l ne
  · intro K hk L hl ne
    rcases mem_insert.mp hk with rfl | k <;> rcases mem_insert.mp hl with rfl | l
    · exact False.elim (ne rfl)
    · exact oldContact l ne
    · exact (oldContact k ne.symm).symm
    · exact family.sparse K k L l ne
  · intro K hk x hx y hy miss e
    have yc : y ∉ C := miss _ (mem_insert_self _ _)
    have yi := mem_of_mem_erase hy
    rcases mem_insert.mp hk with rfl | old
    · exact yc (Cyc_closed hx yi e)
    · have yh : y ≠ h := fun eq => yc (eq ▸ self)
      exact family.untouched K old x hx y ((mem_insert.mp yi).resolve_left yh)
        (fun _ hl => miss _ (mem_insert_of_mem hl)) e
abbrev OneSideReach (G : SimpleGraph V) [DecidableRel G.Adj] (B A A' : Finset V) :=
  Relation.ReflTransGen (fun X Y => RotA (G := G) X B Y) A A'
private lemma carryFamily {B A A' C : Finset V} (tri : ReedResearch.NoTriangle G)
    (hr : OneSideReach G B A A') {F : Finset (Finset V)} (recorded : C ∈ F)
    (family : CycleFamily G A F) (avoids : ∀ K ∈ F, Disjoint K B) :
    ∃ F', C ∈ F' ∧ CycleFamily G A' F' ∧ ∀ K ∈ F', Disjoint K B := by
  induction hr with
  | refl => exact ⟨F, recorded, family, avoids⟩
  | tail _ step ih =>
    obtain ⟨old, keep, pack, away⟩ := ih
    obtain ⟨h, t, w, hw, wh, rfl⟩ := step
    refine ⟨_, mem_insert_of_mem keep, advanceFamily tri t pack (compareWhenDisjoint away) hw wh, ?_⟩
    intro K hk
    rcases mem_insert.mp hk with rfl | mem
    · exact cycleAvoids t
    · exact away K mem
theorem oneSideCycles {A A' B : Finset V} {h j : V} (tri : ReedResearch.NoTriangle G)
    (first : Tight (G := G) A B h) (hr : OneSideReach G B A A') (last : Tight (G := G) A' B j) :
    Cyc (G := G) A h = Cyc (G := G) A' j ∨
      (Disjoint (Cyc (G := G) A h) (Cyc (G := G) A' j) ∧
       AtMostOneEdge G (Cyc (G := G) A h) (Cyc (G := G) A' j)) := by
  classical
  let C := Cyc (G := G) A h
  let D := Cyc (G := G) A' j
  obtain ⟨F, keep, family, away⟩ := carryFamily tri hr (mem_singleton_self C) (startFamily first)
    (fun K hk => (mem_singleton.mp hk) ▸ cycleAvoids first)
  obtain ⟨w, hw⟩ := last.comp_hole.1
  have pack := advanceFamily tri last family (compareWhenDisjoint away) (mem_erase.mp hw).2 (mem_erase.mp hw).1
  by_cases eq : C = D
  · exact Or.inl eq
  · exact Or.inr ⟨pack.disjoint C (mem_insert_of_mem keep) D (mem_insert_self _ _) eq,
      pack.sparse C (mem_insert_of_mem keep) D (mem_insert_self _ _) eq⟩
lemma oneSideReverse {A T B : Finset V} (walk : OneSideReach G B A T) : OneSideReach G B T A := by
  induction walk with
  | refl => exact .refl
  | tail _ step ih => exact Relation.ReflTransGen.head (RotA.reverse step) ih
theorem initialCyclePuncture {A T B : Finset V} {x : V} (tri : ReedResearch.NoTriangle G)
    (walk : OneSideReach G B A T) (last : Tight (G := G) T B x) :
    ∃ m ∈ Cyc (G := G) T x, m ∉ A ∧ m ∉ B ∧
      IsComp (G := G) A ((Cyc (G := G) T x).erase m) ∧
      (Bip G A → Bip G (insert m (A \ (Cyc (G := G) T x).erase m))) := by
  let K := Cyc (G := G) T x
  obtain ⟨F, keep, family, away⟩ := carryFamily tri (oneSideReverse walk)
    (mem_singleton_self K) (startFamily last) (fun C hc => (mem_singleton.mp hc) ▸ cycleAvoids last)
  obtain ⟨m, mk, ma, _, comp⟩ := family.omission K keep
  exact ⟨m,mk,ma,disjoint_left.mp (away K keep) mk,comp,fun ba => family.exteriorBip ba keep mk ma⟩
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] in
theorem edgeAwayTwoSites {S : Finset V} (tri : ReedResearch.NoTriangle G)
    (odd : ¬ Bip G S) (p q : V) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q := by
  classical
  by_contra! fail
  have cover {a b : V} (ha : a ∈ S) (hb : b ∈ S) (ab : G.Adj a b) :
      a = p ∨ a = q ∨ b = p ∨ b = q := by
    by_contra! away
    exact away.2.2.2 (fail a ha b hb ab away.1 away.2.1 away.2.2.1)
  apply odd
  by_cases pq : G.Adj p q
  · refine ⟨fun v => decide (G.Adj p v), fun a ha b hb ab => ?_⟩
    rcases cover ha hb ab with rfl | rfl | rfl | rfl
    · simp [ab]
    · simp [pq, tri _ _ _ pq ab]
    · simp [ab.symm]
    · simp [pq, tri _ _ _ pq ab.symm]
  · refine ⟨fun v => decide (v = p ∨ v = q), fun a ha b hb ab => ?_⟩
    have hit := cover ha hb ab
    have ne := ab.ne
    have rev := ab.symm
    grind
lemma tightCycleNotBip {A B : Finset V} {x : V} (t : Tight (G := G) A B x) :
    ¬ Bip G (Cyc (G := G) A x) := by
  rintro ⟨f,hf⟩
  obtain ⟨g,hg⟩ := t.opt.1.2.1
  apply not_bip_insert_hole t.opt t.notA t.notB
  classical
  let C := Cyc (G := G) A x
  refine ⟨fun w => if w ∈ C then f w else g w, fun u hu v hv e => ?_⟩
  by_cases uc : u ∈ C
  · have vc := Cyc_closed uc hv e
    simpa [C, uc, vc] using hf u uc v vc e
  · have vc : v ∉ C := fun hc => uc (Cyc_closed hc hu e.symm)
    have old {w} (hw : w ∈ insert x A) (miss : w ∉ C) : w ∈ A :=
      (mem_insert.mp hw).resolve_left (fun eq => miss (eq ▸ self_mem_Cyc A x))
    simpa only [if_neg uc, if_neg vc] using hg u (old hu uc) v (old hv vc) e
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure Recorded (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B X : Finset V) (h : V) (C : Finset V) : Prop where
  hole : Hole (A,B) h
  source : ∃ U, OneSideReach G B A U ∧ U ⊆ A ∪ X ∧
    Tight (G := G) U B h ∧ Cyc (G := G) U h = C
omit [Fintype V] in
lemma Recorded.mono {A B X Y C : Finset V} {h : V} (r : Recorded G A B X h C)
    (sub : X ⊆ Y) : Recorded G A B Y h C := by
  obtain ⟨U,w,s,t,e⟩ := r.source
  exact ⟨r.hole,U,w,s.trans (union_subset_union_right sub),t,e⟩
lemma Recorded.mem {A B X C : Finset V} {h : V} (r : Recorded G A B X h C) : h ∈ C := by
  obtain ⟨U,_,_,_,eq⟩ := r.source
  exact eq ▸ self_mem_Cyc U h
lemma Recorded.comp {A B X C : Finset V} {h : V} (r : Recorded G A B X h C)
    (tri : ReedResearch.NoTriangle G) : IsComp (G := G) A (C.erase h) := by
  obtain ⟨U,walk,_,t,rfl⟩ := r.source
  obtain ⟨m,_,_,_,comp,_⟩ := initialCyclePuncture tri walk t
  by_cases eq : h = m
  · subst m; exact comp
  · exact (r.hole.1 (comp.2.1 (mem_erase.mpr ⟨eq,self_mem_Cyc U h⟩))).elim
lemma Recorded.reg {A B X C : Finset V} {h v : V} (r : Recorded G A B X h C) (hv : v ∈ C) :
    dg G C v = 2 := by
  obtain ⟨_,_,_,t,rfl⟩ := r.source
  exact t.reg hv
lemma Recorded.odd {A B X C : Finset V} {h : V} (r : Recorded G A B X h C) : ¬ Bip G C := by
  obtain ⟨_,_,_,t,rfl⟩ := r.source
  exact tightCycleNotBip t
lemma Recorded.punctured {A B X C : Finset V} {h v : V} (r : Recorded G A B X h C) (hv : v ∈ C) :
    Bip G (C.erase v) := by
  obtain ⟨_,_,_,t,rfl⟩ := r.source
  exact bip_mono (t.opt_erase hv).1.2.1 (t.comp_erase hv).2.1
lemma Recorded.pack {A B X Y C D : Finset V} {h j : V} (tri : ReedResearch.NoTriangle G)
    (r : Recorded G A B X h C) (s : Recorded G A B Y j D) (ne : h ≠ j) :
    Disjoint C D ∧ AtMostOneEdge G C D := by
  obtain ⟨U,w,_,t,eq⟩ := r.source
  obtain ⟨Z,w',_,t',eq'⟩ := s.source
  have pack := oneSideCycles tri t ((oneSideReverse w).trans w') t'
  rw [eq,eq'] at pack
  exact pack.resolve_left (fun same => r.hole.1 ((s.comp tri).2.1 (mem_erase.mpr ⟨ne,same ▸ r.mem⟩)))
lemma Recorded.omit {A B X C : Finset V} {h v : V} (r : Recorded G A B X h C) (hx : h ∈ X)
    (vc : v ∈ C) : ∃ U, OneSideReach G B A U ∧ U ⊆ A ∪ X ∧ Tight (G := G) U B v := by
  obtain ⟨U,w,s,t,rfl⟩ := r.source
  by_cases eq : v = h
  · exact eq ▸ ⟨U,w,s,t⟩
  · exact ⟨_,w.tail ⟨h,t,v,vc,eq,rfl⟩,(erase_subset _ _).trans (insert_subset (mem_union_right _ hx) s),
      (t.reverse vc).1⟩
omit [Fintype V] in
lemma bipOneBridge {D E : Finset V} (bd : Bip G D) (be : Bip G E)
    (one : AtMostOneEdge G D E) : Bip G (D ∪ E) := by
  classical
  obtain ⟨f,hf⟩ := bd
  obtain ⟨g,hg⟩ := be
  have shift : ∃ k : Bool, ∀ a ∈ D, ∀ b ∈ E, G.Adj a b → f a ≠ (g b ^^ k) := by
    by_cases link : ∃ a ∈ D, ∃ b ∈ E, G.Adj a b
    · obtain ⟨u,ud,v,ve,uv⟩ := link
      refine ⟨decide (f u = g v),?_⟩
      intro a ad b eb ab
      obtain ⟨rfl,rfl⟩ := one a ad b eb u ud v ve ab uv
      cases f a <;> cases g b <;> decide
    · exact ⟨false, fun a ha b hb e => (link ⟨a,ha,b,hb,e⟩).elim⟩
  obtain ⟨k,cross⟩ := shift
  refine ⟨fun v => if v ∈ D then f v else g v ^^ k, fun a ha b hb e => ?_⟩
  by_cases ad : a ∈ D <;> by_cases bD : b ∈ D
  · simpa [ad,bD] using hf _ ad _ bD e
  · simpa [ad,bD] using cross a ad b ((mem_union.mp hb).resolve_left bD) e
  · simpa [ad,bD] using (cross b bD a ((mem_union.mp ha).resolve_left ad) e.symm).symm
  · have diff := hg _ ((mem_union.mp ha).resolve_left ad) _ ((mem_union.mp hb).resolve_left bD) e
    cases k <;> simp_all
def Joined (G : SimpleGraph V) (C D : Finset V) : Prop :=
  ∃ a ∈ C, ∃ b ∈ D, G.Adj a b
structure SliceForest (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B X : Finset V) (K : V → Finset V) : Prop where
  record : ∀ h ∈ X, Recorded G A B X h (K h)
  contacts : ∀ h ∈ X, ∀ v ∈ A, G.Adj h v → ∃ j ∈ X, v ∈ K j
  forest : ∀ Z ⊆ X, Z.Nonempty → ∃ i ∈ Z, ∀ j ∈ Z, ∀ k ∈ Z, j ≠ i → k ≠ i →
    Joined G (K i) (K j) → Joined G (K i) (K k) → j = k
  bip : ∀ O : Finset V, (∀ j ∈ X, ∃ v ∈ K j, v ∈ O) → Bip G ((A ∪ X) \ O)
lemma SliceForest.add {A B X D : Finset V} {K : V → Finset V} {h : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (fresh : h ∉ X)
    (r : Recorded G A B (insert h X) h D)
    (budget : dg G ((A ∪ X) \ D) h ≤ 1)
    (contacts : ∀ v ∈ A, G.Adj h v → v ∈ D ∨ ∃ j ∈ X, v ∈ K j) :
    SliceForest G A B (insert h X) (Function.update K h D) := by
  classical
  let L := Function.update K h D
  have old {j} (jX : j ∈ X) : j ≠ h := fun eq => fresh (eq ▸ jX)
  have same {j} (jX : j ∈ X) : L j = K j := Function.update_of_ne (old jX) _ _
  have newK : L h = D := Function.update_self ..
  have attach {a b : V} (ad : a ∈ D) (ba : b ∈ A ∪ X) (bd : b ∉ D) (e : G.Adj a b) :
      a = h ∧ b ∈ nbr G ((A ∪ X) \ D) h := by
    suffices eq : a = h by exact ⟨eq,mem_nbr.mpr ⟨mem_sdiff.mpr ⟨ba,bd⟩,eq ▸ e⟩⟩
    by_contra ne
    have ap := mem_erase.mpr ⟨ne,ad⟩
    rcases mem_union.mp ba with bA | bX
    · exact bd (mem_of_mem_erase ((r.comp tri).2.2.1 a ap b bA e))
    · obtain ⟨j,jX,aj⟩ := f.contacts b bX a ((r.comp tri).2.1 ap) e.symm
      exact disjoint_left.mp (r.pack tri (f.record j jX) (old jX).symm).1 ad aj
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    change Recorded G A B (insert h X) j (L j)
    rcases mem_insert.mp hj with rfl | jX
    · exact newK ▸ r
    · exact (same jX) ▸ (f.record j jX).mono (subset_insert _ _)
  · intro j hj v va e
    change ∃ i ∈ insert h X, v ∈ L i
    have keep (m : ∃ i ∈ X, v ∈ K i) : ∃ i ∈ insert h X, v ∈ L i := by
      obtain ⟨i,hi,hit⟩ := m
      exact ⟨i,mem_insert_of_mem hi,(same hi) ▸ hit⟩
    rcases mem_insert.mp hj with rfl | jX
    · exact (contacts v va e).elim (fun hit => ⟨_,mem_insert_self _ _,newK ▸ hit⟩) keep
    · exact keep (f.contacts j jX v va e)
  · intro Z sub nonempty
    change ∃ i ∈ Z, ∀ j ∈ Z, ∀ k ∈ Z, j ≠ i → k ≠ i →
      Joined G (L i) (L j) → Joined G (L i) (L k) → j = k
    by_cases hz : h ∈ Z
    · refine ⟨h,hz,?_⟩
      intro j jz k kz jh kh ej ek
      have jX := (mem_insert.mp (sub jz)).resolve_left jh
      have kX := (mem_insert.mp (sub kz)).resolve_left kh
      have neighbor {i} (ix : i ∈ X) (e : Joined G (L h) (L i)) :
          ∃ b ∈ K i, b ∈ nbr G ((A ∪ X) \ D) h := by
        rw [newK,same ix] at e
        obtain ⟨a,ad,b,bk,ab⟩ := e
        have ri := f.record i ix
        have ba : b ∈ A ∪ X := by
          by_cases eq : b = i
          · exact mem_union_right _ (eq ▸ ix)
          · exact mem_union_left _ ((ri.comp tri).2.1 (mem_erase.mpr ⟨eq,bk⟩))
        have bd : b ∉ D := fun mem => disjoint_left.mp (r.pack tri ri (old ix).symm).1 mem bk
        exact ⟨b,bk,(attach ad ba bd ab).2⟩
      obtain ⟨u,uj,un⟩ := neighbor jX ej
      obtain ⟨v,vk,vn⟩ := neighbor kX ek
      have eq := card_le_one.mp budget u un v vn
      by_contra ne
      exact disjoint_left.mp ((f.record j jX).pack tri (f.record k kX) ne).1 uj (eq ▸ vk)
    · have oldZ : Z ⊆ X := fun i iz => (mem_insert.mp (sub iz)).resolve_left (fun eq => hz (eq ▸ iz))
      obtain ⟨i,iz,leaf⟩ := f.forest Z oldZ nonempty
      refine ⟨i,iz,?_⟩
      intro j jz k kz ji ki ej ek
      rw [same (oldZ iz),same (oldZ jz)] at ej
      rw [same (oldZ iz),same (oldZ kz)] at ek
      exact leaf j jz k kz ji ki ej ek
  · intro O hit
    change ∀ j ∈ insert h X, ∃ v ∈ L j, v ∈ O at hit
    have previous := f.bip O (fun j jX => (same jX) ▸ hit j (mem_insert_of_mem jX))
    let E := ((A ∪ X) \ O) \ D
    let N := D \ O
    obtain ⟨v,vL,vo⟩ := hit h (mem_insert_self _ _)
    have inside : Bip G N := bip_mono (r.punctured (newK ▸ vL)) (fun w hw =>
      mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hw).2 (eq ▸ vo),(mem_sdiff.mp hw).1⟩)
    have outside : Bip G E := bip_mono previous sdiff_subset
    have bridge {a b : V} (an : a ∈ N) (be : b ∈ E) (e : G.Adj a b) :=
      attach (mem_sdiff.mp an).1 (mem_sdiff.mp (mem_sdiff.mp be).1).1 (mem_sdiff.mp be).2 e
    have unionB := bipOneBridge inside outside (fun a an b be c cn d de ab cd =>
      ⟨(bridge an be ab).1.trans (bridge cn de cd).1.symm,
       card_le_one.mp budget b (bridge an be ab).2 d (bridge cn de cd).2⟩)
    apply bip_mono unionB
    intro w hw
    obtain ⟨wi,wo⟩ := mem_sdiff.mp hw
    by_cases wd : w ∈ D
    · exact mem_union_left _ (mem_sdiff.mpr ⟨wd,wo⟩)
    · apply mem_union_right
      apply mem_sdiff.mpr
      refine ⟨mem_sdiff.mpr ⟨?_,wo⟩,wd⟩
      rcases mem_union.mp wi with wa | wX
      · exact mem_union_left _ wa
      · exact mem_union_right _ ((mem_insert.mp wX).resolve_left (fun eq => wd (eq ▸ r.mem)))
private abbrev Extends (A B X : Finset V) (h : V) :=
  ∃ L : V → Finset V, SliceForest G A B (insert h X) L
private lemma addRoot {A B X : Finset V} {K : V → Finset V} {h : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (hx : h ∉ X)
    (t : Tight (G := G) A B h) (room : dg G X h ≤ 1) : Extends (G := G) A B X h := by
  let D := Cyc (G := G) A h
  have owns {v} (va : v ∈ A) (e : G.Adj h v) : v ∈ D :=
    Cyc_closed (self_mem_Cyc A h) (mem_insert_of_mem va) e
  have entry : Recorded G A B (insert h X) h D :=
    ⟨⟨t.notA,t.notB⟩,A,.refl,subset_union_left,t,rfl⟩
  apply Exists.intro _ (f.add tri hx entry ?_ (fun _ va e => Or.inl (owns va e)))
  apply le_trans (card_le_card ?_) room
  intro v hv
  obtain ⟨vd,e⟩ := mem_nbr.mp hv
  obtain ⟨av,miss⟩ := mem_sdiff.mp vd
  exact mem_nbr.mpr ⟨(mem_union.mp av).resolve_left (fun va => miss (owns va e)),e⟩
private lemma addContact {A B X : Finset V} {K : V → Finset V} {h j v : V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6)
    (f : SliceForest G A B X K) (hh : Hole (A,B) h) (fresh : h ∉ X)
    (threeA : dg G A h = 3) (threeB : dg G B h = 3)
    (alone : ∀ k ∈ holes (A,B), ¬ G.Adj h k)
    (jX : j ∈ X) (vj : v ∈ K j) (hv : G.Adj h v) : Extends (G := G) A B X h := by
  classical
  have parent := f.record j jX
  obtain ⟨U,walk,sub,t⟩ := parent.omit jX vj
  have hu : h ∉ U := fun hi => (mem_union.mp (sub hi)).elim hh.1 fresh
  have sum := dg_univ_split (G := G) (t := (U,B)) t.opt.1.1 h
  change dg G univ h = dg G U h + dg G B h + dg G (holes (U,B)) h at sum
  have lower := two_le_dg_of_hole t.opt hu hh.2
  have one : 0 < dg G (holes (U,B)) h := card_pos.mpr
    ⟨v,mem_nbr.mpr ⟨mem_holes.mpr ⟨t.notA,t.notB⟩,hv⟩⟩
  have limit := cap h
  have ht : Tight (G := G) U B h := ⟨t.opt,hu,hh.2,by omega⟩
  let D := Cyc (G := G) U h
  have entry : Recorded G A B (insert h X) h D :=
    ⟨hh,U,walk,sub.trans (union_subset_union_right (subset_insert _ _)),ht,rfl⟩
  have hj : h ≠ j := fun eq => fresh (eq ▸ jX)
  have vd : v ∉ D := fun d => disjoint_left.mp (entry.pack tri parent hj).1 d vj
  have vA := (parent.comp tri).2.1 (mem_erase.mpr ⟨fun eq => alone j (mem_holes.mpr parent.hole) (eq ▸ hv),vj⟩)
  have subN : nbr G D h ⊆ nbr G A h := by
    intro a ha
    obtain ⟨ad,e⟩ := mem_nbr.mp ha
    exact mem_nbr.mpr ⟨(entry.comp tri).2.1 (mem_erase.mpr ⟨e.ne.symm,ad⟩),e⟩
  have difference : nbr G (A \ D) h = nbr G A h \ nbr G D h := by
    ext a; simp only [mem_nbr,mem_sdiff]; tauto
  have room : dg G (A \ D) h ≤ 1 := by
    change (nbr G (A \ D) h).card ≤ 1
    rw [difference, card_sdiff_of_subset subN]
    change dg G A h - dg G D h ≤ 1
    rw [threeA,entry.reg entry.mem]
  have only {a} (aA : a ∈ A) (ad : a ∉ D) (e : G.Adj h a) : a = v :=
    card_le_one.mp room a (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨aA,ad⟩,e⟩) v
      (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨vA,vd⟩,hv⟩)
  refine ⟨_,f.add tri fresh entry ?_ ?_⟩
  · apply le_trans (card_le_card ?_) room
    intro a ha
    obtain ⟨as,e⟩ := mem_nbr.mp ha
    obtain ⟨ai,ad⟩ := mem_sdiff.mp as
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨(mem_union.mp ai).resolve_right
      (fun aX => alone a (mem_holes.mpr (f.record a aX).hole) e),ad⟩,e⟩
  · intro a aA e
    by_cases ad : a ∈ D
    · exact Or.inl ad
    · exact Or.inr ⟨j,jX,only aA ad e ▸ vj⟩
structure ForestAllocation (G : SimpleGraph V) [DecidableRel G.Adj] (A B X Y : Finset V)
    (K L : V → Finset V) : Prop where
  left : SliceForest G A B X K
  right : SliceForest G B A Y L
  disjoint : Disjoint X Y
  fixed : ∀ h ∈ holes (A,B), h ∉ X → h ∉ Y →
    (∀ z ∈ holes (A,B), ¬ G.Adj h z) ∧
    (∀ i ∈ X, ∀ a ∈ K i, ¬ G.Adj h a) ∧ (∀ i ∈ Y, ∀ b ∈ L i, ¬ G.Adj h b)
lemma SliceForest.subHoles {A B X : Finset V} {K : V → Finset V} (f : SliceForest G A B X K) :
    X ⊆ holes (A,B) := fun i hi => mem_holes.mpr (f.record i hi).hole
theorem forestReduction {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) :
    ∃ X Y K L, ForestAllocation G A B X Y K L := by
  classical
  let valid (p : Finset V × Finset V) := Disjoint p.1 p.2 ∧
    ∃ K L : V → Finset V, SliceForest G A B p.1 K ∧ SliceForest G B A p.2 L
  let pool := univ.filter valid
  have empty {D E : Finset V} (bd : Bip G D) : SliceForest G D E ∅ (fun _ => ∅) := by
    refine ⟨by simp,by simp,by simp,fun O _ => bip_mono bd ?_⟩
    simp
  have seed : (∅,∅) ∈ pool := mem_filter.mpr ⟨mem_univ _,disjoint_empty_left _,
    _,_,empty o.1.2.1,empty o.1.2.2⟩
  obtain ⟨⟨X,Y⟩,good,best⟩ := exists_max_image pool (fun p => p.1.card + p.2.card) ⟨_,seed⟩
  obtain ⟨dis,K,L,f,g⟩ := (mem_filter.mp good).2
  change Disjoint X Y at dis
  change SliceForest G A B X K at f
  change SliceForest G B A Y L at g
  refine ⟨X,Y,K,L,f,g,dis,?_⟩
  intro h hh hx hy
  have noX : ¬ Extends (G := G) A B X h := by
    rintro ⟨K',add⟩
    have ok : (insert h X,Y) ∈ pool := mem_filter.mpr ⟨mem_univ _,disjoint_insert_left.mpr ⟨hy,dis⟩,_,_,add,g⟩
    have bound := best _ ok
    change (insert h X).card + Y.card ≤ X.card + Y.card at bound
    rw [card_insert_of_notMem hx] at bound; omega
  have noY : ¬ Extends (G := G) B A Y h := by
    rintro ⟨L',add⟩
    have ok : (X,insert h Y) ∈ pool := mem_filter.mpr ⟨mem_univ _,disjoint_insert_right.mpr ⟨hx,dis⟩,_,_,f,add⟩
    have bound := best _ ok
    change X.card + (insert h Y).card ≤ X.card + Y.card at bound
    rw [card_insert_of_notMem hy] at bound; omega
  have hH := mem_holes.mp hh
  have minA := two_le_dg_of_hole o hH.1 hH.2
  have minB := two_le_dg_of_hole o.symm hH.2 hH.1
  have sum := dg_univ_split (G := G) (t := (A,B)) o.1.1 h
  change dg G univ h = dg G A h + dg G B h + dg G (holes (A,B)) h at sum
  have maxD := cap h
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  have xyD : dg G X h + dg G Y h ≤ dg G (holes (A,B)) h := by
    have d := dis.mono (nbr_subset (G := G) X h) (nbr_subset (G := G) Y h)
    rw [dg,dg,← card_union_of_disjoint d]
    apply card_le_card (union_subset (nbr_mono f.subHoles h) (nbr_mono (sw ▸ g.subHoles) h))
  have ea (two : dg G A h = 2) : 2 ≤ dg G X h := by
    by_contra! low
    exact noX (addRoot tri f hx ⟨o,hH.1,hH.2,two⟩ (by omega))
  have eb (two : dg G B h = 2) : 2 ≤ dg G Y h := by
    by_contra! low
    exact noY (addRoot tri g hy ⟨o.symm,hH.2,hH.1,two⟩ (by omega))
  have a3 : dg G A h = 3 := by omega
  have b3 : dg G B h = 3 := by omega
  have alone : ∀ k ∈ holes (A,B), ¬ G.Adj h k := by
    intro k hk e
    have pos : 0 < dg G (holes (A,B)) h := card_pos.mpr ⟨k,mem_nbr.mpr ⟨hk,e⟩⟩
    omega
  exact ⟨alone,fun i hi v hv e => noX (addContact tri cap f hH hx a3 b3 alone hi hv e),
    fun i hi v hv e => noY (addContact tri cap g ⟨hH.2,hH.1⟩ hy b3 a3 (sw ▸ alone) hi hv e)⟩
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def high (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.filter fun v => 3 ≤ dg G A v
theorem Recorded.lowOnSupport {A B X C : Finset V} {j v : V} (r : Recorded G A B X j C)
    (tri : ReedResearch.NoTriangle G) (va : v ∈ A) (vc : v ∈ C) : dg G A v ≤ 2 := by
  have ne : v ≠ j := fun eq => r.hole.1 (eq ▸ va)
  have vp := mem_erase.mpr ⟨ne,vc⟩
  have c := r.comp tri
  have sub : nbr G A v ⊆ nbr G C v := by
    intro w hw
    obtain ⟨wa,edge⟩ := mem_nbr.mp hw
    exact mem_nbr.mpr ⟨mem_of_mem_erase (c.2.2.1 v vp w wa edge),edge⟩
  exact (card_le_card sub).trans (r.reg vc).le
theorem SliceForest.high_outside {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) {v : V}
    (hv : v ∈ high G A) {j : V} (hj : j ∈ X) : v ∉ K j := by
  intro vc
  obtain ⟨va,deg⟩ := mem_filter.mp hv
  have low := (f.record j hj).lowOnSupport tri va vc
  omega
theorem SliceForest.high_neighbours_repuncture {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) (O : Finset V)
    (only : ∀ w ∈ O, ∃ j ∈ X, w ∈ K j) {v : V} (hv : v ∈ high G A) :
    nbr G ((A ∪ X) \ O) v = nbr G A v := by
  have va := (mem_filter.mp hv).1
  ext w
  constructor
  · intro hw
    obtain ⟨ws,edge⟩ := mem_nbr.mp hw
    refine mem_nbr.mpr ⟨?_,edge⟩
    rcases mem_union.mp (mem_sdiff.mp ws).1 with wa | wx
    · exact wa
    · obtain ⟨j,hj,vj⟩ := f.contacts w wx v va edge.symm
      exact (f.high_outside tri hv hj vj).elim
  · intro hw
    obtain ⟨wa,edge⟩ := mem_nbr.mp hw
    refine mem_nbr.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ wa,?_⟩,edge⟩
    intro gone
    obtain ⟨j,hj,wk⟩ := only w gone
    have r := f.record j hj
    have ne : w ≠ j := fun eq => r.hole.1 (eq ▸ wa)
    have vp := (r.comp tri).2.2.1 w (mem_erase.mpr ⟨ne,wk⟩) v va edge.symm
    exact f.high_outside tri hv hj (mem_of_mem_erase vp)
theorem SliceForest.high_subset_repuncture {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) (O : Finset V)
    (only : ∀ w ∈ O, ∃ j ∈ X, w ∈ K j) : high G A ⊆ high G ((A ∪ X) \ O) := by
  intro v hv
  obtain ⟨va,deg⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ va,?_⟩,?_⟩
  · intro gone
    obtain ⟨j,hj,vk⟩ := only v gone
    exact f.high_outside tri hv hj vk
  · unfold dg
    rw [f.high_neighbours_repuncture tri O only hv]
    exact deg
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma ForestAllocation.swap {A B X Y : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) : ForestAllocation G B A Y X L K := by
  refine ⟨f.right,f.left,f.disjoint.symm,?_⟩
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  rw [sw]
  intro h hh hy hx
  obtain ⟨alone,left,right⟩ := f.fixed h hh hx hy
  exact ⟨alone,right,left⟩
lemma ForestAllocation.across {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (f : ForestAllocation G A B X Y K L)
    {i j} (ix : i ∈ X) (jy : j ∈ Y) : Disjoint (K i) (L j) := by
  apply disjoint_left.mpr
  intro v vk vl
  have ri := f.left.record i ix
  have rj := f.right.record j jy
  by_cases vi : v = i <;> by_cases vj : v = j
  · exact disjoint_left.mp f.disjoint ix (vi ▸ vj ▸ jy)
  · exact ri.hole.2 (vi ▸ ((rj.comp tri).2.1 (mem_erase.mpr ⟨vj,vl⟩)))
  · exact rj.hole.2 (vj ▸ ((ri.comp tri).2.1 (mem_erase.mpr ⟨vi,vk⟩)))
  · exact disjoint_left.mp o.1.1 ((ri.comp tri).2.1 (mem_erase.mpr ⟨vi,vk⟩))
      ((rj.comp tri).2.1 (mem_erase.mpr ⟨vj,vl⟩))
theorem ForestAllocation.colour {A B X Y O : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) (o : Opt G A B)
    (selected : ∀ a ∈ O, ∀ b ∈ O, ¬ G.Adj a b)
    (onA : ∀ i ∈ X, ∃ v ∈ K i, v ∈ O) (onB : ∀ j ∈ Y, ∃ v ∈ L j, v ∈ O)
    (support : ∀ v ∈ O, (∃ i ∈ X, v ∈ K i) ∨ ∃ j ∈ Y, v ∈ L j) :
    ReedResearch.ColorableOn G univ 5 := by
  let S := (A ∪ X) \ O
  let T := (B ∪ Y) \ O
  have d : Disjoint (A ∪ X) (B ∪ Y) := by
    apply disjoint_left.mpr
    intro v h1 h2
    rcases mem_union.mp h1 with va | vx <;> rcases mem_union.mp h2 with vb | vy
    · exact disjoint_left.mp o.1.1 va vb
    · exact (f.right.record v vy).hole.2 va
    · exact (f.left.record v vx).hole.2 vb
    · exact disjoint_left.mp f.disjoint vx vy
  have feas : Feas G S T := ⟨d.mono sdiff_subset sdiff_subset,f.left.bip O onA,f.right.bip O onB⟩
  have classify {v} (ns : v ∉ S) (nt : v ∉ T) :
      v ∈ O ∨ v ∈ holes (A,B) ∧ v ∉ X ∧ v ∉ Y := by
    by_cases vo : v ∈ O
    · exact Or.inl vo
    have s : v ∉ A ∪ X := fun m => ns (mem_sdiff.mpr ⟨m,vo⟩)
    have t : v ∉ B ∪ Y := fun m => nt (mem_sdiff.mpr ⟨m,vo⟩)
    exact Or.inr ⟨mem_holes.mpr ⟨fun m => s (mem_union_left _ m),fun m => t (mem_union_left _ m)⟩,
      fun m => s (mem_union_right _ m),fun m => t (mem_union_right _ m)⟩
  have clear {h} (fixed : h ∈ holes (A,B) ∧ h ∉ X ∧ h ∉ Y) {v} (vo : v ∈ O) : ¬ G.Adj h v := by
    have safe := f.fixed h fixed.1 fixed.2.1 fixed.2.2
    rcases support v vo with ⟨i,ix,vi⟩ | ⟨j,jy,vj⟩
    · exact safe.2.1 i ix v vi
    · exact safe.2.2 j jy v vj
  apply colorable_of_stable_residual feas
  intro u v us ut vs vt e
  rcases classify us ut with hu | hu <;> rcases classify vs vt with hv | hv
  · exact selected u hu v hv e
  · exact clear hv hu e.symm
  · exact clear hu hv e
  · exact (f.fixed u hu.1 hu.2.1 hu.2.2).1 v hv.1 e
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def placed (A X : Finset V) (p : V → V) := (A ∪ X) \ X.image p
lemma SliceForest.siteInSpan {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {i u : V} (ix : i ∈ X) (ui : u ∈ K i) : u ∈ A ∪ X := by
  by_cases eq : u = i
  · exact mem_union_right _ (eq ▸ ix)
  · exact mem_union_left _ (((f.record i ix).comp tri).2.1 (mem_erase.mpr ⟨eq,ui⟩))
lemma SliceForest.placementCard {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    (p : V → V) (pin : ∀ i ∈ X, p i ∈ K i) : (placed A X p).card = A.card := by
  classical
  have sub : X.image p ⊆ A ∪ X := by
    intro v hv
    obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
    exact f.siteInSpan tri ix (pin i ix)
  have inj : Set.InjOn p (X : Set V) := by
    intro i ix j jx eq
    by_contra ne
    exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) ne).1 (pin i ix) (eq ▸ pin j jx)
  have dis : Disjoint A X := disjoint_left.mpr (fun i hi ix => (f.record i ix).hole.1 hi)
  rw [placed,card_sdiff_of_subset sub,card_image_of_injOn inj,card_union_of_disjoint dis]
  omega
lemma ForestAllocation.spanDisjoint {A B X Y : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) (o : Opt G A B) : Disjoint (A ∪ X) (B ∪ Y) := by
  apply disjoint_left.mpr
  intro v h1 h2
  rcases mem_union.mp h1 with va | vx <;> rcases mem_union.mp h2 with vb | vy
  · exact disjoint_left.mp o.1.1 va vb
  · exact (f.right.record v vy).hole.2 va
  · exact (f.left.record v vx).hole.2 vb
  · exact disjoint_left.mp f.disjoint vx vy
lemma ForestAllocation.placementFeas {A B X Y : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) (o : Opt G A B)
    (p q : V → V) (pa : ∀ i ∈ X, p i ∈ K i) (qb : ∀ j ∈ Y, q j ∈ L j) :
    Feas G (placed A X p) (placed B Y q) :=
  ⟨(f.spanDisjoint o).mono sdiff_subset sdiff_subset,
    f.left.bip _ (fun i ix => ⟨p i,pa i ix,mem_image_of_mem p ix⟩),
    f.right.bip _ (fun j jy => ⟨q j,qb j jy,mem_image_of_mem q jy⟩)⟩
theorem maxOrderHoleDegrees {A B P Q : Finset V} (o : Opt G A B) (pq : Feas G P Q)
    (order : P.card + Q.card = A.card + B.card) {s} (hs : Hole (P,Q) s) :
    2 ≤ dg G P s ∧ 2 ≤ dg G Q s := by
  constructor
  · by_contra! low
    have bip := bip_insert pq.2.1 (show dg G P s ≤ 1 by omega)
    have feas : Feas G (insert s P) Q := ⟨disjoint_insert_left.mpr ⟨hs.2,pq.1⟩,bip,pq.2.2⟩
    have high := (o.2 _ _ feas).1
    rw [card_insert_of_notMem (show s ∉ P from hs.1)] at high
    omega
  · by_contra! low
    have bip := bip_insert pq.2.2 (show dg G Q s ≤ 1 by omega)
    have feas : Feas G P (insert s Q) := ⟨disjoint_insert_right.mpr ⟨hs.1,pq.1⟩,pq.2.1,bip⟩
    have high := (o.2 _ _ feas).1
    rw [card_insert_of_notMem (show s ∉ Q from hs.2)] at high
    omega
theorem forestPlacementHoleCap {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (p q : V → V)
    (pa : ∀ i ∈ X, p i ∈ K i) (qb : ∀ j ∈ Y, q j ∈ L j) {s}
    (hs : Hole (placed A X p,placed B Y q) s) :
    dg G (holes (placed A X p,placed B Y q)) s ≤ 2 := by
  have feas := f.placementFeas o p q pa qb
  have order := congrArg₂ Nat.add (f.left.placementCard tri p pa) (f.right.placementCard tri q qb)
  obtain ⟨l,r⟩ := maxOrderHoleDegrees o feas order hs
  have split := dg_univ_split (G := G) (t := (placed A X p,placed B Y q)) feas.1 s
  change dg G univ s = dg G (placed A X p) s + dg G (placed B Y q) s +
    dg G (holes (placed A X p,placed B Y q)) s at split
  have := cap s
  omega
theorem forestOppositePartCap {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) {i s} (ix : i ∈ X) (si : s ∈ K i) :
    (Y.filter fun j => 0 < dg G (L j) s).card ≤ 2 := by
  classical
  let H := Y.filter fun j => 0 < dg G (L j) s
  let p := Function.update id i s
  have pa : ∀ j ∈ X, p j ∈ K j := by
    intro j jx
    by_cases eq : j = i
    · simpa [p,eq] using si
    · simpa [p,Function.update_of_ne eq] using (f.left.record j jx).mem
  have existN {j : V} (jh : j ∈ H) : (nbr G (L j) s).Nonempty :=
    card_pos.mp (mem_filter.mp jh).2
  let q (j : V) := if jh : j ∈ H then (existN jh).choose else j
  have pick {j} (jh : j ∈ H) : q j ∈ nbr G (L j) s := by
    simpa [q,jh] using (existN jh).choose_spec
  have qb : ∀ j ∈ Y, q j ∈ L j := by
    intro j jy
    by_cases jh : j ∈ H
    · exact (mem_nbr.mp (pick jh)).1
    · simpa [q,jh] using (f.right.record j jy).mem
  have dis := f.spanDisjoint o
  have hs : Hole (placed A X p,placed B Y q) s := by
    refine ⟨fun h => (mem_sdiff.mp h).2 ?_,fun h =>
      disjoint_left.mp dis (f.left.siteInSpan tri ix si) (mem_sdiff.mp h).1⟩
    exact mem_image.mpr ⟨i,ix,by simp [p]⟩
  have residual := forestPlacementHoleCap tri cap o f p q pa qb hs
  have incl : H.image q ⊆ nbr G (holes (placed A X p,placed B Y q)) s := by
    intro v hv
    obtain ⟨j,jh,rfl⟩ := mem_image.mp hv
    have jy := (mem_filter.mp jh).1
    obtain ⟨vj,sv⟩ := mem_nbr.mp (pick jh)
    refine mem_nbr.mpr ⟨mem_holes.mpr ⟨fun h => ?_,fun h => ?_⟩,sv⟩
    · exact disjoint_left.mp dis (mem_sdiff.mp h).1 (f.right.siteInSpan tri jy vj)
    · exact (mem_sdiff.mp h).2 (mem_image_of_mem q jy)
  have inj : Set.InjOn q (H : Set V) := by
    intro j jh k kh eq
    by_contra ne
    have jy := (mem_filter.mp jh).1
    have ky := (mem_filter.mp kh).1
    exact disjoint_left.mp ((f.right.record j jy).pack tri (f.right.record k ky) ne).1
      (qb j jy) (eq ▸ qb k ky)
  change H.card ≤ 2
  rw [← card_image_of_injOn inj]
  exact (card_le_card incl).trans residual
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Tertiary (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  ∀ P Q, Opt G P Q →
    (high G P).card + (high G Q).card ≤ (high G A).card + (high G B).card
theorem tertiaryExists (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A B, Opt G A B ∧ Tertiary G A B := by
  classical
  let choices := (univ : Finset (Finset V × Finset V)).filter fun p => Opt G p.1 p.2
  obtain ⟨A,B,o⟩ := opt_exists (G := G)
  have seed : (A,B) ∈ choices := mem_filter.mpr ⟨mem_univ _,o⟩
  obtain ⟨⟨P,Q⟩,best,top⟩ := exists_max_image choices
    (fun p => (high G p.1).card + (high G p.2).card) ⟨_,seed⟩
  exact ⟨P,Q,(mem_filter.mp best).2,fun U W ow => top (U,W) (mem_filter.mpr ⟨mem_univ _,ow⟩)⟩
theorem Tertiary.symm {A B : Finset V} (best : Tertiary G A B) : Tertiary G B A := by
  intro P Q o
  simpa only [Nat.add_comm] using best Q P o.symm
private lemma highMono {P Q : Finset V} (sub : P ⊆ Q) : high G P ⊆ high G Q := by
  intro v hv
  obtain ⟨vp,deg⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨sub vp,deg.trans (dg_mono sub v)⟩
theorem tertiaryRepairImpossible {A B X Y P Q : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (best : Tertiary G A B)
    (f : ForestAllocation G A B X Y K L) (p q : V → V)
    (pa : ∀ i ∈ X, p i ∈ K i) (qb : ∀ j ∈ Y, q j ∈ L j)
    (hp : P = placed A X p) (hq : Q = placed B Y q)
    {s b w j : V} (sP : s ∉ P) (sQ : s ∉ Q) (bQ : b ∈ Q)
    (costP : sdeg G P ≤ sdeg G A) (costQ : sdeg G Q ≤ sdeg G B + 2)
    (deletion : 2 ≤ dg G Q b) (insertion : dg G (Q.erase b) s ≤ 1)
    (wLive : w ∈ Q.erase b) (sw : G.Adj s w) (wDegree : 2 ≤ dg G (Q.erase b) w)
    (jy : j ∈ Y) (wj : w ∈ L j) (bCycle : ∃ k ∈ Y, b ∈ L k) : False := by
  subst P; subst Q
  let P := placed A X p
  let Q := placed B Y q
  let T := insert s (Q.erase b)
  have fresh : s ∉ Q.erase b := fun m => sQ (mem_of_mem_erase m)
  have paired := f.placementFeas o p q pa qb
  have feas : Feas G P T :=
    ⟨disjoint_insert_right.mpr ⟨sP,paired.1.mono_right (erase_subset ..)⟩,
     paired.2.1,bip_insert (bip_mono paired.2.2 (erase_subset ..)) insertion⟩
  have order : P.card + T.card = A.card + B.card := by
    have cp : P.card = A.card := f.left.placementCard tri p pa
    have cq : Q.card = B.card := f.right.placementCard tri q qb
    have cut := card_erase_add_one bQ
    dsimp [T]
    rw [card_insert_of_notMem fresh]
    change (Q.erase b).card + 1 = Q.card at cut
    omega
  have repairCost : cost G P T ≤ cost G A B := by
    have rm := sdeg_erase (G := G) bQ
    have add := sdeg_insert (G := G) fresh
    change sdeg G Q = sdeg G (Q.erase b) + 2 * dg G Q b at rm
    change sdeg G T = sdeg G (Q.erase b) + 2 * dg G (Q.erase b) s at add
    change sdeg G P + sdeg G T ≤ sdeg G A + sdeg G B
    change sdeg G P ≤ sdeg G A at costP
    change sdeg G Q ≤ sdeg G B + 2 at costQ
    change 2 ≤ dg G Q b at deletion
    change dg G (Q.erase b) s ≤ 1 at insertion
    omega
  have opt := opt_of_eq o feas order (le_antisymm repairCost ((o.2 _ _ feas).2 order))
  have highP : high G A ⊆ high G P := by
    apply f.left.high_subset_repuncture tri
    intro v hv
    obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
    exact ⟨i,ix,pa i ix⟩
  have Qcut : Q.erase b = (B ∪ Y) \ insert b (Y.image q) := by
    ext u; simp [Q,placed]; tauto
  have kept : high G B ⊆ high G (Q.erase b) := by
    rw [Qcut]
    apply f.right.high_subset_repuncture tri
    intro v hv
    rcases mem_insert.mp hv with rfl | vi
    · exact bCycle
    · obtain ⟨k,ky,rfl⟩ := mem_image.mp vi
      exact ⟨k,ky,qb k ky⟩
  have newW : w ∈ high G T := by
    refine mem_filter.mpr ⟨mem_insert_of_mem wLive,?_⟩
    have deg := dg_insert_other (G := G) (x := w) fresh
    rw [if_pos sw.symm] at deg
    change dg G T w = dg G (Q.erase b) w + 1 at deg
    change 2 ≤ dg G (Q.erase b) w at wDegree
    omega
  have oldW : w ∉ high G B := fun old => f.right.high_outside tri old jy wj
  have sub : insert w (high G B) ⊆ high G T :=
    insert_subset newW (kept.trans (highMono (subset_insert ..)))
  have gain := card_le_card sub
  rw [card_insert_of_notMem oldW] at gain
  have left := card_le_card highP
  have limit := best P T opt
  omega
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem SliceForest.site_mem_placed {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {p : V → V} (pin : ∀ i ∈ X, p i ∈ K i) {j x : V} (jx : j ∈ X) (xj : x ∈ K j) :
    x ∈ placed A X p ↔ x ≠ p j := by
  constructor
  · intro hx eq
    exact (mem_sdiff.mp hx).2 (eq ▸ mem_image_of_mem p jx)
  · intro ne
    refine mem_sdiff.mpr ⟨f.siteInSpan tri jx xj, ?_⟩
    intro hm
    obtain ⟨i, ix, hi⟩ := mem_image.mp hm
    by_cases same : i = j
    · exact ne (same ▸ hi.symm)
    · exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) same).1
        (pin i ix) (hi ▸ xj)
theorem SliceForest.preservedCycleDegree {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {p : V → V} (pin : ∀ i ∈ X, p i ∈ K i) {j x b : V} (jx : j ∈ X) (xj : x ∈ K j)
    (miss : ¬ G.Adj x (p j)) (apart : ¬ G.Adj x b) :
    2 ≤ dg G ((placed A X p).erase b) x := by
  rw [← (f.record j jx).reg xj]
  apply card_le_card
  intro v hv
  obtain ⟨vj, edge⟩ := mem_nbr.mp hv
  refine mem_nbr.mpr ⟨mem_erase.mpr ⟨fun eq => apart (eq ▸ edge), ?_⟩,edge⟩
  exact (f.site_mem_placed tri pin jx vj).2 (fun eq => miss (eq ▸ edge))
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def CoversExcept (G : SimpleGraph V) (X : Finset V) (K : V → Finset V)
    (p : V → V) (ex : Option (V × V)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∀ a ∈ K i, ∀ b ∈ K j, G.Adj a b →
    a = p i ∨ b = p j ∨ ex = some (a,b) ∨ ex = some (b,a)
private abbrev ChoiceOn (Z : Finset V) (K : V → Finset V) (p : V → V) :=
  ∀ j ∈ Z, p j ∈ K j
private def LeafLink (G : SimpleGraph V) (K : V → Finset V) (Z : Finset V)
    (t a m b : V) : Prop :=
  ∀ j ∈ Z.erase t, ∀ x ∈ K t, ∀ y ∈ K j, G.Adj x y →
    j = m ∧ x = a ∧ y = b
private lemma leafPorts {A B X Z : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    (sub : Z ⊆ X) (hn : Z.Nonempty) :
    ∃ t ∈ Z, ∃ a ∈ K t, ∃ m b, (m ∈ Z.erase t → b ∈ K m) ∧ LeafLink G K Z t a m b := by
  classical
  obtain ⟨t,ht,leaf⟩ := f.forest Z sub hn
  by_cases e : ∃ m ∈ Z.erase t, Joined G (K t) (K m)
  · obtain ⟨m,hm,a,ha,b,hb,ab⟩ := e
    refine ⟨t,ht,a,ha,m,b,fun _ => hb,?_⟩
    intro j hj x hx y hy xy
    have eq := leaf j (mem_of_mem_erase hj) m (mem_of_mem_erase hm) (ne_of_mem_erase hj)
      (ne_of_mem_erase hm) ⟨x,hx,y,hy,xy⟩ ⟨a,ha,b,hb,ab⟩
    subst j
    exact ⟨rfl,((f.record t (sub ht)).pack tri (f.record m (sub (mem_of_mem_erase hm)))
      (ne_of_mem_erase hm).symm).2 x hx y hy a ha b hb xy ab⟩
  · refine ⟨t,ht,t,(f.record t (sub ht)).mem,t,t,by simp,?_⟩
    intro j hj x hx y hy xy
    exact (e ⟨j,hj,x,hx,y,hy,xy⟩).elim
omit [Fintype V] in
private lemma extendChoice {Z : Finset V} {K : V → Finset V} {t a : V} {p : V → V}
    (old : ChoiceOn (Z.erase t) K p) (ha : a ∈ K t) : ChoiceOn Z K (Function.update p t a) := by
  intro j hj
  by_cases eq : j = t
  · simpa [eq, Function.update_self] using ha
  · simpa [Function.update_of_ne eq] using old j (mem_erase.mpr ⟨eq,hj⟩)
omit [Fintype V] [DecidableRel G.Adj] in
private lemma extendCover {Z : Finset V} {K : V → Finset V} {t v : V} {p : V → V}
    {ex : Option (V × V)} (old : CoversExcept G (Z.erase t) K p ex)
    (link : ∀ j ∈ Z.erase t, ∀ a ∈ K t, ∀ b ∈ K j, G.Adj a b →
      a = v ∨ b = p j ∨ ex = some (a,b) ∨ ex = some (b,a)) :
    CoversExcept G Z K (Function.update p t v) ex := by
  intro i hi j hj ne a ha b hb ab
  by_cases it : i = t
  · subst i
    simpa [Function.update_self, Function.update_of_ne ne.symm] using
      link j (mem_erase.mpr ⟨ne.symm,hj⟩) a ha b hb ab
  by_cases jt : j = t
  · subst j
    simp only [Function.update_self, Function.update_of_ne it]
    rcases link i (mem_erase.mpr ⟨it,hi⟩) b hb a ha ab.symm with h|h|h|h <;> tauto
  · simpa [Function.update_of_ne it, Function.update_of_ne jt] using
      old i (mem_erase.mpr ⟨it,hi⟩) j (mem_erase.mpr ⟨jt,hj⟩) ne a ha b hb ab
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma permitException {Z : Finset V} {K : V → Finset V} {p : V → V}
    (h : CoversExcept G Z K p none) (ex : Option (V × V)) : CoversExcept G Z K p ex := by
  intro i hi j hj ne a ha b hb ab
  have old := h i hi j hj ne a ha b hb ab
  simp at old
  tauto
private lemma coverOneOn {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (Z : Finset V) :
    ∀ (sub : Z ⊆ X) (i u : V), (i ∈ Z → u ∈ K i) →
    ∃ p, ChoiceOn Z K p ∧ (i ∈ Z → p i = u) ∧ CoversExcept G Z K p none := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    intro sub i u hu
    by_cases empty : Z = ∅
    · subst Z; exact ⟨id,by simp [ChoiceOn],by simp,by simp [CoversExcept]⟩
    obtain ⟨t,ht,a,ha,m,b,mb,link⟩ := leafPorts tri f sub (Finset.nonempty_iff_ne_empty.mpr empty)
    have smaller := ih (Z.erase t) (erase_ssubset ht) ((erase_subset _ _).trans sub)
    by_cases it : i = t
    · subst i
      obtain ⟨p,valid,hit,cover⟩ := smaller m b mb
      refine ⟨_,extendChoice valid (hu ht),by simp,extendCover cover ?_⟩
      intro j hj x hx y hy xy
      obtain ⟨rfl,_,rfl⟩ := link j hj x hx y hy xy
      exact Or.inr (Or.inl (hit hj).symm)
    · obtain ⟨p,valid,hit,cover⟩ := smaller i u (fun h => hu (mem_of_mem_erase h))
      refine ⟨_,extendChoice valid ha,fun h => ?_,extendCover cover ?_⟩
      · simpa [Function.update_of_ne it] using hit (mem_erase.mpr ⟨it,h⟩)
      · intro j hj x hx y hy xy
        exact Or.inl (link j hj x hx y hy xy).2.1
theorem SliceForest.onePinCover {A B X : Finset V} {K : V → Finset V} {i u : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (hi : i ∈ X) (hu : u ∈ K i) :
    ∃ p, (∀ j ∈ X, p j ∈ K j) ∧ p i = u ∧ CoversExcept G X K p none := by
  obtain ⟨p,valid,hit,cover⟩ := coverOneOn tri f X Subset.rfl i u (fun _ => hu)
  exact ⟨p,valid,hit hi,cover⟩
private lemma coverTwoOn {A B X : Finset V} {K : V → Finset V} {i j u v : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (ne : i ≠ j)
    (hu : u ∈ K i) (hv : v ∈ K j) (Z : Finset V) :
    ∀ (sub : Z ⊆ X), i ∈ Z → j ∈ Z →
    ∃ p ex, ChoiceOn Z K p ∧ p i = u ∧ p j = v ∧ CoversExcept G Z K p ex := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    intro sub hi hj
    obtain ⟨t,ht,a,ha,m,b,_,link⟩ := leafPorts tri f sub ⟨i,hi⟩
    have sub' := (erase_subset t Z).trans sub
    have pay {p : V → V} {w : V} (cover : CoversExcept G (Z.erase t) K p none) :
        CoversExcept G Z K (Function.update p t w) (some (a,b)) := by
      apply extendCover (permitException cover _)
      intro k hk x hx y hy xy
      obtain ⟨_,rfl,rfl⟩ := link k hk x hx y hy xy
      exact Or.inr (Or.inr (Or.inl rfl))
    by_cases it : i = t
    · subst i
      have j' := mem_erase.mpr ⟨ne.symm,hj⟩
      obtain ⟨p,valid,hit,cover⟩ := coverOneOn tri f _ sub' j v (fun _ => hv)
      exact ⟨_,_,extendChoice valid hu,by simp,by simpa [Function.update_of_ne ne.symm] using hit j',pay cover⟩
    by_cases jt : j = t
    · subst j
      have i' := mem_erase.mpr ⟨ne,hi⟩
      obtain ⟨p,valid,hit,cover⟩ := coverOneOn tri f _ sub' i u (fun _ => hu)
      exact ⟨_,_,extendChoice valid hv,by simpa [Function.update_of_ne ne] using hit i',by simp,pay cover⟩
    obtain ⟨p,ex,valid,h1,h2,cover⟩ := ih _ (erase_ssubset ht) sub'
      (mem_erase.mpr ⟨it,hi⟩) (mem_erase.mpr ⟨jt,hj⟩)
    refine ⟨_,ex,extendChoice valid ha,by simpa [Function.update_of_ne it] using h1,
      by simpa [Function.update_of_ne jt] using h2,extendCover cover ?_⟩
    intro k hk x hx y hy xy
    exact Or.inl (link k hk x hx y hy xy).2.1
theorem SliceForest.twoPinCoverExcept {A B X : Finset V} {K : V → Finset V} {i j u v : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j) (hu : u ∈ K i) (hv : v ∈ K j) :
    ∃ p ex, (∀ k ∈ X, p k ∈ K k) ∧ p i = u ∧ p j = v ∧ CoversExcept G X K p ex :=
  coverTwoOn tri f ne hu hv X Subset.rfl hi hj
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
theorem independentPunctureCost (U O : Finset V) (sub : O ⊆ U)
    (ind : ∀ x ∈ O, ∀ y ∈ O, ¬ H.Adj x y) (reg : ∀ x ∈ O, dg H U x = 2) :
    sdeg H U = sdeg H (U \ O) + 4 * O.card := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | @insert x O hx ih =>
    have small : O ⊆ insert x O := subset_insert _ _
    have xu := sub (mem_insert_self _ _)
    have xs : x ∈ U \ O := mem_sdiff.mpr ⟨xu,hx⟩
    have nd : nbr H (U \ O) x = nbr H U x := by
      apply Subset.antisymm (nbr_mono sdiff_subset _)
      intro v hv
      obtain ⟨vu,e⟩ := mem_nbr.mp hv
      exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨vu,fun vo => ind x (mem_insert_self _ _) v (small vo) e⟩,e⟩
    have d : dg H (U \ O) x = 2 := by simpa [dg,nd] using reg x (mem_insert_self _ _)
    have erase : (U \ O).erase x = U \ insert x O := by ext v; simp; tauto
    have del := sdeg_erase (G := H) xs
    rw [d,erase] at del
    have prior := ih (small.trans sub) (fun a ha b hb => ind a (small ha) b (small hb))
      (fun a ha => reg a (small ha))
    rw [card_insert_of_notMem hx]
    omega
private def arcs (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ((_ : V) × V) := S.sigma (nbr G S)
omit [Fintype V] [DecidableEq V] in
private lemma arcsCard (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (arcs S G).card = sdeg G S := by simp [arcs,sdeg,dg]
theorem occupiedBridgeCost (S : Finset V) (ex : Option (V × V))
    (edges : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b →
      H.Adj a b ∨ ex = some (a,b) ∨ ex = some (b,a)) :
    sdeg G S ≤ sdeg H S + (if ex.isSome then 2 else 0) := by
  classical
  rw [← arcsCard,← arcsCard]
  cases ex with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    apply card_le_card
    rintro ⟨a,b⟩ hb
    obtain ⟨ha,hn⟩ := mem_sigma.mp hb
    obtain ⟨hs,e⟩ := mem_nbr.mp hn
    exact mem_sigma.mpr ⟨ha,mem_nbr.mpr ⟨hs,by simpa using edges a ha b hs e⟩⟩
  | some e =>
    obtain ⟨x,y⟩ := e
    let D := arcs S H
    let a : (i : V) × V := ⟨x,y⟩
    let b : (i : V) × V := ⟨y,x⟩
    have sub : arcs S G ⊆ insert a (insert b D) := by
      rintro ⟨v,w⟩ h
      obtain ⟨vs,wn⟩ := mem_sigma.mp h
      obtain ⟨ws,ed⟩ := mem_nbr.mp wn
      rcases edges v vs w ws ed with ok | eq | eq
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_sigma.mpr ⟨vs,mem_nbr.mpr ⟨ws,ok⟩⟩))
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact mem_insert_self _ _
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact mem_insert_of_mem (mem_insert_self _ _)
    have sz := card_le_card sub
    have s1 := card_insert_le a (insert b D)
    have s2 := card_insert_le b D
    change (arcs S G).card ≤ D.card + 2
    omega
theorem SliceForest.repunctureCost {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    (p : V → V) (hp : ∀ i ∈ X, p i ∈ K i) {ex : Option (V × V)}
    (cover : CoversExcept G X K p ex) :
    sdeg G (placed A X p) ≤ sdeg G A + (if ex.isSome then 2 else 0) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ∀ i ∈ X, x ∈ K i ↔ y ∈ K i
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun i ix => (h.2 i ix).symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  let U := A ∪ X
  have same {i x y} (ix : i ∈ X) (xi : x ∈ K i) (yi : y ∈ K i) :
      ∀ j ∈ X, x ∈ K j ↔ y ∈ K j := by
    intro j jx
    by_cases eq : i = j
    · subst j; exact ⟨fun _ => yi,fun _ => xi⟩
    · have dis := ((f.record i ix).pack tri (f.record j jx) eq).1
      exact ⟨fun xj => (disjoint_left.mp dis xi xj).elim,fun yj => (disjoint_left.mp dis yi yj).elim⟩
  have cost {q : V → V} (pin : ∀ i ∈ X, q i ∈ K i) :
      sdeg H U = sdeg H (placed A X q) + 4 * X.card := by
    have inj : Set.InjOn q (X : Set V) := by
      intro i ix j jx eq
      by_contra ne
      exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) ne).1 (pin i ix) (eq ▸ pin j jx)
    rw [← card_image_of_injOn inj]
    apply independentPunctureCost
    · intro v hv
      obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
      exact f.siteInSpan tri ix (pin i ix)
    · intro v hv w hw ed
      obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
      obtain ⟨j,jx,rfl⟩ := mem_image.mp hw
      by_cases eq : i = j
      · subst i; exact (noloop _) ed
      · exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) eq).1
          ((ed.2 i ix).mp (pin i ix)) (pin j jx)
    · intro v hv
      obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
      have N : nbr H U (q i) = nbr G (K i) (q i) := by
        ext w
        simp only [mem_nbr]
        exact ⟨fun h => ⟨(h.2.2 i ix).mp (pin i ix),h.2.1⟩,
          fun h => ⟨f.siteInSpan tri ix h.1,h.2,same ix (pin i ix) h.1⟩⟩
      simpa only [dg,N] using (f.record i ix).reg (pin i ix)
  have identity : placed A X id = A := by
    ext v
    simp only [placed,image_id,mem_sdiff,mem_union]
    constructor
    · exact fun h => h.1.resolve_right h.2
    · exact fun va => ⟨Or.inl va,fun vx => (f.record v vx).hole.1 va⟩
  have ca := cost (q := id) (fun i ix => (f.record i ix).mem)
  rw [identity] at ca
  have cp := cost hp
  have base : sdeg H A ≤ sdeg G A := by
    apply sum_le_sum
    intro v _
    apply card_le_card
    intro w hw
    exact mem_nbr.mpr ⟨(mem_nbr.mp hw).1,(mem_nbr.mp hw).2.1⟩
  have locate {i a b : V} (ix : i ∈ X) (ai : a ∈ K i) (bu : b ∈ U)
      (e : G.Adj a b) : ∃ j ∈ X, b ∈ K j := by
    rcases mem_union.mp bu with ba | bx
    · by_cases eq : a = i
      · subst a; exact f.contacts i ix b ba e
      · exact ⟨i,ix,mem_of_mem_erase (((f.record i ix).comp tri).2.2.1
          a (mem_erase.mpr ⟨eq,ai⟩) b ba e)⟩
    · exact ⟨b,bx,(f.record b bx).mem⟩
  have covered {i a b : V} (ix : i ∈ X) (ai : a ∈ K i) (bi : b ∉ K i)
      (ap : a ∈ placed A X p) (bp : b ∈ placed A X p) (e : G.Adj a b) :
      ex = some (a,b) ∨ ex = some (b,a) := by
    obtain ⟨j,jx,bj⟩ := locate ix ai (mem_sdiff.mp bp).1 e
    have ne : i ≠ j := fun eq => bi (eq ▸ bj)
    rcases cover i ix j jx ne a ai b bj e with h | h | h | h
    · exact ((mem_sdiff.mp ap).2 (h ▸ mem_image_of_mem p ix)).elim
    · exact ((mem_sdiff.mp bp).2 (h ▸ mem_image_of_mem p jx)).elim
    · exact Or.inl h
    · exact Or.inr h
  have candidate := occupiedBridgeCost (G := G) (H := H) (placed A X p) ex (by
    intro a ap b bp e
    by_cases one : ∀ i ∈ X, a ∈ K i ↔ b ∈ K i
    · exact Or.inl ⟨e,one⟩
    right
    obtain ⟨i,hi⟩ := not_forall.mp one
    obtain ⟨ix,h⟩ := Classical.not_imp.mp hi
    by_cases ai : a ∈ K i
    · exact covered ix ai (fun bi => h ⟨fun _ => bi,fun _ => ai⟩) ap bp e
    · have bi : b ∈ K i := by by_contra bn; exact h (iff_of_false ai bn)
      exact (covered ix bi ai bp ap e.symm).symm)
  omega
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma SliceForest.unionClosed {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {x y : V} (hx : x ∈ X.biUnion K) (hy : y ∈ A ∪ X) (e : G.Adj x y) :
    y ∈ X.biUnion K := by
  obtain ⟨i,ix,xi⟩ := mem_biUnion.mp hx
  rcases mem_union.mp hy with ya | yx
  · by_cases eq : x = i
    · exact mem_biUnion.mpr (f.contacts i ix y ya (eq ▸ e))
    · have inP := ((f.record i ix).comp tri).2.2.1 x (mem_erase.mpr ⟨eq,xi⟩) y ya e
      exact mem_biUnion.mpr ⟨i,ix,mem_of_mem_erase inP⟩
  · exact mem_biUnion.mpr ⟨y,yx,(f.record y yx).mem⟩
theorem branchFourthContact {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) {i s j k a b d : V}
    (ix : i ∈ X) (si : s ∈ K i) (jy : j ∈ Y) (ky : k ∈ Y) (jk : j ≠ k)
    (aj : a ∈ L j) (bj : b ∈ L j) (dk : d ∈ L k) (ab : a ≠ b)
    (sa : G.Adj s a) (sb : G.Adj s b) (sd : G.Adj s d) :
    ∃ w ∈ L j ∪ L k, w ∉ ({a,b,d} : Finset V) ∧ G.Adj s w ∧
      nbr G (B ∪ Y) s = {a,b,d,w} := by
  classical
  let N := nbr G (B ∪ Y) s
  let Z : Finset V := {a,b,d}
  have dis := f.spanDisjoint o
  have apart := ((f.right.record j jy).pack tri (f.right.record k ky) jk).1
  have ad : a ≠ d := fun h => disjoint_left.mp apart aj (h ▸ dk)
  have bd : b ≠ d := fun h => disjoint_left.mp apart bj (h ▸ dk)
  have sizeZ : Z.card = 3 := by simp [Z,ab,ad,bd]
  have sub : Z ⊆ N := by
    intro u hu
    simp only [Z,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri jy aj,sa⟩
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri jy bj,sb⟩
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri ky dk,sd⟩
  have budget : N.card ≤ 4 := by
    have sep : Disjoint (nbr G (K i) s) N := dis.mono
      ((nbr_subset _ _).trans (fun _ h => f.left.siteInSpan tri ix h)) (nbr_subset _ _)
    have H := card_le_card (union_subset (nbr_mono (G := G) (subset_univ (K i)) s)
      (nbr_mono (G := G) (subset_univ (B ∪ Y)) s))
    rw [card_union_of_disjoint sep] at H
    have inside := (f.left.record i ix).reg si
    change (nbr G (K i) s).card = 2 at inside
    have high := cap s
    change (nbr G univ s).card ≤ 6 at high
    change (nbr G (K i) s).card + N.card ≤ (nbr G univ s).card at H
    omega
  have leftOver : (N \ Z).card ≤ 1 := by rw [card_sdiff_of_subset sub,sizeZ]; omega
  let F := Y.biUnion L
  have newContact : ∃ w ∈ F, w ∈ N \ Z := by
    by_contra! none
    let p := Function.update id i s
    let q (l : V) := if l = j then a else if l = k then d else l
    have pa : ∀ l ∈ X, p l ∈ K l := by
      intro l lx
      by_cases eq : l = i
      · simpa [p,eq] using si
      · simpa [p,Function.update_of_ne eq] using (f.left.record l lx).mem
    have qb : ∀ l ∈ Y, q l ∈ L l := by
      intro l ly
      by_cases lj : l = j
      · simpa [q,lj] using aj
      · by_cases lk : l = k
        · simpa [q,lk,Ne.symm jk] using dk
        · simpa [q,lj,lk] using (f.right.record l ly).mem
    let P := placed A X p
    let Q := placed B Y q
    have feas := f.placementFeas o p q pa qb
    have order := congrArg₂ Nat.add (f.left.placementCard tri p pa) (f.right.placementCard tri q qb)
    have sp : s ∉ P := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,ix,by simp [p]⟩)
    have sq : s ∉ Q := fun h => disjoint_left.mp dis (f.left.siteInSpan tri ix si) (mem_sdiff.mp h).1
    have aq : a ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨j,jy,by simp [q]⟩)
    have dq : d ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨k,ky,by simp [q,Ne.symm jk]⟩)
    have zf : Z ⊆ F := by
      intro u hu
      simp only [Z,mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨j,jy,aj⟩
      · exact mem_biUnion.mpr ⟨j,jy,bj⟩
      · exact mem_biUnion.mpr ⟨k,ky,dk⟩
    have insertable : Bip G (insert s Q) := by
      apply bipInsertOfSparseContacts feas.2.2
      intro D comp
      have inN {v : V} (h : v ∈ nbr G D s) : v ∈ N :=
        mem_nbr.mpr ⟨(mem_sdiff.mp (comp.2.1 (mem_nbr.mp h).1)).1,(mem_nbr.mp h).2⟩
      by_cases touch : ∃ v ∈ D, v ∈ F
      · obtain ⟨v,vd,vf⟩ := touch
        have inF {w} (wd : w ∈ D) : w ∈ F := by
          apply reach_stays (X := D) (D := F) (fun x xf y yd e =>
            f.right.unionClosed tri xf (mem_sdiff.mp (comp.2.1 yd)).1 e) (comp.2.2.2 v vd w wd) vf
        apply le_trans (card_le_card (show nbr G D s ⊆ {b} from ?_)) (by simp)
        intro w hw
        have wf := inF (mem_nbr.mp hw).1
        have wz : w ∈ Z := by
          by_contra wz
          exact none w wf (mem_sdiff.mpr ⟨inN hw,wz⟩)
        have wq := comp.2.1 (mem_nbr.mp hw).1
        simp only [Z,mem_insert,mem_singleton] at wz
        exact mem_singleton.mpr (wz.elim (fun h => (aq (h ▸ wq)).elim)
          (fun h => h.resolve_right (fun e => dq (e ▸ wq))))
      · apply le_trans (card_le_card (show nbr G D s ⊆ N \ Z from ?_)) leftOver
        intro w hw
        exact mem_sdiff.mpr ⟨inN hw,fun wz => touch ⟨w,(mem_nbr.mp hw).1,zf wz⟩⟩
    have augmented : Feas G P (insert s Q) :=
      ⟨disjoint_insert_right.mpr ⟨sp,feas.1⟩,feas.2.1,insertable⟩
    have excess := (o.2 _ _ augmented).1
    rw [card_insert_of_notMem sq] at excess
    change P.card + Q.card = A.card + B.card at order
    omega
  obtain ⟨w,wf,wr⟩ := newContact
  obtain ⟨wn,wz⟩ := mem_sdiff.mp wr
  obtain ⟨l,ly,wl⟩ := mem_biUnion.mp wf
  have touched {h v : V} (hy : h ∈ Y) (vh : v ∈ L h) (sv : G.Adj s v) :
      h ∈ Y.filter (fun t => 0 < dg G (L t) s) :=
    mem_filter.mpr ⟨hy,card_pos.mpr ⟨v,mem_nbr.mpr ⟨vh,sv⟩⟩⟩
  have located : l = j ∨ l = k := by
    by_contra! neither
    have subH : ({l,j,k} : Finset V) ⊆ Y.filter (fun t => 0 < dg G (L t) s) := by
      exact insert_subset (touched ly wl (mem_nbr.mp wn).2)
        (insert_subset (touched jy aj sa) (singleton_subset_iff.mpr (touched ky dk sd)))
    have three := card_le_card subH
    simp [neither.1,neither.2,jk] at three
    have few := forestOppositePartCap tri cap o f ix si
    omega
  refine ⟨w,located.elim (fun e => mem_union_left _ (e ▸ wl))
    (fun e => mem_union_right _ (e ▸ wl)),wz,(mem_nbr.mp wn).2,?_⟩
  have eq := eq_of_subset_of_card_le (insert_subset wn sub)
    (show N.card ≤ (insert w Z).card by rw [card_insert_of_notMem wz,sizeZ]; exact budget)
  change N = {a,b,d,w}
  rw [← eq]
  ext v
  simp only [Z,mem_insert,mem_singleton]
  tauto
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
private lemma degreeOnTwoEdges {a b c d : V} (tri : ReedResearch.NoTriangle G)
    (ab : G.Adj a b) (cd : G.Adj c d) (s : V) :
    dg G ({a,b} ∪ {c,d}) s ≤ 2 := by
  classical
  have single {x y : V} (xy : G.Adj x y) : (nbr G {x,y} s).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pm,sp⟩ := mem_nbr.mp hp
    obtain ⟨qm,sq⟩ := mem_nbr.mp hq
    simp only [mem_insert,mem_singleton] at pm qm
    rcases pm with rfl | rfl <;> rcases qm with rfl | rfl
    · rfl
    · exact (tri _ _ _ sp xy sq).elim
    · exact (tri _ _ _ sq xy sp).elim
    · rfl
  have deg : nbr G ({a,b} ∪ {c,d}) s = nbr G {a,b} s ∪ nbr G {c,d} s := by
    ext u; simp only [mem_union,mem_nbr]; tauto
  change (nbr G _ s).card ≤ 2
  rw [deg]
  exact (card_union_le _ _).trans (by have := single ab; have := single cd; omega)
theorem fourSitesAwayPort {C : Finset V} (tri : ReedResearch.NoTriangle G)
    (odd : ¬ Bip G C) (reg : ∀ u ∈ C, dg G C u = 2) (p : V) :
    ∃ T ⊆ C.erase p, T.card = 4 ∧ ∀ s : V, dg G T s ≤ 2 := by
  classical
  have matching : ∃ a ∈ C.erase p, ∃ b ∈ C.erase p, ∃ c ∈ C.erase p, ∃ d ∈ C.erase p,
      G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    by_cases pc : p ∈ C
    · obtain ⟨a,ha,_⟩ := exists_mem_ne (show 2 ≤ (nbr G C p).card from (reg p pc).ge) p
      obtain ⟨ac,pa⟩ := mem_nbr.mp ha
      obtain ⟨b,hb,bp⟩ := exists_mem_ne (show 2 ≤ (nbr G C a).card from (reg a ac).ge) p
      obtain ⟨bc,ab⟩ := mem_nbr.mp hb
      have eqN : ({p,b} : Finset V) = nbr G C a := by
        apply eq_of_subset_of_card_le
        · exact insert_subset (mem_nbr.mpr ⟨pc,pa.symm⟩) (singleton_subset_iff.mpr hb)
        · rw [card_pair bp.symm]; exact (reg a ac).le
      obtain ⟨c,cc,d,dc,cd,cp,cb,dp,db⟩ := edgeAwayTwoSites tri odd p b
      have away {x : V} (xc : x ∈ C) (xp : x ≠ p) (xb : x ≠ b) : ¬ G.Adj a x := by
        intro ax
        have : x ∈ nbr G C a := mem_nbr.mpr ⟨xc,ax⟩
        rw [← eqN] at this
        simpa [xp,xb] using this
      refine ⟨a,mem_erase.mpr ⟨pa.ne.symm,ac⟩,b,mem_erase.mpr ⟨bp,bc⟩,
        c,mem_erase.mpr ⟨cp,cc⟩,d,mem_erase.mpr ⟨dp,dc⟩,ab,cd,?_,?_,cb.symm,db.symm⟩
      · rintro rfl; exact away dc dp db cd
      · rintro rfl; exact away cc cp cb cd.symm
    · obtain ⟨a,ac,b,bc,ab,ap,_,bp,_⟩ := edgeAwayTwoSites tri odd p p
      obtain ⟨c,cc,d,dc,cd,ca,cb,da,db⟩ := edgeAwayTwoSites tri odd a b
      exact ⟨a,mem_erase.mpr ⟨ap,ac⟩,b,mem_erase.mpr ⟨bp,bc⟩,
        c,mem_erase.mpr ⟨fun e => pc (e ▸ cc),cc⟩,d,mem_erase.mpr ⟨fun e => pc (e ▸ dc),dc⟩,
        ab,cd,ca.symm,da.symm,cb.symm,db.symm⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,ac,ad,bc,bd⟩ := matching
  refine ⟨{a,b} ∪ {c,d},union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
    (insert_subset hc (singleton_subset_iff.mpr hd)),?_,degreeOnTwoEdges tri ab cd⟩
  have dis : Disjoint ({a,b} : Finset V) {c,d} := by simp [ac.symm,ad.symm,bc.symm,bd.symm]
  rw [card_union_of_disjoint dis, card_pair ab.ne, card_pair cd.ne]
theorem fourSiteDomination (p : V → I) (S D : Finset I) (X : Finset V)
    (sub : D ⊆ S) (four : ∀ i ∈ D, (univ.filter fun v => p v = i).card = 4)
    (dom : ∀ v : V, p v ∈ D → ∃ w ∈ X, G.Adj w v)
    (cap : ∀ w ∈ X, dg G (univ.filter fun v => p v ∈ S) w ≤ 2) :
    2 * D.card ≤ X.card := by
  classical
  let B (i : I) := univ.filter fun v : V => p v = i
  let U := univ.filter fun v : V => p v ∈ S
  have unionSize : (D.biUnion B).card = 4 * D.card := by
    rw [card_biUnion]
    · calc
        ∑ i ∈ D, (B i).card = ∑ _i ∈ D, 4 := sum_congr rfl fun i hi => four i hi
        _ = _ := by simp [Nat.mul_comm]
    · intro i _ j _ ne
      apply disjoint_left.mpr
      intro v vi vj
      exact ne ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)
  have cover : D.biUnion B ⊆ X.biUnion (fun w => nbr G U w) := by
    intro v hv
    obtain ⟨i,id,vi⟩ := mem_biUnion.mp hv
    have eq := (mem_filter.mp vi).2
    have pv : p v ∈ D := eq ▸ id
    obtain ⟨w,wx,wv⟩ := dom v pv
    exact mem_biUnion.mpr ⟨w,wx,mem_nbr.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub pv⟩,wv⟩⟩
  have budget : (X.biUnion (fun w => nbr G U w)).card ≤ 2 * X.card := by
    calc _ ≤ ∑ w ∈ X, (nbr G U w).card := card_biUnion_le
         _ ≤ ∑ _w ∈ X, 2 := sum_le_sum fun w wx => cap w wx
         _ = _ := by simp [Nat.mul_comm]
  have count := (card_le_card cover).trans budget
  rw [unionSize] at count
  omega
end ClosureResearch
namespace ClosureResearch
open Finset
variable {V I P : Type*} [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype P] [DecidableEq P]
private def InRegion (p : V → I) (a : I) (name : P → I) (J : Finset P) (v : V) :=
  p v = a ∨ ∃ j ∈ J, p v = name j
private def Avoids (G : SimpleGraph V) (v : V) (D : Finset V) :=
  ∀ d ∈ D, ¬ G.Adj v d
omit [DecidableEq I] in
private theorem searchDomination (G : SimpleGraph V) (p : V → I) (a : I) (name : P → I)
    (J : Finset P) (X : Finset V) (r : P → V) (pool : (P → V) → Prop)
    (active : pool r) (coords : ∀ s, pool s → ∀ i, p (s i) = name i)
    (agree : ∀ s, pool s → ∀ j ∈ J, s j = r j)
    (swap : ∀ s, pool s → ∀ j ∉ J, ∀ w, p w = name j →
      (∀ i, ¬ G.Adj w (s i)) → Avoids G w X → pool (Function.update s j w))
    (blocked : ∀ s, pool s → ∀ w, InRegion p a name J w →
      Avoids G w (X ∪ J.image r) → ∃ i, G.Adj w (s i))
    (size : X.card ≤ J.card) (inside : ∀ x ∈ X, InRegion p a name J x) :
    ∃ K : Finset P, ∃ D : Finset V, D.card ≤ 2 * K.card ∧
      (∀ d ∈ D, InRegion p a name K d) ∧
      ∀ w, InRegion p a name K w → ∃ d ∈ D, G.Adj w d := by
  classical
  let D := X ∪ J.image r
  by_cases dom : ∀ w, InRegion p a name J w → ∃ d ∈ D, G.Adj w d
  · refine ⟨J,D,?_,?_,dom⟩
    · have h₁ := card_union_le X (J.image r)
      have h₂ := card_image_le (s := J) (f := r)
      dsimp [D]
      omega
    · intro d hd
      rcases mem_union.mp hd with hx | hy
      · exact inside d hx
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        exact Or.inr ⟨i,hi,coords r active i⟩
  push Not at dom
  obtain ⟨x,xreg,hx⟩ := dom
  have xaway : Avoids G x D := hx
  let hits (s : P → V) := univ.filter fun i => G.Adj x (s i)
  let F := univ.filter pool
  obtain ⟨t,ht,hmin⟩ := F.exists_min_image (fun s => (hits s).card)
    ⟨r,mem_filter.mpr ⟨mem_univ _,active⟩⟩
  have tpool : pool t := (mem_filter.mp ht).2
  let Z := hits t
  let K := J ∪ Z
  let X' := insert x X
  let pool' (s : P → V) := pool s ∧ hits s = Z ∧ ∀ j ∈ Z, s j = t j
  have tp' : pool' t := ⟨tpool,rfl,fun _ _ => rfl⟩
  have incl : J ⊆ K := subset_union_left
  have regIncl {w : V} (h : InRegion p a name J w) : InRegion p a name K w := by
    rcases h with ha | ⟨j,hj,hh⟩
    · exact Or.inl ha
    · exact Or.inr ⟨j,incl hj,hh⟩
  have more : J.card < K.card := by
    obtain ⟨j,hj⟩ := blocked t tpool x xreg xaway
    have jin : j ∈ Z := mem_filter.mpr ⟨mem_univ _,hj⟩
    have jout : j ∉ J := by
      intro old
      exact xaway (r j) (mem_union_right _ (mem_image_of_mem r old))
        (agree t tpool j old ▸ hj)
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl, fun eq =>
      jout (eq ▸ mem_union_right _ jin)⟩)
  have oldD : D ⊆ X' ∪ K.image t := by
    intro d hd
    rcases mem_union.mp hd with hd | hd
    · exact mem_union_left _ (mem_insert_of_mem hd)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      rw [← agree t tpool j hj]
      exact mem_union_right _ (mem_image_of_mem t (incl hj))
  refine searchDomination G p a name K X' t pool' tp' (fun s hs => coords s hs.1) ?_ ?_ ?_ ?_ ?_
  · intro s hs j hj
    rcases mem_union.mp hj with old | new
    · exact (agree s hs.1 j old).trans (agree t tpool j old).symm
    · exact hs.2.2 j new
  · intro s hs j hj w hw miss avoid
    have old : j ∉ J := fun h => hj (incl h)
    have new : j ∉ Z := fun h => hj (mem_union_right _ h)
    have wx : ¬ G.Adj x w := fun e => avoid x (mem_insert_self ..) e.symm
    refine ⟨swap s hs.1 j old w hw miss (fun d hd => avoid d (mem_insert_of_mem hd)),?_,?_⟩
    · ext i
      by_cases eq : i = j
      · subst i
        simp [hits,wx,new]
      · simpa [hits,Function.update_of_ne eq] using
          (Finset.ext_iff.mp hs.2.1 i)
    · intro i hi
      rw [Function.update_of_ne (fun (e : i = j) => new (e ▸ hi))]
      exact hs.2.2 i hi
  · intro s hs w wreg avoid
    by_cases old : InRegion p a name J w
    · exact blocked s hs.1 w old (fun d hd => avoid d (oldD hd))
    obtain ⟨j,hj,hw⟩ := wreg.resolve_left (fun e => old (Or.inl e))
    have jout : j ∉ J := fun h => old (Or.inr ⟨j,h,hw⟩)
    have jz : j ∈ Z := (mem_union.mp hj).resolve_left jout
    by_contra! miss
    let u := Function.update s j w
    have upool : pool u := swap s hs.1 j jout w hw miss
      (fun d hd => avoid d (mem_union_left _ (mem_insert_of_mem hd)))
    have wx : ¬ G.Adj x w := fun e => avoid x (mem_union_left _ (mem_insert_self ..)) e.symm
    have fewer : hits u = Z.erase j := by
      ext i
      by_cases eq : i = j
      · subst i
        simp [hits,u,wx]
      · simpa [hits,u,Function.update_of_ne eq,eq] using (Finset.ext_iff.mp hs.2.1 i)
    have lo := hmin u (mem_filter.mpr ⟨mem_univ _,upool⟩)
    change Z.card ≤ (hits u).card at lo
    rw [fewer] at lo
    exact (not_le_of_gt (card_lt_card (erase_ssubset jz))) lo
  · have hin := card_insert_le x X
    dsimp [X']
    omega
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact regIncl xreg
    · exact regIncl (inside _ hw)
termination_by Fintype.card P - J.card
decreasing_by
  change Fintype.card P - K.card < Fintype.card P - J.card
  have bound := Finset.card_le_univ K
  omega
private def Reps (G : SimpleGraph V) (p : V → I) (T : Finset I) (r : T → V) :=
  (∀ i, p (r i) = i.val) ∧ ∀ i j, ¬ G.Adj (r i) (r j)
omit [Fintype V] [DecidableEq V] in
private lemma insertRep (G : SimpleGraph V) (p : V → I) (T : Finset I) (a : I)
    (s : T → V) (ok : Reps G p T s) (w : V) (hw : p w = a)
    (miss : ∀ i, ¬ G.Adj w (s i)) :
    ∃ r, Reps G p (insert a T) r := by
  classical
  let r (i : ↥(insert a T)) := if h : i.val ∈ T then s ⟨i.val,h⟩ else w
  refine ⟨r,?_,?_⟩
  · intro i
    by_cases h : i.val ∈ T
    · simpa [r,h] using ok.1 ⟨i.val,h⟩
    · simpa [r,h] using hw.trans ((mem_insert.mp i.property).resolve_right h).symm
  · intro i j
    by_cases h : i.val ∈ T <;> by_cases k : j.val ∈ T
    · simpa [r,h,k] using ok.2 ⟨_,h⟩ ⟨_,k⟩
    · simpa [r,h,k] using fun e => miss ⟨_,h⟩ (G.adj_symm e)
    · simpa [r,h,k] using miss ⟨_,k⟩
    · simp [r,h,k]
private def HaxellBound (G : SimpleGraph V) (p : V → I) (T : Finset I) :=
  ∀ S ⊆ T, S.Nonempty → ∀ D : Finset V, (∀ d ∈ D, p d ∈ S) →
    (∀ w, p w ∈ S → ∃ d ∈ D, G.Adj w d) → 2 * (S.card - 1) < D.card
private lemma transversalReps (G : SimpleGraph V) (p : V → I) (T : Finset I) :
    HaxellBound G p T → ∃ r, Reps G p T r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun i => False.elim (notMem_empty _ i.property),
      fun i => False.elim (notMem_empty _ i.property), fun i => False.elim (notMem_empty _ i.property)⟩
  | @insert a T fresh ih =>
    intro bound
    obtain ⟨r,hr⟩ := ih (fun S sub => bound S (sub.trans (subset_insert ..)))
    by_contra no
    let pool (s : T → V) := Reps G p T s
    have swap (s) (hs : pool s) (j : T) (w : V) (hw : p w = j.val)
        (miss : ∀ i, ¬ G.Adj w (s i)) : pool (Function.update s j w) := by
      constructor
      · intro i
        by_cases h : i = j
        · subst i; simpa using hw
        · simpa [Function.update_of_ne h] using hs.1 i
      · intro i k
        by_cases h : i = j <;> by_cases h' : k = j
        · subst i; subst k; simp
        · subst i; simpa [Function.update_of_ne h'] using miss k
        · subst k; simpa [Function.update_of_ne h] using fun e => miss i (G.adj_symm e)
        · simpa [Function.update_of_ne h,Function.update_of_ne h'] using hs.2 i k
    have blocked (s) (hs : pool s) (w) (hw : InRegion p a Subtype.val (∅ : Finset T) w) :
        ∃ i, G.Adj w (s i) := by
      have eq : p w = a := by simpa [InRegion] using hw
      by_contra! miss
      exact no (insertRep G p T a s hs w eq miss)
    obtain ⟨K,D,size,inside,dom⟩ := searchDomination G p a Subtype.val ∅ ∅ r pool hr
      (fun _ hs => hs.1) (by simp) (fun s hs j _ w hw miss _ => swap s hs j w hw miss)
      (fun s hs w hw _ => blocked s hs w hw) (by simp) (by simp)
    let S := insert a (K.image Subtype.val)
    have region (w : V) : p w ∈ S ↔ InRegion p a Subtype.val K w := by
      simp [S,InRegion,eq_comm]
    have sub : S ⊆ insert a T := by
      refine insert_subset_insert _ ?_
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    have fa : a ∉ K.image Subtype.val := by
      intro ha
      obtain ⟨j,_,hj⟩ := mem_image.mp ha
      exact fresh (hj ▸ j.property)
    have card : S.card = K.card + 1 := by
      dsimp [S]
      rw [card_insert_of_notMem fa,card_image_of_injective _ Subtype.val_injective]
    have lt := bound S sub ⟨a,mem_insert_self ..⟩ D
      (fun d hd => (region d).mpr (inside d hd)) (fun w hw => dom w ((region w).mp hw))
    rw [card] at lt
    omega
theorem haxellTransversal (G : SimpleGraph V) (p : V → I) (T : Finset I)
    (cond : ∀ S ⊆ T, S.Nonempty → ∀ D : Finset V, (∀ d ∈ D, p d ∈ S) →
      (∀ w, p w ∈ S → ∃ d ∈ D, G.Adj w d) → 2 * (S.card - 1) < D.card) :
    ∃ R : Finset V, R.image p = T ∧ Set.InjOn p (↑R) ∧
      ∀ v ∈ R, ∀ w ∈ R, ¬ G.Adj v w := by
  classical
  obtain ⟨r,coords,ind⟩ := transversalReps G p T cond
  refine ⟨univ.image r,?_,?_,?_⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact coords j ▸ j.property
    · intro hi
      exact mem_image.mpr ⟨r ⟨i,hi⟩,mem_image_of_mem _ (mem_univ _),coords _⟩
  · intro u hu v hv eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    apply congrArg r
    exact Subtype.ext ((coords i).symm.trans (eq.trans (coords j)))
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ind i j
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] in
private lemma tagParts (P : Finset V) (W : V → Finset V)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (W i) (W j)) :
    ∃ p : V → Option V, ∀ v i, p v = some i ↔ i ∈ P ∧ v ∈ W i := by
  classical
  let p (v : V) : Option V := if h : ∃ i ∈ P, v ∈ W i then some h.choose else none
  refine ⟨p,fun v i => ?_⟩
  by_cases h : ∃ j ∈ P, v ∈ W j
  · simp only [p,dif_pos h,Option.some.injEq]
    obtain ⟨inP,inW⟩ := h.choose_spec
    constructor
    · rintro rfl; exact ⟨inP,inW⟩
    · rintro ⟨hi,vi⟩
      exact Classical.byContradiction fun ne => disjoint_left.mp (dis _ inP _ hi ne) inW vi
  · simp only [p,dif_neg h,reduceCtorEq,false_iff,not_and]
    exact fun hi vi => h ⟨i,hi,vi⟩
def ExclusiveContacts (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (K L : V → Finset V) : Prop :=
  ∀ i ∈ X, ∀ s ∈ (K i).erase i,
    (∃ j ∈ Y, ∀ v ∈ Y.biUnion L, G.Adj s v → v ∈ L j) ∨ (nbr G (Y.biUnion L) s).card ≤ 2
private lemma puncturesApart {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    {i j s v : V} (ix : i ∈ X) (jx : j ∈ X) (ne : i ≠ j)
    (si : s ∈ (K i).erase i) (vj : v ∈ (K j).erase j) : ¬ G.Adj s v := by
  intro sv
  have ri := f.record i ix
  have rj := f.record j jx
  have close := (ri.comp tri).2.2.1 s si v ((rj.comp tri).2.1 vj) sv
  exact disjoint_left.mp (ri.pack tri rj ne).1 (mem_of_mem_erase close) (mem_of_mem_erase vj)
theorem fiveColorOfExclusiveForest {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (f : ForestAllocation G A B X Y K L)
    (left : ExclusiveContacts G X Y K L) (right : ExclusiveContacts G Y X L K) :
    ReedResearch.ColorableOn G univ 5 := by
  classical
  let P := X ∪ Y
  let C (i : V) := if i ∈ X then K i else L i
  have cl {i} (ix : i ∈ X) : C i = K i := if_pos ix
  have cr {j} (jy : j ∈ Y) : C j = L j := if_neg (fun jx => disjoint_left.mp f.disjoint jx jy)
  have four (i : V) (ip : i ∈ P) : ∃ T ⊆ (C i).erase i, T.card = 4 ∧ ∀ s : V, dg G T s ≤ 2 := by
    rcases mem_union.mp ip with ix | iy
    · rw [cl ix]
      have r := f.left.record _ ix
      exact fourSitesAwayPort tri r.odd (fun v hv => r.reg hv) i
    · rw [cr iy]
      have r := f.right.record _ iy
      exact fourSitesAwayPort tri r.odd (fun v hv => r.reg hv) i
  let W (i : V) := if ip : i ∈ P then (four i ip).choose else ∅
  have spec {i} (ip : i ∈ P) : W i ⊆ (C i).erase i ∧ (W i).card = 4 ∧ ∀ s, dg G (W i) s ≤ 2 := by
    rw [show W i = (four i ip).choose from dif_pos ip]
    obtain ⟨sub,rest⟩ := (four i ip).choose_spec
    exact ⟨sub,rest⟩
  have distinct {i j} (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    rcases mem_union.mp ip with ix | iy <;> rcases mem_union.mp jp with jx | jy
    · rw [cl ix,cl jx]; exact ((f.left.record i ix).pack tri (f.left.record j jx) ne).1
    · rw [cl ix,cr jy]; exact f.across tri o ix jy
    · rw [cr iy,cl jx]; exact (f.across tri o jx iy).symm
    · rw [cr iy,cr jy]; exact ((f.right.record i iy).pack tri (f.right.record j jy) ne).1
  obtain ⟨p,tag⟩ := tagParts P W (fun _ ip _ jp ne =>
    (distinct ip jp ne).mono ((spec ip).1.trans (erase_subset _ _)) ((spec jp).1.trans (erase_subset _ _)))
  let Q := P.image (some : V → Option V)
  let H : SimpleGraph V := {
    Adj := fun v w => G.Adj v w ∧ p v ≠ p w
    symm := ⟨fun _ _ e => ⟨e.1.symm,Ne.symm e.2⟩⟩
    loopless := ⟨fun _ e => e.2 rfl⟩ }
  have tagQ {v} (hv : p v ∈ Q) : ∃ i ∈ P, v ∈ W i ∧ p v = some i := by
    obtain ⟨i,ip,he⟩ := mem_image.mp hv
    exact ⟨i,ip,((tag v i).mp he.symm).2,he.symm⟩
  have Wl {i} (ix : i ∈ X) : W i ⊆ (K i).erase i := cl ix ▸ (spec (mem_union_left _ ix)).1
  have Wr {j} (jy : j ∈ Y) : W j ⊆ (L j).erase j := cr jy ▸ (spec (mem_union_right _ jy)).1
  have degree {i s} (ip : i ∈ P) (si : s ∈ W i) :
      dg H (univ.filter fun v => p v ∈ Q) s ≤ 2 := by
    have tagS := (tag s i).mpr ⟨ip,si⟩
    have basic {J : Finset V} {F : V → Finset V}
        (wsub : ∀ j ∈ J, W j ⊆ F j)
        (inP : J ⊆ P)
        (cross : ∀ v, p v ∈ Q → H.Adj s v → v ∈ J.biUnion W)
        (exclusive : (∃ j ∈ J, ∀ v ∈ J.biUnion F, G.Adj s v → v ∈ F j) ∨
          (nbr G (J.biUnion F) s).card ≤ 2)
        (apart : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (F j) (F k)) :
        dg H (univ.filter fun v => p v ∈ Q) s ≤ 2 := by
      have inc : nbr H (univ.filter fun v => p v ∈ Q) s ⊆ nbr G (J.biUnion W) s := by
        intro v hv
        obtain ⟨q,e⟩ := mem_nbr.mp hv
        exact mem_nbr.mpr ⟨cross v (mem_filter.mp q).2 e,e.1⟩
      apply (card_le_card inc).trans
      have subsetJF : J.biUnion W ⊆ J.biUnion F := by
        intro v hv
        obtain ⟨j,jj,vj⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨j,jj,wsub j jj vj⟩
      rcases exclusive with ⟨j,jj,only⟩ | bounded
      · apply le_trans (card_le_card (show nbr G (J.biUnion W) s ⊆ nbr G (W j) s from ?_)) ((spec (inP jj)).2.2 s)
        intro v hv
        obtain ⟨vw,sv⟩ := mem_nbr.mp hv
        obtain ⟨k,kj,vk⟩ := mem_biUnion.mp vw
        have eq : j = k := Classical.byContradiction fun ne =>
          disjoint_left.mp (apart j jj k kj ne) (only v (subsetJF vw) sv) (wsub k kj vk)
        exact mem_nbr.mpr ⟨eq ▸ vk,sv⟩
      · exact (dg_mono (G := G) subsetJF s).trans bounded
    rcases mem_union.mp ip with ix | iy
    · apply basic (J := Y) (F := L) (fun j jy => (Wr jy).trans (erase_subset _ _)) (fun _ hj => mem_union_right _ hj) ?_
        (left i ix s (Wl ix si))
        (fun j jy k ky ne => ((f.right.record j jy).pack tri (f.right.record k ky) ne).1)
      intro v vq e
      obtain ⟨j,jp,vj,tj⟩ := tagQ vq
      rcases mem_union.mp jp with jx | jy
      · have ne : i ≠ j := fun eq => e.2 (tagS.trans (eq ▸ tj.symm))
        exact (puncturesApart tri f.left ix jx ne (Wl ix si) (Wl jx vj) e.1).elim
      · exact mem_biUnion.mpr ⟨j,jy,vj⟩
    · apply basic (J := X) (F := K) (fun j jx => (Wl jx).trans (erase_subset _ _)) (fun _ hj => mem_union_left _ hj) ?_
        (right i iy s (Wr iy si))
        (fun j jx k kx ne => ((f.left.record j jx).pack tri (f.left.record k kx) ne).1)
      intro v vq e
      obtain ⟨j,jp,vj,tj⟩ := tagQ vq
      rcases mem_union.mp jp with jx | jy
      · exact mem_biUnion.mpr ⟨j,jx,vj⟩
      · have ne : i ≠ j := fun eq => e.2 (tagS.trans (eq ▸ tj.symm))
        exact (puncturesApart tri f.right iy jy ne (Wr iy si) (Wr jy vj) e.1).elim
  obtain ⟨R,projection,injective,stable⟩ := haxellTransversal H p Q (by
    intro J jq nonempty D inside dom
    have n := fourSiteDomination (G := H) p Q J D jq (fun a aj => by
      obtain ⟨i,ip,rfl⟩ := mem_image.mp (jq aj)
      have fibre : (univ.filter fun v => p v = some i) = W i := by ext v; simp [tag,ip]
      rw [fibre]; exact (spec ip).2.1)
      (fun v vj => by obtain ⟨w,wd,vw⟩ := dom v vj; exact ⟨w,wd,vw.symm⟩)
      (fun w wd => by obtain ⟨i,ip,wi,_⟩ := tagQ (jq (inside w wd)); exact degree ip wi)
    have pos := card_pos.mpr nonempty
    omega)
  have whereR {v} (vr : v ∈ R) := tagQ (projection ▸ mem_image_of_mem p vr)
  have meet {i} (ip : i ∈ P) : ∃ v ∈ C i, v ∈ R := by
    have somei : some i ∈ R.image p := projection ▸ mem_image_of_mem some ip
    obtain ⟨v,vr,t⟩ := mem_image.mp somei
    exact ⟨v,mem_of_mem_erase ((spec ip).1 ((tag v i).mp t).2),vr⟩
  apply f.colour o (O := R)
  · intro v vr w wr e
    have ne : p v ≠ p w := fun eq => e.ne (injective vr wr eq)
    exact stable v vr w wr ⟨e,ne⟩
  · exact fun i ix => cl ix ▸ meet (mem_union_left _ ix)
  · exact fun j jy => cr jy ▸ meet (mem_union_right _ jy)
  · intro v vr
    obtain ⟨i,ip,vi,_⟩ := whereR vr
    rcases mem_union.mp ip with ix | iy
    · exact Or.inl ⟨i,ix,mem_of_mem_erase (Wl ix vi)⟩
    · exact Or.inr ⟨i,iy,mem_of_mem_erase (Wr iy vi)⟩
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def NoSharedRepeat (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (K L : V → Finset V) : Prop :=
  ∀ i ∈ X, ∀ s ∈ (K i).erase i, ∀ j ∈ Y, ∀ k ∈ Y, j ≠ k →
    2 ≤ dg G (L j) s → 0 < dg G (L k) s → False
theorem exclusiveOfNoSharedRepeat {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (privateHits : NoSharedRepeat G X Y K L) :
    ExclusiveContacts G X Y K L := by
  classical
  intro i ix s si
  by_cases repeated : ∃ j ∈ Y, 2 ≤ dg G (L j) s
  · obtain ⟨j,jy,two⟩ := repeated
    refine Or.inl ⟨j,jy,?_⟩
    intro v hv sv
    obtain ⟨k,ky,vk⟩ := mem_biUnion.mp hv
    by_contra outside
    exact privateHits i ix s si j jy k ky (fun eq => outside (eq ▸ vk)) two
      (card_pos.mpr ⟨v,mem_nbr.mpr ⟨vk,sv⟩⟩)
  · right
    let hit := Y.filter fun j => 0 < dg G (L j) s
    have atMostTwo : hit.card ≤ 2 := forestOppositePartCap tri cap o f ix (mem_of_mem_erase si)
    have subset : nbr G (Y.biUnion L) s ⊆ hit.biUnion (fun j => nbr G (L j) s) := by
      intro v hv
      obtain ⟨site,sv⟩ := mem_nbr.mp hv
      obtain ⟨j,jy,vj⟩ := mem_biUnion.mp site
      have contact : v ∈ nbr G (L j) s := mem_nbr.mpr ⟨vj,sv⟩
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jy,card_pos.mpr ⟨v,contact⟩⟩,contact⟩
    have single (j : V) (jh : j ∈ hit) : (nbr G (L j) s).card ≤ 1 := by
      by_contra! many
      exact repeated ⟨j,(mem_filter.mp jh).1,many⟩
    have bound := card_biUnion_le_card_mul hit (fun j => nbr G (L j) s) 1 single
    exact (card_le_card subset).trans ((by simpa using bound : _ ≤ hit.card).trans atMostTwo)
theorem fiveColorOfNoSharedRepeats {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L)
    (left : NoSharedRepeat G X Y K L) (right : NoSharedRepeat G Y X L K) :
    ReedResearch.ColorableOn G univ 5 :=
  fiveColorOfExclusiveForest tri o f (exclusiveOfNoSharedRepeat tri cap o f left)
    (exclusiveOfNoSharedRepeat tri cap o.symm f.swap right)
end ClosureResearch
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem tertiaryPrivateContacts {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (best : Tertiary G A B) (f : ForestAllocation G A B X Y K L) :
    ∀ i ∈ X, ∀ s ∈ K i, ∀ j ∈ Y, ∀ k ∈ Y, j ≠ k →
      2 ≤ dg G (L j) s → 0 < dg G (L k) s → False := by
  classical
  intro i ix s si' j jy k ky jk rep other
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < (nbr G (L j) s).card from rep)
  obtain ⟨aj,sa⟩ := mem_nbr.mp ha
  obtain ⟨bj,sb⟩ := mem_nbr.mp hb
  obtain ⟨d,hd⟩ := card_pos.mp other
  obtain ⟨dk,sd⟩ := mem_nbr.mp hd
  obtain ⟨w,wpart,wfresh,sw,all⟩ := branchFourthContact tri cap o f ix si' jy ky jk aj bj dk ab sa sb sd
  obtain ⟨p,pa,pi,cp⟩ := f.left.onePinCover tri ix si'
  obtain ⟨q,ex,qb,qj,qk,cq⟩ := f.right.twoPinCoverExcept tri jy ky jk aj dk
  let P := placed A X p
  let Q := placed B Y q
  have sP : s ∉ P := fun m => (mem_sdiff.mp m).2 (pi ▸ mem_image_of_mem p ix)
  have sQ : s ∉ Q := fun m =>
    disjoint_left.mp (f.spanDisjoint o) (f.left.siteInSpan tri ix si') (mem_sdiff.mp m).1
  have ba : b ≠ q j := qj ▸ ab.symm
  have bQ := (f.right.site_mem_placed tri qb jy bj).mpr ba
  have outside (x : V) (hx : x ∈ ({a,b,d} : Finset V)) : w ≠ x := fun h => wfresh (h ▸ hx)
  have wa := outside a (by simp)
  have wb := outside b (by simp)
  have wd := outside d (by simp)
  have miss {u v : V} (su : G.Adj s u) (sv : G.Adj s v) : ¬ G.Adj u v :=
    fun e => tri s u v su e sv
  have highB : 2 ≤ dg G Q b := by
    have bound := f.right.preservedCycleDegree (b := b) tri qb jy bj
      (qj ▸ miss sb sa) (noloop b)
    exact bound.trans (dg_mono (erase_subset ..) _)
  have low : dg G (Q.erase b) s ≤ 1 := by
    apply card_le_one.mpr
    have only {v} (hv : v ∈ nbr G (Q.erase b) s) : v = w := by
      obtain ⟨vcut,sv⟩ := mem_nbr.mp hv
      have ⟨vb,vQ⟩ := mem_erase.mp vcut
      have hqv := mem_sdiff.mp vQ
      have whole : v ∈ nbr G (B ∪ Y) s := mem_nbr.mpr ⟨hqv.1,sv⟩
      rw [all] at whole
      rcases mem_insert.mp whole with eq | m
      · exact (hqv.2 (eq ▸ qj ▸ mem_image_of_mem q jy)).elim
      rcases mem_insert.mp m with eq | m
      · exact (vb eq).elim
      rcases mem_insert.mp m with eq | m
      · exact (hqv.2 (eq ▸ qk ▸ mem_image_of_mem q ky)).elim
      exact mem_singleton.mp m
    exact fun u hu v hv => (only hu).trans (only hv).symm
  have costA := f.left.repunctureCost tri p pa cp
  have costB := f.right.repunctureCost tri q qb cq
  have costA' : sdeg G P ≤ sdeg G A := by simpa [P] using costA
  have costB' : sdeg G Q ≤ sdeg G B + 2 := by
    exact costB.trans (Nat.add_le_add_left (show (if ex.isSome then 2 else 0) ≤ 2 by split <;> decide) _)
  have finish {t} (ty : t ∈ Y) (wt : w ∈ L t) (neq : w ≠ q t) (noedge : ¬ G.Adj w (q t)) : False := by
    have alive : w ∈ Q.erase b :=
      mem_erase.mpr ⟨wb,(f.right.site_mem_placed tri qb ty wt).mpr neq⟩
    have degree := f.right.preservedCycleDegree tri qb ty wt noedge (miss sw sb)
    exact tertiaryRepairImpossible tri o best f p q pa qb rfl rfl sP sQ bQ costA' costB'
      highB low alive sw degree ty wt ⟨j,jy,bj⟩
  rcases mem_union.mp wpart with wj | wk
  · exact finish jy wj (qj ▸ wa) (qj ▸ miss sw sa)
  · exact finish ky wk (qk ▸ wd) (qk ▸ miss sw sd)
theorem tertiaryNoSharedRepeat {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (best : Tertiary G A B) (f : ForestAllocation G A B X Y K L) :
    NoSharedRepeat G X Y K L :=
  fun _ ix _ si _ jy _ ky => tertiaryPrivateContacts tri cap o best f _ ix _ (mem_of_mem_erase si) _ jy _ ky
theorem triangleFreeFiveColour (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨A,B,o,best⟩ := tertiaryExists G
  obtain ⟨X,Y,K,L,f⟩ := forestReduction tri cap o
  exact fiveColorOfNoSharedRepeats tri cap o f (tertiaryNoSharedRepeat tri cap o best f)
    (tertiaryNoSharedRepeat tri cap o.symm best.symm f.swap)
theorem triangleFreeFiveGoal :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      ReedResearch.NoTriangle H → (∀ v : W, ReedResearch.deg H v ≤ 6) →
      ReedResearch.ColorableOn H Finset.univ 5 := by
  classical
  intro W _ _ H tri deg
  apply triangleFreeFiveColour tri
  intro v
  simpa [dg,nbr,ReedResearch.deg,ReedResearch.neighborsIn] using deg v
end ClosureResearch
theorem mathlib_triangleFree_maxDegreeSix_fiveColorable
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 6) : G.Colorable 5 := by
  classical
  have tri : ReedResearch.NoTriangle G := by
    intro a b c hab hbc hac
    exact htri {a, b, c} ((SimpleGraph.is3Clique_triple_iff).mpr ⟨hab, hac, hbc⟩)
  have deg : ∀ v, ReedResearch.deg G v ≤ 6 := by
    intro v
    have h1 : ReedResearch.deg G v = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      unfold ReedResearch.deg ReedResearch.neighborsIn
      congr 1
      ext w; simp
    rw [h1]; exact hdeg v
  obtain ⟨c, hc⟩ := ClosureResearch.triangleFreeFiveGoal V G tri deg
  exact ⟨SimpleGraph.Coloring.mk c (fun {v w} h => hc v (Finset.mem_univ _) w (Finset.mem_univ _) h)⟩

theorem OMA.solution : type_of% @OMA.S_mo_37923.main :=
  fun V _ G _ htri hdeg => mathlib_triangleFree_maxDegreeSix_fiveColorable G htri hdeg
