import OMAStatements.S_mo_488219
/- References:
Jakobian, Every open cover has a σ-discrete locally finite open refinement (2025), https://mathoverflow.net/questions/488219
-/
import Mathlib

open Set Filter
open OMA.S_mo_488219

namespace Mo488219

variable {X : Type*}

def Meets (s t : Set X) : Prop := (s ∩ t).Nonempty

lemma meets_comm {s t : Set X} : Meets s t ↔ Meets t s := by
  unfold Meets
  rw [inter_comm]

lemma Meets.mono {s t u v : Set X} (h : Meets s t) (hs : s ⊆ u) (ht : t ⊆ v) :
    Meets u v :=
  Set.Nonempty.mono (inter_subset_inter hs ht) h

variable [TopologicalSpace X]

structure Cover (X : Type*) [TopologicalSpace X] where
  sets : X → Set X
  isOpen (i : X) : IsOpen (sets i)
  covers : ⋃ i, sets i = univ
  locallyFinite : LocallyFinite sets

lemma Cover.exists_mem (C : Cover X) (x : X) : ∃ i, x ∈ C.sets i :=
  mem_iUnion.mp (C.covers.symm ▸ mem_univ x)

lemma exists_next [ParacompactSpace X] (C : Cover X) :
    ∃ D : Cover X, ∀ i : X,
      (∃ j, D.sets i ⊆ C.sets j) ∧ {j | Meets (D.sets i) (C.sets j)}.Finite := by
  classical
  have step (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (∃ j, U ⊆ C.sets j) ∧ {j | Meets U (C.sets j)}.Finite := by
    obtain ⟨s, hs, hf⟩ := C.locallyFinite x
    obtain ⟨U, hUs, hUo, hx⟩ := mem_nhds_iff.mp hs
    obtain ⟨j, hj⟩ := C.exists_mem x
    refine ⟨U ∩ C.sets j, hUo.inter (C.isOpen j), ⟨hx, hj⟩,
      ⟨j, inter_subset_right⟩, hf.subset ?_⟩
    exact fun k hk => (meets_comm.mp hk).mono Subset.rfl (inter_subset_left.trans hUs)
  choose U hUo hUx hUsub hUfin using step
  have hUc : ⋃ i, U i = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hUx x⟩
  obtain ⟨D, hDo, hDc, hDl, hDsub⟩ := precise_refinement U hUo hUc
  refine ⟨⟨D, hDo, hDc, hDl⟩, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hUsub i
    exact ⟨j, (hDsub i).trans hj⟩
  · exact (hUfin i).subset fun _ h => h.mono (hDsub i) Subset.rfl

-- Each level refines the previous one, and each member meets finitely many members
-- of the previous level.
structure Tower (X : Type*) [TopologicalSpace X] where
  level : ℕ → Cover X
  refine (n : ℕ) (i : X) : ∃ j, (level (n + 1)).sets i ⊆ (level n).sets j
  finiteMeet (n : ℕ) (i : X) :
    {j | Meets ((level (n + 1)).sets i) ((level n).sets j)}.Finite

noncomputable def Tower.build [ParacompactSpace X] (C : Cover X) : Tower X where
  level n := Nat.rec C (fun _ D => (exists_next D).choose) n
  refine _n i := ((exists_next _).choose_spec i).1
  finiteMeet _n i := ((exists_next _).choose_spec i).2

abbrev Tower.U (T : Tower X) (n : ℕ) (i : X) := (T.level n).sets i

lemma Tower.ancestor (T : Tower X) {m n : ℕ} (h : m ≤ n) (i : X) :
    ∃ j, T.U n i ⊆ T.U m j := by
  induction n, h using Nat.le_induction generalizing i with
  | base => exact ⟨i, Subset.rfl⟩
  | succ n _ ih =>
    obtain ⟨j, hj⟩ := T.refine n i
    obtain ⟨k, hk⟩ := ih j
    exact ⟨k, hj.trans hk⟩

def Vertex (T : Tower X) (n : ℕ) :=
  {p : X × X // Meets (T.U n p.1) (T.U 0 p.2)}

-- Two basic pieces can interact if a member of their level meets both.
-- Direct the interaction toward the smaller level-zero label.
def Step (T : Tower X) (n : ℕ) (p q : Vertex T n) : Prop :=
  WellOrderingRel q.val.2 p.val.2 ∧
    ∃ a, Meets (T.U n p.val.1) (T.U n a) ∧ Meets (T.U n a) (T.U n q.val.1)

def Path (T : Tower X) (n : ℕ) (p : Vertex T n) (k : ℕ) : Prop :=
  ∃ f : ℕ → Vertex T n, f 0 = p ∧ ∀ j < k, Step T n (f j) (f (j + 1))

lemma Path.zero (T : Tower X) (n : ℕ) (p : Vertex T n) : Path T n p 0 :=
  ⟨fun _ => p, rfl, by simp⟩

lemma Path.prepend {T : Tower X} {n k : ℕ} {p q : Vertex T n}
    (h : Step T n p q) (hq : Path T n q k) : Path T n p (k + 1) := by
  obtain ⟨f, hf, hstep⟩ := hq
  refine ⟨fun j => Nat.casesOn j p f, rfl, ?_⟩
  intro j hj
  cases j with
  | zero => simpa [hf] using h
  | succ j => exact hstep j (by omega)

-- At each step we descend two levels, once for each intersection.
-- The possible endpoints at the lower level form a finite set.
lemma Tower.pathBound (T : Tower X) (x : X) (m k : ℕ) :
    ∃ S : Set X, S.Finite ∧ ∀ n ≥ m + 2 * k, ∀ f : ℕ → Vertex T n,
      x ∈ T.U n (f 0).val.1 →
      (∀ j < k, Step T n (f j) (f (j + 1))) →
      ∃ a ∈ S, T.U n (f k).val.1 ⊆ T.U m a := by
  induction k generalizing m with
  | zero =>
    refine ⟨{a | x ∈ T.U m a}, (T.level m).locallyFinite.point_finite x, ?_⟩
    intro n hn f hx _
    obtain ⟨a, ha⟩ := T.ancestor (by omega : m ≤ n) (f 0).val.1
    exact ⟨a, ha hx, ha⟩
  | succ k ih =>
    obtain ⟨S, hS, hb⟩ := ih (m + 2)
    let A : Set X := ⋃ a ∈ S, {b | Meets (T.U (m + 2) a) (T.U (m + 1) b)}
    have hA : A.Finite := hS.biUnion fun a _ => T.finiteMeet (m + 1) a
    refine ⟨⋃ b ∈ A, {c | Meets (T.U (m + 1) b) (T.U m c)},
      hA.biUnion (fun b _ => T.finiteMeet m b), ?_⟩
    intro n hn f hx hs
    obtain ⟨a, ha, hsa⟩ := hb n (by omega) f hx (fun j hj => hs j (by omega))
    obtain ⟨e, h₁, h₂⟩ := (hs k (Nat.lt_succ_self k)).2
    obtain ⟨b, hsb⟩ := T.ancestor (by omega : m + 1 ≤ n) e
    obtain ⟨c, hsc⟩ := T.ancestor (by omega : m ≤ n) (f (k + 1)).val.1
    have hbA : b ∈ A := mem_iUnion₂.mpr ⟨a, ha, h₁.mono hsa hsb⟩
    exact ⟨c, mem_iUnion₂.mpr ⟨b, hbA, h₂.mono hsb hsc⟩, hsc⟩

lemma Tower.labelBound (T : Tower X) (x : X) (k : ℕ) :
    ∃ S : Set X, S.Finite ∧ ∀ n ≥ 1 + 2 * k, ∀ f : ℕ → Vertex T n,
      x ∈ T.U n (f 0).val.1 →
      (∀ j < k, Step T n (f j) (f (j + 1))) → (f k).val.2 ∈ S := by
  obtain ⟨A, hA, h⟩ := T.pathBound x 1 k
  refine ⟨⋃ a ∈ A, {i | Meets (T.U 1 a) (T.U 0 i)},
    hA.biUnion (fun a _ => T.finiteMeet 0 a), ?_⟩
  intro n hn f hx hs
  obtain ⟨a, ha, hsub⟩ := h n hn f hx hs
  exact mem_iUnion₂.mpr ⟨a, ha, (f k).property.mono hsub Subset.rfl⟩

lemma Tower.finitePath (T : Tower X) (x i : X) (hi : x ∈ T.U 0 i) :
    ∃ (n : ℕ) (p : Vertex T n), x ∈ T.U n p.val.1 ∧ p.val.2 = i ∧ ¬ Path T n p n := by
  classical
  by_contra h
  push Not at h
  have paths (n : ℕ) : ∃ f : ℕ → Vertex T n,
      x ∈ T.U n (f 0).val.1 ∧ (f 0).val.2 = i ∧
        ∀ j < n, Step T n (f j) (f (j + 1)) := by
    obtain ⟨a, ha⟩ := (T.level n).exists_mem x
    let p : Vertex T n := ⟨(a, i), ⟨x, ha, hi⟩⟩
    obtain ⟨f, hf, hs⟩ := h n p ha rfl
    exact ⟨f, hf.symm ▸ ha, hf.symm ▸ (rfl : p.val.2 = i), hs⟩
  choose f hx hf hs using paths
  -- A label appearing at a fixed position for arbitrarily high levels would
  -- have a smaller such successor, since only finitely many successors are possible.
  let seen : Set X := {a | ∃ j, ∃ᶠ n : ℕ in atTop, (f n j).val.2 = a}
  have hseen : seen.Nonempty := ⟨i, 0, (Eventually.of_forall hf).frequently⟩
  let wf : WellFounded (@WellOrderingRel X) := IsWellFounded.wf
  let a := wf.min seen hseen
  obtain ⟨j, hj⟩ : a ∈ seen := wf.min_mem seen hseen
  obtain ⟨S, hS, hbound⟩ := T.labelBound x (j + 1)
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 + 2 * (j + 1) ≤ n :=
    eventually_ge_atTop _
  have hb : ∀ᶠ n : ℕ in atTop, (f n (j + 1)).val.2 ∈ S :=
    hlarge.mono fun n hn =>
      hbound n hn (f n) (hx n) (fun k hk => hs n k (by omega))
  have hex : ∃ b ∈ S, ∃ᶠ n : ℕ in atTop,
      (f n j).val.2 = a ∧ (f n (j + 1)).val.2 = b := by
    by_contra hall
    push Not at hall
    have hn : ∀ᶠ n : ℕ in atTop, ∀ b ∈ S,
        (f n j).val.2 = a → (f n (j + 1)).val.2 ≠ b :=
      hS.eventually_all.mpr hall
    obtain ⟨n, ⟨ha, hb⟩, hn⟩ := ((hj.and_eventually hb).and_eventually hn).exists
    exact hn _ hb ha rfl
  obtain ⟨b, _, hb⟩ := hex
  have hbs : b ∈ seen := ⟨j + 1, hb.mono fun _ h => h.2⟩
  obtain ⟨n, ⟨ha, hb'⟩, hn⟩ := (hb.and_eventually hlarge).exists
  have hlt := (hs n j (by omega)).1
  rw [ha, hb'] at hlt
  exact wf.not_lt_min seen hbs hlt

def Rank (T : Tower X) (n : ℕ) (p : Vertex T n) (k : ℕ) : Prop :=
  Path T n p k ∧ ¬ Path T n p (k + 1)

lemma exists_rank {T : Tower X} {n : ℕ} {p : Vertex T n}
    (h : ¬ Path T n p n) : ∃ k, Rank T n p k := by
  classical
  let existsMissing : ∃ m, ¬ Path T n p m := ⟨n, h⟩
  have hm := Nat.find_spec existsMissing
  cases heq : Nat.find existsMissing with
  | zero => exact (hm (heq.symm ▸ Path.zero T n p)).elim
  | succ k =>
    refine ⟨k, ?_, heq ▸ hm⟩
    by_contra hn
    exact (Nat.find_min existsMissing (show k < Nat.find existsMissing by omega)) hn

def group (T : Tower X) (n k : ℕ) (i : X) : Set X :=
  ⋃ (p : Vertex T n) (_ : p.val.2 = i ∧ Rank T n p k), T.U n p.val.1 ∩ T.U 0 i

lemma open_group (T : Tower X) (n k : ℕ) (i : X) :
    IsOpen (group T n k i) :=
  isOpen_iUnion fun p => isOpen_iUnion fun _ =>
    ((T.level n).isOpen p.val.1).inter ((T.level 0).isOpen i)

lemma group_subset (T : Tower X) (n k : ℕ) (i : X) :
    group T n k i ⊆ T.U 0 i := by
  intro x hx
  obtain ⟨_, _, hx⟩ := mem_iUnion₂.mp hx
  exact hx.2

lemma exists_group (T : Tower X) (x : X) : ∃ n k i, x ∈ group T n k i := by
  obtain ⟨i, hi⟩ := (T.level 0).exists_mem x
  obtain ⟨n, p, hx, hpi, hp⟩ := T.finitePath x i hi
  obtain ⟨k, hk⟩ := exists_rank hp
  exact ⟨n, k, i, mem_iUnion₂.mpr ⟨p, ⟨hpi, hk⟩, hx, hi⟩⟩

lemma group_near (T : Tower X) (n k : ℕ) (e : X) :
    {i | Meets (group T n k i) (T.U n e)}.Subsingleton := by
  intro i hi j hj
  obtain ⟨x, hx, hxe⟩ := hi
  obtain ⟨y, hy, hye⟩ := hj
  obtain ⟨p, ⟨hpi, hp⟩, hxp, _⟩ := mem_iUnion₂.mp hx
  obtain ⟨q, ⟨hqj, hq⟩, hyq, _⟩ := mem_iUnion₂.mp hy
  rcases trichotomous_of WellOrderingRel i j with hij | heq | hji
  · have hedge : Step T n q p :=
      ⟨by rwa [hpi, hqj], e, ⟨y, hyq, hye⟩, ⟨x, hxe, hxp⟩⟩
    exact (hq.2 (Path.prepend hedge hp.1)).elim
  · exact heq
  · have hedge : Step T n p q :=
      ⟨by rwa [hpi, hqj], e, ⟨x, hxp, hxe⟩, ⟨y, hye, hyq⟩⟩
    exact (hp.2 (Path.prepend hedge hq.1)).elim

-- Refine the countable cover by the unions of the discrete layers, then
-- intersect the resulting sets with the original members of their layers.
lemma indexedRefinement [ParacompactSpace X] (A : ℕ → X → Set X)
    (hopen : ∀ n i, IsOpen (A n i)) (hcover : ∀ x, ∃ n i, x ∈ A n i)
    (hdiscrete : ∀ n (x : X), ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      {i | Meets (A n i) W}.Subsingleton) :
    ∃ B : ℕ × X → Set X,
      (∀ p, IsOpen (B p) ∧ B p ⊆ A p.1 p.2) ∧
      (⋃ p, B p) = univ ∧ LocallyFinite B := by
  classical
  have hC : ⋃ n, ⋃ i, A n i = univ :=
    eq_univ_of_forall fun x => mem_iUnion₂.mpr (hcover x)
  obtain ⟨D, hDo, hDc, hDl, hDs⟩ := precise_refinement
    (fun n => ⋃ i, A n i) (fun n => isOpen_iUnion (hopen n)) hC
  let B (p : ℕ × X) := D p.1 ∩ A p.1 p.2
  refine ⟨B, fun p => ⟨(hDo _).inter (hopen _ _), inter_subset_right⟩,
    iUnion_eq_univ_iff.mpr ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hDc x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hDs n hn)
    exact ⟨(n, i), hn, hi⟩
  · intro x
    obtain ⟨t, ht, hfin⟩ := hDl x
    choose W hWo hWx hWs using fun n => hdiscrete n x
    let S : Set ℕ := {n | (D n ∩ t).Nonempty}
    have hS : S.Finite := hfin
    have hW : {y | ∀ n ∈ S, y ∈ W n} ∈ nhds x :=
      hS.eventually_all.mpr (fun n _ => (hWo n).mem_nhds (hWx n))
    refine ⟨t ∩ {y | ∀ n ∈ S, y ∈ W n}, inter_mem ht hW, ?_⟩
    have hbig : (⋃ n ∈ S, Prod.mk n '' {i | Meets (A n i) (W n)}).Finite :=
      hS.biUnion fun n _ => (hWs n).finite.image (Prod.mk n)
    apply hbig.subset
    rintro ⟨n, i⟩ ⟨y, ⟨hyD, hyA⟩, hyt, hyW⟩
    have hn : n ∈ S := ⟨y, hyD, hyt⟩
    exact mem_iUnion₂.mpr ⟨n, hn, i, ⟨y, hyA, hyW n hn⟩, rfl⟩

lemma almostFullyNormal [ParacompactSpace X] : AlmostFullyNormal X := by
  classical
  intro U hUo hUc
  have hc (x : X) : ∃ s ∈ U, x ∈ s :=
    mem_sUnion.mp (hUc.symm ▸ mem_univ x)
  choose C hCU hxC using hc
  have hC : ⋃ i, C i = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hxC x⟩
  obtain ⟨E, hEo, hEc, hEl, hEs⟩ := precise_refinement C (fun i => hUo _ (hCU i)) hC
  let T : Tower X := Tower.build ⟨E, hEo, hEc, hEl⟩
  let A (r : ℕ) := group T (Nat.pairEquiv.symm r).1 (Nat.pairEquiv.symm r).2
  have hAo (r : ℕ) (i : X) : IsOpen (A r i) := open_group _ _ _ _
  have hAc (x : X) : ∃ r i, x ∈ A r i := by
    obtain ⟨n, k, i, hx⟩ := exists_group T x
    exact ⟨Nat.pairEquiv (n, k), i, by simpa [A] using hx⟩
  have hAd (r : ℕ) (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      {i | Meets (A r i) W}.Subsingleton := by
    let n := (Nat.pairEquiv.symm r).1
    obtain ⟨e, he⟩ := (T.level n).exists_mem x
    exact ⟨T.U n e, (T.level n).isOpen e, he, group_near _ _ _ _⟩
  obtain ⟨B, hB, hBc, hBl⟩ := indexedRefinement A hAo hAc hAd
  let F (r : ℕ) : Set (Set X) := range fun i : X => B (r, i)
  let V : Set (Set X) := ⋃ r, F r
  have hrep (s : V) : ∃ p, B p = (s : Set X) := by
    obtain ⟨r, i, hi⟩ := mem_iUnion.mp s.property
    exact ⟨(r, i), hi⟩
  choose rep hrep using hrep
  refine ⟨V, ?_, ?_, ?_, F, rfl, ?_⟩
  · intro s hs
    let p := rep ⟨s, hs⟩
    have hp : B p = s := hrep ⟨s, hs⟩
    rw [← hp]
    exact ⟨(hB p).1, C p.2, hCU p.2,
      (hB p).2.trans ((group_subset _ _ _ _).trans (hEs p.2))⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨⟨r, i⟩, hx⟩ := iUnion_eq_univ_iff.mp hBc x
    exact mem_sUnion.mpr ⟨B (r, i), mem_iUnion.mpr ⟨r, i, rfl⟩, hx⟩
  · have hinj : Function.Injective rep := by
      intro s t h
      apply Subtype.ext
      rw [← hrep s, ← hrep t, h]
    have heq : B ∘ rep = (fun s : V => (s : Set X)) := funext hrep
    rw [← heq]
    exact hBl.comp_injective hinj
  · intro r x
    obtain ⟨W, hWo, hxW, hWs⟩ := hAd r x
    refine ⟨W, hWo, hxW, ?_⟩
    rintro s ⟨⟨i, rfl⟩, hi⟩ t ⟨⟨j, rfl⟩, hj⟩
    have h : i = j :=
      hWs (Meets.mono hi (hB (r, i)).2 Subset.rfl)
        (Meets.mono hj (hB (r, j)).2 Subset.rfl)
    rw [h]

end Mo488219

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488219.main) := by
  rintro ⟨X, t, hp, hn⟩
  exact hn (@Mo488219.almostFullyNormal X t hp)
