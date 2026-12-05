import OMAStatements.S_mo_198417

/-!
# Reconstruction from the Hadwiger graph of connected sets (MO 198417)

We prove that for any connected simple graphs `G` on `V` and `H` on `W` (finite or infinite),
any graph isomorphism `hadwiger G ≃g hadwiger H` induces a graph isomorphism `G ≃g H`.

The key is a purely graph-theoretic characterization of the singleton vertices `{v}` inside
`hadwiger G`: a connected nonempty subset `S ⊆ V` is a singleton if and only if there do not
exist two adjacent vertices `A, B` of `hadwiger G`, both distinct from `S`, whose neighborhoods
cover the neighborhood of `S` (`N(S) ⊆ N(A) ∪ N(B)`).

* If `|S| ≥ 2`, a Zorn-maximal connected subset `A ⊆ S` containing `x` and avoiding `y` yields
  a partition `S = A ⊔ B` into two adjacent nonempty connected subsets, and every neighbor of `S`
  in `hadwiger G` is adjacent to `A` or `B`.
* If `S = {v}` and `A, B` are adjacent vertices distinct from `{v}`:
  - When `v ∉ A ∪ B`, adjoining a simple path from `v` (minus `v`) to `A ∪ B` yields a neighbor
    of `{v}` intersecting both `A` and `B`.
  - When `v ∈ A` (so `v ∉ B`), the connected component `K` of `B` in `G \ {v}` is a neighbor of
    `{v}` meeting `B`; if `K` misses `A`, then the connected component `C` of any `w ∈ A \ {v}`
    in `G \ {v}` is a neighbor of `{v}` meeting `A` and having no edge to `B`.

Since graph isomorphisms preserve this neighborhood-covering property, `φ : hadwiger G ≃g hadwiger H`
restricts to a bijection between singletons that preserves and reflects adjacency in `G` and `H`.
-/

namespace OMA.P198417

open OMA.S_mo_198417 SimpleGraph

universe u v

/-- A purely graph-theoretic characterization of singleton vertices in `hadwiger G`. -/
def IsGraphSingleton {α : Type*} (X : SimpleGraph α) (s : α) : Prop :=
  ¬ ∃ a b : α, X.Adj a b ∧ a ≠ s ∧ b ≠ s ∧ ∀ c : α, X.Adj s c → X.Adj a c ∨ X.Adj b c

lemma isGraphSingleton_iff_of_iso {α : Type*} {β : Type*}
    {X : SimpleGraph α} {Y : SimpleGraph β} (φ : X ≃g Y) (s : α) :
    IsGraphSingleton X s ↔ IsGraphSingleton Y (φ s) := by
  constructor
  · intro hs ⟨a, b, hab, has, hbs, hcov⟩
    apply hs
    refine ⟨φ.symm a, φ.symm b, (φ.symm.map_rel_iff).mpr hab, ?_, ?_, ?_⟩
    · intro h; apply has; simpa using congrArg φ h
    · intro h; apply hbs; simpa using congrArg φ h
    · intro c hsc
      rcases hcov (φ c) (φ.map_rel_iff.mpr hsc) with hac | hbc
      · left; exact (φ.map_rel_iff).mp (by simpa using hac)
      · right; exact (φ.map_rel_iff).mp (by simpa using hbc)
  · intro hs ⟨a, b, hab, has, hbs, hcov⟩
    apply hs
    refine ⟨φ a, φ b, φ.map_rel_iff.mpr hab, ?_, ?_, ?_⟩
    · intro h; exact has (φ.injective h)
    · intro h; exact hbs (φ.injective h)
    · intro c hsc
      have h1 : X.Adj s (φ.symm c) := (φ.map_rel_iff).mp (by simpa using hsc)
      rcases hcov (φ.symm c) h1 with hac | hbc
      · left; simpa using φ.map_rel_iff.mpr hac
      · right; simpa using φ.map_rel_iff.mpr hbc

lemma singleton_connected {V : Type u} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  have : Nonempty ({x} : Set V) := ⟨⟨x, Set.mem_singleton x⟩⟩
  refine ⟨fun a b => ?_⟩
  have hab : a = b :=
    Subtype.ext (by rw [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2])
  subst hab
  exact Reachable.refl _

def singletonSet {V : Type u} (G : SimpleGraph V) (x : V) : ConnectedSets G :=
  ⟨{x}, Set.singleton_nonempty x, singleton_connected G x⟩

lemma singletonSet_injective {V : Type u} (G : SimpleGraph V) :
    Function.Injective (singletonSet G) := by
  intro x y h
  exact Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)

lemma hadwiger_adj_singleton_iff {V : Type u} (G : SimpleGraph V) (x y : V) :
    (hadwiger G).Adj (singletonSet G x) (singletonSet G y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨_, a, ha, b, hb, hab⟩
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at hab
    exact hab
  · intro hxy
    exact ⟨Set.disjoint_singleton.mpr (G.ne_of_adj hxy), x, Set.mem_singleton x,
      y, Set.mem_singleton y, hxy⟩

def walkLiftInduce {V : Type u} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ w ∈ p.support, w ∈ S),
      (G.induce S).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, Walk.nil, _ => Walk.nil
  | a, _, @Walk.cons _ _ _ w _ h q, hp =>
    Walk.cons
      (show (G.induce S).Adj ⟨a, hp a (List.mem_cons_self ..)⟩
        ⟨w, hp w (List.mem_cons_of_mem _ q.start_mem_support)⟩ from h)
      (walkLiftInduce q (fun z hz => hp z (List.mem_cons_of_mem _ hz)))

lemma reachable_induce_mono {V : Type u} {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {a b : S} (h : (G.induce S).Reachable a b) :
    (G.induce T).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := by
  obtain ⟨p⟩ := h
  refine ⟨?_⟩
  induction p with
  | nil => exact Walk.nil
  | @cons u w _ hadj _ ih =>
    exact Walk.cons (show (G.induce T).Adj ⟨u.1, hST u.2⟩ ⟨w.1, hST w.2⟩ from hadj) ih

lemma connected_induce_union_of_adj {V : Type u} {G : SimpleGraph V} {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    (G.induce (A ∪ B)).Connected := by
  have : Nonempty (A ∪ B : Set V) := ⟨⟨a, Or.inl ha⟩⟩
  refine ⟨fun x y => ?_⟩
  have hax : ∀ z : (A ∪ B : Set V), (G.induce (A ∪ B)).Reachable ⟨a, Or.inl ha⟩ z := by
    rintro ⟨z, hz | hz⟩
    · exact reachable_induce_mono Set.subset_union_left (hA.preconnected ⟨a, ha⟩ ⟨z, hz⟩)
    · have h1 : (G.induce (A ∪ B)).Adj ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩ := hab
      have h2 := reachable_induce_mono (Set.subset_union_right (s := A) (t := B))
        (hB.preconnected ⟨b, hb⟩ ⟨z, hz⟩)
      exact h1.reachable.trans h2
  exact (hax x).symm.trans (hax y)

lemma connected_induce_union_of_mem {V : Type u} {G : SimpleGraph V} {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {a : V} (ha : a ∈ A) (hb : a ∈ B) :
    (G.induce (A ∪ B)).Connected := by
  have : Nonempty (A ∪ B : Set V) := ⟨⟨a, Or.inl ha⟩⟩
  refine ⟨fun x y => ?_⟩
  have hax : ∀ z : (A ∪ B : Set V), (G.induce (A ∪ B)).Reachable ⟨a, Or.inl ha⟩ z := by
    rintro ⟨z, hz | hz⟩
    · exact reachable_induce_mono Set.subset_union_left (hA.preconnected ⟨a, ha⟩ ⟨z, hz⟩)
    · exact reachable_induce_mono Set.subset_union_right (hB.preconnected ⟨a, hb⟩ ⟨z, hz⟩)
  exact (hax x).symm.trans (hax y)

lemma walkSupport_connected {V : Type u} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (G.induce {x : V | x ∈ p.support}).Connected := by
  induction p with
  | @nil u =>
    have hset : {x : V | x ∈ (Walk.nil (G := G) (u := u)).support} = {u} := by
      ext x; simp
    rw [hset]
    exact singleton_connected G u
  | @cons u w v h q ih =>
    have hset : {x : V | x ∈ (Walk.cons h q).support} = {u} ∪ {x : V | x ∈ q.support} := by
      ext x; simp
    rw [hset]
    exact connected_induce_union_of_adj (singleton_connected G u) ih
      (Set.mem_singleton u) q.start_mem_support h

def compIn {V : Type u} (G : SimpleGraph V) (S : Set V) (x₀ : V) (hx₀ : x₀ ∈ S) : Set V :=
  {x : V | ∃ hx : x ∈ S, (G.induce S).Reachable ⟨x₀, hx₀⟩ ⟨x, hx⟩}

lemma mem_compIn_self {V : Type u} (G : SimpleGraph V) (S : Set V) (x₀ : V) (hx₀ : x₀ ∈ S) :
    x₀ ∈ compIn G S x₀ hx₀ :=
  ⟨hx₀, Reachable.refl _⟩

lemma compIn_connected {V : Type u} (G : SimpleGraph V) (S : Set V) (x₀ : V) (hx₀ : x₀ ∈ S) :
    (G.induce (compIn G S x₀ hx₀)).Connected := by
  have hstep : ∀ {a b : S} (q : (G.induce S).Walk a b)
      (ha : (G.induce S).Reachable ⟨x₀, hx₀⟩ a),
      (G.induce (compIn G S x₀ hx₀)).Reachable
        ⟨a.1, ⟨a.2, ha⟩⟩ ⟨b.1, ⟨b.2, ha.trans ⟨q⟩⟩⟩ := by
    intro a b q ha
    induction q with
    | nil => exact Reachable.refl _
    | @cons u w v hadj r ih =>
      have hw : (G.induce S).Reachable ⟨x₀, hx₀⟩ w := ha.trans hadj.reachable
      have h1 : (G.induce (compIn G S x₀ hx₀)).Adj ⟨u.1, ⟨u.2, ha⟩⟩ ⟨w.1, ⟨w.2, hw⟩⟩ := hadj
      exact h1.reachable.trans (ih hw)
  have : Nonempty (compIn G S x₀ hx₀) := ⟨⟨x₀, mem_compIn_self G S x₀ hx₀⟩⟩
  refine ⟨fun x y => ?_⟩
  have hfrom : ∀ z : compIn G S x₀ hx₀,
      (G.induce (compIn G S x₀ hx₀)).Reachable ⟨x₀, mem_compIn_self G S x₀ hx₀⟩ z := by
    rintro ⟨z, hzS, ⟨p⟩⟩
    exact hstep p (Reachable.refl _)
  exact (hfrom x).symm.trans (hfrom y)

lemma walk_avoid_or_last_exit {V : Type u} {G : SimpleGraph V} {A : Set V} {v : V} (hv : v ∉ A) :
    ∀ {u : V} (p : G.Walk u v),
      (∀ z ∈ p.support, z ∉ A) ∨
      ∃ a ∈ A, ∃ b, ∃ hb : b ∉ A, G.Adj a b ∧ (G.induce Aᶜ).Reachable ⟨b, hb⟩ ⟨v, hv⟩
  | _, Walk.nil => Or.inl (by simp [hv])
  | u, Walk.cons h q => by
    rcases walk_avoid_or_last_exit hv q with hq | hexit
    · by_cases hu : u ∈ A
      · right
        have hw : _ ∉ A := hq _ q.start_mem_support
        exact ⟨u, hu, _, hw, h, ⟨walkLiftInduce q hq⟩⟩
      · left
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hu
        · exact hq z hz'
    · exact Or.inr hexit

lemma exists_last_exit {V : Type u} {G : SimpleGraph V} {A : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a ∈ A, ∃ b, ∃ hb : b ∉ A, G.Adj a b ∧ (G.induce Aᶜ).Reachable ⟨b, hb⟩ ⟨v, hv⟩ := by
  rcases walk_avoid_or_last_exit hv p with hall | hexit
  · exact absurd hu (hall u p.start_mem_support)
  · exact hexit

lemma singleton_isGraphSingleton_of_mem {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    {v : V} {A B : ConnectedSets G}
    (hAB : (hadwiger G).Adj A B) (hAv : A ≠ singletonSet G v)
    (hvA : v ∈ A.1)
    (hcov : ∀ C : ConnectedSets G, (hadwiger G).Adj (singletonSet G v) C →
      (hadwiger G).Adj A C ∨ (hadwiger G).Adj B C) : False := by
  have hvB : v ∉ B.1 := Set.disjoint_left.mp hAB.1 hvA
  have hexw : ∃ w ∈ A.1, w ≠ v := by
    by_contra h
    push Not at h
    apply hAv
    apply Subtype.ext
    ext x
    simp only [singletonSet, Set.mem_singleton_iff]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ hvA⟩
  obtain ⟨w, hwA, hwv⟩ := hexw
  obtain ⟨b₀, hb₀B⟩ := B.2.1
  have hb₀v : b₀ ∉ ({v} : Set V) := fun h => hvB (Set.mem_singleton_iff.mp h ▸ hb₀B)
  let K : Set V := compIn G ({v}ᶜ) b₀ hb₀v
  let Ks : ConnectedSets G :=
    ⟨K, ⟨b₀, mem_compIn_self G ({v}ᶜ) b₀ hb₀v⟩, compIn_connected G ({v}ᶜ) b₀ hb₀v⟩
  have hK_adj_v : (hadwiger G).Adj (singletonSet G v) Ks := by
    obtain ⟨p⟩ := hG.preconnected v b₀
    obtain ⟨a, ha, b, hb, hab, hreach⟩ := exists_last_exit p (Set.mem_singleton v) hb₀v
    rw [Set.mem_singleton_iff.mp ha] at hab
    refine ⟨?_, v, Set.mem_singleton v, b, ⟨hb, hreach.symm⟩, hab⟩
    change Disjoint ({v} : Set V) K
    rw [Set.disjoint_singleton_left]
    exact fun hvK => hvK.1 (Set.mem_singleton v)
  have hK_not_B : ¬ (hadwiger G).Adj B Ks :=
    fun hBK => Set.disjoint_left.mp hBK.1 hb₀B (mem_compIn_self G ({v}ᶜ) b₀ hb₀v)
  have hdisjAK : Disjoint A.1 K := ((hcov Ks hK_adj_v).resolve_right hK_not_B).1
  have hwv' : w ∉ ({v} : Set V) := fun h => hwv (Set.mem_singleton_iff.mp h)
  let C : Set V := compIn G ({v}ᶜ) w hwv'
  let Cs : ConnectedSets G :=
    ⟨C, ⟨w, mem_compIn_self G ({v}ᶜ) w hwv'⟩, compIn_connected G ({v}ᶜ) w hwv'⟩
  have hC_adj_v : (hadwiger G).Adj (singletonSet G v) Cs := by
    obtain ⟨p⟩ := hG.preconnected v w
    obtain ⟨a, ha, b, hb, hab, hreach⟩ := exists_last_exit p (Set.mem_singleton v) hwv'
    rw [Set.mem_singleton_iff.mp ha] at hab
    refine ⟨?_, v, Set.mem_singleton v, b, ⟨hb, hreach.symm⟩, hab⟩
    change Disjoint ({v} : Set V) C
    rw [Set.disjoint_singleton_left]
    exact fun hvC => hvC.1 (Set.mem_singleton v)
  have hC_not_A : ¬ (hadwiger G).Adj A Cs :=
    fun hAC => Set.disjoint_left.mp hAC.1 hwA (mem_compIn_self G ({v}ᶜ) w hwv')
  obtain ⟨_, b, hbB, c, hcC, hbc⟩ := (hcov Cs hC_adj_v).resolve_left hC_not_A
  have hBsub : B.1 ⊆ ({v} : Set V)ᶜ := fun x hx hxv => hvB (Set.mem_singleton_iff.mp hxv ▸ hx)
  have hbK : (G.induce ({v}ᶜ)).Reachable ⟨b₀, hb₀v⟩ ⟨b, hBsub hbB⟩ :=
    reachable_induce_mono hBsub (B.2.2.preconnected ⟨b₀, hb₀B⟩ ⟨b, hbB⟩)
  have hbc' : (G.induce ({v}ᶜ)).Adj ⟨b, hBsub hbB⟩ ⟨c, hcC.1⟩ := hbc
  have hwK : w ∈ K := ⟨hwv', (hbK.trans hbc'.reachable).trans hcC.2.symm⟩
  exact Set.disjoint_left.mp hdisjAK hwA hwK

lemma singleton_isGraphSingleton {V : Type u} {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    IsGraphSingleton (hadwiger G) (singletonSet G v) := by
  classical
  rintro ⟨A, B, hAB, hAv, hBv, hcov⟩
  by_cases hvA : v ∈ A.1
  · exact singleton_isGraphSingleton_of_mem hG hAB hAv hvA hcov
  · by_cases hvB : v ∈ B.1
    · exact singleton_isGraphSingleton_of_mem hG hAB.symm hBv hvB
        (fun C hC => (hcov C hC).symm)
    · obtain ⟨a₀, ha₀A⟩ := A.2.1
      obtain ⟨b₀, hb₀B⟩ := B.2.1
      obtain ⟨p⟩ := hG.preconnected v a₀
      let q := p.toPath
      have hva₀ : v ≠ a₀ := fun h => hvA (h ▸ ha₀A)
      cases hq : q.1 with
      | nil => exact hva₀ rfl
      | @cons _ u _ hvu r =>
        have hnodup : (Walk.cons hvu r).support.Nodup := hq ▸ q.2.support_nodup
        have hvr : v ∉ r.support := (List.nodup_cons.mp hnodup).1
        let Pset : Set V := {x : V | x ∈ r.support}
        have hP_conn : (G.induce Pset).Connected := walkSupport_connected r
        obtain ⟨_, a₁, ha₁A, b₁, hb₁B, hab₁⟩ := hAB
        have hAB_conn : (G.induce (A.1 ∪ B.1)).Connected :=
          connected_induce_union_of_adj A.2.2 B.2.2 ha₁A hb₁B hab₁
        let Cset : Set V := Pset ∪ (A.1 ∪ B.1)
        have hC_conn : (G.induce Cset).Connected :=
          connected_induce_union_of_mem hP_conn hAB_conn r.end_mem_support (Or.inl ha₀A)
        let Cs : ConnectedSets G := ⟨Cset, ⟨a₀, Or.inr (Or.inl ha₀A)⟩, hC_conn⟩
        have hvC : v ∉ Cset := by
          rintro (h1 | h2 | h3)
          · exact hvr h1
          · exact hvA h2
          · exact hvB h3
        have hC_adj_v : (hadwiger G).Adj (singletonSet G v) Cs :=
          ⟨Set.disjoint_singleton_left.mpr hvC, v, Set.mem_singleton v,
            u, Or.inl r.start_mem_support, hvu⟩
        rcases hcov Cs hC_adj_v with hAC | hBC
        · exact Set.disjoint_left.mp hAC.1 ha₀A (Or.inr (Or.inl ha₀A))
        · exact Set.disjoint_left.mp hBC.1 hb₀B (Or.inr (Or.inr hb₀B))

lemma connected_split_two {α : Type u} (H : SimpleGraph α) (hH : H.Connected)
    {x y : α} (hxy : x ≠ y) :
    ∃ A B : Set α, Disjoint A B ∧ A ∪ B = Set.univ ∧
      x ∈ A ∧ y ∈ B ∧ (H.induce A).Connected ∧ (H.induce B).Connected ∧
      ∃ a ∈ A, ∃ b ∈ B, H.Adj a b := by
  let fam : Set (Set α) := {A : Set α | x ∈ A ∧ y ∉ A ∧ (H.induce A).Connected}
  have hchain : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → ∃ ub ∈ fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    by_cases hce : c.Nonempty
    · refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · obtain ⟨A₀, hA₀⟩ := hce
        exact Set.mem_sUnion.mpr ⟨A₀, hA₀, (hc hA₀).1⟩
      · intro hy
        obtain ⟨A₀, hA₀, hyA₀⟩ := Set.mem_sUnion.mp hy
        exact (hc hA₀).2.1 hyA₀
      · obtain ⟨A₀, hA₀⟩ := hce
        have : Nonempty (⋃₀ c : Set α) :=
          ⟨⟨x, Set.mem_sUnion.mpr ⟨A₀, hA₀, (hc hA₀).1⟩⟩⟩
        refine ⟨fun u v => ?_⟩
        obtain ⟨A₁, hA₁, hu₁⟩ := Set.mem_sUnion.mp u.2
        obtain ⟨A₂, hA₂, hv₂⟩ := Set.mem_sUnion.mp v.2
        rcases hch.total hA₁ hA₂ with h12 | h21
        · exact reachable_induce_mono (Set.subset_sUnion_of_mem hA₂)
            ((hc hA₂).2.2.preconnected ⟨u.1, h12 hu₁⟩ ⟨v.1, hv₂⟩)
        · exact reachable_induce_mono (Set.subset_sUnion_of_mem hA₁)
            ((hc hA₁).2.2.preconnected ⟨u.1, hu₁⟩ ⟨v.1, h21 hv₂⟩)
    · refine ⟨{x}, ⟨Set.mem_singleton x, fun h => hxy (Set.mem_singleton_iff.mp h).symm,
        singleton_connected H x⟩, fun s hs => (hce ⟨s, hs⟩).elim⟩
  obtain ⟨A, hA_mem, hA_max⟩ := zorn_subset fam hchain
  obtain ⟨hxA, hyA, hA_conn⟩ := hA_mem
  let B : Set α := Aᶜ
  have hB_conn : (H.induce B).Connected := by
    have : Nonempty B := ⟨⟨y, hyA⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreach_y : ∀ z : B, (H.induce B).Reachable z ⟨y, hyA⟩ := by
      intro z
      by_contra hzy
      let K : Set α := compIn H B z.1 z.2
      have hK_conn : (H.induce K).Connected := compIn_connected H B z.1 z.2
      have hyK : y ∉ K := fun ⟨_, hr⟩ => hzy hr
      obtain ⟨p⟩ := hH.preconnected x z.1
      obtain ⟨a, haA, b, hbB, hab, hbz⟩ := exists_last_exit p hxA z.2
      have hbK : b ∈ K := ⟨hbB, hbz.symm⟩
      have hAK_mem : A ∪ K ∈ fam :=
        ⟨Or.inl hxA, fun h => h.elim hyA hyK,
          connected_induce_union_of_adj hA_conn hK_conn haA hbK hab⟩
      have hAK_sub : A ∪ K ⊆ A := hA_max hAK_mem Set.subset_union_left
      exact z.2 (hAK_sub (Or.inr (mem_compIn_self H B z.1 z.2)))
    exact (hreach_y u).trans (hreach_y v).symm
  obtain ⟨p⟩ := hH.preconnected x y
  obtain ⟨a, haA, b, hbB, hab, _⟩ := exists_last_exit p hxA hyA
  exact ⟨A, B, disjoint_compl_right, Set.union_compl_self A, hxA, hyA, hA_conn, hB_conn,
    a, haA, b, hbB, hab⟩

def walkMapSubtype {V : Type u} {G : SimpleGraph V} {S : Set V} {A : Set S} :
    ∀ {a b : A}, ((G.induce S).induce A).Walk a b →
      (G.induce (Subtype.val '' A)).Walk ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩ ⟨b.1.1, ⟨b.1, b.2, rfl⟩⟩
  | _, _, Walk.nil => Walk.nil
  | a, _, @Walk.cons _ _ _ w _ hadj q =>
    Walk.cons (show (G.induce (Subtype.val '' A)).Adj
      ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩ ⟨w.1.1, ⟨w.1, w.2, rfl⟩⟩ from hadj) (walkMapSubtype q)

lemma connected_induce_image_subtype {V : Type u} {G : SimpleGraph V} {S : Set V} {A : Set S}
    (hA : ((G.induce S).induce A).Connected) :
    (G.induce (Subtype.val '' A)).Connected := by
  have : Nonempty (Subtype.val '' A : Set V) := by
    obtain ⟨⟨⟨x, hxS⟩, hxA⟩⟩ := hA.nonempty
    exact ⟨⟨x, ⟨⟨x, hxS⟩, hxA, rfl⟩⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨u', hu'A, hu'eq⟩ := u.2
  obtain ⟨v', hv'A, hv'eq⟩ := v.2
  obtain ⟨p⟩ := hA.preconnected ⟨u', hu'A⟩ ⟨v', hv'A⟩
  have hwalk := walkMapSubtype p
  have hu_eq : (⟨u'.1, ⟨u', hu'A, rfl⟩⟩ : (Subtype.val '' A : Set V)) = u := Subtype.ext hu'eq
  have hv_eq : (⟨v'.1, ⟨v', hv'A, rfl⟩⟩ : (Subtype.val '' A : Set V)) = v := Subtype.ext hv'eq
  exact hu_eq ▸ hv_eq ▸ ⟨hwalk⟩

lemma isGraphSingleton_iff_exists_singleton {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    (S : ConnectedSets G) :
    IsGraphSingleton (hadwiger G) S ↔ ∃ v : V, S = singletonSet G v := by
  constructor
  · intro hS
    obtain ⟨x, hxS⟩ := S.2.1
    refine ⟨x, ?_⟩
    apply Subtype.ext
    ext z
    simp only [singletonSet, Set.mem_singleton_iff]
    refine ⟨fun hzS => ?_, fun hzx => hzx ▸ hxS⟩
    by_contra hzx
    obtain ⟨A, B, hdisj, hunion, hxA, hzB, hA_conn, hB_conn, a, haA, b, hbB, hab⟩ :=
      connected_split_two (G.induce S.1) S.2.2 (show (⟨x, hxS⟩ : S.1) ≠ ⟨z, hzS⟩ from
        fun h => hzx (congrArg Subtype.val h).symm)
    let A' : Set V := Subtype.val '' A
    let B' : Set V := Subtype.val '' B
    let As : ConnectedSets G :=
      ⟨A', ⟨x, ⟨⟨x, hxS⟩, hxA, rfl⟩⟩, connected_induce_image_subtype hA_conn⟩
    let Bs : ConnectedSets G :=
      ⟨B', ⟨z, ⟨⟨z, hzS⟩, hzB, rfl⟩⟩, connected_induce_image_subtype hB_conn⟩
    have hdisj' : Disjoint A' B' :=
      Set.disjoint_image_of_injective Subtype.val_injective hdisj
    have hunion' : A' ∪ B' = S.1 := by
      ext w
      constructor
      · rintro (⟨⟨u, huS⟩, _, rfl⟩ | ⟨⟨u, huS⟩, _, rfl⟩) <;> exact huS
      · intro hwS
        have hmem : (⟨w, hwS⟩ : S.1) ∈ A ∪ B := by rw [hunion]; trivial
        rcases hmem with h1 | h2
        · exact Or.inl ⟨⟨w, hwS⟩, h1, rfl⟩
        · exact Or.inr ⟨⟨w, hwS⟩, h2, rfl⟩
    have hAB_adj : (hadwiger G).Adj As Bs :=
      ⟨hdisj', a.1, ⟨a, haA, rfl⟩, b.1, ⟨b, hbB, rfl⟩, hab⟩
    have hAS : As ≠ S := by
      intro h
      have hval : A' = S.1 := congrArg Subtype.val h
      exact Set.disjoint_left.mp hdisj' (hval.symm ▸ hzS) ⟨⟨z, hzS⟩, hzB, rfl⟩
    have hBS : Bs ≠ S := by
      intro h
      have hval : B' = S.1 := congrArg Subtype.val h
      exact Set.disjoint_left.mp hdisj' ⟨⟨x, hxS⟩, hxA, rfl⟩ (hval.symm ▸ hxS)
    apply hS
    refine ⟨As, Bs, hAB_adj, hAS, hBS, fun C hSC => ?_⟩
    obtain ⟨hSC_disj, s, hsS, c, hcC, hsc⟩ := hSC
    rcases (hunion'.symm ▸ hsS : s ∈ A' ∪ B') with hsA | hsB
    · left
      refine ⟨hSC_disj.mono_left ?_, s, hsA, c, hcC, hsc⟩
      rw [← hunion']; exact Set.subset_union_left
    · right
      refine ⟨hSC_disj.mono_left ?_, s, hsB, c, hcC, hsc⟩
      rw [← hunion']; exact Set.subset_union_right
  · rintro ⟨v, rfl⟩
    exact singleton_isGraphSingleton hG v

lemma reconstruct :
    ∀ (V : Type u) (W : Type v) [Infinite V] [Infinite W]
      (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
      Nonempty (hadwiger G ≃g hadwiger H) → Nonempty (G ≃g H) := by
  intro V W _ _ G H hG hH ⟨φ⟩
  have hfwd : ∀ x : V, ∃ y : W, φ (singletonSet G x) = singletonSet H y := fun x =>
    (isGraphSingleton_iff_exists_singleton hH _).mp
      ((isGraphSingleton_iff_of_iso φ _).mp (singleton_isGraphSingleton hG x))
  have hbwd : ∀ y : W, ∃ x : V, φ.symm (singletonSet H y) = singletonSet G x := fun y =>
    (isGraphSingleton_iff_exists_singleton hG _).mp
      ((isGraphSingleton_iff_of_iso φ.symm _).mp (singleton_isGraphSingleton hH y))
  let f : V → W := fun x => Classical.choose (hfwd x)
  let g : W → V := fun y => Classical.choose (hbwd y)
  have hf : ∀ x : V, φ (singletonSet G x) = singletonSet H (f x) :=
    fun x => Classical.choose_spec (hfwd x)
  have hg : ∀ y : W, φ.symm (singletonSet H y) = singletonSet G (g y) :=
    fun y => Classical.choose_spec (hbwd y)
  let e : V ≃ W := {
    toFun := f
    invFun := g
    left_inv := fun x => singletonSet_injective G (by
      rw [← hg (f x), ← hf x, φ.symm_apply_apply])
    right_inv := fun y => singletonSet_injective H (by
      rw [← hf (g y), ← hg y, φ.apply_symm_apply])
  }
  refine ⟨⟨e, fun {x y} => ?_⟩⟩
  change H.Adj (f x) (f y) ↔ G.Adj x y
  rw [← hadwiger_adj_singleton_iff H, ← hf x, ← hf y, φ.map_rel_iff,
    hadwiger_adj_singleton_iff G]

end OMA.P198417

theorem OMA.solution : type_of% @OMA.S_mo_198417.main :=
  OMA.P198417.reconstruct
