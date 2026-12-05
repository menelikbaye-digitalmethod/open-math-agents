import OMAReductions.R_opg_antidirected_trees_in_digraphs_R1

/- Split the host into a copy for arc tails and a copy for arc heads. A copy of the tree
can use different labels within each part yet repeat an original label across the two parts.
A copy maximizing the number of original labels blocks every one-vertex repair. -/
namespace OMA.R_opg_antidirected_trees_in_digraphs_R1_H2_R1
open OMA.S_opg_antidirected_trees_in_digraphs

/-- The tree embeds with distinct images within its source class and within its sink class. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ), 2 ≤ k →
    (k-2)*Fintype.card V < (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card →
    ∀ T : Digraph (Fin k), IsAntidirectedTree T → ∃ f : Fin k → V, (∀ x y, T.Adj x y → D.Adj (f x) (f y)) ∧
      ∀ x y, ((∃ u, T.Adj x u) ↔ (∃ u, T.Adj y u)) → f x=f y → x=y

/-- If every single-vertex repair of a collision is blocked by an incident arc,
and each color class has a deficient Hall set after the opposite labels are fixed,
a simultaneous rearrangement in the sparsity circuit increases the number of labels. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ), 2 ≤ k →
    (∀ v, ¬ D.Adj v v) →
    (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card=(k-2)*Fintype.card V+1 →
    (∀ S : Finset V, S≠Finset.univ →
      (Finset.univ.filter (fun p : V × V => p.1∈S ∧ p.2∈S ∧ D.Adj p.1 p.2)).card ≤ (k-2)*S.card) →
    ∀ T : Digraph (Fin k), IsAntidirectedTree T → ∀ f : Fin k → V,
      (∀ x y, T.Adj x y → D.Adj (f x) (f y)) → (∀ x y, ((∃ u, T.Adj x u) ↔ (∃ u, T.Adj y u)) → f x=f y → x=y) → ¬Function.Injective f →
      (∀ x, (∃ j, j≠x ∧ f j=f x) → ∀ z, z∉Finset.univ.image f →
        (∃ y,T.Adj x y ∧ ¬D.Adj z (f y)) ∨ (∃ y,T.Adj y x ∧ ¬D.Adj (f y) z)) →
      (∀ b : Bool, ∃ Y : Finset (Fin k), ∃ U : Finset V, U.card<Y.card ∧
        (∀ y∈Y, ((∃ w,T.Adj y w) ↔ b=true)) ∧ ∀ y∈Y, ∀ z,
          (∀ i, (¬((∃ w,T.Adj i w) ↔ b=true)) → f i≠z) →
          (∀ i,T.Adj y i → D.Adj z (f i)) → (∀ i,T.Adj i y → D.Adj (f i) z) → z∈U) →
      ∃ g : Fin k → V, (∀ x y, T.Adj x y → D.Adj (g x) (g y)) ∧ (∀ x y, ((∃ u, T.Adj x u) ↔ (∃ u, T.Adj y u)) → g x=g y → x=y) ∧
        (Finset.univ.image f).card<(Finset.univ.image g).card

open Finset
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
theorem grow {T : A → A → Prop} {D : V → V → Prop} {c : A → Bool} {f : A → V}
    (loopless : ∀ x,¬T x x) (hf : ((∀ x y,T x y → D (f x) (f y)) ∧ (∀ x y,c x=c y → f x=f y → x=y))) {x j : A} (ne : j≠x) (same : f j=f x)
    {z : V} (fresh : z∉Finset.univ.image f) (outgoing : ∀ w,T x w → D z (f w))
    (incoming : ∀ w,T w x → D (f w) z) :
    ∃ g : A → V, ((∀ x y,T x y → D (g x) (g y)) ∧ (∀ x y,c x=c y → g x=g y → x=y)) ∧ (Finset.univ.image f).card<(Finset.univ.image g).card := by
  classical
  let g (i : A) := if i=x then z else f i
  have atx : g x=z := by simp [g]
  have other (i : A) (h : i≠x) : g i=f i := by simp [g,h]
  have absent (i : A) : z≠f i := fun e => fresh (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro a b e
    by_cases p : a=x
    · subst a
      have nb : b≠x := by rintro rfl; exact loopless _ e
      rw [atx,other _ nb]; exact outgoing _ e
    by_cases q : b=x
    · subst b; rw [atx,other _ p]; exact incoming _ e
    · rw [other _ p,other _ q]; exact hf.1 _ _ e
  · intro a b col eq
    by_cases h : a=x <;> by_cases k : b=x
    · exact h.trans k.symm
    · subst a; rw [atx,other _ k] at eq; exact (absent _ eq).elim
    · subst b; rw [atx,other _ h] at eq; exact (absent _ eq.symm).elim
    · rw [other _ h,other _ k] at eq; exact hf.2 _ _ col eq
  · apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      by_cases h : i=x
      · subst i; exact mem_image.mpr ⟨j,mem_univ _,(other _ ne).trans same⟩
      · exact mem_image.mpr ⟨i,mem_univ _,other _ h⟩
    · intro eq; apply fresh; rw [eq]
      exact mem_image.mpr ⟨x,mem_univ _,atx⟩

theorem maximal {T : A → A → Prop} {D : V → V → Prop} {c : A → Bool}
    (loopless : ∀ x,¬T x x) (ex : ∃ f : A → V,((∀ x y,T x y → D (f x) (f y)) ∧ (∀ x y,c x=c y → f x=f y → x=y))) :
    ∃ f : A → V, ((∀ x y,T x y → D (f x) (f y)) ∧ (∀ x y,c x=c y → f x=f y → x=y)) ∧ (∀ x, (∃ j,j≠x ∧ f j=f x) → ∀ z,z∉Finset.univ.image f → (∃ w,T x w ∧ ¬D z (f w)) ∨ (∃ w,T w x ∧ ¬D (f w) z)) ∧
        ∀ g,((∀ x y,T x y → D (g x) (g y)) ∧ (∀ x y,c x=c y → g x=g y → x=y)) → (Finset.univ.image g).card ≤ (Finset.univ.image f).card := by
  classical
  let F := univ.filter (fun f : A → V => (∀ x y,T x y → D (f x) (f y)) ∧ (∀ x y,c x=c y → f x=f y → x=y))
  obtain ⟨f0,h0⟩ := ex
  obtain ⟨f,hf,best⟩ := Finset.exists_max_image F (fun g => (Finset.univ.image g).card)
    ⟨f0,Finset.mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  have val := (Finset.mem_filter.mp hf).2
  have bound (g : A → V) (hg : ((∀ x y,T x y → D (g x) (g y)) ∧ (∀ x y,c x=c y → g x=g y → x=y))) := best g (Finset.mem_filter.mpr ⟨mem_univ _,hg⟩)
  refine ⟨f,val,?_,bound⟩
  rintro x ⟨j,ne,eq⟩ z fresh
  by_contra! bad
  obtain ⟨g,hg,larger⟩ := grow loopless val ne eq fresh bad.1 bad.2
  exact larger.not_ge (bound g hg)

theorem witness {T : A → A → Prop} {D : V → V → Prop} {c : A → Bool} {f : A → V}
    (color : ∀ x y, T x y → c x≠c y) (hf : ((∀ x y,T x y → D (f x) (f y)) ∧ (∀ x y,c x=c y → f x=f y → x=y)))
    (impossible : ¬∃ g : A → V, Function.Injective g ∧ ∀ x y,T x y → D (g x) (g y))
    (b : Bool) :
    ∃ Y : Finset A, ∃ U : Finset V, U.card<Y.card ∧ (∀ y∈Y,c y=b) ∧
      ∀ y∈Y, ∀ z, (∀ i,c i≠b → f i≠z) → (∀ i,T y i → D z (f i)) →
        (∀ i,T i y → D (f i) z) → z∈U := by
  classical
  let Side := {x : A // c x=b}
  let N (y : Side) := univ.filter (fun z : V => (∀ i,c i≠b → f i≠z) ∧
    (∀ i,T y i → D z (f i)) ∧ (∀ i,T i y → D (f i) z))
  by_cases hall : ∀ S : Finset Side,S.card ≤ (S.biUnion N).card
  · obtain ⟨h,inj,choices⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
    let g (x : A) := if e : c x=b then h ⟨x,e⟩ else f x
    have here (x : A) (e : c x=b) : g x=h ⟨x,e⟩ := by simp [g,e]
    have there (x : A) (e : c x≠b) : g x=f x := by simp [g,e]
    exfalso; apply impossible
    refine ⟨g,?_,?_⟩
    · intro x y eq
      by_cases p : c x=b <;> by_cases q : c y=b
      · rw [here _ p,here _ q] at eq; exact congrArg Subtype.val (inj eq)
      · rw [here _ p,there _ q] at eq
        exact ((mem_filter.mp (choices ⟨x,p⟩)).2.1 y q eq.symm).elim
      · rw [there _ p,here _ q] at eq
        exact ((mem_filter.mp (choices ⟨y,q⟩)).2.1 x p eq).elim
      · rw [there _ p,there _ q] at eq
        have e : c x=c y := by cases a : c x <;> cases d : c y <;> cases b <;> simp_all
        exact hf.2 _ _ e eq
    · intro x y e
      by_cases p : c x=b
      · have q : c y≠b := fun eq => color _ _ e (p.trans eq.symm)
        rw [here _ p,there _ q]; exact (mem_filter.mp (choices ⟨x,p⟩)).2.2.1 _ e
      by_cases q : c y=b
      · rw [there _ p,here _ q]; exact (mem_filter.mp (choices ⟨y,q⟩)).2.2.2 _ e
      · rw [there _ p,there _ q]; exact hf.1 _ _ e
  · push Not at hall
    obtain ⟨S,small⟩ := hall
    let emb : Side ↪ A := Function.Embedding.subtype _
    refine ⟨S.map emb,S.biUnion N,by simpa using small,?_,?_⟩
    · intro y hy; obtain ⟨x,_,rfl⟩ := mem_map.mp hy; exact x.property
    · intro y hy z avoid outgoing incoming
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,avoid,outgoing,incoming⟩⟩

theorem main : H1 → H2 → OMA.R_opg_antidirected_trees_in_digraphs_R1.H2 := by
  classical
  intro start augment
  intro V _ _ D _ k hk loops count sparse T tree
  let c (i : Fin k) := decide (∃ j,T.Adj i j)
  have color (i j : Fin k) : c i=c j ↔ ((∃ w,T.Adj i w) ↔ (∃ w,T.Adj j w)) := by simp [c]
  obtain ⟨seed,hseed,sep⟩ := start V D k hk (by omega) T tree
  have ir : ∀ x, ¬T.Adj x x := fun x h => tree.1 x x h h
  obtain ⟨f,⟨hom,distinct⟩,blocked,best⟩ := maximal (D:=D.Adj) (c:=c) ir
    ⟨seed,hseed,fun i j h => sep i j ((color i j).mp h)⟩
  by_contra impossible
  have ok : ¬Function.Injective f := fun injective => impossible ⟨f,injective,hom⟩
  have opp (i j : Fin k) (e : T.Adj i j) : c i≠c j := by
    have yes : ∃ u,T.Adj i u := ⟨j,e⟩
    have no : ¬∃ u,T.Adj j u := by
      rintro ⟨u,a⟩
      rcases tree.2.2 j with h|h
      · exact h i e
      · exact h u a
    simp [c,yes,no]
  have cb (i : Fin k) (b : Bool) : c i=b ↔ ((∃ u,T.Adj i u) ↔ b=true) := by
    cases b <;> simp [c]
  have hall (b : Bool) := witness opp ⟨hom,distinct⟩ impossible b
  obtain ⟨g,hg,dg,larger⟩ := augment V D k hk loops count sparse T tree f hom
      (fun i j h => distinct i j ((color i j).mpr h)) ok blocked (by
        intro b
        obtain ⟨Y,U,small,shade,cover⟩ := hall b
        refine ⟨Y,U,small,fun y hy => (cb y b).mp (shade y hy),?_⟩
        intro y hy z avoid
        exact cover y hy z (fun i h => avoid i (fun e => h ((cb i b).mpr e))))
  exact (larger.not_ge (best g ⟨hg,fun i j h => dg i j ((color i j).mp h)⟩)).elim
end OMA.R_opg_antidirected_trees_in_digraphs_R1_H2_R1
