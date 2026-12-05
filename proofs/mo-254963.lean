import OMAStatements.S_mo_254963

namespace Proof_S_mo_254963

open Function Finset

private theorem triangleFree_iff {V : Type} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False := by
  classical
  constructor
  · intro h x y z hxy hxz hyz
    exact h {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
  · intro h s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h x y z hxy hxz hyz

private theorem ncard_le_of_cover {U V : Type} [Fintype U] [Finite V]
    (s : Set V) (f : U → V) (h : s ⊆ Set.range f) :
    s.ncard ≤ Fintype.card U := by
  classical
  rw [← Finset.card_univ (α := U)]
  refine (Set.ncard_le_ncard h).trans ?_
  rw [show Set.range f = (Finset.univ.image f : Finset V) by ext; simp]
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le

/-- Bounds within a block and into each later block. -/
private def Capacity {V : Type} {k : ℕ}
    (G : SimpleGraph V) (b : V → Fin k) (D a : ℕ) : Prop :=
  ∀ v j, b v ≤ j →
    {w | G.Adj v w ∧ b w = j}.ncard ≤ if b v = j then D else a

private def HasRepresentatives {V : Type} {k : ℕ}
    (G : SimpleGraph V) (b : V → Fin k) (a m : ℕ) : Prop :=
  ∀ c : G.Coloring (Fin m), ∃ f : Fin k × Fin a → V,
    (∀ i, b (f i) = i.1) ∧ Injective (c ∘ f)

/-- A new copy chooses one old neighbor per vertex and per color slot in each old block.
The chosen neighbors come from distinct old copies. -/
private abbrev Choices {V W I : Type} {k a : ℕ} (b : V → Fin k) :=
  { f : W × (Fin k × Fin a) → I × V //
    Injective (Prod.fst ∘ f) ∧ ∀ i, b (f i).2 = i.2.1 }

private def attach {V W I : Type} {k a : ℕ} (b : V → Fin k)
    (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph ((I × V) ⊕ (Choices (I := I) (W := W) (a := a) b × W)) where
  Adj
    | .inl (i,v), .inl (j,w) => i = j ∧ G.Adj v w
    | .inl (i,v), .inr (f,w) => ∃ t, f.val (w,t) = (i,v)
    | .inr (f,w), .inl (i,v) => ∃ t, f.val (w,t) = (i,v)
    | .inr (f,v), .inr (g,w) => f = g ∧ H.Adj v w
  symm := by
    constructor
    rintro (⟨i,v⟩ | ⟨f,v⟩) (⟨j,w⟩ | ⟨g,w⟩)
    · exact fun h => ⟨h.1.symm, h.2.symm⟩
    · exact id
    · exact id
    · exact fun h => ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (⟨i,v⟩ | ⟨f,v⟩) h
    · exact G.irrefl h.2
    · exact H.irrefl h.2

private def attachBlock {V W I : Type} {k a : ℕ} (b : V → Fin k) :
    ((I × V) ⊕ (Choices (I := I) (W := W) (a := a) b × W)) → Fin (k+1)
  | .inl (_,v) => (b v).succ
  | .inr _ => 0

private theorem attach_triangleFree {V W I : Type} {k a : ℕ} (b : V → Fin k)
    (G : SimpleGraph V) (H : SimpleGraph W) (hg : G.CliqueFree 3) (hh : H.CliqueFree 3) :
    (attach (I := I) (a := a) b G H).CliqueFree 3 := by
  apply (triangleFree_iff _).2
  have twoOld (i j : I) (v w : V)
      (f : Choices (I := I) (W := W) (a := a) b) (x : W)
      (hvw : i = j ∧ G.Adj v w)
      (hv : ∃ t, f.val (x,t) = (i,v)) (hw : ∃ t, f.val (x,t) = (j,w)) : False := by
    obtain ⟨t,ht⟩ := hv
    obtain ⟨s,hs⟩ := hw
    have he : (x,t) = (x,s) := f.property.1 (by simp [Function.comp_def, ht, hs, hvw.1])
    exact G.ne_of_adj hvw.2 (by rw [he, hs] at ht; exact (congrArg Prod.snd ht).symm)
  have twoNew (i : I) (v : V)
      (f g : Choices (I := I) (W := W) (a := a) b) (x y : W)
      (hxy : f = g ∧ H.Adj x y)
      (hx : ∃ t, f.val (x,t) = (i,v)) (hy : ∃ t, g.val (y,t) = (i,v)) : False := by
    obtain ⟨rfl,hxy⟩ := hxy
    obtain ⟨t,ht⟩ := hx
    obtain ⟨s,hs⟩ := hy
    have he : (x,t) = (y,s) := f.property.1 (by simp [Function.comp_def, ht, hs])
    exact H.ne_of_adj hxy (congrArg Prod.fst he)
  rintro (⟨i,v⟩ | ⟨f,x⟩) (⟨j,w⟩ | ⟨g,y⟩) (⟨l,u⟩ | ⟨h,z⟩) h1 h2 h3
  · exact (triangleFree_iff G).1 hg v w u h1.2 h2.2 h3.2
  · exact twoOld i j v w h z h1 h2 h3
  · exact twoOld i l v u g y h2 h1 h3
  · exact twoNew i v g h y z h3 h1 h2
  · exact twoOld j l w u f x h3 h1 h2
  · exact twoNew j w f h x z h2 h1 h3
  · exact twoNew l u f g x y h1 h2 h3
  · exact (triangleFree_iff H).1 hh x y z h1.2 h2.2 h3.2

private theorem attach_capacity {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
    {k D a : ℕ} (b : V → Fin k) (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : Capacity G b D a) (hh : ∀ v, (H.neighborSet v).ncard ≤ D) :
    Capacity (attach (I := I) (a := a) b G H) (attachBlock b) D a := by
  classical
  let : Fintype (Choices (I := I) (W := W) (a := a) b) :=
    Fintype.ofFinite _
  rintro (⟨i,v⟩ | ⟨f,x⟩) j hj
  · revert hj
    refine Fin.cases ?_ (fun t ht => ?_) j
    · intro h
      change (b v).val + 1 ≤ 0 at h
      omega
    · change (b v).succ ≤ t.succ at ht
      have hsub :
          {w | (attach (a := a) b G H).Adj (.inl (i,v)) w ∧ attachBlock b w = t.succ} ⊆
            (fun w => Sum.inl (i,w)) '' {w | G.Adj v w ∧ b w = t} := by
        rintro (⟨l,w⟩ | ⟨g,w⟩) ⟨ha,hb⟩
        · have h' : i = l ∧ G.Adj v w := ha
          rcases h' with ⟨rfl,hAdj⟩
          exact ⟨w, ⟨hAdj, Fin.succ_injective _ hb⟩, rfl⟩
        · exact (Fin.succ_ne_zero _ hb.symm).elim
      have hbound := (Set.ncard_le_ncard hsub).trans_eq
        (Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)))
      exact hbound.trans (by
        simpa [attachBlock, Fin.succ_inj] using hg v t (Fin.succ_le_succ_iff.mp ht))
  · revert hj
    refine Fin.cases ?_ (fun t ht => ?_) j
    · intro _
      have hsub :
          {w | (attach b G H).Adj (.inr (f,x)) w ∧ attachBlock b w = 0} ⊆
            (fun w => Sum.inr (f,w)) '' H.neighborSet x := by
        rintro (⟨i,w⟩ | ⟨g,w⟩) ⟨ha,hb⟩
        · exact (Fin.succ_ne_zero _ hb).elim
        · have h' : f = g ∧ H.Adj x w := ha
          rcases h' with ⟨rfl, hAdj⟩
          exact ⟨w, hAdj, rfl⟩
      simpa [attachBlock] using
        (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_of_injective _
          (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h))).trans_le (hh x))
    · have hb : ∀ w : I × V, ∀ q : Fin k × Fin a, f.val (x,q) = w →
          (b w.2).succ = t.succ → q.1 = t := by
        intro w q hq hw
        have h' := f.property.2 (x,q)
        rw [hq] at h'
        exact h'.symm.trans (Fin.succ_injective _ hw)
      have hc := ncard_le_of_cover
        {w | (attach b G H).Adj (.inr (f,x)) w ∧ attachBlock b w = t.succ}
        (fun s : Fin a => Sum.inl (f.val (x,(t,s)))) (by
          rintro (⟨i,w⟩ | ⟨g,w⟩) ⟨ha,hw⟩
          · obtain ⟨q,hq⟩ : ∃ q, f.val (x,q) = (i,w) := ha
            obtain ⟨j,s⟩ := q
            have he : j = t := hb _ _ hq hw
            subst j
            exact ⟨s, congrArg Sum.inl hq⟩
          · exact (Fin.succ_ne_zero _ hw.symm).elim)
      simpa [attachBlock, (Fin.succ_ne_zero t).symm] using hc

private theorem pick_repeated {I P A : Type} [Fintype I] [Fintype P] [Fintype A]
    [Nonempty P] (f : I → P)
    (h : Fintype.card P * Fintype.card A ≤ Fintype.card I) :
    ∃ (p : P) (e : A ↪ I), ∀ a, f (e a) = p := by
  classical
  obtain ⟨p,hp⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := f) h
  rw [← Fintype.card_subtype] at hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hp
  exact ⟨p, e.trans ⟨Subtype.val, Subtype.val_injective⟩, fun a => (e a).property⟩

/-- Repeated palettes allow an entire new copy to avoid the same old colors. -/
private theorem attach_representatives {V W : Type} [Fintype V] [Fintype W] {k a m : ℕ}
    (b : V → Fin k) (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : HasRepresentatives G b a m)
    (hh : ∀ c : H.Coloring (Fin m), ∃ f : Fin a → W, Injective (c ∘ f)) :
    ∃ i : ℕ, HasRepresentatives (attach (I := Fin i) (a := a) b G H) (attachBlock b) a m := by
  classical
  let A := W × (Fin k × Fin a)
  let P := Unit ⊕ ((Fin k × Fin a) → Fin m)
  have : Nonempty P := ⟨Sum.inl ()⟩
  let i := Fintype.card P * Fintype.card A
  refine ⟨i, ?_⟩
  intro c
  let col (j : Fin i) : G.Coloring (Fin m) :=
    ⟨fun v => c (.inl (j,v)), fun h => c.valid (show (attach b G H).Adj _ _ from ⟨rfl,h⟩)⟩
  choose rep repBlock repInj using fun j => hg (col j)
  let palette (j : Fin i) : P := .inr (col j ∘ rep j)
  obtain ⟨p,e,he⟩ := pick_repeated (I := Fin i) (P := P) (A := A) palette (by simp [i])
  let f : Choices (I := Fin i) (W := W) (a := a) b :=
    ⟨fun t => (e t,rep (e t) t.2), e.injective, fun t => repBlock (e t) t.2⟩
  let newCol : H.Coloring (Fin m) :=
    ⟨fun w => c (.inr (f,w)), fun h => c.valid (show (attach b G H).Adj _ _ from ⟨rfl,h⟩)⟩
  obtain ⟨newRep,hnew⟩ := hh newCol
  let r : Fin (k+1) × Fin a → (Fin i × V) ⊕ (Choices b × W) :=
    fun t => Fin.cases (.inr (f,newRep t.2))
      (fun j => .inl (f.val (newRep t.2,(j,t.2)))) t.1
  refine ⟨r, ?_, ?_⟩
  · rintro ⟨j,t⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [r, attachBlock]
    · simpa [r, attachBlock] using f.property.2 (newRep t,(l,t))
  · rintro ⟨j,t⟩ ⟨l,s⟩
    refine Fin.cases (Fin.cases ?_ (fun l => ?_) l)
      (fun j => Fin.cases ?_ (fun l => ?_) l) j
    · intro h
      have ht : t = s := hnew h
      subst s
      rfl
    · intro h
      have hk := Sum.inr.inj ((he (newRep s,(l,s))).trans (he (newRep t,(l,s))).symm)
      exact (c.valid (show (attach b G H).Adj (.inr (f,newRep t))
        (.inl (f.val (newRep t,(l,s)))) from ⟨(l,s),rfl⟩)
        (h.trans (congrFun hk (l,s)))).elim
    · intro h
      have hk := Sum.inr.inj ((he (newRep t,(j,t))).trans (he (newRep s,(j,t))).symm)
      exact (c.valid (show (attach b G H).Adj (.inr (f,newRep s))
        (.inl (f.val (newRep s,(j,t)))) from ⟨(j,t),rfl⟩)
        (h.symm.trans (congrFun hk (j,t)))).elim
    · intro h
      have hk := Sum.inr.inj ((he (newRep t,(j,t))).trans (he (newRep s,(l,s))).symm)
      have heq : (j,t) = (l,s) := repInj (e (newRep s,(l,s)))
        ((congrFun hk (j,t)).symm.trans h)
      exact congrArg (fun u : Fin k × Fin a => (u.1.succ,u.2)) heq

private theorem layered {W : Type} [Fintype W] (H : SimpleGraph W) {D a m : ℕ}
    (ht : H.CliqueFree 3) (hd : ∀ v, (H.neighborSet v).ncard ≤ D)
    (hc : ∀ c : H.Coloring (Fin m), ∃ f : Fin a → W, Injective (c ∘ f)) (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (b : V → Fin k),
      G.CliqueFree 3 ∧ Capacity G b D a ∧ HasRepresentatives G b a m := by
  classical
  induction k with
  | zero =>
    refine ⟨Empty, inferInstance, ⊥, Empty.elim, SimpleGraph.cliqueFree_bot (by decide), ?_, ?_⟩
    · intro v
      exact v.elim
    · intro _
      exact ⟨fun t => t.1.elim0, fun t => t.1.elim0, fun {t} => t.1.elim0⟩
  | succ k ih =>
    obtain ⟨V,inst,G,b,hg,hb,hr⟩ := ih
    let _ := inst
    obtain ⟨i,hri⟩ := attach_representatives b G H hr hc
    let : Fintype (Choices (I := Fin i) (W := W) (a := a) b) := Fintype.ofFinite _
    exact ⟨_, inferInstance, attach b G H, attachBlock b,
      attach_triangleFree b G H hg ht, attach_capacity b G H hb hd, hri⟩

private noncomputable def indicator (P : Prop) : ℝ := by
  classical exact if P then 1 else 0

private theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  unfold indicator
  split <;> norm_num

private theorem indicator_mono {P Q : Prop} (h : P → Q) :
    indicator P ≤ indicator Q := by
  classical
  by_cases hP : P
  · simp [indicator, hP, h hP]
  · simpa only [indicator, if_neg hP] using indicator_nonneg Q

private theorem indicator_exists_le {A : Type} [Fintype A] (P : A → Prop) :
    indicator (∃ a, P a) ≤ ∑ a, indicator (P a) := by
  classical
  by_cases h : ∃ a, P a
  · obtain ⟨a,ha⟩ := h
    simpa [indicator, ha, show ∃ a, P a from ⟨a,ha⟩] using
      (Finset.single_le_sum (s := Finset.univ) (fun x _ => indicator_nonneg (P x))
        (Finset.mem_univ a))
  · simp only [indicator, if_neg h]
    exact Finset.sum_nonneg fun a _ => by exact indicator_nonneg (P a)

private noncomputable def bit (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

private noncomputable def weight {E : Type} [Fintype E]
    (p : ℝ) (ω : E → Bool) : ℝ := ∏ e, bit p (ω e)

private noncomputable def average {E : Type} [Fintype E]
    (p : ℝ) (X : (E → Bool) → ℝ) : ℝ := by
  classical exact ∑ ω, weight p ω * X ω

private theorem weight_nonneg {E : Type} [Fintype E] {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (ω : E → Bool) : 0 ≤ weight p ω := by
  apply Finset.prod_nonneg
  intro e _
  cases ω e <;> simp [bit, hp, hq]

private theorem average_mono {E : Type} [Fintype E] {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) {X Y : (E → Bool) → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    average p X ≤ average p Y := by
  classical
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (weight_nonneg hp hq ω)

private theorem average_const {E : Type} [Fintype E] (p c : ℝ) :
    average (E := E) p (fun _ => c) = c := by
  classical
  unfold average weight
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  simp [bit]

private theorem average_add {E : Type} [Fintype E] (p : ℝ)
    (X Y : (E → Bool) → ℝ) :
    average p (fun ω => X ω + Y ω) = average p X + average p Y := by
  simp [average, mul_add, Finset.sum_add_distrib]

private theorem average_mul {E : Type} [Fintype E] (p c : ℝ)
    (X : (E → Bool) → ℝ) :
    average p (fun ω => c * X ω) = c * average p X := by
  simp [average, Finset.mul_sum, mul_left_comm]

private theorem average_sum {E A : Type} [Fintype E] [Fintype A] (p : ℝ)
    (X : A → (E → Bool) → ℝ) :
    average p (fun ω => ∑ a, X a ω) = ∑ a, average p (X a) := by
  classical
  simp only [average, Finset.mul_sum]
  exact Finset.sum_comm

private theorem average_restrict {E : Type} [Fintype E] (p : ℝ) (S : Finset E) (b : Bool) :
    average p (fun ω => indicator (∀ e ∈ S, ω e = b)) = bit p b ^ S.card := by
  classical
  have hprod (ω : E → Bool) :
      weight p ω * indicator (∀ e ∈ S, ω e = b) =
        ∏ e, bit p (ω e) * indicator (e ∈ S → ω e = b) := by
    rw [Finset.prod_mul_distrib, weight]
    congr 1
    by_cases h : ∀ e ∈ S, ω e = b
    · rw [show indicator (∀ e ∈ S, ω e = b) = 1 by simp only [indicator, if_pos h]]
      symm
      apply Finset.prod_eq_one
      intro e _
      simp only [indicator, if_pos (h e)]
    · have hex : ∃ e ∈ S, ω e ≠ b := by push Not at h; exact h
      obtain ⟨e,he,hb⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (show indicator (e ∈ S → ω e = b) = 0 by
        simp [indicator, he, hb])]
      simp only [indicator, if_neg h]
  simp only [average, hprod]
  rw [← Fintype.prod_sum (κ := fun _ : E => Bool)
    (fun e j => bit p j * indicator (e ∈ S → j = b))]
  have hone (e : E) :
      (∑ j : Bool, bit p j * indicator (e ∈ S → j = b)) =
        if e ∈ S then bit p b else 1 := by
    by_cases he : e ∈ S <;> cases b <;>
      simp [indicator, he, bit]
  have hS : Finset.univ.filter (· ∈ S) = S := by ext; simp
  simp only [hone, Finset.prod_ite, hS, Finset.prod_const, one_pow, mul_one]

private theorem average_restrict_inj {E A : Type} [Fintype E] [Fintype A]
    (p : ℝ) (f : A → E) (hf : Injective f) (b : Bool) :
    average p (fun ω => indicator (∀ a, ω (f a) = b)) = bit p b ^ Fintype.card A := by
  classical
  have he (ω : E → Bool) :
      (∀ a, ω (f a) = b) ↔ (∀ e ∈ Finset.univ.image f, ω e = b) := by
    simp
  simp_rw [he, average_restrict, Finset.card_image_of_injective _ hf, Finset.card_univ]

private abbrev Coord (n : ℕ) := Fin n × Fin n

private def edgeKey {n : ℕ} (x y : Fin n) : Coord n := (min x y, max x y)

private theorem edgeKey_comm {n : ℕ} (x y : Fin n) : edgeKey x y = edgeKey y x := by
  simp [edgeKey, min_comm, max_comm]

private theorem edgeKey_eq {n : ℕ} {x y z w : Fin n}
    (h : edgeKey x y = edgeKey z w) : (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  rcases le_total x y with hxy | hyx <;> rcases le_total z w with hzw | hwz
  · left
    simpa [edgeKey, min_eq_left hxy, max_eq_right hxy, min_eq_left hzw, max_eq_right hzw] using h
  · right
    simpa [edgeKey, min_eq_left hxy, max_eq_right hxy, min_eq_right hwz, max_eq_left hwz] using h
  · right
    have h' : y = z ∧ x = w := by
      simpa [edgeKey, min_eq_right hyx, max_eq_left hyx, min_eq_left hzw, max_eq_right hzw] using h
    exact ⟨h'.2,h'.1⟩
  · left
    have h' : y = w ∧ x = z := by
      simpa [edgeKey, min_eq_right hyx, max_eq_left hyx, min_eq_right hwz, max_eq_left hwz] using h
    exact ⟨h'.2,h'.1⟩

private def sampleGraph {n : ℕ} (ω : Coord n → Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ω (edgeKey x y) = true
  symm := ⟨fun x y h => ⟨h.1.symm, (congrArg ω (edgeKey_comm y x)).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem average_edge {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (x y : Fin n) :
    average p (fun ω => indicator ((sampleGraph ω).Adj x y)) ≤ p := by
  calc
    _ ≤ average p (fun ω => indicator (∀ _ : Unit, ω (edgeKey x y) = true)) :=
      average_mono hp hq fun _ => indicator_mono fun h _ => h.2
    _ = p := by
      rw [average_restrict_inj p (fun _ : Unit => edgeKey x y) (fun a b _ => Subsingleton.elim a b)]
      simp [bit]

private def triangle {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n × Fin n × Fin n) : Prop :=
  G.Adj v.1 v.2.1 ∧ G.Adj v.1 v.2.2 ∧ G.Adj v.2.1 v.2.2

private theorem average_triangle {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (v : Fin n × Fin n × Fin n) :
    average p (fun ω => indicator (triangle (sampleGraph ω) v)) ≤ p^3 := by
  classical
  obtain ⟨x,y,z⟩ := v
  by_cases hne : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · let f : Fin 3 → Coord n := ![edgeKey x y, edgeKey x z, edgeKey y z]
    have hi : Injective f := by
      have h1 : edgeKey x y ≠ edgeKey x z := by
        intro h
        rcases edgeKey_eq h with h' | h' <;> exact hne.2.2 (by aesop)
      have h2 : edgeKey x y ≠ edgeKey y z := by
        intro h
        rcases edgeKey_eq h with h' | h' <;> first | exact hne.1 h'.1 | exact hne.2.1 h'.1
      have h3 : edgeKey x z ≠ edgeKey y z := by
        intro h
        rcases edgeKey_eq h with h' | h'
        · exact hne.1 h'.1
        · exact hne.2.1 h'.1
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [f]
    have he (ω : Coord n → Bool) : triangle (sampleGraph ω) (x,y,z) ↔ ∀ j, ω (f j) = true := by
      simp [triangle, sampleGraph, hne.1, hne.2.1, hne.2.2, Fin.forall_fin_succ, f]
    simp_rw [he, average_restrict_inj p f hi true, bit, Fintype.card_fin]
    exact le_rfl
  · have he (ω : Coord n → Bool) : ¬ triangle (sampleGraph ω) (x,y,z) := by
      intro h
      exact hne ⟨h.1.1,h.2.1.1,h.2.2.1⟩
    simpa [he, indicator, average_const] using (pow_nonneg hp 3)

private def NoEdges {n s : ℕ} (G : SimpleGraph (Fin n)) (f : Fin s ⊕ Fin s ↪ Fin n) : Prop :=
  ∀ i j, ¬ G.Adj (f (.inl i)) (f (.inr j))

private theorem average_noEdges {n s : ℕ} (p : ℝ) (f : Fin s ⊕ Fin s ↪ Fin n) :
    average p (fun ω => indicator (NoEdges (sampleGraph ω) f)) = (1-p)^(s*s) := by
  classical
  let loc (t : Fin s × Fin s) := edgeKey (f (.inl t.1)) (f (.inr t.2))
  have hi : Injective loc := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    rcases edgeKey_eq h with h | h
    · exact Prod.ext (Sum.inl.inj (f.injective h.1)) (Sum.inr.inj (f.injective h.2))
    · exact (Sum.inl_ne_inr (f.injective h.1)).elim
  have hne (i j : Fin s) : f (.inl i) ≠ f (.inr j) :=
    fun h => Sum.inl_ne_inr (f.injective h)
  have he (ω : Coord n → Bool) : NoEdges (sampleGraph ω) f ↔ ∀ t, ω (loc t) = false := by
    simp [NoEdges, sampleGraph, hne, loc, Bool.not_eq_true, Prod.forall]
  simp_rw [he, average_restrict_inj p loc hi false, bit, Fintype.card_prod, Fintype.card_fin]
  rfl

private abbrev Good {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) : Set (Fin n) :=
  {x | (G.neighborSet x).ncard ≤ D ∧ ¬ ∃ y z, triangle G (x,y,z)}

/-- The first two terms bound the number of discarded vertices. The last term
penalizes pairs of disjoint vertex sets with no edges between them. -/
private noncomputable def loss {n s D : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact (∑ x, ((G.neighborSet x).ncard : ℝ) / D) +
    (∑ v, indicator (triangle G v)) +
    n * indicator (∃ f : Fin s ⊕ Fin s ↪ Fin n, NoEdges G f)

private theorem degree_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    ((G.neighborSet x).ncard : ℝ) = ∑ y, indicator (G.Adj x y) := by
  classical
  have he : G.neighborSet x = (Finset.univ.filter (G.Adj x) : Finset (Fin n)) := by
    ext
    simp
  rw [he, Set.ncard_coe_finset]
  exact (Finset.sum_boole (G.Adj x) Finset.univ).symm

private theorem expected_degrees {n D : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hD : 0 < D) (h : n*p ≤ D/8) :
    average (E := Coord n) p (fun ω => ∑ x, (((sampleGraph ω).neighborSet x).ncard : ℝ) / D) ≤ n/8 := by
  classical
  simp_rw [degree_eq_sum, div_eq_mul_inv, mul_comm _ ((D : ℝ)⁻¹),
    average_sum, average_mul, average_sum]
  have hnD : 0 < (D : ℝ) := by exact_mod_cast hD
  have hper (x : Fin n) :
      (D : ℝ)⁻¹ * ∑ y, average p (fun ω => indicator ((sampleGraph ω).Adj x y)) ≤ 1/8 := by
    have hh : (∑ y : Fin n, average p (fun ω => indicator ((sampleGraph ω).Adj x y))) ≤ n*p := by
      calc
        _ ≤ ∑ _ : Fin n, p := Finset.sum_le_sum fun y _ => average_edge hp hq x y
        _ = _ := by simp
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hnD).2
    linarith
  calc
    _ ≤ ∑ _ : Fin n, (1/8 : ℝ) := Finset.sum_le_sum fun x _ => hper x
    _ = n/8 := by simp [div_eq_mul_inv]

private theorem expected_triangles {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (h : (n*p)^3 ≤ n/8) :
    average (E := Coord n) p (fun ω => ∑ v, indicator (triangle (sampleGraph ω) v)) ≤ n/8 := by
  classical
  rw [average_sum]
  calc
    _ ≤ ∑ _ : Fin n × Fin n × Fin n, p^3 := Finset.sum_le_sum fun v _ =>
      average_triangle hp v
    _ = (n*p)^3 := by simp; ring
    _ ≤ _ := h

private theorem expected_noEdges {n s : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1)
    (h : (n : ℝ)^(2*s) * (1-p)^(s*s) ≤ 1/8) :
    average (E := Coord n) p
      (fun ω => indicator (∃ f : Fin s ⊕ Fin s ↪ Fin n, NoEdges (sampleGraph ω) f)) ≤ 1/8 := by
  classical
  have hcard : (Fintype.card (Fin s ⊕ Fin s ↪ Fin n) : ℝ) ≤ (n : ℝ)^(2*s) := by
    have hl := Fintype.card_le_of_injective
      (fun f : Fin s ⊕ Fin s ↪ Fin n => (f : Fin s ⊕ Fin s → Fin n))
      (fun _ _ h => DFunLike.coe_injective h)
    simpa [Fintype.card_fun, two_mul] using (by exact_mod_cast hl :
      (Fintype.card (Fin s ⊕ Fin s ↪ Fin n) : ℝ) ≤
        (Fintype.card (Fin s ⊕ Fin s → Fin n) : ℝ))
  calc
    _ ≤ average p (fun ω => ∑ f : Fin s ⊕ Fin s ↪ Fin n,
      indicator (NoEdges (sampleGraph ω) f)) :=
      average_mono hp hq fun ω => indicator_exists_le (fun f => NoEdges (sampleGraph ω) f)
    _ = (Fintype.card (Fin s ⊕ Fin s ↪ Fin n) : ℝ) * (1-p)^(s*s) := by
      rw [average_sum]
      simp_rw [average_noEdges]
      simp
    _ ≤ (n : ℝ)^(2*s) * (1-p)^(s*s) :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg (sub_nonneg.mpr hq) _)
    _ ≤ _ := h

private theorem loss_nonneg_parts {n s D : ℕ} (G : SimpleGraph (Fin n)) :
    n * indicator (∃ f : Fin s ⊕ Fin s ↪ Fin n, NoEdges G f) ≤ loss (s := s) (D := D) G := by
  classical
  unfold loss
  have h₁ : 0 ≤ ∑ x, ((G.neighborSet x).ncard : ℝ) / D := by positivity
  have h₂ : 0 ≤ ∑ v, indicator (triangle G v) :=
    Finset.sum_nonneg fun v _ => indicator_nonneg (triangle G v)
  linarith

private theorem loss_bounds_removed {n s D : ℕ} (G : SimpleGraph (Fin n))
    (hD : 0 < D) (h : loss (s := s) (D := D) G < n/2) :
    (n : ℝ)/2 < Nat.card (Good G D) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hnD : 0 < (D : ℝ) := by exact_mod_cast hD
  have hper (x : Fin n) : indicator (x ∈ Good G D) +
      ((G.neighborSet x).ncard : ℝ) / D +
      ∑ yz : Fin n × Fin n, indicator (triangle G (x,yz)) ≥ 1 := by
    have h₁ : 0 ≤ ((G.neighborSet x).ncard : ℝ) / D := by positivity
    have h₂ : 0 ≤ ∑ yz : Fin n × Fin n, indicator (triangle G (x,yz)) :=
      Finset.sum_nonneg fun yz _ => indicator_nonneg _
    by_cases hx : x ∈ Good G D
    · simp only [indicator, if_pos hx] at *
      linarith
    · rw [show indicator (x ∈ Good G D) = 0 by simp only [indicator, if_neg hx]]
      change ¬ ((G.neighborSet x).ncard ≤ D ∧ ¬ ∃ y z, triangle G (x,y,z)) at hx
      by_cases hdeg : (G.neighborSet x).ncard ≤ D
      · have ht : ∃ y z, triangle G (x,y,z) := by by_contra hnot; exact hx ⟨hdeg,hnot⟩
        obtain ⟨y,z,hyz⟩ := ht
        have hh : 1 ≤ ∑ yz : Fin n × Fin n, indicator (triangle G (x,yz)) := by
          have := Finset.single_le_sum (s := Finset.univ)
            (fun yz _ => indicator_nonneg (triangle G (x,yz))) (Finset.mem_univ (y,z))
          simpa only [indicator, if_pos hyz] using this
        linarith
      · have hh : 1 ≤ ((G.neighborSet x).ncard : ℝ) / D := by
          apply (le_div_iff₀ hnD).2
          rw [one_mul]
          exact_mod_cast (le_of_lt (lt_of_not_ge hdeg))
        linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hper x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Finset.sum_add_distrib] at hsum
  have hc : (∑ x : Fin n, indicator (x ∈ Good G D)) = (Fintype.card (Good G D) : ℝ) := by
    rw [Fintype.card_subtype]
    rw [← Finset.sum_boole (R := ℝ) (fun x : Fin n => x ∈ Good G D) Finset.univ]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ Good G D
    · simp only [indicator, if_pos hx]
    · simp only [indicator, if_neg hx]
  rw [hc, ← Fintype.sum_prod_type (fun v : Fin n × Fin n × Fin n => indicator (triangle G v))] at hsum
  have hrest : 0 ≤ (n : ℝ) * indicator (∃ f : Fin s ⊕ Fin s ↪ Fin n, NoEdges G f) :=
    mul_nonneg (Nat.cast_nonneg _) (indicator_nonneg _)
  unfold loss at h
  linarith

private theorem large_colors {n s D a m : ℕ} (G : SimpleGraph (Fin n))
    (hInd : ¬ ∃ f : Fin s ⊕ Fin s ↪ Fin n, NoEdges G f)
    (hsize : a*(2*s) < Nat.card (Good G D))
    (c : (G.induce (Good G D)).Coloring (Fin m)) :
    ∃ f : Fin a → Good G D, Injective (c ∘ f) := by
  classical
  rw [Nat.card_eq_fintype_card] at hsize
  let R := Set.range (fun v => c v)
  let color (v : Good G D) : R := ⟨c v, ⟨v,rfl⟩⟩
  have hc : a ≤ Fintype.card R := by
    by_contra! hsmall
    have hh : Fintype.card R * (2*s) < Fintype.card (Good G D) :=
      (Nat.mul_le_mul_right _ (le_of_lt hsmall)).trans_lt hsize
    obtain ⟨r,hr⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := color) hh
    rw [← Fintype.card_subtype] at hr
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s ⊕ Fin s)
      (by simpa [two_mul] using (le_of_lt hr))
    let f : Fin s ⊕ Fin s ↪ Fin n :=
      e.trans (Function.Embedding.subtype _ |>.trans (Function.Embedding.subtype _))
    apply hInd
    refine ⟨f, fun i j hij => ?_⟩
    have hadj : (G.induce (Good G D)).Adj (e (.inl i)).val (e (.inr j)).val := hij
    exact c.valid hadj (congrArg Subtype.val
      ((e (.inl i)).property.trans (e (.inr j)).property.symm))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin a) (β := R) (by simpa only [Fintype.card_fin] using hc)
  have hrep (i : Fin a) : ∃ v : Good G D, c v = (e i : R).val := (e i : R).property
  choose f hf using hrep
  refine ⟨f, fun i j hij => e.injective (Subtype.ext ?_)⟩
  exact (hf i).symm.trans (hij.trans (hf j))

private theorem sample_exists {n s D a : ℕ} {p : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hdeg : n*p ≤ D/8) (htri : (n*p)^3 ≤ n/8)
    (hind : (n : ℝ)^(2*s) * (1-p)^(s*s) ≤ 1/8)
    (hsize : (a : ℝ)*(2*s) ≤ n/2) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.CliqueFree 3 ∧
      (∀ v, (H.neighborSet v).ncard ≤ D) ∧
      ∀ m (c : H.Coloring (Fin m)), ∃ f : Fin a → W, Injective (c ∘ f) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hav : average (E := Coord n) p (fun ω => loss (s := s) (D := D) (sampleGraph ω)) < n/2 := by
    unfold loss
    rw [average_add, average_add, average_mul]
    have h₁ := expected_degrees (n := n) hp hq hD hdeg
    have h₂ := expected_triangles (n := n) hp htri
    have h₃ := expected_noEdges (n := n) (s := s) hp hq hind
    linarith [mul_le_mul_of_nonneg_left h₃ (le_of_lt hnR)]
  have he : ∃ ω : Coord n → Bool, loss (s := s) (D := D) (sampleGraph ω) < n/2 := by
    by_contra! h
    have hh := average_mono hp hq h
    rw [average_const] at hh
    exact (not_le_of_gt hav) hh
  obtain ⟨ω,hω⟩ := he
  let G := sampleGraph ω
  let H := G.induce (Good G D)
  refine ⟨Good G D, inferInstance, H, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact x.property.2 ⟨y.val,z.val,hxy,hxz,hyz⟩
  · intro v
    have hsub : Subtype.val '' H.neighborSet v ⊆ G.neighborSet v.val := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    have hc := Set.ncard_le_ncard hsub
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc
    exact hc.trans v.property.1
  · have hInd : ¬ ∃ f : Fin s ⊕ Fin s ↪ Fin n, NoEdges G f := by
      intro hh
      have hl := loss_nonneg_parts (s := s) (D := D) G
      rw [show indicator (∃ f : Fin s ⊕ Fin s ↪ Fin n, NoEdges G f) = 1 by
        simp only [indicator, if_pos hh], mul_one] at hl
      linarith
    have hgood := loss_bounds_removed (s := s) (D := D) G hD hω
    intro m c
    apply large_colors G hInd (c := c)
    exact_mod_cast hsize.trans_lt hgood

private theorem small_noEdges {n s t : ℕ} {p : ℝ}
    (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (hp : p ≤ 1) (hsp : (s : ℝ)*p = 16*t)
    (hl : Real.log n ≤ 4*t) :
    (n : ℝ)^(2*s) * (1-p)^(s*s) ≤ 1/8 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hst : (1 : ℝ) ≤ (s : ℝ)*t := one_le_mul_of_one_le_of_one_le hs' ht'
  have hlog := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(s : ℝ) by positivity)
  have htprod : (s : ℝ)*s*p = 16*(s : ℝ)*t := by
    rw [mul_assoc, hsp]
    ring
  have harg : ((2*s : ℕ) : ℝ)*Real.log n + ((s*s : ℕ) : ℝ)*(-p) ≤ -3 := by
    push_cast
    nlinarith only [hlog, htprod, hst]
  have he : (8 : ℝ) ≤ Real.exp 3 := by
    have he₁ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      (8:ℝ) = (2:ℝ)^3 := by norm_num
      _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) he₁ 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp (((2*s : ℕ) : ℝ)*Real.log n + ((s*s : ℕ) : ℝ)*(-p)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn']
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hp) ?_ _) (by positivity)
      linarith only [Real.add_one_le_exp (-p)]
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr harg
    _ ≤ 1/8 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he

private theorem exponent_bound (u : ℕ) (hu : 4 ≤ u) : u+7 ≤ 2^u := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  induction v with
  | zero => decide
  | succ v ih =>
    have ih' := ih (by omega)
    rw [show 4+(v+1) = (4+v)+1 by omega, pow_succ]
    omega

/-- Dyadic parameters keep the degree proportional to the target density and
make the number of colors forced by one block proportional to the degree divided by its logarithm. -/
private theorem parameter_bounds (u : ℕ) (hu : 4 ≤ u) :
    let t : ℕ := 2^u
    let n : ℕ := 2^(4*t)
    let D : ℕ := 2^(t+3)
    let s : ℕ := 2^(3*t+u+4)
    let a : ℕ := 2^(t-u-7)
    let p : ℝ := ((2:ℝ)^(3*t))⁻¹
    0 < n ∧ 0 < D ∧ 0 ≤ p ∧ p ≤ 1 ∧
    (n:ℝ)*p ≤ D/8 ∧ ((n:ℝ)*p)^3 ≤ n/8 ∧
    (n : ℝ)^(2*s) * (1-p)^(s*s) ≤ 1/8 ∧
    (a:ℝ)*(2*s) ≤ n/2 ∧ (a:ℝ)*t*1024 = D := by
  dsimp only
  let t : ℕ := 2^u
  let n : ℕ := 2^(4*t)
  let D : ℕ := 2^(t+3)
  let s : ℕ := 2^(3*t+u+4)
  let a : ℕ := 2^(t-u-7)
  let p : ℝ := ((2:ℝ)^(3*t))⁻¹
  change 0 < n ∧ 0 < D ∧ 0 ≤ p ∧ p ≤ 1 ∧
    (n:ℝ)*p ≤ D/8 ∧ ((n:ℝ)*p)^3 ≤ n/8 ∧
    (n : ℝ)^(2*s) * (1-p)^(s*s) ≤ 1/8 ∧
    (a:ℝ)*(2*s) ≤ n/2 ∧ (a:ℝ)*t*1024 = D
  have ht : u+7 ≤ t := exponent_bound u hu
  have hq : (1:ℝ) ≤ (2:ℝ)^(3*t) := one_le_pow₀ (by norm_num)
  have hp : p ≤ 1 := by
    dsimp [p]
    exact inv_le_one_of_one_le₀ hq
  have hNp : (n:ℝ)*p = (2:ℝ)^t := by
    dsimp only [n,p]
    push_cast
    rw [show 4*t = t+3*t by omega, pow_add]
    field_simp
  have hSp : (s:ℝ)*p = 16*t := by
    dsimp only [s,p]
    push_cast
    rw [show 3*t+u+4 = (u+4)+3*t by omega, pow_add, pow_add (2:ℝ) u 4]
    have htu : (t:ℝ) = (2:ℝ)^u := by simp [t]
    rw [htu]
    field_simp
    ring
  have hnlog : Real.log (n:ℝ) ≤ 4*t := by
    dsimp only [n]
    push_cast
    rw [Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(t:ℝ) by positivity)]
  refine ⟨by positivity, by positivity, by positivity, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNp]
    dsimp only [D]
    push_cast
    rw [pow_add]
    norm_num
  · rw [hNp, ← pow_mul]
    have hh : (2:ℝ)^(t*3+3) ≤ (2:ℝ)^(4*t) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hh
    norm_num at hh
    have hn : (n:ℝ) = (2:ℝ)^(4*t) := by simp [n]
    rw [hn]
    linarith
  · exact small_noEdges (t := t) (by positivity) (by positivity) (by positivity) hp hSp hnlog
  · have hmul : (a:ℝ)*(2*s)*4 = n := by
      have hpow : (2:ℝ)^(t-u-7+1+(3*t+u+4)+2) = (2:ℝ)^(4*t) := by
        congr 1
        omega
      dsimp only [a,s,n]
      push_cast
      rw [← hpow]
      simp only [pow_add, pow_one]
      ring
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  · have hpow : (2:ℝ)^(t-u-7+u+10) = (2:ℝ)^(t+3) := by
      congr 1
      omega
    simpa only [a,D, show (t:ℝ) = (2:ℝ)^u by simp [t], Nat.cast_pow,
      Nat.cast_ofNat, pow_add (2:ℝ) (t-u-7+u) 10, pow_add (2:ℝ) (t-u-7) u,
      show (2:ℝ)^10 = 1024 by norm_num] using hpow

private theorem finite_counterexample {W : Type} [Fintype W] (H : SimpleGraph W)
    {D a m r : ℕ} (ht : H.CliqueFree 3) (hd : ∀ v, (H.neighborSet v).ncard ≤ D)
    (hc : ∀ c : H.Coloring (Fin m), ∃ f : Fin a → W, Injective (c ∘ f))
    (hD : a * 2^r ≤ D) (hm : m < r*a) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (b : Fin n → Fin r),
      G.CliqueFree 3 ∧ OMA.S_mo_254963.DecayingDegrees G b D ∧ ¬ G.Colorable m := by
  classical
  obtain ⟨V,inst,G,b,hG,hcap,hrep⟩ := layered H ht hd hc r
  let _ := inst
  let e := Fintype.equivFin V
  let G' := G.comap e.symm
  let b' := b ∘ e.symm
  refine ⟨Fintype.card V, G', b', ?_, ?_, ?_⟩
  · apply (triangleFree_iff _).2
    intro x y z hxy hxz hyz
    exact (triangleFree_iff _).1 hG (e.symm x) (e.symm y) (e.symm z) hxy hxz hyz
  · intro v j hv
    have hset : {w | G'.Adj v w ∧ b' w = j} = e '' {w | G.Adj (e.symm v) w ∧ b w = j} := by
      ext w
      constructor
      · exact fun h => ⟨e.symm w, h, e.apply_symm_apply w⟩
      · rintro ⟨x,hx,rfl⟩
        simpa [G', b'] using hx
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    have hbound := hcap (e.symm v) j hv
    change (({w | G.Adj (e.symm v) w ∧ b w = j}.ncard : ℕ) : ℝ) ≤
      (D : ℝ) / (2 : ℝ) ^ (j.val - (b (e.symm v)).val)
    by_cases h : b (e.symm v) = j
    · rw [show j.val - (b (e.symm v)).val = 0 by rw [← h, Nat.sub_self], pow_zero, div_one]
      simp only [if_pos h] at hbound
      exact_mod_cast hbound
    · simp only [if_neg h] at hbound
      have h₁ : ({w | G.Adj (e.symm v) w ∧ b w = j}.ncard : ℝ) ≤ a := by
        exact_mod_cast hbound
      have h₂ : (a : ℝ) * (2 : ℝ)^r ≤ D := by exact_mod_cast hD
      have h₃ : (2 : ℝ) ^ (j.val - (b (e.symm v)).val) ≤ (2 : ℝ)^r :=
        pow_le_pow_right₀ (by norm_num) (by have := j.isLt; omega)
      apply (le_div_iff₀ (by positivity)).2
      exact (mul_le_mul h₁ h₃ (by positivity) (Nat.cast_nonneg _)).trans h₂
  · rintro ⟨c⟩
    let c' : G.Coloring (Fin m) :=
      ⟨fun v => c (e v), fun {v w} h => c.valid (show G'.Adj (e v) (e w) from by
        simpa [G'] using h)⟩
    obtain ⟨f,_,hf⟩ := hrep c'
    have hn := Fintype.card_le_of_injective (c' ∘ f) hf
    simp only [Fintype.card_prod, Fintype.card_fin] at hn
    omega

private theorem ratio_bound {r D a t : ℕ} {C : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hD : D = 2^(t+3))
    (hscale : (a:ℝ)*t*1024 = D) (hr : 2048*C < r) :
    C*D / Real.log D < ((r*a : ℕ) : ℝ) := by
  have hl₂ : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hl : (t:ℝ)/2 ≤ Real.log D := by
    rw [hD, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    have h := mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ (t:ℝ) + 3 by positivity)
    linarith
  have htp : (0:ℝ) < t := by exact_mod_cast ht
  have hlog : 0 < Real.log D := (by positivity : (0:ℝ) < t/2).trans_le hl
  apply (div_lt_iff₀ hlog).2
  push_cast
  calc
    _ = (2048*C)*((a:ℝ)*(t/2)) := by rw [← hscale]; ring
    _ < (r:ℝ)*((a:ℝ)*(t/2)) := mul_lt_mul_of_pos_right hr (by positivity)
    _ ≤ (r:ℝ)*a*Real.log D := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)

end Proof_S_mo_254963

open Proof_S_mo_254963 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254963.main) := by
  classical
  rintro ⟨C,hC,d₀,_,hUniversal⟩
  obtain ⟨r,hr⟩ := exists_nat_gt (2048*C)
  obtain ⟨u,hu⟩ := exists_nat_gt (max d₀ ((r:ℝ)+4))
  have h₀u : d₀ ≤ (u:ℝ) := le_of_lt ((le_max_left _ _).trans_lt hu)
  have hru : (r:ℝ)+4 < u := (le_max_right _ _).trans_lt hu
  have hu₄ : 4 ≤ u := by
    exact_mod_cast (show (4:ℝ) ≤ u by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hru' : r ≤ u := by
    exact_mod_cast (show (r:ℝ) ≤ u by linarith)
  let t : ℕ := 2^u
  let n : ℕ := 2^(4*t)
  let D : ℕ := 2^(t+3)
  let s : ℕ := 2^(3*t+u+4)
  let a : ℕ := 2^(t-u-7)
  let p : ℝ := ((2:ℝ)^(3*t))⁻¹
  have ht : u+7 ≤ t := exponent_bound u hu₄
  obtain ⟨hn,hD,hp,hq,hd,ht',hi,hs,hscale⟩ := parameter_bounds u hu₄
  obtain ⟨W,inst,H,hH,hdeg,hcolors⟩ :=
    sample_exists (n := n) (D := D) (s := s) (a := a) (p := p) hn hD hp hq hd ht' hi hs
  let _ := inst
  have hratio : C*D / Real.log D < ((r*a : ℕ) : ℝ) :=
    ratio_bound (t := t) (by positivity) (by positivity) rfl hscale hr
  have hDa : a*2^r ≤ D := by
    dsimp only [a,D]
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hD₀ : d₀ ≤ (D:ℝ) := by
    apply h₀u.trans
    exact_mod_cast (show u ≤ D from
      (show u ≤ t+3 by omega).trans (show t+3 < 2^(t+3) from Nat.lt_two_pow_self).le)
  have hra : 0 < r*a := by
    have hr' : 0 < (r:ℝ) := (by positivity : 0 < 2048*C).trans hr
    have hr'' : 0 < r := by exact_mod_cast hr'
    positivity
  let m := r*a-1
  obtain ⟨N,G,b,hfree,hdecay,hnot⟩ :=
    finite_counterexample H hH hdeg (hcolors m) hDa (by dsimp [m]; omega)
  obtain ⟨m',hcol,hbound⟩ := hUniversal D hD₀ N r G b hfree hdecay
  have hmm' : m' < r*a := by exact_mod_cast hbound.trans_lt hratio
  exact hnot (hcol.mono (by dsimp [m]; omega))
