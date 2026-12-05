import OMAStatements.S_mo_487090

noncomputable section

namespace OMA.TreeExample

open Set Classical OMA.S_mo_487090

instance levelBot : OrderBot Level := by
  letI : Nonempty Level := Ordinal.nonempty_toType_iff.mpr ((Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)).ne')
  exact WellFoundedLT.toOrderBot Level

instance levelNoMax : NoMaxOrder Level := Cardinal.noMaxOrder (by simp)

theorem countableBelow (i : Level) : Countable (Iio i) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  simpa [Level] using Cardinal.mk_Iio_lt i (by simp [Level])

theorem noReal (f : Level → ℝ) : ¬ StrictMono f := by
  intro hf
  let next (i : Level) := wellFounded_lt.min (Ioi i) (exists_gt i)
  have hn (i : Level) : i < next i := wellFounded_lt.min_mem _ _
  have hmin (i j : Level) (h : i < j) : next i ≤ j :=
    le_of_not_gt (wellFounded_lt.not_lt_min (Ioi i) h)
  choose q hq using fun i => exists_rat_btwn (hf (hn i))
  have hqmono : StrictMono q := by
    intro i j hij
    have hle := hf.monotone (hmin i j hij)
    exact_mod_cast lt_trans (lt_of_lt_of_le (hq i).2 hle) (hq j).1
  letI : Countable Level := hqmono.injective.countable
  have hc := Cardinal.mk_le_aleph0 (α := Level)
  exact Cardinal.aleph0_lt_aleph_one.{0}.not_ge (by simpa only [Level,Cardinal.mk_ord_toType] using hc)

structure Node where
  level : Level
  label : Iio level → ℝ
  increasing : StrictMono label

def Extends (x y : Node) : Prop :=
  x.level ≤ y.level ∧ ∀ i (hi : i < x.level) (hj : i < y.level),
    x.label ⟨i,hi⟩ = y.label ⟨i,hj⟩

instance : PartialOrder Node where
  le := Extends
  le_refl x := ⟨le_rfl, fun _ _ _ => rfl⟩
  le_trans x y z h₁ h₂ := ⟨h₁.1.trans h₂.1, fun i hx hz =>
    (h₁.2 i hx (hx.trans_le h₁.1)).trans (h₂.2 i (hx.trans_le h₁.1) hz)⟩
  le_antisymm x y h₁ h₂ := by
    cases x with
    | mk i a ha =>
      cases y with
      | mk j b hb =>
        obtain rfl : i = j := le_antisymm h₁.1 h₂.1
        have he : a = b := funext fun z => h₁.2 z.1 z.2 z.2
        subst b
        rfl

def root : Node where
  level := ⊥
  label := fun i => (not_lt_bot (α := Level) (a := i.1) i.2).elim
  increasing := fun {a} => (not_lt_bot (α := Level) (a := a.1) a.2).elim

instance : OrderBot Node where
  bot := root
  bot_le x := ⟨(show (⊥ : Level) ≤ x.level from bot_le),fun i h _ => (not_lt_bot (α := Level) (a := i) h).elim⟩

theorem cmp {x y z : Node} (hx : x ≤ z) (hy : y ≤ z) (h : x.level ≤ y.level) : x ≤ y :=
  ⟨h,fun i hi hj => (hx.2 i hi (hi.trans_le hx.1)).trans (hy.2 i hj (hj.trans_le hy.1)).symm⟩

theorem levelStrict : StrictMono Node.level := by
  intro x y h
  exact lt_of_le_of_ne h.le.1 (fun e => h.not_ge (cmp le_rfl h.le e.ge))

def cut (x : Node) (i : Level) (hi : i ≤ x.level) : Node where
  level := i
  label j := x.label ⟨j.1,j.2.trans_le hi⟩
  increasing := fun _ _ h => x.increasing h

theorem cut_le (x : Node) (i : Level) (hi : i ≤ x.level) : cut x i hi ≤ x :=
  ⟨hi,fun _ _ _ => rfl⟩

theorem levels : HasTreeLevels Node.level := by
  refine ⟨?_,levelStrict,?_,?_⟩
  · intro i
    letI := countableBelow i
    obtain ⟨f⟩ := Order.embedding_from_countable_to_dense (α := Iio i) (β := ℝ)
    exact ⟨⟨i,f,f.strictMono⟩,rfl⟩
  · intro x a ha b hb _
    rcases le_total a.level b.level with h|h
    · exact Or.inl (cmp ha.le hb.le h)
    · exact Or.inr (cmp hb.le ha.le h)
  · intro x i hi
    have hz := cut_le x i hi.le
    refine ⟨cut x i hi.le, ⟨lt_of_le_not_ge hz (fun h => hi.not_ge h.1),rfl⟩, ?_⟩
    intro y hy
    exact le_antisymm (cmp hy.1.le hz hy.2.le) (cmp hz hy.1.le hy.2.ge)

theorem chain_countable (C : Set Node) (hC : IsChain (· ≤ ·) C) : C.Countable := by
  classical
  by_cases h : ∃ i : Level, ∀ x ∈ C, x.level < i
  · obtain ⟨i, hi⟩ := h
    letI := countableBelow i
    let emb (x : C) : Iio i := ⟨x.1.level, hi _ x.2⟩
    apply Function.Injective.countable (f := emb)
    intro x y hxy
    have he : x.1.level = y.1.level := congrArg Subtype.val hxy
    apply Subtype.ext
    rcases hC.total x.2 y.2 with hle|hle
    · exact le_antisymm hle (cmp le_rfl hle he.ge)
    · exact le_antisymm (cmp le_rfl hle he.le) hle
  · push Not at h
    have hh (i : Level) : ∃ x ∈ C, i < x.level := by
      obtain ⟨j,hj⟩ := exists_gt i
      obtain ⟨x,hx,hj'⟩ := h j
      exact ⟨x,hx,hj.trans_le hj'⟩
    choose x hxC hx using hh
    let f (i : Level) := (x i).label ⟨i,hx i⟩
    exfalso
    apply noReal f
    intro i j hij
    rcases hC.total (hxC i) (hxC j) with hab|hba
    · change (x i).label _ < (x j).label _
      rw [hab.2 i (hx i) (hij.trans (hx j))]
      exact (x j).increasing hij
    · change (x i).label _ < (x j).label _
      rw [hba.2 j (hx j) ((hx j).trans_le hba.1)]
      exact (x i).increasing hij

def extendValue (g : Node → ℝ) (i : Level) (rec : ∀ j : Level, j < i → ℝ) : ℝ :=
  if h : StrictMono (fun j : Iio i => rec j.1 j.2) then
    g ⟨i,fun j => rec j.1 j.2,h⟩ else 0

def diagonal (g : Node → ℝ) : Level → ℝ := wellFounded_lt.fix (extendValue g)

theorem diag_eq (g : Node → ℝ) (i : Level) (hi : StrictMono (fun j : Iio i => diagonal g j.1)) :
    diagonal g i = g ⟨i,fun j => diagonal g j.1,hi⟩ := by
  conv_lhs => unfold diagonal; rw [WellFounded.fix_eq]
  change extendValue g i (fun j _ => diagonal g j) = _
  simp [extendValue, hi]

theorem noLabel (g : Node → ℝ) (hg : StrictMono g) : False := by
  have hi (i : Level) : ∀ j < i, diagonal g j < diagonal g i := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Level → Level → Prop)).induction with
    | h i ih =>
      intro j hj
      have hmi : StrictMono (fun t : Iio i => diagonal g t.1) :=
        fun {a b} hab => ih b.1 b.2 a.1 hab
      have hmj : StrictMono (fun t : Iio j => diagonal g t.1) :=
        fun {a b} hab => ih b.1 (b.2.trans hj) a.1 hab
      rw [diag_eq g j hmj, diag_eq g i hmi]
      apply hg
      apply lt_of_le_not_ge
      · exact ⟨hj.le,fun _ _ _ => rfl⟩
      · exact fun h => hj.not_ge h.1
  exact noReal (diagonal g) (fun {_ j} hj => hi j _ hj)

/-- A countable family of upper sets separating comparable elements is a necessary
and sufficient extra hypothesis for a real-valued strictly increasing map. -/
theorem separating_criterion {T : Type*} [PartialOrder T] :
    (∃ f : T → ℝ, StrictMono f) ↔
      ∃ U : ℕ → Set T, (∀ n, IsUpperSet (U n)) ∧
        ∀ x y : T, x < y → ∃ n, x ∉ U n ∧ y ∈ U n := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
    refine ⟨fun n => {x | (q n : ℝ) < f x}, fun n _ _ h h' => lt_of_lt_of_le h' (hf.monotone h), ?_⟩
    intro x y h
    obtain ⟨r,hxr,hry⟩ := exists_rat_btwn (hf h)
    obtain ⟨n,rfl⟩ := hq r
    exact ⟨n,hxr.not_gt,hry⟩
  · rintro ⟨U,hU,hsep⟩
    let w (x : T) (n : ℕ) : ℝ := if x ∈ U n then (1/2 : ℝ)^n else 0
    have hnn (x : T) (n : ℕ) : 0 ≤ w x n := by unfold w; split <;> positivity
    have hsum (x : T) : Summable (w x) := by
      apply Summable.of_nonneg_of_le (hnn x) _ (summable_geometric_of_lt_one
        (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
      intro n
      unfold w
      split <;> first | rfl | positivity
    refine ⟨fun x => ∑' n, w x n, ?_⟩
    intro x y hxy
    obtain ⟨n,hn,hn'⟩ := hsep x y hxy
    apply Summable.tsum_lt_tsum_of_nonneg (hnn x) _ (i := n) _ (hsum y)
    · intro i
      by_cases hi : x ∈ U i
      · simp [w,hi,hU i hxy.le hi]
      · simpa [w,hi] using hnn y i
    · simp [w,hn,hn',pow_pos (by norm_num : 0 < (1/2 : ℝ))]

end OMA.TreeExample

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487090.main) := by
  intro h
  obtain ⟨g,hg⟩ := h OMA.TreeExample.Node OMA.TreeExample.Node.level
    OMA.TreeExample.levels OMA.TreeExample.chain_countable
  exact OMA.TreeExample.noLabel g hg
