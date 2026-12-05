import OMAStatements.S_mo_172681

open FirstOrder FirstOrder.Language Cardinal Order
open OMA.S_mo_172681

section

universe u

/-!
Ari Herman gives the collapse argument and the case through the first infinite
cardinal in the MathOverflow question and its comments. Joel David Hamkins
identified the missing finite case and confirmed the completed argument.

For uncountable cardinals, the proof uses a hull closed under witnesses for
levels and their definitions. Induction on the stage indices in the hull
shows that its membership collapse preserves the constructible hierarchy.
-/

namespace OMA.Mo172681Proof

variable {A x y : ZFSet.{u}} {α β : Ordinal.{u}}

lemma definedSubset_le {n : ℕ} (φ : DefFormula n) (p : Fin n → A) :
    definedSubset A φ p ⊆ A :=
  ZFSet.sep_subset

lemma mem_definedSubset {n : ℕ} (φ : DefFormula n) (p : Fin n → A) (a : A) :
    a.val ∈ definedSubset A φ p ↔ φ.Realize default (Fin.snoc p a) := by
  simp [definedSubset, ZFSet.mem_sep, a.property]

lemma mem_defPower :
    x ∈ defPower A ↔ ∃ (n : ℕ) (φ : DefFormula n) (p : Fin n → A), x = definedSubset A φ p := by
  refine ZFSet.mem_sep.trans ⟨And.right, ?_⟩
  rintro ⟨n, φ, p, rfl⟩
  exact ⟨ZFSet.mem_powerset.2 (definedSubset_le φ p), n, φ, p, rfl⟩

lemma mem_level : x ∈ level α ↔ ∃ β < α, x ∈ defPower (level β) := by
  rw [level, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨β, hβ⟩, hx⟩ => ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ => ⟨⟨β, hβ⟩, hx⟩⟩

lemma level_mono (h : α ≤ β) : level α ⊆ level β := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_level.1 hx
  exact mem_level.2 ⟨i, hi.trans_le h, hx⟩

lemma level_transitive (α : Ordinal.{u}) : (level α).IsTransitive := by
  intro x hx y hy
  obtain ⟨β, hβ, hx⟩ := mem_level.1 hx
  obtain ⟨n, φ, p, rfl⟩ := mem_defPower.1 hx
  exact level_mono hβ.le (definedSubset_le φ p hy)

lemma finite_definable [Finite A] (hx : x ⊆ A) : x ∈ defPower A := by
  classical
  let : Finite x := Finite.of_injective (fun a : x => (⟨a.val, hx a.property⟩ : A))
    (fun a b h => Subtype.ext (congrArg (fun a : A => a.val) h))
  let : Fintype x := Fintype.ofFinite x
  let n := Fintype.card x
  let e : x ≃ Fin n := Fintype.equivFin x
  let p : Fin n → A := fun i => ⟨(e.symm i).val, hx (e.symm i).property⟩
  let φ : DefFormula n := BoundedFormula.iSup fun i : Fin n =>
    (Term.var (Sum.inr (Fin.last n))).bdEqual (Term.var (Sum.inr i.castSucc))
  refine mem_defPower.2 ⟨n, φ, p, ?_⟩
  ext y
  by_cases hy : y ∈ A
  · rw [mem_definedSubset (A := A) φ p (⟨y, hy⟩ : A)]
    simp only [φ, BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, p, Subtype.mk.injEq]
    exact ⟨fun h => ⟨e ⟨y, h⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e.symm i).property⟩
  · exact iff_of_false (mt (fun h => hx h) hy) (mt (fun h => definedSubset_le φ p h) hy)

lemma finite_vonNeumann_nat (n : ℕ) : Finite (ZFSet.vonNeumann (n : Ordinal.{u})) := by
  rw [← Cardinal.mk_lt_aleph0_iff, ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann,
    Cardinal.preBeth_nat, Cardinal.lift_natCast]
  exact Cardinal.natCast_lt_aleph0

lemma level_nat (n : ℕ) : level (n : Ordinal.{u}) = ZFSet.vonNeumann n := by
  induction n with
  | zero =>
    apply ZFSet.ext
    simp [mem_level]
  | succ n ih =>
    rw [Nat.cast_succ, ZFSet.vonNeumann_add_one]
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_powerset]
    constructor
    · rintro h
      obtain ⟨β, hβ, hx⟩ := mem_level.1 h
      have hβ' : β ≤ (n : Ordinal.{u}) := lt_add_one_iff.1 hβ
      obtain ⟨k, φ, p, rfl⟩ := mem_defPower.1 hx
      rw [← ih]
      exact (definedSubset_le φ p).trans (level_mono hβ')
    · intro hx
      let : Finite (level (n : Ordinal.{u})) := by
        rw [ih]
        exact finite_vonNeumann_nat n
      exact mem_level.2 ⟨n, by simp, finite_definable (ih ▸ hx)⟩


/-- The restricted membership collapse, defined on all sets by retaining only children in M. -/
noncomputable def collapse (M : Set ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun a : {y : x // y.val ∈ M} => collapse M a.val.val
termination_by ZFSet.rank x
decreasing_by exact ZFSet.rank_lt_of_mem a.val.property

lemma mem_collapse {M : Set ZFSet.{u}} :
    y ∈ collapse M x ↔ ∃ z ∈ x, z ∈ M ∧ collapse M z = y := by
  rw [collapse, ZFSet.mem_range]
  exact ⟨fun ⟨⟨⟨z, hz⟩, hM⟩, e⟩ => ⟨z, hz, hM, e⟩,
    fun ⟨z, hz, hM, e⟩ => ⟨⟨⟨z, hz⟩, hM⟩, e⟩⟩

lemma collapse_eq_self {M : Set ZFSet.{u}} (x : ZFSet.{u})
    (hx : ∃ A : ZFSet.{u}, A.IsTransitive ∧ (A : Set ZFSet) ⊆ M ∧ x ⊆ A) :
    collapse M x = x := by
  obtain ⟨A, ht, hA, hx⟩ := hx
  ext y
  rw [mem_collapse]
  constructor
  · rintro ⟨z, hz, _, rfl⟩
    rw [collapse_eq_self z ⟨A, ht, hA, ht z (hx hz)⟩]
    exact hz
  · intro hy
    exact ⟨y, hy, hA (hx hy), collapse_eq_self y ⟨A, ht, hA, ht y (hx hy)⟩⟩
termination_by ZFSet.rank x
decreasing_by all_goals exact ZFSet.rank_lt_of_mem ‹_›

def RestrictedExtensional (M : Set ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y

lemma collapse_injective {M : Set ZFSet.{u}} (hM : RestrictedExtensional M)
    (x : ZFSet.{u}) (hx : x ∈ M) (y : ZFSet.{u}) (hy : y ∈ M)
    (h : collapse M x = collapse M y) : x = y := by
  apply hM x hx y hy
  intro z hz
  constructor
  · intro hzx
    have hc : collapse M z ∈ collapse M y := h ▸ mem_collapse.2 ⟨z, hzx, hz, rfl⟩
    obtain ⟨w, hw, hwM, he⟩ := mem_collapse.1 hc
    rwa [collapse_injective hM z hz w hwM he.symm]
  · intro hzy
    have hc : collapse M z ∈ collapse M x := h.symm ▸ mem_collapse.2 ⟨z, hzy, hz, rfl⟩
    obtain ⟨w, hw, hwM, he⟩ := mem_collapse.1 hc
    rwa [← collapse_injective hM w hwM z hz he]
termination_by ZFSet.rank x
decreasing_by all_goals exact ZFSet.rank_lt_of_mem ‹_›

lemma collapse_mem_iff {M : Set ZFSet.{u}} (he : RestrictedExtensional M)
    (hx : x ∈ M) : collapse M x ∈ collapse M y ↔ x ∈ y := by
  rw [mem_collapse]
  exact ⟨fun ⟨z, hz, hMz, e⟩ => collapse_injective he z hMz x hx e ▸ hz,
    fun h => ⟨x, h, hx, rfl⟩⟩

lemma collapse_transitive (M : Set ZFSet.{u}) (hx : x.IsTransitive) :
    (collapse M x).IsTransitive := by
  intro y hy z hz
  obtain ⟨b, hb, hbM, rfl⟩ := mem_collapse.1 hy
  obtain ⟨a, ha, haM, rfl⟩ := mem_collapse.1 hz
  exact mem_collapse.2 ⟨a, hx b hb ha, haM, rfl⟩

lemma collapse_ordinal (M : Set ZFSet.{u}) (hx : x.IsOrdinal) :
    (collapse M x).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · exact collapse_transitive M hx.isTransitive
  · intro z hz
    obtain ⟨a, ha, _, rfl⟩ := mem_collapse.1 hz
    exact collapse_transitive M (hx.mem ha).isTransitive

noncomputable def index (M : Set ZFSet.{u}) (α : Ordinal.{u}) : Ordinal.{u} :=
  (collapse M α.toZFSet).rank

lemma index_toZFSet (M : Set ZFSet.{u}) (α : Ordinal.{u}) :
    (index M α).toZFSet = collapse M α.toZFSet :=
  (collapse_ordinal M (ZFSet.isOrdinal_toZFSet α)).toZFSet_rank_eq

lemma index_lt_iff {M : Set ZFSet.{u}} (he : RestrictedExtensional M)
    (hα : α.toZFSet ∈ M) : index M α < index M β ↔ α < β := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, index_toZFSet, index_toZFSet,
    collapse_mem_iff he hα, Ordinal.toZFSet_mem_toZFSet_iff]

lemma exists_index {M : Set ZFSet.{u}} {a : Ordinal.{u}} (h : a < index M α) :
    ∃ β < α, β.toZFSet ∈ M ∧ index M β = a := by
  have hm : a.toZFSet ∈ collapse M α.toZFSet := by
    rw [← index_toZFSet, Ordinal.toZFSet_mem_toZFSet_iff]
    exact h
  obtain ⟨z, hz, hzM, e⟩ := mem_collapse.1 hm
  have hzO := (ZFSet.isOrdinal_toZFSet α).mem hz
  rw [← hzO.toZFSet_rank_eq] at hz hzM e
  exact ⟨z.rank, Ordinal.toZFSet_mem_toZFSet_iff.1 hz, hzM,
    (congrArg ZFSet.rank e).trans (Ordinal.rank_toZFSet a)⟩


private instance : Countable memLanguage.Symbols := by
  apply Function.Injective.countable (f := fun a : memLanguage.Symbols => (0 : Fin 1))
  rintro (⟨n, f⟩ | ⟨n, r⟩) (⟨k, g⟩ | ⟨k, s⟩) _
  · exact Empty.elim f
  · exact Empty.elim f
  · exact Empty.elim g
  · cases r
    cases s
    rfl

private instance : Countable (Σ n, DefFormula n) := by
  apply Function.Injective.countable
    (f := fun a : (Σ n, DefFormula n) =>
      (⟨a.1 + 1, a.2⟩ : Σ n, memLanguage.BoundedFormula Empty n))
  exact Nat.succ_injective.sigma_map (fun _ => Function.injective_id)

private structure DefinitionAt (A : ZFSet.{u}) where
  n : ℕ
  formula : DefFormula n
  params : Fin n → A

private noncomputable def DefinitionAt.value (d : DefinitionAt A) : ZFSet.{u} :=
  definedSubset A d.formula d.params

private lemma exists_definition (hx : x ∈ level α) :
    ∃ d : Σ β, DefinitionAt (level β), d.1 < α ∧ d.2.value = x := by
  obtain ⟨β, hβ, hx⟩ := mem_level.1 hx
  obtain ⟨n, φ, p, h⟩ := mem_defPower.1 hx
  exact ⟨⟨β, ⟨n, φ, p⟩⟩, hβ, h.symm⟩

private noncomputable def earlierDefinition (hx : x ∈ level α) : Σ β, DefinitionAt (level β) :=
  Classical.choose (exists_definition hx)

private lemma earlierDefinition_spec (hx : x ∈ level α) :
    (earlierDefinition hx).1 < α ∧ (earlierDefinition hx).2.value = x :=
  Classical.choose_spec (exists_definition hx)

/-- Operations under which the hull is closed. The stage arguments are ordinals as sets. -/
private inductive HullOp
  | distinguish
  | earlier
  | parameter (i : ℕ)
  | define {n : ℕ} (φ : DefFormula n)
  | witness {n : ℕ} (φ : DefFormula n)

private instance : Countable HullOp := by
  let encode : HullOp → ℕ ⊕ (Bool × (Σ n, DefFormula n))
    | .distinguish => .inl 0
    | .earlier => .inl 1
    | .parameter i => .inl (i + 2)
    | .define φ => .inr (false, ⟨_, φ⟩)
    | .witness φ => .inr (true, ⟨_, φ⟩)
  apply Function.Injective.countable (f := encode)
  intro a b h
  cases a <;> cases b <;> simp_all [encode]

private abbrev HullOp.arity : HullOp → ℕ
  | .distinguish | .earlier | .parameter _ => 2
  | .define (n := n) _ | .witness (n := n) _ => n + 1

private def hullLanguage : Language :=
  ⟨fun n => {op : HullOp // op.arity = n}, fun _ => Empty⟩

private instance : Countable (Σ n, hullLanguage.Functions n) := by
  refine Function.Injective.countable (f := fun a : (Σ n, hullLanguage.Functions n) => a.2.val) ?_
  rintro ⟨n, a, rfl⟩ ⟨m, b, rfl⟩ rfl
  rfl

private noncomputable def withParameters {n : ℕ} (A : ZFSet.{u}) (p : Fin n → ZFSet.{u})
    (f : (Fin n → A) → ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∀ i, p i ∈ A then f (fun i => ⟨p i, h i⟩) else ∅

private noncomputable def chooseWitness {n : ℕ} (A : ZFSet.{u}) (φ : DefFormula n) (p : Fin n → A) :
    ZFSet.{u} :=
  Classical.epsilon fun x => ∃ hx : x ∈ A, φ.Realize default (Fin.snoc p ⟨x, hx⟩)

private noncomputable def HullOp.run (op : HullOp) (v : Fin op.arity → ZFSet.{u}) : ZFSet.{u} := by
  classical
  cases op with
  | distinguish => exact Classical.epsilon fun z =>
      ¬ (z ∈ v 0 ↔ z ∈ v 1)
  | earlier =>
    exact if h : v 0 ∈ level (v 1).rank then (earlierDefinition h).1.toZFSet else ∅
  | parameter i =>
    exact if h : v 0 ∈ level (v 1).rank then
      let d := (earlierDefinition h).2
      if hi : i < d.n then (d.params ⟨i, hi⟩).val else ∅
    else ∅
  | @define n φ =>
    exact withParameters (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
      (definedSubset _ φ)
  | @witness n φ =>
    exact withParameters (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
      (chooseWitness _ φ)

private noncomputable instance : hullLanguage.Structure ZFSet.{u} where
  funMap f v := f.val.run (v ∘ Fin.cast f.property)
  RelMap r := Empty.elim r

private abbrev Hull := hullLanguage.Substructure ZFSet.{u}

private lemma Hull.closed (S : Hull) (op : HullOp) (v : Fin op.arity → ZFSet.{u})
    (hv : ∀ i, v i ∈ S) : op.run v ∈ S :=
  S.fun_mem (⟨op, rfl⟩ : hullLanguage.Functions op.arity) v hv

private lemma hull_extensional (S : Hull) : RestrictedExtensional (S : Set ZFSet.{u}) := by
  classical
  intro x hx y hy h
  by_contra hne
  have hd : ∃ z : ZFSet.{u}, ¬ (z ∈ x ↔ z ∈ y) := by
    by_contra! hd
    exact hne (ZFSet.ext hd)
  have hc := S.closed HullOp.distinguish ![x, y] (by intro i; fin_cases i <;> assumption)
  exact (Classical.epsilon_spec hd) (h _ hc)

private lemma hull_earlier (S : Hull) (hα : α.toZFSet ∈ S) (hxS : x ∈ S) (hx : x ∈ level α) :
    ∃ β < α, β.toZFSet ∈ S ∧ ∃ (n : ℕ) (φ : DefFormula n) (p : Fin n → level β),
      (∀ i, (p i).val ∈ S) ∧ definedSubset (level β) φ p = x := by
  classical
  let d := earlierDefinition hx
  have hβ : d.1.toZFSet ∈ S := by
    simpa [HullOp.run, hx, d] using
      (S.closed HullOp.earlier ![x, α.toZFSet] (by intro i; fin_cases i <;> assumption))
  refine ⟨d.1, (earlierDefinition_spec hx).1, hβ, d.2.n, d.2.formula, d.2.params, ?_,
    (earlierDefinition_spec hx).2⟩
  intro i
  have hi : i.val < (earlierDefinition hx).2.n := i.isLt
  have h := S.closed (HullOp.parameter i.val) ![x, α.toZFSet]
    (by intro j; fin_cases j <;> assumption)
  change (if ht : x ∈ level α.toZFSet.rank then
    if hn : i.val < (earlierDefinition ht).2.n then
      ((earlierDefinition ht).2.params ⟨i.val, hn⟩).val else ∅ else ∅) ∈ S at h
  rw [Ordinal.rank_toZFSet, dif_pos hx, dif_pos hi] at h
  exact h

private lemma hull_defined (S : Hull) (hβ : β.toZFSet ∈ S) {n : ℕ} (φ : DefFormula n)
    (p : Fin n → level β) (hp : ∀ i, (p i).val ∈ S) :
    definedSubset (level β) φ p ∈ S := by
  classical
  let v : Fin (n + 1) → ZFSet := Fin.snoc (fun i => (p i).val) β.toZFSet
  have hv : ∀ i, v i ∈ S := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [v] using hβ
    · simpa [v] using hp j
  have hc := S.closed (HullOp.define φ) v hv
  change withParameters (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
    (definedSubset _ φ) ∈ S at hc
  have hvlast : v (Fin.last n) = β.toZFSet := Fin.snoc_last _ _
  have hvparams : v ∘ Fin.castSucc = fun i => (p i).val := by
    funext i
    simp only [Function.comp_apply, v, Fin.snoc_castSucc]
  rw [hvlast, Ordinal.rank_toZFSet, hvparams] at hc
  simpa [withParameters, (fun i => (p i).property)] using hc

private def levelPart (S : Hull) (β : Ordinal.{u}) : memLanguage.Substructure (level β) where
  carrier := {a | a.val ∈ S}
  fun_mem f := Empty.elim f

private lemma levelPart_elementary (S : Hull) (hβ : β.toZFSet ∈ S) :
    (levelPart S β).IsElementary := by
  classical
  apply Substructure.isElementary_of_exists
  intro n φ p a ha
  let v : Fin (n + 1) → ZFSet := Fin.snoc (fun i => (p i).val.val) β.toZFSet
  have hv : ∀ i, v i ∈ S := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [v] using hβ
    · simpa only [v, Fin.snoc_castSucc] using
        (show (p j).val.val ∈ S from (p j).property)
  have hc := S.closed (HullOp.witness φ) v hv
  have hw : chooseWitness (level β) φ (Subtype.val ∘ p) ∈ S := by
    change withParameters (level (v (Fin.last n)).rank) (v ∘ Fin.castSucc)
      (chooseWitness _ φ) ∈ S at hc
    have hvlast : v (Fin.last n) = β.toZFSet := Fin.snoc_last _ _
    have hvparams : v ∘ Fin.castSucc = fun i => (p i).val.val := by
      funext i
      simp only [Function.comp_apply, v, Fin.snoc_castSucc]
    rw [hvlast, Ordinal.rank_toZFSet, hvparams] at hc
    rw [withParameters, dif_pos (fun i => (p i).val.property)] at hc
    exact hc
  obtain ⟨hb, hr⟩ := Classical.epsilon_spec (p := fun b : ZFSet =>
      ∃ hb : b ∈ level β, φ.Realize default (Fin.snoc (Subtype.val ∘ p) ⟨b, hb⟩))
    ⟨a.val, a.property, ha⟩
  exact ⟨⟨⟨_, hb⟩, hw⟩, hr⟩


private noncomputable def levelIso (S : Hull) (β : Ordinal.{u}) :
    levelPart S β ≃[memLanguage] collapse (S : Set ZFSet) (level β) where
  toEquiv := Equiv.ofBijective (fun a : levelPart S β =>
    ⟨collapse (S : Set ZFSet) a.val.val, mem_collapse.2 ⟨_, a.val.property, a.property, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (Subtype.ext (collapse_injective (hull_extensional S)
      _ a.property _ b.property (congrArg Subtype.val h))),
    fun b => by
      obtain ⟨a, ha, haS, he⟩ := mem_collapse.1 b.property
      exact ⟨⟨⟨a, ha⟩, haS⟩, Subtype.ext he⟩⟩
  map_fun' f := Empty.elim f
  map_rel' := by
    intro _ r v
    cases r
    change collapse (S : Set ZFSet) (v 0).val.val ∈ collapse (S : Set ZFSet) (v 1).val.val ↔
      (v 0).val.val ∈ (v 1).val.val
    exact collapse_mem_iff (hull_extensional S) (v 0).property

private lemma mem_levelIso (S : Hull) (β : Ordinal.{u}) (a : levelPart S β) :
    (levelIso S β a).val = collapse (S : Set ZFSet) a.val.val := rfl

/-- Collapsing a definable subset transfers its formula and collapses its parameters. -/
private lemma collapse_defined (S : Hull) (hβ : β.toZFSet ∈ S)
    {n : ℕ} (φ : DefFormula n) (p : Fin n → levelPart S β) :
    collapse (S : Set ZFSet) (definedSubset (level β) φ (Subtype.val ∘ p)) =
      definedSubset (collapse (S : Set ZFSet) (level β)) φ (levelIso S β ∘ p) := by
  ext z
  by_cases hz : z ∈ collapse (S : Set ZFSet) (level β)
  · obtain ⟨a, ha⟩ := (levelIso S β).toEquiv.surjective ⟨z, hz⟩
    have he : (levelIso S β a).val = z := congrArg Subtype.val ha
    rw [← he, mem_definedSubset φ _ (levelIso S β a), mem_levelIso,
      collapse_mem_iff (hull_extensional S) a.property, mem_definedSubset φ _ a.val]
    let E : memLanguage.ElementarySubstructure (level β) :=
      ⟨levelPart S β, levelPart_elementary S hβ⟩
    have e1 := E.subtype.map_boundedFormula φ (default : Empty → E) (Fin.snoc p a)
    have e2 := StrongHomClass.realize_boundedFormula (levelIso S β) φ
      (v := (default : Empty → levelPart S β)) (xs := Fin.snoc p a)
    simp only [Fin.comp_snoc, Unique.eq_default] at e1 e2
    exact e1.trans e2.symm
  · have hleft : z ∉ collapse (S : Set ZFSet)
        (definedSubset (level β) φ (Subtype.val ∘ p)) := by
      intro h
      obtain ⟨a, ha, haM, hEq⟩ := mem_collapse.1 h
      exact hz (mem_collapse.2 ⟨a, definedSubset_le φ _ ha, haM, hEq⟩)
    exact iff_of_false hleft (mt (fun h => definedSubset_le φ _ h) hz)

private theorem collapse_level (S : Hull) (α : Ordinal.{u}) (hα : α.toZFSet ∈ S) :
    collapse (S : Set ZFSet) (level α) = level (index (S : Set ZFSet) α) := by
  ext z
  rw [mem_collapse, mem_level]
  constructor
  · rintro ⟨x, hx, hxS, rfl⟩
    obtain ⟨β, hβα, hβ, n, φ, p, hp, hd⟩ := hull_earlier S hα hxS hx
    let p' : Fin n → levelPart S β := fun i => ⟨p i, hp i⟩
    refine ⟨index (S : Set ZFSet) β, (index_lt_iff (hull_extensional S) hβ).2 hβα, ?_⟩
    rw [← collapse_level S β hβ, mem_defPower]
    exact ⟨n, φ, levelIso S β ∘ p', hd ▸ collapse_defined S hβ φ p'⟩
  · rintro ⟨a, ha, hz⟩
    obtain ⟨β, hβα, hβ, rfl⟩ := exists_index ha
    rw [← collapse_level S β hβ] at hz
    obtain ⟨n, φ, p, rfl⟩ := mem_defPower.1 hz
    let p' : Fin n → levelPart S β := fun i => (levelIso S β).toEquiv.symm (p i)
    let x := definedSubset (level β) φ (Subtype.val ∘ p')
    refine ⟨x, mem_level.2 ⟨β, hβα, mem_defPower.2 ⟨n, φ, Subtype.val ∘ p', rfl⟩⟩,
      hull_defined S hβ φ _ (fun i => (p' i).property), ?_⟩
    have hp : (levelIso S β) ∘ p' = p := by
      funext i
      exact (levelIso S β).toEquiv.apply_symm_apply (p i)
    simpa only [hp] using collapse_defined S hβ φ p'
termination_by α
decreasing_by all_goals exact hβα


private lemma index_card_le (M : Set ZFSet.{u}) (α : Ordinal.{u}) :
    Cardinal.lift.{u + 1} (index M α).card ≤ #M := by
  rw [← Ordinal.card_toZFSet, ← ZFSet.cardinalMk_coe_sort, index_toZFSet]
  let f (x : {a : α.toZFSet // a.val ∈ M}) : collapse M α.toZFSet :=
    ⟨collapse M x.val.val, mem_collapse.2 ⟨_, x.val.property, x.property, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, hxM, he⟩ := mem_collapse.1 y.property
    exact ⟨⟨⟨x, hx⟩, hxM⟩, Subtype.ext he⟩
  exact (Cardinal.mk_le_of_surjective hf).trans <|
    Cardinal.mk_le_of_injective
      (f := fun x : {a : α.toZFSet // a.val ∈ M} => (⟨x.val.val, x.property⟩ : M))
      (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : M => x.val) h)))

private lemma defPower_card (A : ZFSet.{u}) {c : Cardinal.{u + 1}} (hc : ℵ₀ ≤ c)
    (hA : #A ≤ c) : #(defPower A) ≤ c := by
  let Code := ULift.{u + 1} (Σ n, DefFormula n)
  let Params : Code → Type (u + 1) := fun d => Fin d.down.1 → A
  let f (d : Σ i, Params i) : defPower A :=
    ⟨definedSubset A d.1.down.2 d.2, mem_defPower.2 ⟨_, _, _, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨n, φ, p, he⟩ := mem_defPower.1 hx
    exact ⟨⟨⟨⟨n, φ⟩⟩, p⟩, Subtype.ext he.symm⟩
  have hCode : #Code ≤ c := Cardinal.mk_le_aleph0.trans hc
  have hParam (d : Code) : #(Params d) ≤ c := by
    change #(Fin d.down.1 → A) ≤ c
    rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_mk_fin]
    exact (Cardinal.power_le_power_right hA).trans
      (Cardinal.power_natCast c _ ▸ Cardinal.power_nat_le hc)
  calc
    #(defPower A) ≤ #(Σ i, Params i) := Cardinal.mk_le_of_surjective hf
    _ = Cardinal.sum (fun i => #(Params i)) := Cardinal.mk_sigma _
    _ ≤ #Code * ⨆ i, #(Params i) := Cardinal.sum_le_mk_mul_iSup _
    _ ≤ c * c := mul_le_mul' hCode (ciSup_le' hParam)
    _ = c := Cardinal.mul_eq_self hc

private lemma level_card (α : Ordinal.{u}) :
    #(level α) ≤ max ℵ₀ (Cardinal.lift.{u + 1} α.card) := by
  let c : Cardinal.{u + 1} := max ℵ₀ (Cardinal.lift.{u + 1} α.card)
  have hc : ℵ₀ ≤ c := le_max_left _ _
  have hIndex : #(Set.Iio α) ≤ c := by rw [Cardinal.mk_Iio_ordinal]; exact le_max_right _ _
  have hStages (i : Set.Iio α) : #(defPower (level i.val)) ≤ c := by
    apply defPower_card _ hc
    refine (level_card i.val).trans (max_le hc ?_)
    exact (Cardinal.lift_le.2 (Ordinal.card_le_card i.property.le)).trans (le_max_right _ _)
  change #((level α : Set ZFSet.{u})) ≤ c
  rw [level, ZFSet.coe_iUnion]
  calc
    _ ≤ #(Set.Iio α) * ⨆ i : Set.Iio α, #(defPower (level i.val)) :=
      Cardinal.mk_iUnion_le _
    _ ≤ c * c := mul_le_mul' hIndex (ciSup_le' hStages)
    _ = c := Cardinal.mul_eq_self hc
termination_by α
decreasing_by exact i.property

private lemma small_hull (α γ : Ordinal.{u}) (y : ZFSet.{u}) :
    ∃ S : Hull, (level α : Set ZFSet) ⊆ S ∧ y ∈ S ∧ γ.toZFSet ∈ S ∧
      #S ≤ max ℵ₀ (Cardinal.lift.{u + 1} α.card) := by
  let c : Cardinal.{u + 1} := max ℵ₀ (Cardinal.lift.{u + 1} α.card)
  have hc : ℵ₀ ≤ c := le_max_left _ _
  let s : Set ZFSet.{u} := insert γ.toZFSet (insert y (level α : Set ZFSet))
  have hSeed : #s ≤ c := by
    have hAdd (t : Set ZFSet.{u}) (a : ZFSet.{u}) (h : #t ≤ c) : #(insert a t : Set ZFSet) ≤ c :=
      Cardinal.mk_insert_le.trans ((add_le_add_left h 1).trans (Cardinal.add_one_eq hc).le)
    exact hAdd _ _ (hAdd _ _ (level_card α))
  let S := Substructure.closure hullLanguage s
  have hSub : s ⊆ S := Substructure.subset_closure
  refine ⟨S, fun z hz => hSub (by simp [s, hz]), hSub (by simp [s]), hSub (by simp [s]), ?_⟩
  have hFun : Cardinal.lift.{u + 1} #(Σ i, hullLanguage.Functions i) ≤ c :=
    (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0).trans hc
  have hC := Substructure.lift_card_closure_le (L := hullLanguage) (s := s)
  rw [Cardinal.lift_uzero, Cardinal.lift_uzero] at hC
  exact hC.trans (max_le hc ((add_le_add hSeed hFun).trans (Cardinal.add_eq_max hc).le |>.trans
    (max_self c).le))

private lemma small_cardinal_case {κ : Cardinal.{u}} (hκ : κ ≤ ℵ₀)
    {x y : ZFSet.{u}} (hx : x ∈ level κ.ord) (hy : y ⊆ x) : y ∈ level κ.ord := by
  obtain ⟨α, hα, hx⟩ := mem_level.1 hx
  have ha : α < Ordinal.omega0 := hα.trans_le (Cardinal.ord_aleph0 ▸ Cardinal.ord_le_ord.2 hκ)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  have hf : Finite (level (n : Ordinal.{u})) := by rw [level_nat]; exact finite_vonNeumann_nat n
  obtain ⟨k, φ, p, rfl⟩ := mem_defPower.1 hx
  exact mem_level.2 ⟨n, hα, finite_definable (hy.trans (definedSubset_le φ p))⟩

private lemma larger_cardinal_case (constructible : ∀ z : ZFSet.{u}, ∃ α, z ∈ level α)
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {x y : ZFSet.{u}}
    (hx : x ∈ level κ.ord) (hy : y ⊆ x) : y ∈ level κ.ord := by
  obtain ⟨α, hα, hx⟩ := mem_level.1 hx
  obtain ⟨γ, hyγ⟩ := constructible y
  obtain ⟨S, hS, hyS, hγS, hCard⟩ := small_hull α γ y
  have hβ : index (S : Set ZFSet) γ < κ.ord := by
    apply Cardinal.lt_ord.2
    apply Cardinal.lift_lt.{u, u + 1}.1
    refine (index_card_le (S : Set ZFSet) γ).trans hCard |>.trans_lt (max_lt ?_ ?_)
    · simpa using (Cardinal.lift_lt.{u, u + 1}.2 hκ)
    · exact Cardinal.lift_lt.{u, u + 1}.2 (Cardinal.lt_ord.1 hα)
  have hyfix : collapse (S : Set ZFSet) y = y := by
    obtain ⟨n, φ, p, rfl⟩ := mem_defPower.1 hx
    exact collapse_eq_self y ⟨level α, level_transitive α, hS, hy.trans (definedSubset_le φ p)⟩
  have hmem : y ∈ level (index (S : Set ZFSet) γ) := by
    rw [← collapse_level S γ hγS]
    exact mem_collapse.2 ⟨y, hyγ, hyS, hyfix⟩
  exact level_mono hβ.le hmem

end OMA.Mo172681Proof

theorem OMA.solution : type_of% @OMA.S_mo_172681.main := by
  intro constructible κ x hx y hy
  rcases le_or_gt κ ℵ₀ with hκ | hκ
  · exact OMA.Mo172681Proof.small_cardinal_case hκ hx (ZFSet.mem_powerset.1 hy)
  · exact OMA.Mo172681Proof.larger_cardinal_case constructible hκ hx (ZFSet.mem_powerset.1 hy)

end
