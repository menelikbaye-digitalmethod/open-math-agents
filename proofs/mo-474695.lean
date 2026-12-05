import OMAStatements.S_mo_474695
import Mathlib

namespace OMA.S_mo_474695

universe u v w

private def meetOps : Connectives := fun n =>
  {f | (∀ p, ¬ f p) ∨ ∃ s : Set (Fin n), ∀ p, f p ↔ ∀ i ∈ s, p i}

private def meetClone : Clone where
  ops := meetOps
  proj i := Or.inr ⟨{i}, by simp⟩
  comp := by
    classical
    intro m n f g hf hg
    change (∀ p, ¬ f p) ∨ _ at hf
    rcases hf with hf | ⟨s, hs⟩
    · exact Or.inl (fun p => hf _)
    by_cases hbad : ∃ i ∈ s, ∀ p, ¬ g i p
    · obtain ⟨i, hi, hb⟩ := hbad
      exact Or.inl (fun p h => hb p ((hs _).mp h i hi))
    have hex (i : s) : ∃ t : Set (Fin n), ∀ p, g i p ↔ ∀ j ∈ t, p j :=
      (hg i).resolve_left (fun h => hbad ⟨i, i.property, h⟩)
    choose t ht using hex
    refine Or.inr ⟨{j | ∃ i : s, j ∈ t i}, fun p => (hs _).trans ?_⟩
    constructor
    · rintro h j ⟨i, hj⟩
      exact (ht i p).mp (h i i.property) j hj
    · intro h i hi
      exact (ht ⟨i, hi⟩ p).mpr (fun j hj => h j ⟨⟨i, hi⟩, hj⟩)

private def dual {n : ℕ} (f : (Fin n → Prop) → Prop) : (Fin n → Prop) → Prop :=
  fun p => ¬ f (fun i => ¬ p i)

private def joinClone : Clone where
  ops n := {f | dual f ∈ meetClone.ops n}
  proj i := by
    classical
    change dual (fun p => p i) ∈ meetClone.ops _
    have hd : dual (fun p : Fin _ → Prop => p i) = fun p => p i := by
      funext p
      simp [dual]
    rw [hd]
    exact meetClone.proj i
  comp := by
    classical
    intro m n f g hf hg
    have h := meetClone.comp (f := dual f) (g := fun i => dual (g i)) hf hg
    change dual (fun p => f (fun i => g i p)) ∈ meetClone.ops n
    have hd : (fun p => dual f (fun i => dual (g i) p)) =
        dual (fun p => f (fun i => g i p)) := by
      funext p
      simp [dual]
    rwa [hd] at h

private theorem projection_or_constant {n : ℕ} {f : (Fin n → Prop) → Prop}
    (hm : f ∈ meetClone.ops n) (hj : f ∈ joinClone.ops n) :
    f = (fun _ => False) ∨ f = (fun _ => True) ∨ ∃ i : Fin n, f = (fun p => p i) := by
  classical
  change (∀ p, ¬ f p) ∨ _ at hm
  change (∀ p, ¬ dual f p) ∨ _ at hj
  rcases hm with hm | ⟨s, hs⟩
  · exact Or.inl (funext fun p => propext (iff_false_intro (hm p)))
  rcases hj with hj | ⟨t, ht⟩
  · right; left
    funext p
    have h := hj (fun i => ¬ p i)
    simp [dual] at h
    exact propext (iff_true_intro h)
  have ht' (p : Fin n → Prop) : f p ↔ ∃ i ∈ t, p i := by
    have h := not_congr (ht (fun i => ¬ p i))
    simpa [dual, not_forall] using h
  obtain ⟨i, hit, -⟩ := (ht' (fun _ => True)).mp ((hs _).mpr (by simp))
  have hall : ∀ j ∈ s, j = i :=
    (hs (fun j => j = i)).mp ((ht' _).mpr ⟨i, hit, rfl⟩)
  by_cases hi : i ∈ s
  · right; right
    refine ⟨i, funext fun p => propext ((hs p).trans ?_)⟩
    exact ⟨fun h => h i hi, fun h j hj => hall j hj ▸ h⟩
  · right; left
    exact funext fun p => propext (iff_true_intro ((hs p).mpr (fun j hj => (hi (hall j hj ▸ hj)).elim)))

private inductive Gate : ℕ → Type v
  | mux : Gate 4
  | notMux : Gate 4

private def gateLanguage : FirstOrder.Language.{u, v} := ⟨fun _ => PEmpty.{u+1}, Gate⟩

private abbrev Bit := ULift.{w} Bool

private abbrev bit (b : Bool) : Bit.{w} := ⟨b⟩

private def mux (a b c : Bit.{w}) : Bit.{w} := if a.down then b else c

private instance gateStructure : gateLanguage.{u, v}.Structure Bit.{w} where
  funMap f := nomatch f
  RelMap {_n} r := match r with
    | Gate.mux => fun x => x 3 = mux (x 0) (x 1) (x 2)
    | Gate.notMux => fun x => x 3 ≠ mux (x 0) (x 1) (x 2)

private abbrev GateDefinable (ops : Connectives) (ι : Type) (r : (ι → Bit.{w}) → Prop) :=
  Definable gateLanguage.{u, v} Bit.{w} ops ι r

private def named {ι : Type} (v : ι ⊕ Bit.{w}) : gateLanguage.{u, v}.Term (ι ⊕ Bit.{w}) := .var v

private theorem equal_def {ops : Connectives} {ι : Type} (a b : ι ⊕ Bit.{w}) :
    GateDefinable.{u, v, w} ops ι (fun x => Sum.elim x id a = Sum.elim x id b) :=
  Definable.equal (named.{u, v, w} a) (named.{u, v, w} b)

private theorem mux_def {ops : Connectives} {ι : Type} (a b c d : ι ⊕ Bit.{w}) :
    GateDefinable.{u, v, w} ops ι (fun x => Sum.elim x id d = mux (Sum.elim x id a) (Sum.elim x id b)
      (Sum.elim x id c)) :=
  Definable.rel Gate.mux ![named.{u, v, w} a, named.{u, v, w} b, named.{u, v, w} c, named.{u, v, w} d]

private theorem notMux_def {ops : Connectives} {ι : Type} (a b c d : ι ⊕ Bit.{w}) :
    GateDefinable.{u, v, w} ops ι (fun x => Sum.elim x id d ≠ mux (Sum.elim x id a) (Sum.elim x id b)
      (Sum.elim x id c)) :=
  Definable.rel Gate.notMux ![named.{u, v, w} a, named.{u, v, w} b, named.{u, v, w} c, named.{u, v, w} d]

private theorem and_def {ι : Type} {r s : (ι → Bit.{w}) → Prop}
    (hr : GateDefinable.{u, v, w} meetClone.ops ι r) (hs : GateDefinable.{u, v, w} meetClone.ops ι s) :
    GateDefinable.{u, v, w} meetClone.ops ι (fun x => r x ∧ s x) := by
  have h : (fun p : Fin 2 → Prop => p 0 ∧ p 1) ∈ meetClone.ops 2 := by
    refine Or.inr ⟨Set.univ, fun p => ?_⟩
    simp only [Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i <;> assumption
    · exact fun h => ⟨h 0, h 1⟩
  refine Definable.connective _ h ![r, s] ?_
  intro i
  fin_cases i <;> assumption

private theorem congr_def {ops : Connectives} {ι : Type} {r s : (ι → Bit.{w}) → Prop}
    (h : GateDefinable.{u, v, w} ops ι r) (hs : ∀ x, r x ↔ s x) : GateDefinable.{u, v, w} ops ι s :=
  (funext fun x => propext (hs x)) ▸ h

private def liftName {ι : Type} : ι ⊕ Bit.{w} → Option (Option ι) ⊕ Bit.{w} :=
  Sum.map (some ∘ some) id

private theorem eval_liftName {ι : Type} (x : ι → Bit.{w}) (a b : Bit.{w}) (v : ι ⊕ Bit.{w}) :
    Sum.elim (fun i : Option (Option ι) => i.elim b (fun j => j.elim a x)) id (liftName v) =
    Sum.elim x id v := by
  cases v <;> rfl

private theorem graph_def {ι : Type} (n : ℕ) (fn : (Fin n → Bit.{w}) → Bit.{w})
    (inputs : Fin n → ι ⊕ Bit.{w}) (out : ι ⊕ Bit.{w}) :
    GateDefinable.{u, v, w} meetClone.ops ι (fun x => Sum.elim x id out = fn (fun i => Sum.elim x id (inputs i))) := by
  induction n generalizing ι with
  | zero =>
    refine congr_def (equal_def out (.inr (fn Fin.elim0))) ?_
    intro x
    have he : (fun i => Sum.elim x id (inputs i)) = Fin.elim0 := Subsingleton.elim _ _
    rw [he]
    rfl
  | succ n ih =>
    let tailNames : Fin n → Option (Option ι) ⊕ Bit.{w} := fun i => liftName (inputs i.succ)
    have ht := ih (fun p => fn (Fin.cons (bit true) p)) tailNames (Sum.inl (some none))
    have hf := ih (fun p => fn (Fin.cons (bit false) p)) tailNames (Sum.inl none)
    have hm := mux_def (ops := meetClone.ops)
      (liftName (inputs 0)) (Sum.inl (some none)) (Sum.inl none) (liftName out)
    refine congr_def (Definable.ex (Definable.ex (and_def ht (and_def hf hm)))) ?_
    intro x
    let tailValues : Fin n → Bit.{w} := fun i => Sum.elim x id (inputs i.succ)
    change (∃ a b : Bit.{w},
      a = fn (Fin.cons (bit true) (fun i => Sum.elim (fun j : Option (Option ι) =>
        j.elim b (fun k => k.elim a x)) id (tailNames i))) ∧
      b = fn (Fin.cons (bit false) (fun i => Sum.elim (fun j : Option (Option ι) =>
        j.elim b (fun k => k.elim a x)) id (tailNames i))) ∧
      Sum.elim (fun j : Option (Option ι) => j.elim b (fun k => k.elim a x)) id (liftName out) =
        mux (Sum.elim (fun j : Option (Option ι) => j.elim b (fun k => k.elim a x)) id
          (liftName (inputs 0))) a b) ↔ _
    simp only [tailNames, eval_liftName]
    suffices h : mux (Sum.elim x id (inputs 0)) (fn (Fin.cons (bit true) tailValues))
        (fn (Fin.cons (bit false) tailValues)) = fn (fun i => Sum.elim x id (inputs i)) by
      rw [← h]
      constructor
      · rintro ⟨_, _, rfl, rfl, h'⟩
        exact h'
      · exact fun h' => ⟨_, _, rfl, rfl, h'⟩
    have hcons := Fin.cons_self_tail (fun i => Sum.elim x id (inputs i))
    change Fin.cons (α := fun _ => Bit.{w}) (Sum.elim x id (inputs 0)) tailValues = _ at hcons
    rw [← hcons]
    obtain ⟨b⟩ := Sum.elim x id (inputs 0)
    cases b <;> rfl

private theorem every_meet (n : ℕ) (r : (Fin n → Bit.{w}) → Prop) :
    GateDefinable.{u, v, w} meetClone.ops (Fin n) r := by
  classical
  refine congr_def (graph_def n (fun x => bit (decide (r x))) Sum.inl (.inr (bit true))) ?_
  intro x
  change (bit true = bit (decide (r x))) ↔ r x
  simp

private theorem term_is_var {ι : Type} (t : gateLanguage.{u, v}.Term (ι ⊕ Bit.{w})) :
    ∃ v : ι ⊕ Bit.{w}, t = named.{u, v, w} v := by
  cases t with
  | var v => exact ⟨v, rfl⟩
  | func f _ => exact nomatch f

/-- Negating the gate atoms and exchanging quantifiers dualizes an entire formula. -/
private theorem neg_meet {ι : Type} {r : (ι → Bit.{w}) → Prop} (h : GateDefinable.{u, v, w} meetClone.ops ι r) :
    GateDefinable.{u, v, w} joinClone.ops ι (fun x => ¬ r x) := by
  classical
  induction h with
  | equal s t =>
    obtain ⟨a, rfl⟩ := term_is_var s
    obtain ⟨b, rfl⟩ := term_is_var t
    refine congr_def (notMux_def (.inr (bit true)) b b a) ?_
    intro x
    rfl
  | rel g ts =>
    cases g with
    | mux =>
      exact Definable.rel Gate.notMux ts
    | notMux =>
      refine congr_def (Definable.rel Gate.mux ts) ?_
      intro x
      change _ = _ ↔ ¬ (_ ≠ _)
      exact not_not.symm
  | connective c hc rs _ ih =>
    have hm : dual c ∈ joinClone.ops _ := by
      change dual (dual c) ∈ meetClone.ops _
      have hdd : dual (dual c) = c := by
        funext p
        simp [dual]
      rwa [hdd]
    refine congr_def (Definable.connective (dual c) hm (fun i x => ¬ rs i x) ih) ?_
    intro x
    simp [dual]
  | ex _ ih => exact congr_def (Definable.all ih) (fun _ => not_exists.symm)
  | all _ ih => exact congr_def (Definable.ex ih) (fun _ => Classical.not_forall.symm)

private def MayDependOn {ι : Type} (r : (ι → Bit.{w}) → Prop) (s : Finset ι) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (r x ↔ r y)

private def varSupport {ι : Type} (v : ι ⊕ Bit.{w}) : Finset ι :=
  v.elim (fun i => {i}) (fun _ => ∅)

private theorem varSupport_card {ι : Type} (v : ι ⊕ Bit.{w}) : (varSupport v).card ≤ 1 := by
  cases v <;> simp [varSupport]

private theorem var_agree {ι : Type} {v : ι ⊕ Bit.{w}} {x y : ι → Bit.{w}}
    (h : ∀ i ∈ varSupport v, x i = y i) : Sum.elim x id v = Sum.elim y id v := by
  cases v with
  | inl i => exact h i (by simp [varSupport])
  | inr _ => rfl

private theorem atom_support {ι : Type} {n : ℕ} (ts : Fin n → gateLanguage.{u, v}.Term (ι ⊕ Bit.{w}))
    (P : (Fin n → Bit.{w}) → Prop) :
    ∃ s : Finset ι, s.card ≤ n ∧
      MayDependOn (fun x => P (fun i => (ts i).realize (Sum.elim x id))) s := by
  classical
  choose v hv using fun i => term_is_var (ts i)
  let s : Finset ι := Finset.univ.biUnion fun i => varSupport (v i)
  refine ⟨s, ?_, ?_⟩
  · calc
      s.card ≤ ∑ i : Fin n, (varSupport (v i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => varSupport_card (v i)
      _ = n := by simp
  · intro x y hxy
    have hval : (fun i => (ts i).realize (Sum.elim x id)) =
        (fun i => (ts i).realize (Sum.elim y id)) := by
      funext i
      rw [hv i]
      exact var_agree (fun j hj => hxy j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩))
    exact iff_of_eq (congrArg P hval)

private theorem pass_binder {ι : Type} {r : (Option ι → Bit.{w}) → Prop} {s : Finset (Option ι)}
    (h : MayDependOn r s) :
    ∃ t : Finset ι, t.card ≤ s.card ∧ ∀ x y, (∀ i ∈ t, x i = y i) →
      ∀ a : Bit.{w}, (r (fun i => i.elim a x) ↔ r (fun i => i.elim a y)) := by
  classical
  have hi : Function.Injective (@some ι) := fun _ _ e => Option.some.inj e
  let t := s.preimage some hi.injOn
  refine ⟨t, ?_, ?_⟩
  · rw [Finset.card_preimage]
    exact Finset.card_filter_le _ _
  · intro x y hxy a
    apply h
    intro i hi
    cases i with
    | none => rfl
    | some j => exact hxy j (Finset.mem_preimage.mpr hi)

private theorem support_common {ι : Type} {r : (ι → Bit.{w}) → Prop}
    (h : GateDefinable.{u, v, w} (common gateLanguage.{u, v} Bit.{w}) ι r) : ∃ s : Finset ι, s.card ≤ 4 ∧ MayDependOn r s := by
  have hm : IsStrong gateLanguage.{u, v} Bit.{w} meetClone.ops := fun n r _ => every_meet n r
  have hj : IsStrong gateLanguage.{u, v} Bit.{w} joinClone.ops := by
    intro n r _
    exact congr_def (neg_meet (every_meet n (fun x => ¬ r x))) (fun _ => not_not)
  induction h with
  | equal t₀ t₁ =>
    obtain ⟨s, hs, h⟩ := atom_support ![t₀, t₁] (fun x => x 0 = x 1)
    exact ⟨s, hs.trans (by decide), h⟩
  | rel g ts =>
    cases g with
    | mux => exact atom_support ts (FirstOrder.Language.Structure.RelMap (L := gateLanguage.{u, v}) Gate.mux)
    | notMux => exact atom_support ts (FirstOrder.Language.Structure.RelMap (L := gateLanguage.{u, v}) Gate.notMux)
  | connective f hf rs _ ih =>
    rcases projection_or_constant (hf meetClone hm) (hf joinClone hj) with h | h | ⟨i, h⟩
    · subst f
      exact ⟨∅, by simp, fun _ _ _ => Iff.rfl⟩
    · subst f
      exact ⟨∅, by simp, fun _ _ _ => Iff.rfl⟩
    · subst f
      exact ih i
  | ex _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, ht'⟩ := pass_binder h
    exact ⟨t, ht.trans hs, fun x y hxy => exists_congr (ht' x y hxy)⟩
  | all _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, ht'⟩ := pass_binder h
    exact ⟨t, ht.trans hs, fun x y hxy => forall_congr' (ht' x y hxy)⟩

private theorem counterexample :
    ¬ (∀ (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M],
      IsStrong L M (common L M)) := by
  intro h
  let r : (Fin 5 → Bit.{w}) → Prop := fun x => ∀ i, x i = bit true
  have hdef : GateDefinable.{u, v, w} (fun _ => Set.univ) (Fin 5) r := by
    refine congr_def (Definable.connective (fun p : Fin 5 → Prop => ∀ i, p i) (Set.mem_univ _)
      (fun i x => x i = bit true) (fun i => equal_def (.inl i) (.inr (bit true)))) (fun _ => Iff.rfl)
  have hstrong := h gateLanguage.{u, v} Bit.{w}
  obtain ⟨s, hs, hdep⟩ := support_common (hstrong 5 r hdef)
  have hsmall : s.card < (Finset.univ : Finset (Fin 5)).card := by
    simpa using Nat.lt_succ_of_le hs
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  let x : Fin 5 → Bit.{w} := fun _ => bit true
  let y : Fin 5 → Bit.{w} := fun j => if j = i then bit false else bit true
  have hxy : ∀ j ∈ s, x j = y j := by
    intro j hj
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    simp [x, y, hn]
  have hy : r y := (hdep x y hxy).mp (fun _ => rfl)
  simpa [y] using congrArg ULift.down (hy i)

end OMA.S_mo_474695

open OMA.S_mo_474695 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474695.main) :=
  counterexample
