import OMAStatements.S_mo_47120

/-!
Disproof of the characterization conjecture in MathOverflow 47120:
While every strict Horn sentence is preserved by direct products (including the empty product),
the converse fails: we exhibit a sentence `φ₀` in the language `{0, ⊓}` that is preserved by all
direct products (including the empty product) but fails in the Fréchet reduced product
`∏_{n : ℕ} Bool / atTop`, whereas every strict Horn sentence is preserved by all reduced products.
-/

namespace OMA.P_mo_47120

open FirstOrder FirstOrder.Language Filter OMA.S_mo_47120

section ReducedProduct

/-- Prestructure on `F.productSetoid M` for an arbitrary filter `F`. -/
private instance reducedSetoidPrestructure {L : FirstOrder.Language.{0, 0}} {α : Type*}
    (M : α → Type*) [∀ a, L.Structure (M a)] (F : Filter α) :
    L.Prestructure (F.productSetoid M) where
  toStructure :=
    { funMap := fun {_} f x a => Structure.funMap f fun i => x i a
      RelMap := fun {_} r x => ∀ᶠ a : α in F, Structure.RelMap r fun i => x i a }
  fun_equiv := fun {n} f x y xy => by
    refine mem_of_superset (iInter_mem.2 xy) fun a ha => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at ha
    simp only [Set.mem_ofPred_eq, ha]
  rel_equiv := fun {n} r x y xy => by
    rw [← iff_eq_eq]
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · refine mem_of_superset (inter_mem hx (iInter_mem.2 xy)) ?_
      rintro a ⟨ha1, ha2⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at *
      rw [← funext ha2]
      exact ha1
    · refine mem_of_superset (inter_mem hy (iInter_mem.2 xy)) ?_
      rintro a ⟨ha1, ha2⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at *
      rw [funext ha2]
      exact ha1

private instance reducedProductStructure {L : FirstOrder.Language.{0, 0}} {α : Type*}
    (M : α → Type*) [∀ a, L.Structure (M a)] (F : Filter α) :
    L.Structure (F.Product M) :=
  inferInstanceAs <| L.Structure (Quotient _)

private lemma funMap_reducedProduct_mk {L : FirstOrder.Language.{0, 0}} {α : Type*}
    (M : α → Type*) [∀ a, L.Structure (M a)] (F : Filter α)
    {n : ℕ} (f : L.Functions n) (x : Fin n → ∀ a, M a) :
    (Structure.funMap (M := F.Product M) f fun i => (⟦x i⟧ : F.Product M)) =
      (⟦fun a => Structure.funMap f fun i => x i a⟧ : F.Product M) :=
  funMap_quotient_mk' (F.productSetoid M) f x

private lemma term_realize_cast {L : FirstOrder.Language.{0, 0}} {α β : Type*}
    (M : α → Type*) [∀ a, L.Structure (M a)] (F : Filter α)
    (x : β → ∀ a, M a) (t : L.Term β) :
    (t.realize fun i => (⟦x i⟧ : F.Product M)) =
      (⟦fun a => t.realize fun i => x i a⟧ : F.Product M) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [Term.realize]
    conv_lhs =>
      arg 2
      ext i
      rw [ih i]
    exact funMap_quotient_mk' (F.productSetoid M) f (fun i a => (ts i).realize fun j => x j a)

private lemma isAtomic_realize_iff {L : FirstOrder.Language.{0, 0}} {α : Type*} {β : Type}
    (M : α → Type*) [∀ a, L.Structure (M a)] (F : Filter α)
    {n : ℕ} {φ : L.BoundedFormula β n} (hφ : IsAtomic φ)
    (x : β → ∀ a, M a) (v : Fin n → ∀ a, M a) :
    φ.Realize (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦v i⟧ : F.Product M)) ↔
      ∀ᶠ a : α in F, φ.Realize (fun i => x i a) (fun i => v i a) := by
  cases hφ with
  | equal t₁ t₂ =>
    have hsum : (Sum.elim (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦v i⟧ : F.Product M))) =
        fun i => (⟦Sum.elim x v i⟧ : F.Product M) := by
      ext i; cases i <;> rfl
    have hsum_a : ∀ a : α, (Sum.elim (fun i => x i a) (fun i => v i a)) =
        fun i => Sum.elim x v i a := by
      intro a; ext i; cases i <;> rfl
    simp only [BoundedFormula.Realize, hsum, hsum_a]
    rw [term_realize_cast M F (Sum.elim x v) t₁, term_realize_cast M F (Sum.elim x v) t₂]
    exact Quotient.eq''
  | rel R ts =>
    have hsum : (Sum.elim (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦v i⟧ : F.Product M))) =
        fun i => (⟦Sum.elim x v i⟧ : F.Product M) := by
      ext i; cases i <;> rfl
    have hsum_a : ∀ a : α, (Sum.elim (fun i => x i a) (fun i => v i a)) =
        fun i => Sum.elim x v i a := by
      intro a; ext i; cases i <;> rfl
    simp only [BoundedFormula.Realize, hsum, hsum_a]
    conv_lhs =>
      arg 2
      ext i
      rw [term_realize_cast M F (Sum.elim x v) (ts i)]
    exact relMap_quotient_mk' (F.productSetoid M) R _

private lemma isConjAtomic_realize_iff {L : FirstOrder.Language.{0, 0}} {α : Type*} {β : Type}
    (M : α → Type*) [∀ a, L.Structure (M a)] (F : Filter α)
    {n : ℕ} {φ : L.BoundedFormula β n} (hφ : IsConjAtomic φ)
    (x : β → ∀ a, M a) (v : Fin n → ∀ a, M a) :
    φ.Realize (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦v i⟧ : F.Product M)) ↔
      ∀ᶠ a : α in F, φ.Realize (fun i => x i a) (fun i => v i a) := by
  induction hφ with
  | top => simp
  | atom ha => exact isAtomic_realize_iff M F ha x v
  | inf _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_inf, ih₁, ih₂, eventually_and]

private lemma isStrictBasicHorn_realize_of_eventually {L : FirstOrder.Language.{0, 0}}
    {α : Type*} {β : Type} (M : α → Type*) [∀ a, L.Structure (M a)] (F : Filter α)
    {n : ℕ} {φ : L.BoundedFormula β n} (hφ : IsStrictBasicHorn φ)
    (x : β → ∀ a, M a) (v : Fin n → ∀ a, M a)
    (hev : ∀ᶠ a : α in F, φ.Realize (fun i => x i a) (fun i => v i a)) :
    φ.Realize (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦v i⟧ : F.Product M)) := by
  induction hφ with
  | top => simp
  | atom ha => exact (isAtomic_realize_iff M F ha x v).mpr hev
  | imp_conj hC hB =>
    rw [BoundedFormula.realize_imp]
    intro hC_prod
    have hC_ev := (isConjAtomic_realize_iff M F hC x v).mp hC_prod
    refine (isAtomic_realize_iff M F hB x v).mpr ?_
    filter_upwards [hev, hC_ev] with a ha hCa
    exact (BoundedFormula.realize_imp.mp ha) hCa
  | imp_atom hA _ ih =>
    rw [BoundedFormula.realize_imp]
    intro hA_prod
    have hA_ev := (isAtomic_realize_iff M F hA x v).mp hA_prod
    refine ih ?_
    filter_upwards [hev, hA_ev] with a ha hAa
    exact (BoundedFormula.realize_imp.mp ha) hAa

private lemma isStrictHorn_realize_of_eventually {L : FirstOrder.Language.{0, 0}}
    {α : Type*} {β : Type} (M : α → Type*) [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    (F : Filter α)
    {n : ℕ} {φ : L.BoundedFormula β n} (hφ : IsStrictHorn φ) :
    ∀ (x : β → ∀ a, M a) (v : Fin n → ∀ a, M a),
      (∀ᶠ a : α in F, φ.Realize (fun i => x i a) (fun i => v i a)) →
      φ.Realize (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦v i⟧ : F.Product M)) := by
  induction hφ with
  | basic hb => exact fun x v hev => isStrictBasicHorn_realize_of_eventually M F hb x v hev
  | inf _ _ ih₁ ih₂ =>
    intro x v hev
    rw [BoundedFormula.realize_inf]
    exact ⟨ih₁ x v (hev.mono fun a ha => (BoundedFormula.realize_inf.mp ha).1),
      ih₂ x v (hev.mono fun a ha => (BoundedFormula.realize_inf.mp ha).2)⟩
  | @all k ψ _ ih =>
    intro x v hev
    rw [BoundedFormula.realize_all]
    intro m_q
    obtain ⟨m, hm_eq⟩ := Quotient.exists_rep m_q
    have hm : m_q = (⟦m⟧ : F.Product M) := hm_eq.symm
    rw [hm]
    let vm : Fin (k + 1) → ∀ a, M a := Fin.snoc v m
    have hsnoc_q : Fin.snoc (fun i : Fin k => (⟦v i⟧ : F.Product M)) (⟦m⟧ : F.Product M) =
        fun i => (⟦vm i⟧ : F.Product M) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [vm, Fin.snoc]
      · intro j; simp [vm, Fin.snoc]
    have hsnoc_a : ∀ a : α, (fun i : Fin (k + 1) => vm i a) =
        Fin.snoc (fun i => v i a) (m a) := by
      intro a; ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [vm, Fin.snoc]
      · intro j; simp [vm, Fin.snoc]
    have hψ_vm : ψ.Realize (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦vm i⟧ : F.Product M)) := by
      refine ih x vm ?_
      refine hev.mono fun a ha => ?_
      rw [hsnoc_a]
      exact (BoundedFormula.realize_all.mp ha) (m a)
    convert hψ_vm using 2
  | @ex k ψ _ ih =>
    intro x v hev
    rw [BoundedFormula.realize_ex]
    let m : ∀ a : α, M a := fun a =>
      Classical.epsilon fun y : M a => ψ.Realize (fun i => x i a) (Fin.snoc (fun i => v i a) y)
    refine ⟨(⟦m⟧ : F.Product M), ?_⟩
    let vm : Fin (k + 1) → ∀ a, M a := Fin.snoc v m
    have hsnoc_q : Fin.snoc (fun i : Fin k => (⟦v i⟧ : F.Product M)) (⟦m⟧ : F.Product M) =
        fun i => (⟦vm i⟧ : F.Product M) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [vm, Fin.snoc]
      · intro j; simp [vm, Fin.snoc]
    have hsnoc_a : ∀ a : α, (fun i : Fin (k + 1) => vm i a) =
        Fin.snoc (fun i => v i a) (m a) := by
      intro a; ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [vm, Fin.snoc]
      · intro j; simp [vm, Fin.snoc]
    have hψ_vm : ψ.Realize (fun i => (⟦x i⟧ : F.Product M)) (fun i => (⟦vm i⟧ : F.Product M)) := by
      refine ih x vm ?_
      refine hev.mono fun a ha => ?_
      rw [hsnoc_a]
      exact Classical.epsilon_spec (BoundedFormula.realize_ex.mp ha)
    convert hψ_vm using 2

private theorem isStrictHorn_sentence_reducedProduct {L : FirstOrder.Language.{0, 0}} {α : Type*}
    (M : α → Type*) [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)] (F : Filter α)
    {φ : L.Sentence} (hφ : IsStrictHorn φ) (hev : ∀ᶠ a : α in F, M a ⊨ φ) :
    (F.Product M) ⊨ φ := by
  have hx : (default : Empty → F.Product M) = fun i => (⟦(default : Empty → ∀ a, M a) i⟧) := by
    ext i; exact i.elim
  have hv : (default : Fin 0 → F.Product M) = fun i => (⟦(default : Fin 0 → ∀ a, M a) i⟧) := by
    ext i; exact Fin.elim0 i
  change BoundedFormula.Realize φ (default : Empty → F.Product M) (default : Fin 0 → F.Product M)
  rw [hx, hv]
  refine isStrictHorn_realize_of_eventually M F hφ _ _ ?_
  refine hev.mono fun a ha => ?_
  have hxa : (fun i : Empty => (default : Empty → ∀ a, M a) i a) = default := by
    ext i; exact i.elim
  have hva : (fun i : Fin 0 => (default : Fin 0 → ∀ a, M a) i a) = default := by
    ext i; exact Fin.elim0 i
  change BoundedFormula.Realize φ _ _
  rw [hxa, hva]
  exact ha

end ReducedProduct

section Counterexample

/-- Language with one constant `0` and one binary operation `⊓`. -/
abbrev L0 : FirstOrder.Language.{0, 0} :=
  ⟨fun n => Nat.casesOn n Unit
      (fun k => Nat.casesOn k Empty (fun m => Nat.casesOn m Unit (fun _ => Empty))),
   fun _ => Empty⟩

private def zeroSym : L0.Functions 0 := ()
private def mulSym : L0.Functions 2 := ()

private def zTerm {α : Type*} : L0.Term α := Term.func zeroSym Fin.elim0

private def mTerm {α : Type*} (t₁ t₂ : L0.Term α) : L0.Term α :=
  Term.func mulSym ![t₁, t₂]

private def var0 {n : ℕ} [NeZero n] : L0.Term (Empty ⊕ Fin n) := Term.var (Sum.inr 0)
private def var1 : L0.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)

private def axIdem : L0.Sentence := ∀' BoundedFormula.equal (mTerm var0 var0) var0
private def axComm : L0.Sentence := ∀' ∀' BoundedFormula.equal (mTerm var0 var1) (mTerm var1 var0)
private def axZero : L0.Sentence := ∀' BoundedFormula.equal (mTerm zTerm var0) zTerm
private def axH : L0.Sentence := axIdem ⊓ axComm ⊓ axZero

private def sTrivial : L0.Sentence := ∀' BoundedFormula.equal var0 zTerm

private def sHasAtom : L0.Sentence :=
  ∃' ((∼ (BoundedFormula.equal var0 zTerm)) ⊓
    ∀' (BoundedFormula.equal (mTerm var0 var1) zTerm ⊔
      BoundedFormula.equal (mTerm var0 var1) var0))

private def phi0 : L0.Sentence := axH.imp (sTrivial ⊔ sHasAtom)

private lemma realize_zTerm {M : Type*} [L0.Structure M] {α : Type*} (v : α → M) :
    zTerm.realize v = Structure.funMap zeroSym Fin.elim0 := by
  simp only [zTerm, Term.realize]
  congr 1; ext i; exact Fin.elim0 i

private lemma realize_mTerm {M : Type*} [L0.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : L0.Term α) :
    (mTerm t₁ t₂).realize v = Structure.funMap mulSym ![t₁.realize v, t₂.realize v] := by
  simp only [mTerm, Term.realize]
  congr 1; ext i
  fin_cases i <;> rfl

private lemma realize_axIdem_iff {M : Type*} [L0.Structure M] :
    M ⊨ axIdem ↔ ∀ x : M, Structure.funMap mulSym ![x, x] = x := by
  simp [axIdem, Sentence.Realize, Formula.Realize, BoundedFormula.Realize, var0,
    realize_mTerm, Fin.snoc]

private lemma realize_axComm_iff {M : Type*} [L0.Structure M] :
    M ⊨ axComm ↔ ∀ x y : M, Structure.funMap mulSym ![x, y] = Structure.funMap mulSym ![y, x] := by
  simp [axComm, Sentence.Realize, Formula.Realize, BoundedFormula.Realize, var0, var1,
    realize_mTerm, Fin.snoc]

private lemma realize_axZero_iff {M : Type*} [L0.Structure M] :
    M ⊨ axZero ↔ ∀ x : M,
      Structure.funMap mulSym ![Structure.funMap zeroSym Fin.elim0, x] =
        Structure.funMap zeroSym Fin.elim0 := by
  simp [axZero, Sentence.Realize, Formula.Realize, BoundedFormula.Realize, var0,
    realize_mTerm, realize_zTerm, Fin.snoc]

private lemma realize_axH_iff {M : Type*} [L0.Structure M] :
    M ⊨ axH ↔
      (∀ x : M, Structure.funMap mulSym ![x, x] = x) ∧
      (∀ x y : M, Structure.funMap mulSym ![x, y] = Structure.funMap mulSym ![y, x]) ∧
      (∀ x : M, Structure.funMap mulSym ![Structure.funMap zeroSym Fin.elim0, x] =
        Structure.funMap zeroSym Fin.elim0) := by
  simp only [axH, Sentence.realize_inf, realize_axIdem_iff, realize_axComm_iff, realize_axZero_iff]
  tauto

private lemma realize_sTrivial_iff {M : Type*} [L0.Structure M] :
    M ⊨ sTrivial ↔ ∀ x : M, x = Structure.funMap zeroSym Fin.elim0 := by
  simp [sTrivial, Sentence.Realize, Formula.Realize, BoundedFormula.Realize, var0,
    realize_zTerm, Fin.snoc]

private lemma realize_sHasAtom_iff {M : Type*} [L0.Structure M] :
    M ⊨ sHasAtom ↔
      ∃ a : M, a ≠ Structure.funMap zeroSym Fin.elim0 ∧
        ∀ y : M, Structure.funMap mulSym ![a, y] = Structure.funMap zeroSym Fin.elim0 ∨
          Structure.funMap mulSym ![a, y] = a := by
  simp [sHasAtom, Sentence.Realize, Formula.Realize, BoundedFormula.Realize,
    realize_mTerm, realize_zTerm, var0, var1, Fin.snoc]

private lemma realize_phi0_iff {M : Type*} [L0.Structure M] :
    M ⊨ phi0 ↔
      ((∀ x : M, Structure.funMap mulSym ![x, x] = x) ∧
        (∀ x y : M, Structure.funMap mulSym ![x, y] = Structure.funMap mulSym ![y, x]) ∧
        (∀ x : M, Structure.funMap mulSym ![Structure.funMap zeroSym Fin.elim0, x] =
          Structure.funMap zeroSym Fin.elim0)) →
      ((∀ x : M, x = Structure.funMap zeroSym Fin.elim0) ∨
        ∃ a : M, a ≠ Structure.funMap zeroSym Fin.elim0 ∧
          ∀ y : M, Structure.funMap mulSym ![a, y] = Structure.funMap zeroSym Fin.elim0 ∨
            Structure.funMap mulSym ![a, y] = a) := by
  simp [phi0, Sentence.realize_imp, Sentence.realize_sup, realize_axH_iff,
    realize_sTrivial_iff, realize_sHasAtom_iff]

private lemma piStructure_zero {I : Type} {M : I → Type} [∀ i, L0.Structure (M i)] (i : I) :
    (Structure.funMap (M := ∀ j, M j) zeroSym Fin.elim0) i =
      Structure.funMap zeroSym Fin.elim0 :=
  congrArg (Structure.funMap zeroSym) (funext fun j => Fin.elim0 j)

private lemma piStructure_mul {I : Type} {M : I → Type} [∀ i, L0.Structure (M i)]
    (x y : ∀ j, M j) (i : I) :
    (Structure.funMap (M := ∀ j, M j) mulSym ![x, y]) i =
      Structure.funMap mulSym ![x i, y i] := by
  change Structure.funMap mulSym (fun j => (![x, y] j) i) = _
  congr 1; ext j; fin_cases j <;> rfl

private theorem phi0_preserved : PreservedByDirectProducts phi0 := by
  classical
  intro I M _ _ hM
  rw [realize_phi0_iff]
  intro hH
  rcases isEmpty_or_nonempty I with hEmpty | ⟨i₀⟩
  · left
    intro x
    ext i
    exact hEmpty.elim i
  · have hH_i : ∀ i : I, M i ⊨ axH := by
      intro i
      rw [realize_axH_iff]
      refine ⟨fun x => ?_, fun x y => ?_, fun x => ?_⟩
      · let px : ∀ j, M j := fun j => if h : j = i then h ▸ x else Classical.arbitrary (M j)
        have hx := congrFun (hH.1 px) i
        rw [piStructure_mul] at hx
        simpa [px] using hx
      · let px : ∀ j, M j := fun j => if h : j = i then h ▸ x else Classical.arbitrary (M j)
        let py : ∀ j, M j := fun j => if h : j = i then h ▸ y else Classical.arbitrary (M j)
        have hxy := congrFun (hH.2.1 px py) i
        rw [piStructure_mul, piStructure_mul] at hxy
        simpa [px, py] using hxy
      · let px : ∀ j, M j := fun j => if h : j = i then h ▸ x else Classical.arbitrary (M j)
        have hx := congrFun (hH.2.2 px) i
        rw [piStructure_mul, piStructure_zero] at hx
        simpa [px] using hx
    have hconc : ∀ i : I, (M i ⊨ sTrivial) ∨ (M i ⊨ sHasAtom) := by
      intro i
      have hi := hM i
      rw [phi0, Sentence.realize_imp, Sentence.realize_sup] at hi
      exact hi (hH_i i)
    by_cases hAllTriv : ∀ i : I, M i ⊨ sTrivial
    · left
      intro x
      ext i
      have hi := (realize_sTrivial_iff.mp (hAllTriv i)) (x i)
      rw [piStructure_zero]
      exact hi
    · right
      push Not at hAllTriv
      obtain ⟨j₀, hj₀_ntriv⟩ := hAllTriv
      have hj₀_atom : M j₀ ⊨ sHasAtom := (hconc j₀).resolve_left hj₀_ntriv
      obtain ⟨a₀, ha₀_ne, ha₀_atom⟩ := realize_sHasAtom_iff.mp hj₀_atom
      let a : ∀ i, M i := fun i =>
        if h : i = j₀ then h ▸ a₀ else Structure.funMap zeroSym Fin.elim0
      refine ⟨a, ?_, ?_⟩
      · intro heq
        have hj := congrFun heq j₀
        rw [piStructure_zero] at hj
        apply ha₀_ne
        simpa [a] using hj
      · intro y
        rcases ha₀_atom (y j₀) with hzero | hself
        · left
          ext i
          rw [piStructure_mul, piStructure_zero]
          by_cases hi : i = j₀
          · subst hi
            simpa [a] using hzero
          · have hzi := (realize_axH_iff.mp (hH_i i)).2.2 (y i)
            simpa [a, hi] using hzi
        · right
          ext i
          rw [piStructure_mul]
          by_cases hi : i = j₀
          · subst hi
            simpa [a] using hself
          · have hzi := (realize_axH_iff.mp (hH_i i)).2.2 (y i)
            simpa [a, hi] using hzi

private instance boolL0Structure : L0.Structure Bool where
  funMap {n} f x :=
    match n with
    | 0 => false
    | 2 => x 0 && x 1
    | 1 => Empty.elim f
    | _ + 3 => Empty.elim f
  RelMap {_} r _ := Empty.elim r

private lemma bool_models_phi0 : Bool ⊨ phi0 := by
  rw [realize_phi0_iff]
  intro _
  right
  refine ⟨true, by decide, fun y => ?_⟩
  cases y
  · left; rfl
  · right; rfl

private abbrev FrechetBool := (Filter.atTop : Filter ℕ).Product (fun _ => Bool)

private def mkF (x : ℕ → Bool) : FrechetBool := ⟦x⟧

private lemma frechet_exists_rep (q : FrechetBool) : ∃ x : ℕ → Bool, q = mkF x :=
  let ⟨x, hx⟩ := Quotient.exists_rep q
  ⟨x, hx.symm⟩

private lemma frechet_zeroSym :
    (Structure.funMap (M := FrechetBool) zeroSym Fin.elim0) = mkF (fun _ => false) := by
  refine Eq.trans ?_ (funMap_reducedProduct_mk (fun _ => Bool) Filter.atTop zeroSym Fin.elim0)
  congr 1; ext i; exact Fin.elim0 i

private lemma frechet_mulSym (x y : ℕ → Bool) :
    (Structure.funMap (M := FrechetBool) mulSym ![mkF x, mkF y]) = mkF (fun n => x n && y n) := by
  refine Eq.trans ?_ (funMap_reducedProduct_mk (fun _ => Bool) Filter.atTop mulSym ![x, y])
  congr 1; ext i; fin_cases i <;> rfl

private lemma frechet_mk_eq {x y : ℕ → Bool} :
    mkF x = mkF y ↔ ∀ᶠ n : ℕ in Filter.atTop, x n = y n :=
  Quotient.eq''

private lemma not_frechet_models_phi0 : ¬ FrechetBool ⊨ phi0 := by
  rw [realize_phi0_iff, Classical.not_imp, not_or]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x_q
    obtain ⟨x, rfl⟩ := frechet_exists_rep x_q
    rw [frechet_mulSym, frechet_mk_eq]
    exact Eventually.of_forall fun n => Bool.and_self (x n)
  · intro x_q y_q
    obtain ⟨x, rfl⟩ := frechet_exists_rep x_q
    obtain ⟨y, rfl⟩ := frechet_exists_rep y_q
    rw [frechet_mulSym, frechet_mulSym, frechet_mk_eq]
    exact Eventually.of_forall fun n => Bool.and_comm (x n) (y n)
  · intro x_q
    obtain ⟨x, rfl⟩ := frechet_exists_rep x_q
    rw [frechet_zeroSym, frechet_mulSym, frechet_mk_eq]
    exact Eventually.of_forall fun n => Bool.false_and (x n)
  · intro htriv
    have h1 := htriv (mkF fun _ => true)
    rw [frechet_zeroSym, frechet_mk_eq] at h1
    obtain ⟨n, hn⟩ := h1.exists
    exact Bool.noConfusion hn
  · rintro ⟨a_q, ha_ne, ha_atom⟩
    obtain ⟨a, rfl⟩ := frechet_exists_rep a_q
    have ha_freq : ∃ᶠ n : ℕ in Filter.atTop, a n = true := by
      rw [Filter.frequently_atTop]
      intro N
      by_contra hnone
      push Not at hnone
      apply ha_ne
      rw [frechet_zeroSym, frechet_mk_eq, Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      cases hval : a n
      · rfl
      · exact False.elim (hnone n hn hval)
    let cnt : ℕ → ℕ := fun n => ((Finset.range n).filter (fun k => a k = true)).card
    let y : ℕ → Bool := fun n => a n && decide (cnt n % 2 = 0)
    have hay : ∀ n : ℕ, (a n && y n) = y n := by
      intro n; cases h : a n <;> simp [y, h]
    have hy_prod : Structure.funMap mulSym ![mkF a, mkF y] = mkF y := by
      rw [frechet_mulSym, frechet_mk_eq]
      exact Eventually.of_forall hay
    have hsplit : ∀ N : ℕ, ∃ n₁ ≥ N, ∃ n₂ ≥ N, a n₁ = true ∧ a n₂ = true ∧
        cnt n₂ = cnt n₁ + 1 := by
      intro N
      rw [Filter.frequently_atTop] at ha_freq
      obtain ⟨n₁, hn₁N, ha₁⟩ := ha_freq N
      obtain ⟨m, hm, ham⟩ := ha_freq (n₁ + 1)
      let S := (Finset.Icc (n₁ + 1) m).filter (fun k => a k = true)
      have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ham⟩⟩
      let n₂ := S.min' hS_ne
      have hn₂_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
      have hn₂_gt : n₁ < n₂ := (Finset.mem_Icc.mp hn₂_mem.1).1
      have hn₂_le_m : n₂ ≤ m := (Finset.mem_Icc.mp hn₂_mem.1).2
      have h_none : ∀ k, n₁ < k → k < n₂ → a k ≠ true := by
        intro k hk1 hk2 hak
        have hk_mem : k ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk1, hk2.le.trans hn₂_le_m⟩, hak⟩
        exact (Finset.min'_le S k hk_mem).not_gt hk2
      have hfilt : (Finset.range n₂).filter (fun k => a k = true) =
          insert n₁ ((Finset.range n₁).filter (fun k => a k = true)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hkn₂, hak⟩
          rcases lt_trichotomy k n₁ with hlt | rfl | hgt
          · right; exact ⟨hlt, hak⟩
          · left; rfl
          · exact False.elim (h_none k hgt hkn₂ hak)
        · rintro (rfl | ⟨hkn₁, hak⟩)
          · exact ⟨hn₂_gt, ha₁⟩
          · exact ⟨hkn₁.trans hn₂_gt, hak⟩
      have hnotmem : n₁ ∉ (Finset.range n₁).filter (fun k => a k = true) := by
        simp [Finset.mem_filter, Finset.mem_range]
      refine ⟨n₁, hn₁N, n₂, hn₁N.trans hn₂_gt.le, ha₁, hn₂_mem.2, ?_⟩
      dsimp [cnt]
      rw [hfilt, Finset.card_insert_of_notMem hnotmem]
    rcases ha_atom (mkF y) with hzero | hself
    · rw [hy_prod, frechet_zeroSym, frechet_mk_eq, Filter.eventually_atTop] at hzero
      obtain ⟨N, hN⟩ := hzero
      obtain ⟨n₁, hn₁N, n₂, hn₂N, ha₁, ha₂, hcnt⟩ := hsplit N
      have hy₁ := hN n₁ hn₁N
      have hy₂ := hN n₂ hn₂N
      simp only [y, ha₁, ha₂, Bool.true_and, decide_eq_false_iff_not] at hy₁ hy₂
      omega
    · rw [hy_prod, frechet_mk_eq, Filter.eventually_atTop] at hself
      obtain ⟨N, hN⟩ := hself
      obtain ⟨n₁, hn₁N, n₂, hn₂N, ha₁, ha₂, hcnt⟩ := hsplit N
      have hy₁ := hN n₁ hn₁N
      have hy₂ := hN n₂ hn₂N
      simp only [y, ha₁, ha₂, Bool.true_and, decide_eq_true_eq] at hy₁ hy₂
      omega

end Counterexample

end OMA.P_mo_47120

open OMA.S_mo_47120 OMA.P_mo_47120 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47120.main) := by
  intro hmain
  obtain ⟨ψ, hψ_horn, hψ_equiv⟩ := (hmain L0 phi0).mp phi0_preserved
  have hbool : Bool ⊨ ψ := (hψ_equiv Bool).mp bool_models_phi0
  have hprod_ψ : ((Filter.atTop : Filter ℕ).Product (fun _ => Bool)) ⊨ ψ :=
    isStrictHorn_sentence_reducedProduct (fun _ => Bool) Filter.atTop hψ_horn
      (Filter.Eventually.of_forall fun _ => hbool)
  have hprod_phi : ((Filter.atTop : Filter ℕ).Product (fun _ => Bool)) ⊨ phi0 :=
    (hψ_equiv ((Filter.atTop : Filter ℕ).Product (fun _ => Bool))).mpr hprod_ψ
  exact not_frechet_models_phi0 hprod_phi
