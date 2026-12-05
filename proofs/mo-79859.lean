import OMAStatements.S_mo_79859

namespace OMA.P_mo_79859
open OMA.S_mo_79859 FirstOrder

universe u v w x

section core
variable {A : Type w} {T : Type x} (τ : A → A → T)

def King (y : A) : Prop := ∀ z, τ z z = τ y y → z = y

noncomputable def other (y : A) : A := by
  classical exact if h : ∃ z, τ z z = τ y y ∧ z ≠ y then h.choose else y

theorem other_tau (y : A) : τ (other τ y) (other τ y) = τ y y := by
  unfold other
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

theorem other_ne (y : A) (h : ¬King τ y) : other τ y ≠ y := by
  unfold King at h
  push_neg at h
  obtain ⟨z, hz, hne⟩ := h
  have hh : ∃ z, τ z z = τ y y ∧ z ≠ y := ⟨z, hz, hne⟩
  unfold other
  rw [dif_pos hh]
  exact hh.choose_spec.2

theorem other_king (y : A) (h : King τ y) : other τ y = y := h _ (other_tau τ y)

abbrev BT (Rep : Set (A × A)) := {k : A // King τ k} ⊕ (↥Rep × Fin 3)

variable {τ} {Rep : Set (A × A)}

def aB : BT τ Rep → A
  | .inl k => k.1
  | .inr q => q.1.1.2

def uB : BT τ Rep → A
  | .inl k => k.1
  | .inr q => q.1.1.1

def iB : BT τ Rep → Fin 3
  | .inl _ => 0
  | .inr q => q.2

noncomputable def g (b c : BT τ Rep) : A × A := by
  classical exact
    if (iB c = iB b + 1 ∧ τ (uB c) (uB c) = τ (aB b) (aB b) ∧ uB c ≠ aB c) then (uB c, aB c)
    else if (iB b = iB c + 1 ∧ τ (uB b) (uB b) = τ (aB c) (aB c) ∧ uB b ≠ aB b) then (aB b, uB b)
    else if (aB b ≠ aB c) then (aB b, aB c)
    else (aB b, other τ (aB b))

noncomputable def pB (f : BT τ Rep → ℕ) (b c : BT τ Rep) : A × A := by
  classical exact
    if b = c then (aB b, aB b) else if f b < f c then g b c else (g c b).swap

theorem aB_nk (hRep : ∀ q ∈ Rep, ¬King τ q.2) : ∀ b c : BT τ Rep, b ≠ c → aB b = aB c → ¬King τ (aB b) := by
  rintro (k | q) (k2 | q2) hne h hk
  · exact hne (congrArg Sum.inl (Subtype.ext h))
  · rw [h] at hk
    exact hRep _ q2.1.2 hk
  · exact hRep _ q.1.2 hk
  · exact hRep _ q.1.2 hk

theorem uB_king (hRep : ∀ q ∈ Rep, ¬King τ q.2) (b : BT τ Rep) (h : King τ (aB b)) : uB b = aB b := by
  rcases b with k | q
  · rfl
  · exact absurd h (hRep _ q.1.2)

theorem g1 (b c : BT τ Rep) : τ (g b c).1 (g b c).1 = τ (aB b) (aB b) ∧
    τ (g b c).2 (g b c).2 = τ (aB c) (aB c) := by
  unfold g
  split_ifs with h1 h2 h3
  · exact ⟨h1.2.1, rfl⟩
  · exact ⟨rfl, h2.2.1⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    show τ (other τ (aB b)) (other τ (aB b)) = _
    rw [other_tau τ, not_not.mp h3]

theorem g_ne (hRep : ∀ q ∈ Rep, ¬King τ q.2) (b c : BT τ Rep) (hne : b ≠ c) : (g b c).1 ≠ (g b c).2 := by
  unfold g
  split_ifs with h1 h2 h3
  · exact h1.2.2
  · exact fun h => h2.2.2 h.symm
  · exact h3
  · have := aB_nk hRep b c hne (not_not.mp h3)
    exact fun h => other_ne τ _ this h.symm

theorem g_k2 (hRep : ∀ q ∈ Rep, ¬King τ q.2) (b c : BT τ Rep) (hk : King τ (aB c)) : g b c = (aB b, aB c) := by
  have hu := uB_king hRep c hk
  unfold g
  split_ifs with h1 h2 h3
  · exact absurd hu h1.2.2
  · rw [hk _ h2.2.1]
  · rfl
  · have e := not_not.mp h3
    rw [e, other_king τ _ hk]

theorem g_k1 (hRep : ∀ q ∈ Rep, ¬King τ q.2) (b c : BT τ Rep) (hk : King τ (aB b)) : g b c = (aB b, aB c) := by
  have hu := uB_king hRep b hk
  unfold g
  split_ifs with h1 h2 h3
  · rw [hk _ h1.2.1]
  · exact absurd hu h2.2.2
  · rfl
  · have e := not_not.mp h3
    rw [other_king τ _ hk, e]

theorem p_self (f : BT τ Rep → ℕ) (b : BT τ Rep) : pB f b b = (aB b, aB b) := by
  unfold pB
  rw [if_pos rfl]

theorem p_cases (f : BT τ Rep → ℕ) {b c : BT τ Rep} (h : b ≠ c) :
    pB f b c = g b c ∨ pB f b c = (g c b).swap := by
  unfold pB
  rw [if_neg h]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem p_swap (f : BT τ Rep → ℕ) (hf : Function.Injective f) (b c : BT τ Rep) :
    pB f c b = (pB f b c).swap := by
  by_cases h : b = c
  · subst h
    rw [p_self]
    rfl
  · have hne2 : c ≠ b := fun e => h e.symm
    have hff : f b ≠ f c := fun e => h (hf e)
    unfold pB
    rw [if_neg h, if_neg hne2]
    rcases lt_or_gt_of_ne hff with l | l
    · rw [if_pos l, if_neg (not_lt.mpr l.le)]
    · rw [if_neg (not_lt.mpr l.le), if_pos l]
      rfl

theorem p_tau (f : BT τ Rep → ℕ) (b c : BT τ Rep) : τ (pB f b c).1 (pB f b c).1 = τ (aB b) (aB b) ∧
    τ (pB f b c).2 (pB f b c).2 = τ (aB c) (aB c) := by
  by_cases h : b = c
  · subst h
    rw [p_self]
    exact ⟨rfl, rfl⟩
  · rcases p_cases f h with e | e <;> rw [e]
    · exact g1 b c
    · exact ⟨(g1 c b).2, (g1 c b).1⟩

theorem p_ne (hRep : ∀ q ∈ Rep, ¬King τ q.2) (f : BT τ Rep → ℕ) (b c : BT τ Rep) (h : b ≠ c) : (pB f b c).1 ≠ (pB f b c).2 := by
  rcases p_cases f h with e | e <;> rw [e]
  · exact g_ne hRep b c h
  · exact fun h2 => g_ne hRep c b (Ne.symm h) h2.symm

theorem p_king (hRep : ∀ q ∈ Rep, ¬King τ q.2) (f : BT τ Rep → ℕ) (b c : BT τ Rep) (h : b ≠ c) (hk : King τ (aB b) ∨ King τ (aB c)) :
    pB f b c = (aB b, aB c) := by
  rcases p_cases f h with e | e <;> rw [e]
  · rcases hk with hk | hk
    · exact g_k1 hRep b c hk
    · exact g_k2 hRep b c hk
  · have : g c b = (aB c, aB b) := by
      rcases hk with hk | hk
      · exact g_k2 hRep c b hk
      · exact g_k1 hRep c b hk
    rw [this]
    rfl

theorem p_wit (hRep : ∀ q ∈ Rep, ¬King τ q.2) (f : BT τ Rep → ℕ) (h1 : ∀ x y x2 y2, τ x y = τ x2 y2 → τ x x = τ x2 x2)
    (h3 : ∀ x y x2 y2, τ x y = τ x2 y2 → (x = y ↔ x2 = y2))
    (hRep2 : ∀ x y, ¬King τ y → ∃ q ∈ Rep, τ q.1 q.2 = τ x y)
    (b : BT τ Rep) (e : A) : ∃ d, τ (pB f b d).1 (pB f b d).2 = τ (aB b) e := by
  by_cases he : e = aB b
  · exact ⟨b, by rw [p_self, he]⟩
  by_cases hk : King τ e
  · refine ⟨Sum.inl ⟨e, hk⟩, ?_⟩
    have hne : b ≠ Sum.inl ⟨e, hk⟩ := by
      rintro rfl
      exact he rfl
    rw [p_king hRep f _ _ hne (Or.inr hk)]
    rfl
  · rcases b with k | ⟨q0, i⟩
    · obtain ⟨q, hq, hτ⟩ := hRep2 k.1 e hk
      refine ⟨Sum.inr (⟨q, hq⟩, 0), ?_⟩
      rw [p_king hRep f (Sum.inl k) (Sum.inr (⟨q, hq⟩, 0)) (by simp)
        (Or.inl (show King τ (aB (Sum.inl k : BT τ Rep)) from k.2))]
      have hqk : q.1 = k.1 := k.2 _ (h1 _ _ _ _ hτ)
      rw [hqk] at hτ
      exact hτ
    · obtain ⟨q, hq, hτ⟩ := hRep2 q0.1.2 e hk
      have hne : (Sum.inr (q0, i) : BT τ Rep) ≠ Sum.inr (⟨q, hq⟩, i + 1) := by
        intro h
        have := congrArg iB h
        exact (by decide : ∀ i : Fin 3, i ≠ i + 1) i this
      have c1 : τ q.1 q.1 = τ q0.1.2 q0.1.2 := h1 _ _ _ _ hτ
      have c2 : q.1 ≠ q.2 := fun h => he ((h3 _ _ _ _ hτ).mp h).symm
      have e1 : g (Sum.inr (q0, i) : BT τ Rep) (Sum.inr (⟨q, hq⟩, i + 1)) = (q.1, q.2) := by
        unfold g
        split_ifs with x1 x2 x3
        · rfl
        all_goals exact absurd ⟨rfl, c1, c2⟩ x1
      have e2 : g (Sum.inr (⟨q, hq⟩, i + 1) : BT τ Rep) (Sum.inr (q0, i)) = (q.2, q.1) := by
        unfold g
        split_ifs with x1 x2 x3
        · exact absurd x1.1 ((by decide : ∀ i : Fin 3, i ≠ i + 1 + 1) i)
        · rfl
        all_goals exact absurd ⟨rfl, c1, c2⟩ x2
      refine ⟨Sum.inr (⟨q, hq⟩, i + 1), ?_⟩
      rcases p_cases f hne with e | e <;> rw [e]
      · rw [e1]
        exact hτ
      · rw [e2]
        exact hτ

end core

theorem core {A : Type w} {T : Type x} [Finite T] (τ : A → A → T)
    (h1 : ∀ x y x2 y2, τ x y = τ x2 y2 → τ x x = τ x2 x2)
    (h3 : ∀ x y x2 y2, τ x y = τ x2 y2 → (x = y ↔ x2 = y2)) :
    ∃ (B : Type w) (_ : Finite B) (a : B → A) (p : B → B → A × A),
      (Nonempty A → Nonempty B) ∧
      (∀ b, p b b = (a b, a b)) ∧
      (∀ b c, τ (p b c).1 (p b c).1 = τ (a b) (a b) ∧
        τ (p b c).2 (p b c).2 = τ (a c) (a c)) ∧
      (∀ b c, p c b = (p b c).swap) ∧
      (∀ b c, b ≠ c → (p b c).1 ≠ (p b c).2) ∧
      (∀ b e, ∃ d, τ (p b d).1 (p b d).2 = τ (a b) e) := by
  classical
  let S : Set T := {t | ∃ x y, ¬King τ y ∧ τ x y = t}
  let rf : S → A × A := fun t => (t.2.choose, t.2.choose_spec.choose)
  have hRep : ∀ q ∈ Set.range rf, ¬King τ q.2 := by
    rintro _ ⟨t, rfl⟩
    exact t.2.choose_spec.choose_spec.1
  have hRep2 : ∀ x y, ¬King τ y → ∃ q ∈ Set.range rf, τ q.1 q.2 = τ x y := by
    intro x y hy
    let t : S := ⟨τ x y, x, y, hy, rfl⟩
    exact ⟨rf t, ⟨t, rfl⟩, t.2.choose_spec.choose_spec.2⟩
  have : Finite (Set.range rf) := (Set.finite_range rf).to_subtype
  have : Finite {k : A // King τ k} :=
    Finite.of_injective (fun k => τ k.1 k.1) (fun k k2 h => Subtype.ext (k2.2 _ h))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (BT τ (Set.range rf))
  let f : BT τ (Set.range rf) → ℕ := fun b => (e b : ℕ)
  have hf : Function.Injective f := fun b c h => e.injective (Fin.ext h)
  refine ⟨BT τ (Set.range rf), inferInstance, aB, pB f, ?_, fun b => p_self f b,
    fun b c => p_tau f b c, fun b c => p_swap f hf b c, fun b c h => p_ne hRep f b c h,
    fun b e => p_wit hRep f h1 h3 hRep2 b e⟩
  rintro ⟨a0⟩
  by_cases hk : King τ a0
  · exact ⟨Sum.inl ⟨a0, hk⟩⟩
  · obtain ⟨q, hq, -⟩ := hRep2 a0 a0 hk
    exact ⟨Sum.inr (⟨q, hq⟩, 0)⟩

section logic
open FirstOrder.Language

variable {L : FirstOrder.Language.{u, v}}

def Sub : Formula2 L → Set (Formula2 L)
  | .falsum => {Formula2.falsum}
  | .equal t s => {Formula2.equal t s}
  | .rel R ts => {Formula2.rel R ts}
  | .imp φ ψ => {Formula2.imp φ ψ} ∪ (Sub φ ∪ Sub ψ)
  | .all i φ => {Formula2.all i φ} ∪ Sub φ

theorem sub_self (φ : Formula2 L) : φ ∈ Sub φ := by
  cases φ <;> simp [Sub]

theorem sub_finite (φ : Formula2 L) : (Sub φ).Finite := by
  induction φ with
  | falsum => simp only [Sub]; exact Set.finite_singleton _
  | equal t s => simp only [Sub]; exact Set.finite_singleton _
  | rel R ts => simp only [Sub]; exact Set.finite_singleton _
  | imp a b iha ihb => simp only [Sub]; exact (Set.finite_singleton _).union (iha.union ihb)
  | all i a ih => simp only [Sub]; exact (Set.finite_singleton _).union ih

def tc (t : L.Term (Fin 2)) : Set (L.Functions 0) := {c | ∃ ts, t = Term.func c ts}

theorem tc_finite (t : L.Term (Fin 2)) : (tc t).Finite := by
  apply Set.Subsingleton.finite
  rintro c ⟨ts, rfl⟩ c2 ⟨ts2, h⟩
  cases h
  rfl

def atomConsts : Formula2 L → Set (L.Functions 0)
  | .equal t s => tc t ∪ tc s
  | .rel _ ts => ⋃ l, tc (ts l)
  | _ => ∅

theorem atomConsts_finite (χ : Formula2 L) : (atomConsts χ).Finite := by
  cases χ with
  | equal t s => simp only [atomConsts]; exact (tc_finite t).union (tc_finite s)
  | rel R ts => simp only [atomConsts]; exact Set.finite_iUnion fun l => tc_finite _
  | falsum => simp only [atomConsts]; exact Set.finite_empty
  | imp a b => simp only [atomConsts]; exact Set.finite_empty
  | all i a => simp only [atomConsts]; exact Set.finite_empty

def Cs (φ0 : Formula2 L) : Set (L.Functions 0) := ⋃ χ ∈ Sub φ0, atomConsts χ

theorem Cs_finite (φ0 : Formula2 L) : (Cs φ0).Finite :=
  (sub_finite φ0).biUnion fun χ _ => atomConsts_finite χ

abbrev cT (c : L.Functions 0) : L.Term (Fin 2) := Term.func c Fin.elim0

def NT (φ0 : Formula2 L) : Set (L.Term (Fin 2)) := {Term.var 0} ∪ cT '' Cs φ0

theorem NT_finite (φ0 : Formula2 L) : (NT φ0).Finite :=
  (Set.finite_singleton _).union ((Cs_finite φ0).image _)

def GAof (φ0 : Formula2 L) : Formula2 L → Set (Formula2 L)
  | .rel (n := n) R _ => Set.range fun f : Fin n → ↥(NT φ0) => Formula2.rel R fun l => (f l).1
  | _ => ∅

theorem GAof_finite (φ0 χ : Formula2 L) : (GAof φ0 χ).Finite := by
  have : Finite ↥(NT φ0) := (NT_finite φ0).to_subtype
  cases χ with
  | rel R ts => simp only [GAof]; exact Set.finite_range _
  | equal t s => simp only [GAof]; exact Set.finite_empty
  | falsum => simp only [GAof]; exact Set.finite_empty
  | imp a b => simp only [GAof]; exact Set.finite_empty
  | all i a => simp only [GAof]; exact Set.finite_empty

def Psi (φ0 : Formula2 L) : Set (Formula2 L) :=
  ((Sub φ0 ∪ {Formula2.equal (Term.var 0) (Term.var 1)}) ∪
    (fun c => Formula2.equal (Term.var 0) (cT c)) '' Cs φ0) ∪ ⋃ χ ∈ Sub φ0, GAof φ0 χ

theorem Psi_finite (φ0 : Formula2 L) : (Psi φ0).Finite :=
  (((sub_finite φ0).union (Set.finite_singleton _)).union ((Cs_finite φ0).image _)).union
    ((sub_finite φ0).biUnion fun χ _ => GAof_finite φ0 χ)

theorem psi_sub {φ0 χ : Formula2 L} (h : χ ∈ Sub φ0) : χ ∈ Psi φ0 :=
  Or.inl (Or.inl (Or.inl h))

theorem psi_eq (φ0 : Formula2 L) : Formula2.equal (Term.var 0) (Term.var 1) ∈ Psi φ0 :=
  Or.inl (Or.inl (Or.inr rfl))

theorem psi_c {φ0 : Formula2 L} {c : L.Functions 0} (h : c ∈ Cs φ0) :
    Formula2.equal (Term.var 0) (cT c) ∈ Psi φ0 :=
  Or.inl (Or.inr ⟨c, h, rfl⟩)

theorem psi_ga {φ0 : Formula2 L} {n : ℕ} {R : L.Relations n} {ts0 : Fin n → L.Term (Fin 2)}
    (h0 : Formula2.rel R ts0 ∈ Sub φ0) (ts : Fin n → L.Term (Fin 2))
    (hts : ∀ l, ts l ∈ NT φ0) : Formula2.rel R ts ∈ Psi φ0 := by
  refine Or.inr (Set.mem_biUnion h0 ?_)
  simp only [GAof]
  exact ⟨fun l => ⟨ts l, hts l⟩, rfl⟩

theorem term_cases (hL : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))) (t : L.Term (Fin 2)) :
    t = Term.var 0 ∨ t = Term.var 1 ∨ ∃ (c : L.Functions 0) (ts : Fin 0 → L.Term (Fin 2)),
      t = Term.func c ts := by
  cases t with
  | var i =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | @func n f ts =>
    cases n with
    | zero => exact Or.inr (Or.inr ⟨f, ts, rfl⟩)
    | succ k => exact ((hL k).false f).elim

theorem good_of (hL : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))) {φ0 : Formula2 L}
    (t : L.Term (Fin 2)) (hc : tc t ⊆ Cs φ0) :
    t = Term.var 0 ∨ t = Term.var 1 ∨ ∃ c ∈ Cs φ0, ∃ ts : Fin 0 → L.Term (Fin 2),
      t = Term.func c ts := by
  rcases term_cases hL t with h | h | ⟨c, ts, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨c, hc ⟨ts, h⟩, ts, h⟩)

theorem real_all0 {M : Type w} [L.Structure M] (α : Formula2 L) (x : Fin 2 → M) :
    (Formula2.all 0 α).Realize x ↔ ∀ e, α.Realize ![e, x 1] := by
  have : ∀ e, Function.update x 0 e = ![e, x 1] := by
    intro e
    funext j
    fin_cases j <;> simp [Function.update]
  simp only [Formula2.Realize, this]

theorem real_all1 {M : Type w} [L.Structure M] (α : Formula2 L) (x : Fin 2 → M) :
    (Formula2.all 1 α).Realize x ↔ ∀ e, α.Realize ![x 0, e] := by
  have : ∀ e, Function.update x 1 e = ![x 0, e] := by
    intro e
    funext j
    fin_cases j <;> simp [Function.update]
  simp only [Formula2.Realize, this]

variable {A : Type w} [L.Structure A]

def cA (A : Type w) [L.Structure A] (c : L.Functions 0) : A :=
  Structure.funMap c (Fin.elim0 : Fin 0 → A)

theorem real_const (c : L.Functions 0) (ts : Fin 0 → L.Term (Fin 2)) (x : Fin 2 → A) :
    (Term.func c ts).realize x = cA A c := by
  show Structure.funMap c _ = Structure.funMap c _
  congr 1
  funext i
  exact i.elim0

def Sim (Ψ : Set (Formula2 L)) (x y x2 y2 : A) : Prop :=
  ∀ ψ ∈ Ψ, (ψ.Realize ![x, y] ↔ ψ.Realize ![x2, y2])

theorem sim_symm {Ψ : Set (Formula2 L)} {x y x2 y2 : A} (h : Sim Ψ x y x2 y2) :
    Sim Ψ x2 y2 x y := fun ψ hψ => (h ψ hψ).symm

theorem sim_trans {Ψ : Set (Formula2 L)} {x y x2 y2 x3 y3 : A} (h : Sim Ψ x y x2 y2)
    (h2 : Sim Ψ x2 y2 x3 y3) : Sim Ψ x y x3 y3 := fun ψ hψ => (h ψ hψ).trans (h2 ψ hψ)

theorem king_c {φ0 : Formula2 L} {c : L.Functions 0} (hc : c ∈ Cs φ0) {y : A}
    (hs : Sim (Psi φ0) y y (cA A c) (cA A c)) : y = cA A c := by
  have h := (hs _ (psi_c hc)).mpr (real_const c _ _).symm
  exact h.trans (real_const c _ _)

variable {B : Type w} (a : B → A) (p : B → B → A × A) (φ0 : Formula2 L)
  (hL : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))) [Nonempty B]

noncomputable def cB (c : L.Functions 0) : B := by
  classical exact (if h : ∃ d, a d = cA A c then h.choose else Classical.arbitrary B)

def IsK (y : B) : Prop := ∃ c ∈ Cs φ0, cB a c = y

noncomputable def rho (d d2 y : B) : A := by
  classical exact (if y = d then (p d d2).1 else if y = d2 then (p d d2).2 else a y)

noncomputable def structB : L.Structure B where
  funMap := fun {n} f _ =>
    match n, f with
    | 0, f => cB a f
    | (k + 1), f => ((hL k).false f).elim
  RelMap := fun {_} R bs => ∃ d d2 : B, (∀ l, bs l = d ∨ bs l = d2 ∨ IsK a φ0 (bs l)) ∧
    Structure.RelMap R (fun l => rho a p d d2 (bs l))

def pv (x : Fin 2 → B) : Fin 2 → A := ![(p (x 0) (x 1)).1, (p (x 0) (x 1)).2]

noncomputable def tB (x : Fin 2 → B) (t : L.Term (Fin 2)) : B :=
  letI := structB a p φ0 hL
  t.realize x

def RB (ψ : Formula2 L) (x : Fin 2 → B) : Prop :=
  letI := structB a p φ0 hL
  ψ.Realize x

structure Hyp : Prop where
  self : ∀ b, p b b = (a b, a b)
  sim1 : ∀ b c, Sim (Psi φ0) (p b c).1 (p b c).1 (a b) (a b)
  sim2 : ∀ b c, Sim (Psi φ0) (p b c).2 (p b c).2 (a c) (a c)
  swap : ∀ b c, p c b = (p b c).swap
  ne : ∀ b c, b ≠ c → (p b c).1 ≠ (p b c).2
  wit : ∀ b e, ∃ d, Sim (Psi φ0) (p b d).1 (p b d).2 (a b) e ∧
    Sim (Psi φ0) (p b d).2 (p b d).1 e (a b) ∧ Sim (Psi φ0) (p b d).2 (p b d).2 e e

variable {a p φ0}

theorem a_cB (h : Hyp a p φ0) {c : L.Functions 0} (hc : c ∈ Cs φ0) : a (cB a c) = cA A c := by
  have hex : ∃ d, a d = cA A c := by
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨d, hd⟩ := h.wit b (cA A c)
    exact ⟨d, king_c hc (sim_trans (sim_symm (h.sim2 b d)) hd.2.2)⟩
  unfold cB
  rw [dif_pos hex]
  exact hex.choose_spec

theorem inj_K (h : Hyp a p φ0) {c : L.Functions 0} (hc : c ∈ Cs φ0) {y y2 : B}
    (hy : a y = cA A c) (hy2 : a y2 = cA A c) : y = y2 := by
  by_contra hne
  have e1 : (p y y2).1 = cA A c := king_c hc (by rw [← hy]; exact h.sim1 y y2)
  have e2 : (p y y2).2 = cA A c := king_c hc (by rw [← hy2]; exact h.sim2 y y2)
  exact h.ne y y2 hne (e1.trans e2.symm)

theorem rho_K (h : Hyp a p φ0) {y : B} (hy : IsK a φ0 y) (d d2 : B) :
    rho a p d d2 y = a y := by
  obtain ⟨c, hc, rfl⟩ := hy
  have hy := a_cB h hc
  unfold rho
  split_ifs with x1 x2
  · rw [hy]
    exact king_c hc (by rw [← hy, x1]; exact h.sim1 d d2)
  · rw [hy]
    exact king_c hc (by rw [← hy, x2]; exact h.sim2 d d2)
  · rfl

theorem rho_sim (h : Hyp a p φ0) (d d2 y : B) :
    Sim (Psi φ0) (rho a p d d2 y) (rho a p d d2 y) (a y) (a y) := by
  unfold rho
  split_ifs with x1 x2
  · rw [x1]
    exact h.sim1 d d2
  · rw [x2]
    exact h.sim2 d d2
  · exact fun _ _ => Iff.rfl

theorem rho_left (d d2 : B) : rho a p d d2 d = (p d d2).1 := by
  unfold rho
  rw [if_pos rfl]

theorem rho_right (d d2 : B) (hne : d2 ≠ d) : rho a p d d2 d2 = (p d d2).2 := by
  unfold rho
  rw [if_neg hne, if_pos rfl]

theorem rho_inj (h : Hyp a p φ0) {d d2 y y2 : B} (hy : y = d ∨ y = d2 ∨ IsK a φ0 y)
    (hy2 : y2 = d ∨ y2 = d2 ∨ IsK a φ0 y2) (he : rho a p d d2 y = rho a p d d2 y2) :
    y = y2 := by
  by_cases k1 : IsK a φ0 y
  · obtain ⟨c, hc, rfl⟩ := k1
    rw [rho_K h ⟨c, hc, rfl⟩, a_cB h hc] at he
    have : a y2 = cA A c := king_c hc (by rw [he]; exact sim_symm (rho_sim h d d2 y2))
    exact inj_K h hc (a_cB h hc) this
  by_cases k2 : IsK a φ0 y2
  · obtain ⟨c, hc, rfl⟩ := k2
    rw [rho_K h ⟨c, hc, rfl⟩, a_cB h hc] at he
    have : a y = cA A c := king_c hc (by rw [← he]; exact sim_symm (rho_sim h d d2 y))
    exact (inj_K h hc (a_cB h hc) this).symm
  have hy1 : y = d ∨ y = d2 := by tauto
  have hy3 : y2 = d ∨ y2 = d2 := by tauto
  by_contra hne
  rcases hy1 with e1 | e1 <;> rcases hy3 with e2 | e2
  · exact hne (e1.trans e2.symm)
  · rw [e1, e2] at he hne
    rw [rho_left, rho_right d d2 (Ne.symm hne)] at he
    exact h.ne d d2 hne he
  · rw [e1, e2] at he hne
    rw [rho_left, rho_right d d2 hne] at he
    exact h.ne d d2 (Ne.symm hne) he.symm
  · exact hne (e1.trans e2.symm)

theorem eval_term (h : Hyp a p φ0) (x : Fin 2 → B) (t : L.Term (Fin 2))
    (ht : t = Term.var 0 ∨ t = Term.var 1 ∨ ∃ c ∈ Cs φ0, ∃ ts : Fin 0 → L.Term (Fin 2),
      t = Term.func c ts) :
    t.realize (pv p x) = rho a p (x 0) (x 1) (tB a p φ0 hL x t) ∧
      (tB a p φ0 hL x t = x 0 ∨ tB a p φ0 hL x t = x 1 ∨ IsK a φ0 (tB a p φ0 hL x t)) := by
  rcases ht with rfl | rfl | ⟨c, hc, ts, rfl⟩
  · refine ⟨?_, Or.inl rfl⟩
    show (p (x 0) (x 1)).1 = rho a p (x 0) (x 1) (x 0)
    rw [rho_left]
  · refine ⟨?_, Or.inr (Or.inl rfl)⟩
    show (p (x 0) (x 1)).2 = rho a p (x 0) (x 1) (x 1)
    by_cases e : x 1 = x 0
    · rw [e, rho_left, h.self]
    · rw [rho_right _ _ e]
  · have hk : IsK a φ0 (cB a c) := ⟨c, hc, rfl⟩
    refine ⟨?_, Or.inr (Or.inr hk)⟩
    rw [real_const]
    show cA A c = rho a p (x 0) (x 1) (cB a c)
    rw [rho_K h hk, a_cB h hc]

theorem wd (h : Hyp a p φ0) {n : ℕ} {R : L.Relations n} {ts0 : Fin n → L.Term (Fin 2)}
    (hR : Formula2.rel R ts0 ∈ Sub φ0) (bs : Fin n → B) (d d2 e e2 : B)
    (c1 : ∀ l, bs l = d ∨ bs l = d2 ∨ IsK a φ0 (bs l))
    (c2 : ∀ l, bs l = e ∨ bs l = e2 ∨ IsK a φ0 (bs l))
    (hr : Structure.RelMap R (fun l => rho a p d d2 (bs l))) :
    Structure.RelMap R (fun l => rho a p e e2 (bs l)) := by
  classical
  by_cases hA : ∃ l l2, ¬IsK a φ0 (bs l) ∧ ¬IsK a φ0 (bs l2) ∧ bs l ≠ bs l2
  · obtain ⟨l, l2, k1, k2, hne⟩ := hA
    have a1 : bs l = d ∨ bs l = d2 := by have := c1 l; tauto
    have a2 : bs l2 = d ∨ bs l2 = d2 := by have := c1 l2; tauto
    have b1 : bs l = e ∨ bs l = e2 := by have := c2 l; tauto
    have b2 : bs l2 = e ∨ bs l2 = e2 := by have := c2 l2; tauto
    have key : (e = d ∧ e2 = d2) ∨ (e = d2 ∧ e2 = d ∧ d ≠ d2) := by
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
        rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;>
        first
        | exact absurd (a1.trans a2.symm) hne
        | exact absurd (b1.trans b2.symm) hne
        | exact Or.inl ⟨b1.symm.trans a1, b2.symm.trans a2⟩
        | exact Or.inl ⟨b2.symm.trans a2, b1.symm.trans a1⟩
        | exact Or.inr ⟨b2.symm.trans a2, b1.symm.trans a1,
            fun hh => hne (a1.trans (hh.trans a2.symm))⟩
        | exact Or.inr ⟨b1.symm.trans a1, b2.symm.trans a2,
            fun hh => hne (a1.trans (hh.symm.trans a2.symm))⟩
    rcases key with ⟨k3, k4⟩ | ⟨k3, k4, hdd⟩
    · rw [k3, k4]
      exact hr
    · rw [k3, k4]
      have hsw : ∀ y, rho a p d2 d y = rho a p d d2 y := by
        intro y
        unfold rho
        rw [h.swap d d2]
        by_cases y1 : y = d <;> by_cases y2 : y = d2
        · exact absurd (y1.symm.trans y2) hdd
        · rw [if_neg y2, if_pos y1, if_pos y1]
          rfl
        · rw [if_pos y2, if_neg y1, if_pos y2]
          rfl
        · rw [if_neg y2, if_neg y1, if_neg y1, if_neg y2]
      simp only [hsw]
      exact hr
  · push_neg at hA
    by_cases hne : ∃ l0, ¬IsK a φ0 (bs l0)
    · obtain ⟨l0, hl0⟩ := hne
      let ts : Fin n → L.Term (Fin 2) := fun l =>
        if hk : IsK a φ0 (bs l) then cT hk.choose else Term.var 0
      have hts : Formula2.rel R ts ∈ Psi φ0 := by
        refine psi_ga hR ts fun l => ?_
        show (if hk : IsK a φ0 (bs l) then cT hk.choose else Term.var 0) ∈ NT φ0
        split_ifs with hk
        · exact Or.inr ⟨hk.choose, hk.choose_spec.1, rfl⟩
        · exact Or.inl rfl
      have hev : ∀ dd dd2 : B, (fun l => rho a p dd dd2 (bs l)) =
          fun l => (ts l).realize ![rho a p dd dd2 (bs l0), rho a p dd dd2 (bs l0)] := by
        intro dd dd2
        funext l
        show _ = (if hk : IsK a φ0 (bs l) then cT hk.choose else Term.var 0).realize _
        split_ifs with hk
        · rw [real_const, ← a_cB h hk.choose_spec.1, hk.choose_spec.2]
          exact rho_K h hk dd dd2
        · rw [hA l l0 hk hl0]
          rfl
      have hs : Sim (Psi φ0) (rho a p d d2 (bs l0)) (rho a p d d2 (bs l0))
          (rho a p e e2 (bs l0)) (rho a p e e2 (bs l0)) :=
        sim_trans (rho_sim h d d2 _) (sim_symm (rho_sim h e e2 _))
      rw [hev d d2] at hr
      rw [hev e e2]
      exact (hs _ hts).mp hr
    · push_neg at hne
      have hall : ∀ dd dd2 : B, (fun l => rho a p dd dd2 (bs l)) = fun l => a (bs l) :=
        fun dd dd2 => funext fun l => rho_K h (hne l) dd dd2
      rw [hall] at hr ⊢
      exact hr

theorem truth (h : Hyp a p φ0) : ∀ ψ : Formula2 L, Sub ψ ⊆ Sub φ0 →
    ∀ x : Fin 2 → B, (RB a p φ0 hL ψ x ↔ ψ.Realize (pv p x)) := by
  intro ψ
  induction ψ with
  | falsum =>
    intro _ x
    exact Iff.rfl
  | equal t s =>
    intro hs x
    have hm : Formula2.equal t s ∈ Sub φ0 := hs (sub_self _)
    have g1 := eval_term (hL := hL) h x t (good_of hL t fun c hc =>
      Set.mem_biUnion hm (show c ∈ atomConsts (Formula2.equal t s) from Or.inl hc))
    have g2 := eval_term (hL := hL) h x s (good_of hL s fun c hc =>
      Set.mem_biUnion hm (show c ∈ atomConsts (Formula2.equal t s) from Or.inr hc))
    show (tB a p φ0 hL x t = tB a p φ0 hL x s) ↔ (t.realize (pv p x) = s.realize (pv p x))
    rw [g1.1, g2.1]
    constructor
    · intro e
      rw [e]
    · exact rho_inj h g1.2 g2.2
  | rel R ts =>
    intro hs x
    have hm : Formula2.rel R ts ∈ Sub φ0 := hs (sub_self _)
    have g1 := fun l => eval_term (hL := hL) h x (ts l) (good_of hL (ts l) fun c hc =>
      Set.mem_biUnion hm (show c ∈ atomConsts (Formula2.rel R ts) from
        Set.mem_iUnion.mpr ⟨l, hc⟩))
    show (∃ d d2 : B, (∀ l, tB a p φ0 hL x (ts l) = d ∨ tB a p φ0 hL x (ts l) = d2 ∨
        IsK a φ0 (tB a p φ0 hL x (ts l))) ∧
      Structure.RelMap R (fun l => rho a p d d2 (tB a p φ0 hL x (ts l)))) ↔
      Structure.RelMap R (fun l => (ts l).realize (pv p x))
    have ev : (fun l => (ts l).realize (pv p x)) =
        fun l => rho a p (x 0) (x 1) (tB a p φ0 hL x (ts l)) := funext fun l => (g1 l).1
    rw [ev]
    constructor
    · rintro ⟨d, d2, c1, hr⟩
      exact wd h hm _ d d2 (x 0) (x 1) c1 (fun l => (g1 l).2) hr
    · intro hr
      exact ⟨x 0, x 1, fun l => (g1 l).2, hr⟩
  | imp α β iha ihb =>
    intro hs x
    have ha := iha (fun y hy => hs (by simp only [Sub]; exact Or.inr (Or.inl hy))) x
    have hb := ihb (fun y hy => hs (by simp only [Sub]; exact Or.inr (Or.inr hy))) x
    show (RB a p φ0 hL α x → RB a p φ0 hL β x) ↔ (α.Realize (pv p x) → β.Realize (pv p x))
    rw [ha, hb]
  | all i α ih =>
    intro hs x
    have hα : α ∈ Psi φ0 := psi_sub (hs (by simp only [Sub]; exact Or.inr (sub_self α)))
    have hψ : Formula2.all i α ∈ Psi φ0 := psi_sub (hs (sub_self _))
    have ih2 := ih (fun y hy => hs (by simp only [Sub]; exact Or.inr hy))
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have rb : RB a p φ0 hL (Formula2.all 0 α) x ↔ ∀ d, RB a p φ0 hL α ![d, x 1] := by
        letI := structB a p φ0 hL
        exact real_all0 α x
      rw [rb, real_all0 α (pv p x)]
      show (∀ d, RB a p φ0 hL α ![d, x 1]) ↔ ∀ e, α.Realize ![e, (p (x 0) (x 1)).2]
      have hall : ∀ y y2 : A, Sim (Psi φ0) y y y2 y2 → (∀ e, α.Realize ![e, y]) →
          ∀ e, α.Realize ![e, y2] := by
        intro y y2 hs2 hy
        have h3 := (hs2 _ hψ).mp ((real_all0 α _).mpr hy)
        exact (real_all0 α _).mp h3
      constructor
      · intro hB
        apply hall (a (x 1)) _ (sim_symm (h.sim2 (x 0) (x 1)))
        intro e
        obtain ⟨d, -, hd, -⟩ := h.wit (x 1) e
        have h1 := (ih2 ![d, x 1]).mp (hB d)
        have e1 : pv p ![d, x 1] = ![(p (x 1) d).2, (p (x 1) d).1] := by
          show ![(p d (x 1)).1, (p d (x 1)).2] = _
          rw [h.swap (x 1) d]
          rfl
        rw [e1] at h1
        exact (hd α hα).mp h1
      · intro hA d
        apply (ih2 ![d, x 1]).mpr
        show α.Realize ![(p d (x 1)).1, (p d (x 1)).2]
        exact hall _ _ (sim_trans (h.sim2 (x 0) (x 1)) (sim_symm (h.sim2 d (x 1)))) hA _
    · have rb : RB a p φ0 hL (Formula2.all 1 α) x ↔ ∀ d, RB a p φ0 hL α ![x 0, d] := by
        letI := structB a p φ0 hL
        exact real_all1 α x
      rw [rb, real_all1 α (pv p x)]
      show (∀ d, RB a p φ0 hL α ![x 0, d]) ↔ ∀ e, α.Realize ![(p (x 0) (x 1)).1, e]
      have hall : ∀ y y2 : A, Sim (Psi φ0) y y y2 y2 → (∀ e, α.Realize ![y, e]) →
          ∀ e, α.Realize ![y2, e] := by
        intro y y2 hs2 hy
        have h3 := (hs2 _ hψ).mp ((real_all1 α _).mpr hy)
        exact (real_all1 α _).mp h3
      constructor
      · intro hB
        apply hall (a (x 0)) _ (sim_symm (h.sim1 (x 0) (x 1)))
        intro e
        obtain ⟨d, hd, -, -⟩ := h.wit (x 0) e
        have h1 := (ih2 ![x 0, d]).mp (hB d)
        exact (hd α hα).mp h1
      · intro hA d
        apply (ih2 ![x 0, d]).mpr
        show α.Realize ![(p (x 0) d).1, (p (x 0) d).2]
        exact hall _ _ (sim_trans (h.sim1 (x 0) (x 1)) (sim_symm (h.sim1 (x 0) d))) hA _

end logic

theorem final {L : FirstOrder.Language.{u, v}} (hL : ∀ n : ℕ, IsEmpty (L.Functions (n + 1)))
    (φ : Formula2 L) {M : Type w} [L.Structure M] [Nonempty M]
    (hM : ∀ x : Fin 2 → M, φ.Realize x) :
    ∃ (N : Type w) (_ : L.Structure N) (_ : Nonempty N) (_ : Finite N),
      ∀ x : Fin 2 → N, φ.Realize x := by
  classical
  let φ0 : Formula2 L := Formula2.all 0 (Formula2.all 1 φ)
  have : Finite ↥(Psi φ0) := (Psi_finite φ0).to_subtype
  let τ : M → M → (↥(Psi φ0) → Prop × Prop × Prop × Prop) := fun x y ψ =>
    (ψ.1.Realize ![x, y], ψ.1.Realize ![y, x], ψ.1.Realize ![x, x], ψ.1.Realize ![y, y])
  have h1 : ∀ x y x2 y2, τ x y = τ x2 y2 → τ x x = τ x2 x2 := by
    intro x y x2 y2 h
    funext ψ
    have h4 : ψ.1.Realize ![x, x] = ψ.1.Realize ![x2, x2] :=
      congrArg (fun t => t.2.2.1) (congrFun h ψ)
    exact Prod.ext h4 (Prod.ext h4 (Prod.ext h4 h4))
  have hS : ∀ x y x2 y2, τ x y = τ x2 y2 →
      Sim (Psi φ0) x y x2 y2 ∧ Sim (Psi φ0) y x y2 x2 ∧ Sim (Psi φ0) y y y2 y2 := by
    intro x y x2 y2 h
    refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_, fun ψ hψ => ?_⟩
    · exact iff_of_eq (congrArg (fun t => t.1) (congrFun h ⟨ψ, hψ⟩))
    · exact iff_of_eq (congrArg (fun t => t.2.1) (congrFun h ⟨ψ, hψ⟩))
    · exact iff_of_eq (congrArg (fun t => t.2.2.2) (congrFun h ⟨ψ, hψ⟩))
  have h3 : ∀ x y x2 y2, τ x y = τ x2 y2 → (x = y ↔ x2 = y2) := by
    intro x y x2 y2 h
    exact (hS x y x2 y2 h).1 _ (psi_eq φ0)
  obtain ⟨B, hfin, a, p, hne, c1, c2, c3, c4, c5⟩ := core τ h1 h3
  have hneB : Nonempty B := hne inferInstance
  have hyp : Hyp a p φ0 :=
    { self := c1
      sim1 := fun b c => (hS _ _ _ _ (c2 b c).1).1
      sim2 := fun b c => (hS _ _ _ _ (c2 b c).2).1
      swap := c3
      ne := c4
      wit := fun b e => by
        obtain ⟨d, hd⟩ := c5 b e
        exact ⟨d, hS _ _ _ _ hd⟩ }
  refine ⟨B, structB a p φ0 hL, hneB, hfin, ?_⟩
  intro x
  have hA : φ0.Realize (pv p x) := fun e e2 => hM _
  have ht := (truth (hL := hL) hyp φ0 (fun _ hy => hy) x).mpr hA
  have h2 : @Formula2.Realize L B (structB a p φ0 hL) φ
      (Function.update (Function.update x 0 (x 0)) 1 (x 1)) := ht (x 0) (x 1)
  have ev : Function.update (Function.update x 0 (x 0)) 1 (x 1) = x := by simp
  rw [ev] at h2
  exact h2

end OMA.P_mo_79859

theorem OMA.solution : type_of% @OMA.S_mo_79859.main := by
  intro L hL φ _ ⟨M, inst, hne, hM⟩
  exact OMA.P_mo_79859.final hL φ hM
