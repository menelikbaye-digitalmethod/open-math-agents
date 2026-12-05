import OMAStatements.S_mo_359686

namespace OMA.S_mo_359686
open Equiv Finset

private abbrev Valid {n : ℕ} (f : Fin n → Option (Fin n)) : Prop :=
  (∀ i j, f i = some j → j ≤ i) ∧ (∀ i i' j, f i = some j → f i' = some j → i = i')

private abbrev Rook (n : ℕ) := {f : Fin n → Option (Fin n) // Valid f}

private theorem omap_some {α β : Type} {f : α → β} {x : Option α} {b : β} :
    x.map f = some b ↔ ∃ a, x = some a ∧ f a = b := by cases x <;> simp

private def freeRows {n : ℕ} (r : Rook n) := univ.filter (fun i => r.val i = none)

private def freeCols {n : ℕ} (r : Rook n) := univ.filter (fun j => ¬ ∃ i, r.val i = some j)

private theorem free_same {n : ℕ} (r : Rook n) : (freeRows r).card = (freeCols r).card := by
  classical
  let e : {i : Fin n // ¬ r.val i = none} ≃ {j : Fin n // ∃ i, r.val i = some j} :=
    Equiv.ofBijective (fun x => ⟨(r.val x.val).get (Option.isSome_iff_ne_none.mpr x.property),
      x.val, (Option.some_get _).symm⟩) (by
        constructor
        · intro x y h
          apply Subtype.ext
          have h' := congrArg Subtype.val h
          dsimp at h'
          exact r.property.2 _ _ _ ((Option.some_get _).symm) (by rw [h']; exact (Option.some_get _).symm)
        · rintro ⟨j,i,hi⟩
          refine ⟨⟨i, by simp [hi]⟩, Subtype.ext ?_⟩
          simp [hi])
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  have h₁ : (freeRows r).card + (univ.filter fun i => ¬ r.val i = none).card = n := by
    rw [freeRows, card_filter_add_card_filter_not]; simp
  have h₂ : (univ.filter fun j => ∃ i, r.val i = some j).card + (freeCols r).card = n := by
    rw [freeCols, card_filter_add_card_filter_not]; simp
  omega

private def clip {n : ℕ} (x : Option (Fin (n+1))) : Option (Fin n) :=
  x.bind (finSuccEquiv' (Fin.last n))

private theorem clip_some {n : ℕ} {x : Option (Fin (n+1))} {j : Fin n} :
    clip x = some j ↔ x = some j.castSucc := by
  cases x <;> simp [clip, finSuccEquiv'_eq_some, Fin.succAbove_last]

private def prev {n : ℕ} (r : Rook (n+1)) : Rook n :=
  ⟨fun i => clip (r.val i.castSucc),
    fun i j h => r.property.1 _ _ (clip_some.mp h),
    fun i i' j h h' => Fin.castSucc_injective _ (r.property.2 _ _ _ (clip_some.mp h) (clip_some.mp h'))⟩

private theorem prev_value {n : ℕ} (r : Rook (n+1)) (i : Fin n) :
    r.val i.castSucc = ((prev r).val i).map Fin.castSucc := by
  change r.val i.castSucc = (clip (r.val i.castSucc)).map Fin.castSucc
  cases h : r.val i.castSucc with
  | none => rfl
  | some j =>
    have hj := r.property.1 _ _ h
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc] at hj
      exact (Nat.not_le_of_lt i.isLt hj).elim
    | cast k => rw [clip_some.mpr (rfl : some k.castSucc = some k.castSucc)]; rfl

private abbrev Next {n : ℕ} (r : Rook n) :=
  {j : Fin (n+1) // ∀ i, ((r.val i).map Fin.castSucc) ≠ some j}

private def extension {n : ℕ} (r : Rook n) (t : Option (Next r)) : Rook (n+1) :=
  ⟨Fin.lastCases (t.map Subtype.val) (fun i => (r.val i).map Fin.castSucc), by
    constructor
    · intro i j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · intro _; exact Fin.le_last _
      · simp only [Fin.lastCases_castSucc, omap_some]
        rintro ⟨a,ha,rfl⟩
        exact r.property.1 _ _ ha
    · intro i i' j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · refine Fin.lastCases (by simp) (fun k => ?_) i'
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h₁ h₂
        obtain ⟨a,_,ha⟩ := omap_some.mp h₁
        obtain ⟨b,hb,hb'⟩ := omap_some.mp h₂
        exact (a.property k (omap_some.mpr ⟨b,hb,hb'.trans ha.symm⟩)).elim
      · refine Fin.lastCases ?_ (fun k' => ?_) i'
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro h₁ h₂
          obtain ⟨b,hb,hb'⟩ := omap_some.mp h₁
          obtain ⟨a,_,ha⟩ := omap_some.mp h₂
          exact (a.property k (omap_some.mpr ⟨b,hb,hb'.trans ha.symm⟩)).elim
        · simp only [Fin.lastCases_castSucc, omap_some]
          rintro ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
          have hab := Fin.castSucc_injective _ (ha'.trans hb'.symm)
          subst b
          exact congrArg Fin.castSucc (r.property.2 _ _ _ ha hb)⟩

private def lastOpt {n : ℕ} (r : Rook (n+1)) : Option (Next (prev r)) :=
  (r.val (Fin.last n)).pmap (fun j hj => ⟨j, fun i hi => by
    have h := r.property.2 i.castSucc (Fin.last n) j ((prev_value r i).trans hi) (Option.mem_def.mp hj)
    exact Fin.castSucc_ne_last i h⟩) (fun j hj => hj)

private theorem lastOpt_value {n : ℕ} (r : Rook (n+1)) :
    (lastOpt r).map Subtype.val = r.val (Fin.last n) := by
  unfold lastOpt
  rw [Option.map_pmap, Option.pmap_eq_map]
  change Option.map id _ = _
  rw [Option.map_id]
  rfl

private theorem ext_last {n : ℕ} (r : Rook n) (t : Option (Next r)) :
    (extension r t).val (Fin.last n) = t.map Subtype.val := by simp [extension]

private theorem ext_cast {n : ℕ} (r : Rook n) (t : Option (Next r)) (i : Fin n) :
    (extension r t).val i.castSucc = (r.val i).map Fin.castSucc := by simp [extension]

private def stepEquiv (n : ℕ) : Rook (n+1) ≃ (Σ r : Rook n, Option (Next r)) where
  toFun r := ⟨prev r, lastOpt r⟩
  invFun r := extension r.1 r.2
  left_inv r := by
    apply Subtype.ext; funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change (Fin.lastCases _ _ (Fin.last n)) = r.val (Fin.last n)
      rw [Fin.lastCases_last]
      exact lastOpt_value r
    · change (Fin.lastCases _ _ k.castSucc) = r.val k.castSucc
      rw [Fin.lastCases_castSucc, ← prev_value]
  right_inv r := by
    rcases r with ⟨r,t⟩
    have h : prev (extension r t) = r := by
      apply Subtype.ext; funext i
      have hi := prev_value (extension r t) i
      rw [ext_cast] at hi
      exact (Option.map_injective (Fin.castSucc_injective _)) hi.symm
    apply Sigma.ext h
    have he : ∀ (a b : Rook n) (h : a = b) (u : Option (Next a)) (v : Option (Next b)),
        u.map Subtype.val = v.map Subtype.val → HEq u v := by
      intro a b h u v huv
      subst b
      exact heq_of_eq (Option.map_injective Subtype.val_injective huv)
    apply he _ _ h
    exact (lastOpt_value (extension r t)).trans (ext_last r t)

private theorem rowCons {n : ℕ} (P : Fin (n+1) → Prop) [DecidablePred P] :
    ((univ : Finset (Fin (n+1))).filter P).card =
    ((univ : Finset (Fin n)).filter (fun i => P i.castSucc)).card + if P (Fin.last n) then 1 else 0 := by
  rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
    simp [Finset.filter_map, Function.comp_def, Nat.succ_eq_add_one]
    rfl
  · simp [Finset.filter_map, Function.comp_def]
    rfl

private theorem ext_rows {n : ℕ} (r : Rook n) (t : Option (Next r)) :
    (freeRows (extension r t)).card = (freeRows r).card + if t = none then 1 else 0 := by
  unfold freeRows
  rw [rowCons]
  simp only [ext_cast, ext_last]
  cases t <;> simp

private theorem next_card {n : ℕ} (r : Rook n) : Nat.card (Next r) = (freeRows r).card + 1 := by
  classical
  have h₁ : ∀ j : Fin n, (∀ i, (r.val i).map Fin.castSucc ≠ some j.castSucc) ↔
      ¬ ∃ i, r.val i = some j := by
    intro j
    rw [not_exists]
    apply forall_congr'
    intro i
    exact not_congr (by
      constructor
      · intro h
        obtain ⟨a, ha, he⟩ := omap_some.mp h
        exact ha.trans (congrArg some (Fin.castSucc_injective _ he))
      · intro h
        rw [h]
        rfl)
  have h₂ : ∀ i, (r.val i).map Fin.castSucc ≠ some (Fin.last n) := by
    intro i hi
    obtain ⟨j,_,h⟩ := omap_some.mp hi
    exact Fin.castSucc_ne_last j h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, rowCons, if_pos h₂, free_same r]
  congr 1
  apply congrArg Finset.card
  ext j
  simp [freeCols, h₁]

private abbrev Fiber (n k : ℕ) := {r : Rook n // (freeRows r).card = k}

private abbrev Match (n k : ℕ) := (Σ r : Fiber n k, Next r.val)

private theorem match_card (n k : ℕ) : Nat.card (Match n k) = (k+1) * Nat.card (Fiber n k) := by
  classical
  rw [Nat.card_sigma]
  calc
    ∑ r : Fiber n k, Nat.card (Next r.val) = ∑ _ : Fiber n k, (k+1) := by
      apply Finset.sum_congr rfl
      intro r _
      simpa [r.property] using next_card r.val
    _ = _ := by simp [Nat.card_eq_fintype_card, mul_comm]

private abbrev StepF (n k : ℕ) :=
    {p : Σ r : Rook n, Option (Next r) // (freeRows p.1).card + (if p.2 = none then 1 else 0) = k}

private def stepF (n k : ℕ) : Fiber (n+1) k ≃ StepF n k :=
  (stepEquiv n).symm.subtypeEquiv (fun p => ext_rows p.1 p.2 ▸ Iff.rfl) |>.symm

private def splitF (n k : ℕ) :
    StepF n k ≃ (Match n k ⊕ {r : Rook n // (freeRows r).card + 1 = k}) where
  toFun
    | ⟨⟨r, none⟩, h⟩ => Sum.inr ⟨r, by simpa using h⟩
    | ⟨⟨r, some t⟩, h⟩ => Sum.inl ⟨⟨r, by simpa using h⟩, t⟩
  invFun
    | .inl ⟨r,t⟩ => ⟨⟨r.val, some t⟩, by simpa using r.property⟩
    | .inr r => ⟨⟨r.val, none⟩, by simpa using r.property⟩
  left_inv := by rintro ⟨⟨r, _ | t⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨⟨r,h⟩,t⟩ | ⟨r,h⟩) <;> rfl

private theorem recur (n k : ℕ) : Nat.card (Fiber (n+1) k) =
    (k+1) * Nat.card (Fiber n k) + Nat.card {r : Rook n // (freeRows r).card + 1 = k} := by
  rw [Nat.card_congr ((stepF n k).trans (splitF n k)), Nat.card_sum, match_card]

private theorem count_rooks (n k : ℕ) : Nat.card (Fiber n k) = Nat.stirlingSecond (n+1) (k+1) := by
  classical
  induction n generalizing k with
  | zero =>
    have h (r : Rook 0) : (freeRows r).card = 0 := by simp [freeRows]
    cases k with
    | zero =>
      let a : Rook 0 := ⟨Fin.elim0, (fun i => i.elim0), (fun i => i.elim0)⟩
      let e : Fiber 0 0 ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨a, h a⟩, fun b => Subtype.ext (Subtype.ext (funext (fun i => i.elim0))), fun _ => rfl⟩
      rw [Nat.card_congr e]
      simp [Nat.stirlingSecond]
    | succ k =>
      haveI : IsEmpty (Fiber 0 (k+1)) := ⟨fun r => (Nat.succ_ne_zero k (r.property.symm.trans (h r.val))).elim⟩
      simp [Nat.stirlingSecond_eq_zero_of_lt (show 1 < k+1+1 by omega)]
  | succ n ih =>
    rw [recur, ih, Nat.stirlingSecond_succ_succ]
    congr 1
    cases k with
    | zero =>
      haveI : IsEmpty {r : Rook n // (freeRows r).card + 1 = 0} := ⟨fun r => Nat.succ_ne_zero _ r.property⟩
      simp
    | succ k =>
      rw [← ih]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by omega)


private abbrev UR {n : ℕ} (r : Rook n) := {i : Fin n // r.val i = none}
private abbrev UC {n : ℕ} (r : Rook n) := {j : Fin n // ¬ ∃ i, r.val i = some j}
private abbrev Ext {n : ℕ} (r : Rook n) :=
  {p : Equiv.Perm (Fin n) // ∀ i j, r.val i = some j → p i = j}

set_option maxHeartbeats 60000 in
private def rooksOf {n : ℕ} (w : {w : Equiv.Perm (Fin n) × (Fin n → Bool) // InInterval w}) : Rook n :=
  ⟨fun i => if w.val.2 i then some (w.val.1 i) else none, by
    constructor
    · intro i j hj
      change (if w.val.2 i = true then some (w.val.1 i) else none) = some j at hj
      by_cases h : w.val.2 i = true
      · have he : w.val.1 i = j := by simpa [h] using hj
        exact he ▸ w.property i h
      · simp [h] at hj
    · intro i i' j hi hi'
      dsimp only at hi hi'
      split at hi <;> split at hi' <;> simp_all
      exact w.val.1.injective (hi.trans hi'.symm)⟩

set_option maxHeartbeats 60000 in
private def fromRooks {n : ℕ} (r : Rook n) (p : Ext r) :
    {w : Equiv.Perm (Fin n) × (Fin n → Bool) // InInterval w} :=
  ⟨(p.val, fun i => (r.val i).isSome), by
    intro i h
    change (r.val i).isSome = true at h
    cases hi : r.val i with
    | none => simp [hi] at h
    | some j => exact (p.property i j hi).symm ▸ r.property.1 i j hi⟩

set_option maxHeartbeats 60000 in
private theorem rooksOf_back {n : ℕ} (r : Rook n) (p : Ext r) : rooksOf (fromRooks r p) = r := by
  apply Subtype.ext; funext i
  change (if (r.val i).isSome then some (p.val i) else none) = r.val i
  cases hi : r.val i with
  | none => simp
  | some j => simpa using p.property i j hi

set_option maxHeartbeats 60000 in
private def signedEquiv (n : ℕ) :
    {w : Equiv.Perm (Fin n) × (Fin n → Bool) // InInterval w} ≃ (Σ r : Rook n, Ext r) where
  toFun w := ⟨rooksOf w, ⟨w.val.1, by
    intro i j h
    change (if w.val.2 i then some (w.val.1 i) else none) = some j at h
    split at h <;> simpa using h⟩⟩
  invFun p := fromRooks p.1 p.2
  left_inv w := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    funext i
    change (if w.val.2 i then some (w.val.1 i) else none).isSome = w.val.2 i
    cases w.val.2 i <;> rfl
  right_inv := by
    rintro ⟨r,p⟩
    apply Sigma.ext (rooksOf_back r p)
    have h : ∀ (a b : Rook n) (e : a = b) (u : Ext a) (v : Ext b), u.val = v.val → HEq u v := by
      intro a b e u v huv
      subst b
      exact heq_of_eq (Subtype.ext huv)
    exact h _ _ (rooksOf_back r p) _ _ rfl

set_option maxHeartbeats 60000 in
private noncomputable def restrictP {n : ℕ} (r : Rook n) (p : Ext r) : UR r ≃ UC r :=
  Equiv.ofBijective (fun i => ⟨p.val i.val, by
    rintro ⟨j,hj⟩
    have he := p.val.injective (p.property _ _ hj)
    subst j
    simp [i.property] at hj⟩) (by
    constructor
    · intro i i' h
      exact Subtype.ext (p.val.injective (congrArg Subtype.val h))
    · intro j
      let i := p.val.symm j.val
      have he : p.val i = j.val := p.val.apply_symm_apply _
      have hi : r.val i = none := by
        cases hz : r.val i with
        | none => rfl
        | some k =>
          have hk := p.property _ _ hz
          exact (j.property ⟨i, hz.trans (congrArg some (hk.symm.trans he))⟩).elim
      exact ⟨⟨i,hi⟩, Subtype.ext he⟩)

set_option maxHeartbeats 60000 in
private noncomputable def occEquiv {n : ℕ} (r : Rook n) :
    {i : Fin n // ¬ r.val i = none} ≃ {j : Fin n // ¬ ¬ ∃ i, r.val i = some j} :=
  Equiv.ofBijective (fun x => ⟨(r.val x.val).get (Option.isSome_iff_ne_none.mpr x.property),
    fun h => h ⟨x.val, (Option.some_get _).symm⟩⟩) (by
      constructor
      · intro x y h
        apply Subtype.ext
        have h' := congrArg Subtype.val h
        dsimp at h'
        exact r.property.2 _ _ _ ((Option.some_get _).symm) (by rw [h']; exact (Option.some_get _).symm)
      · classical
        intro j
        obtain ⟨i,hi⟩ := not_not.mp j.property
        exact ⟨⟨i, by simp [hi]⟩, Subtype.ext (by simp [hi])⟩)

set_option maxHeartbeats 60000 in
private noncomputable def extendP {n : ℕ} (r : Rook n) (e : UR r ≃ UC r) : Ext r := by
  classical
  let a := Equiv.sumCompl (fun i : Fin n => r.val i = none)
  let b := Equiv.sumCompl (fun j : Fin n => ¬ ∃ i, r.val i = some j)
  refine ⟨a.symm.trans ((Equiv.sumCongr e (occEquiv r)).trans b), ?_⟩
  intro i j h
  simp [a, b, Equiv.sumCompl, h, occEquiv]
  change (r.val i).get _ = j
  simp [h]

set_option maxHeartbeats 60000 in
private noncomputable def extensionEquiv {n : ℕ} (r : Rook n) : Ext r ≃ (UR r ≃ UC r) where
  toFun := restrictP r
  invFun := extendP r
  left_inv p := by
    classical
    apply Subtype.ext; apply Equiv.ext; intro i
    cases h : r.val i with
    | none =>
      simp [extendP, Equiv.sumCompl, h, restrictP]
      rfl
    | some j =>
      have h₁ := p.property i j h
      have h₂ := (extendP r (restrictP r p)).property i j h
      exact h₂.trans h₁.symm
  right_inv e := by
    classical
    apply Equiv.ext; intro i
    apply Subtype.ext
    simp [extendP, Equiv.sumCompl, i.property, restrictP]

set_option maxHeartbeats 60000 in
private theorem complete_count {n : ℕ} (r : Rook n) : Nat.card (Ext r) = (freeRows r).card.factorial := by
  classical
  have h₁ : Fintype.card (UR r) = (freeRows r).card := by rw [Fintype.card_subtype]; rfl
  have h₂ : Fintype.card (UC r) = (freeCols r).card := by rw [Fintype.card_subtype]; rfl
  let e : UR r ≃ UC r := Fintype.equivOfCardEq (by rw [h₁, h₂, free_same])
  let E : (UR r ≃ UC r) ≃ Equiv.Perm (UR r) :=
    ⟨fun p => p.trans e.symm, fun p => p.trans e, by intro p; apply Equiv.ext; intro i; simp, by intro p; apply Equiv.ext; intro i; simp⟩
  rw [Nat.card_congr ((extensionEquiv r).trans E), Nat.card_perm, Nat.card_eq_fintype_card, h₁]

set_option maxHeartbeats 60000 in
private def groupRooks (n : ℕ) : Rook n ≃ (Σ k : Fin (n+1), Fiber n k.val) where
  toFun r := ⟨⟨(freeRows r).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (freeRows r))⟩, ⟨r,rfl⟩⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,r,hr⟩
    dsimp at hr
    subst k
    rfl

end OMA.S_mo_359686

open OMA.S_mo_359686 in
set_option maxHeartbeats 60000 in
theorem OMA.solution : type_of% @OMA.S_mo_359686.main := by
  classical
  intro g
  rw [Nat.card_congr (signedEquiv g), Nat.card_sigma]
  have h : ∀ r : Rook g, Nat.card (Ext r) = (freeRows r).card.factorial := complete_count
  simp_rw [h]
  rw [← (groupRooks g).symm.sum_comp (fun r : Rook g => (freeRows r).card.factorial)]
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have hh : ∀ r : Fiber g k.val, (freeRows ((groupRooks g).symm ⟨k,r⟩)).card = k.val :=
    fun r => r.property
  simp_rw [hh]
  simp [← Nat.card_eq_fintype_card, count_rooks, mul_comm]
