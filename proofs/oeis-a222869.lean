import OMAStatements.S_oeis_a222869

namespace OMA.S_oeis_a222869

open PowerSeries Finset


instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance


instance {R C K : ℕ} : DecidablePred (@Cond R C K) := fun x => by
  unfold Cond; infer_instance


/-! ## Rows -/

/-- Inside the row r, entries two columns apart differ. -/
def hrow (r : Fin 3 → Fin 6) : Prop := ∀ j j' : Fin 3, j'.val = j.val + 2 → r j ≠ r j'

/-- The row s below r, if any: the entries of r and t in adjacent columns differ. -/
def okBelow (r : Fin 3 → Fin 6) (s : Option (Fin 3 → Fin 6)) : Prop :=
  match s with
  | none => True
  | some t => ∀ j j' : Fin 3, (j'.val = j.val + 1 ∨ j.val = j'.val + 1) → r j ≠ t j'

/-- The rows q and s two apart, if both exist: the entries in the same column differ. -/
def okTwo (q s : Option (Fin 3 → Fin 6)) : Prop :=
  match q, s with
  | some p, some t => ∀ j, p j ≠ t j
  | _, _ => True

/-- The condition on the row r with the row q above it and the row s below it. -/
def rowCond (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (s : Option (Fin 3 → Fin 6)) : Prop :=
  hrow r ∧ okBelow r s ∧ okTwo q s

instance : DecidablePred hrow := fun r => by unfold hrow; infer_instance

instance (r : Fin 3 → Fin 6) (s : Option (Fin 3 → Fin 6)) : Decidable (okBelow r s) := by
  unfold okBelow; split <;> infer_instance

instance (q s : Option (Fin 3 → Fin 6)) : Decidable (okTwo q s) := by
  unfold okTwo; split <;> infer_instance

instance (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (s : Option (Fin 3 → Fin 6)) : Decidable (rowCond q r s) := by
  unfold rowCond; infer_instance

/-! ## Values introduced in row major order, after the values below c -/

/-- The values below c count as introduced before the array; every other value below an entry
occurs at an earlier position in row major order. -/
def RGSfrom {R C K : ℕ} (c : ℕ) (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → u.val < c ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} (c : ℕ) : DecidablePred (@RGSfrom R C K c) := fun x => by
  unfold RGSfrom; infer_instance

/-- The same for one row. -/
def rowRgs {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : Prop :=
  ∀ j, ∀ u : Fin K, u < r j → u.val < c ∨ ∃ j', j' < j ∧ r j' = u

instance {C K : ℕ} (c : ℕ) : DecidablePred (@rowRgs C K c) := fun r => by
  unfold rowRgs; infer_instance

/-- The number of values introduced after the row r, when c were introduced before it. -/
def newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : ℕ := max c (univ.sup fun j => (r j).val + 1)

lemma lt_newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (u : ℕ) :
    u < newc c r ↔ u < c ∨ ∃ j, u ≤ (r j).val := by
  unfold newc
  rw [lt_max_iff, Finset.lt_sup_iff]
  simp

lemma newc_le {C K : ℕ} (c : ℕ) (hc : c ≤ K) (r : Fin C → Fin K) : newc c r ≤ K :=
  max_le hc (Finset.sup_le fun j _ => (r j).isLt)

lemma rmn_iff {R C K : ℕ} (x : Fin R → Fin C → Fin K) : RowMajorNew x ↔ RGSfrom 0 x := by
  unfold RowMajorNew RGSfrom
  simp only [Nat.not_lt_zero, false_or]

lemma RGSfrom_one {C K : ℕ} (c : ℕ) (f : Fin 1 → Fin C → Fin K) : RGSfrom c f ↔ rowRgs c (f 0) := by
  constructor
  · intro H j u hu
    rcases H 0 j u hu with h | ⟨i', j', hb, he⟩
    · exact Or.inl h
    · right
      have hi : i' = 0 := Fin.fin_one_eq_zero i'
      subst hi
      rcases hb with hb | ⟨_, hj⟩
      · exact absurd hb (lt_irrefl _)
      · exact ⟨j', hj, he⟩
  · intro H i j u hu
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rcases H j u hu with h | ⟨j', hj, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, he⟩

lemma RGSfrom_cons {n C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (h : Fin (n + 1) → Fin C → Fin K) :
    RGSfrom c (Fin.cons r h : Fin (n + 2) → Fin C → Fin K) ↔
      rowRgs c r ∧ RGSfrom (newc c r) h := by
  constructor
  · intro H
    refine ⟨fun j u hu => ?_, fun i j u hu => ?_⟩
    · rcases H 0 j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · exact Or.inl h1
      · right
        rcases hb with hb | ⟨rfl, hj⟩
        · exact absurd hb (Fin.not_lt_zero _)
        · exact ⟨j', hj, by simpa using he⟩
    · rcases H i.succ j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · left
        rw [lt_newc]
        exact Or.inl h1
      · induction i' using Fin.cases with
        | zero =>
          left
          rw [lt_newc]
          right
          refine ⟨j', ?_⟩
          simp only [Fin.cons_zero] at he
          rw [he]
        | succ i'' =>
          right
          refine ⟨i'', j', ?_, by simpa using he⟩
          rcases hb with hb | ⟨hb, hj⟩
          · exact Or.inl (Fin.succ_lt_succ_iff.mp hb)
          · exact Or.inr ⟨Fin.succ_injective _ hb, hj⟩
  · rintro ⟨H0, H⟩ i j u hu
    induction i using Fin.cases with
    | zero =>
      rcases H0 j u (by simpa using hu) with h1 | ⟨j', hj, he⟩
      · exact Or.inl h1
      · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, by simpa using he⟩
    | succ i =>
      rcases H i j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · rw [lt_newc] at h1
        rcases h1 with h1 | ⟨j', hj'⟩
        · exact Or.inl h1
        · rcases Nat.lt_or_eq_of_le hj' with hlt | heq
          · rcases H0 j' u hlt with h2 | ⟨j'', _, he⟩
            · exact Or.inl h2
            · exact Or.inr ⟨0, j'', Or.inl (Fin.succ_pos _), by simpa using he⟩
          · exact Or.inr ⟨0, j', Or.inl (Fin.succ_pos _), by simpa using (Fin.ext heq).symm⟩
      · right
        refine ⟨i'.succ, j', ?_, by simpa using he⟩
        rcases hb with hb | ⟨rfl, hj⟩
        · exact Or.inl (Fin.succ_lt_succ_iff.mpr hb)
        · exact Or.inr ⟨rfl, hj⟩


/-! ## Rows with the row above and the row below -/

/-- The row above row i of g: q for the first row, g (i - 1) otherwise. -/
def prevRow {n : ℕ} (q : Option (Fin 3 → Fin 6)) (g : Fin n → Fin 3 → Fin 6) (i : Fin n) : Option (Fin 3 → Fin 6) :=
  match i with
  | ⟨0, _⟩ => q
  | ⟨k + 1, h⟩ => some (g ⟨k, Nat.lt_of_succ_lt h⟩)

/-- The row below row i of g, none for the last row. -/
def nextRow {n : ℕ} (g : Fin n → Fin 3 → Fin 6) (i : Fin n) : Option (Fin 3 → Fin 6) :=
  if h : i.val + 1 < n then some (g ⟨i.val + 1, h⟩) else none

/-- Every row of g satisfies the condition with the rows above and below it; q is the row above
the first row. -/
def ValidFrom {n : ℕ} (q : Option (Fin 3 → Fin 6)) (g : Fin n → Fin 3 → Fin 6) : Prop :=
  ∀ i, rowCond (prevRow q g i) (g i) (nextRow g i)

instance {n : ℕ} (q : Option (Fin 3 → Fin 6)) : DecidablePred (@ValidFrom n q) := fun g => by
  unfold ValidFrom; infer_instance

lemma validFrom_one (q : Option (Fin 3 → Fin 6)) (g : Fin 1 → Fin 3 → Fin 6) :
    ValidFrom q g ↔ rowCond q (g 0) none := by
  constructor
  · intro h
    exact h 0
  · intro h i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact h

lemma prevRow_cons_zero {n : ℕ} (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (h : Fin (n + 1) → Fin 3 → Fin 6) :
    prevRow q (Fin.cons r h : Fin (n + 2) → Fin 3 → Fin 6) 0 = q := rfl

lemma prevRow_cons_succ {n : ℕ} (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (h : Fin (n + 1) → Fin 3 → Fin 6)
    (k : Fin (n + 1)) :
    prevRow q (Fin.cons r h : Fin (n + 2) → Fin 3 → Fin 6) k.succ = prevRow (some r) h k := by
  rcases k with ⟨_ | j, hk⟩ <;> rfl

lemma nextRow_cons_zero {n : ℕ} (r : Fin 3 → Fin 6) (h : Fin (n + 1) → Fin 3 → Fin 6) :
    nextRow (Fin.cons r h : Fin (n + 2) → Fin 3 → Fin 6) 0 = some (h 0) := by
  unfold nextRow
  rw [dif_pos (by simp)]
  rfl

lemma nextRow_cons_succ {n : ℕ} (r : Fin 3 → Fin 6) (h : Fin (n + 1) → Fin 3 → Fin 6) (k : Fin (n + 1)) :
    nextRow (Fin.cons r h : Fin (n + 2) → Fin 3 → Fin 6) k.succ = nextRow h k := by
  unfold nextRow
  by_cases hk : k.val + 1 < n + 1
  · rw [dif_pos (by simp; omega), dif_pos hk]
    rfl
  · rw [dif_neg (by simp; omega), dif_neg hk]

lemma validFrom_cons {n : ℕ} (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (h : Fin (n + 1) → Fin 3 → Fin 6) :
    ValidFrom q (Fin.cons r h : Fin (n + 2) → Fin 3 → Fin 6) ↔
      rowCond q r (some (h 0)) ∧ ValidFrom (some r) h := by
  unfold ValidFrom
  rw [Fin.forall_fin_succ]
  simp only [prevRow_cons_zero, prevRow_cons_succ, nextRow_cons_zero, nextRow_cons_succ,
    Fin.cons_zero, Fin.cons_succ]

/-! ## Counting by the first row -/

/-- W(n, q, r, c): arrays with n + 1 rows, first row r with the row q above it, every row
satisfying the condition, values introduced in row major order after the values below c. -/
def W (n : ℕ) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 3 → Fin 6)).filter
    (fun g => ValidFrom q g ∧ RGSfrom c g ∧ g 0 = r)).card

lemma W_zero (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) :
    W 0 q r c = if rowCond q r none ∧ rowRgs c r then 1 else 0 := by
  unfold W
  split_ifs with hr
  · rw [Finset.card_eq_one]
    refine ⟨fun _ => r, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hf⟩
      funext i
      rw [Fin.fin_one_eq_zero i, hf]
    · rintro rfl
      exact ⟨(validFrom_one q _).2 hr.1, (RGSfrom_one c _).2 hr.2, rfl⟩
  · rw [Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hv, hR, h0⟩
    apply hr
    rw [← h0]
    exact ⟨(validFrom_one q f).1 hv, (RGSfrom_one c f).1 hR⟩

/-- Prepending the row r to an array with n + 1 rows. -/
def consEmb (n : ℕ) (r : Fin 3 → Fin 6) :
    (Fin (n + 1) → Fin 3 → Fin 6) ↪ (Fin (n + 2) → Fin 3 → Fin 6) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Fin 3 → Fin 6) (g : Fin (n + 1) → Fin 3 → Fin 6) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) :
    W (n + 1) q r c = if rowRgs c r then
      ∑ s : Fin 3 → Fin 6, (if rowCond q r (some s) then W n (some r) s (newc c r) else 0) else 0 := by
  have e : ((univ : Finset (Fin (n + 2) → Fin 3 → Fin 6)).filter
      (fun f => ValidFrom q f ∧ RGSfrom c f ∧ f 0 = r)) =
      (((univ : Finset (Fin (n + 1) → Fin 3 → Fin 6)).filter
        (fun g => (rowRgs c r ∧ rowCond q r (g 0)) ∧ ValidFrom (some r) g ∧
          RGSfrom (newc c r) g)).map (consEmb n r)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, hR, h0⟩
      refine ⟨Fin.tail f, ?_, ?_⟩
      · have hf : f = Fin.cons r (Fin.tail f) := by
          rw [← h0]; exact (Fin.cons_self_tail f).symm
        rw [hf, validFrom_cons] at hv
        rw [hf, RGSfrom_cons] at hR
        exact ⟨⟨hR.1, hv.1⟩, hv.2, hR.2⟩
      · rw [← h0]; exact Fin.cons_self_tail f
    · rintro ⟨g, ⟨⟨h1, h2⟩, hg, hR⟩, rfl⟩
      exact ⟨(validFrom_cons q r g).2 ⟨h2, hg⟩, (RGSfrom_cons c r g).2 ⟨h1, hR⟩, by simp⟩
  unfold W
  rw [e, Finset.card_map]
  split_ifs with hrc
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with hrs
    · congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hg⟩, h0⟩
        exact ⟨hg.1, hg.2, h0⟩
      · rintro ⟨hg, hR, h0⟩
        exact ⟨⟨⟨hrc, by rw [h0]; exact hrs⟩, hg, hR⟩, h0⟩
    · rw [Finset.card_eq_zero]
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨_, h2⟩, _⟩, h0⟩
      exact hrs (by rw [← h0]; exact h2)
  · rw [Finset.card_eq_zero]
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1, _⟩, _⟩
    exact hrc h1

/-! ## Renaming the values introduced before a row

W(n, q, r, c) does not change when the values below c are permuted among themselves in all rows at
once (the values from c on, which the array still has to introduce in order, stay fixed). The
kernel checks with a row above p then run only over the pairs with p 0 = 0 (`ren` exchanges the
values p 0 and 0). -/

/-- σ fixes every value from c on. -/
def FixFrom (c : ℕ) (σ : Equiv.Perm (Fin 6)) : Prop := ∀ v : Fin 6, c ≤ v.val → σ v = v

lemma fixFrom_lt (c : ℕ) (σ : Equiv.Perm (Fin 6)) (h : FixFrom c σ) (v : Fin 6)
    (hv : v.val < c) : (σ v).val < c := by
  by_contra hc
  push_neg at hc
  have h1 : σ (σ v) = σ v := h (σ v) hc
  have h2 : σ v = v := σ.injective h1
  rw [h2] at hc
  omega

lemma fixFrom_symm (c : ℕ) (σ : Equiv.Perm (Fin 6)) (h : FixFrom c σ) : FixFrom c σ.symm := by
  intro v hv
  rw [Equiv.symm_apply_eq]
  exact (h v hv).symm

lemma RGSfrom_perm {R : ℕ} (c : ℕ) (σ : Equiv.Perm (Fin 6)) (h : FixFrom c σ)
    (g : Fin R → Fin 3 → Fin 6) (H : RGSfrom c g) : RGSfrom c (fun i j => σ (g i j)) := by
  intro i j u hu
  by_cases huc : u.val < c
  · exact Or.inl huc
  · push_neg at huc
    have hv : c ≤ (g i j).val := by
      by_contra hv
      push_neg at hv
      have h1 := fixFrom_lt c σ h (g i j) hv
      have h2 : u.val < (σ (g i j)).val := hu
      omega
    have hσv : σ (g i j) = g i j := h _ hv
    have hu' : u < g i j := by
      have h2 : u.val < (σ (g i j)).val := hu
      rw [hσv] at h2
      exact h2
    rcases H i j u hu' with h1 | ⟨i', j', hb, he⟩
    · omega
    · right
      refine ⟨i', j', hb, ?_⟩
      show σ (g i' j') = u
      rw [he]
      exact h u huc

/-- The row r with σ applied to its entries. -/
def mapRow (σ : Equiv.Perm (Fin 6)) (r : Fin 3 → Fin 6) : Fin 3 → Fin 6 := fun j => σ (r j)

lemma mapRow_symm_apply (σ : Equiv.Perm (Fin 6)) (r : Fin 3 → Fin 6) : mapRow σ (mapRow σ.symm r) = r := by
  funext j
  simp [mapRow]

lemma mapRow_apply_symm (σ : Equiv.Perm (Fin 6)) (r : Fin 3 → Fin 6) : mapRow σ.symm (mapRow σ r) = r := by
  funext j
  simp [mapRow]

lemma prevRow_map {n : ℕ} (σ : Equiv.Perm (Fin 6)) (q : Option (Fin 3 → Fin 6)) (g : Fin n → Fin 3 → Fin 6)
    (i : Fin n) :
    prevRow (q.map (mapRow σ)) (fun i => mapRow σ (g i)) i = (prevRow q g i).map (mapRow σ) := by
  rcases i with ⟨_ | k, h⟩ <;> rfl

lemma nextRow_map {n : ℕ} (σ : Equiv.Perm (Fin 6)) (g : Fin n → Fin 3 → Fin 6) (i : Fin n) :
    nextRow (fun i => mapRow σ (g i)) i = (nextRow g i).map (mapRow σ) := by
  unfold nextRow
  split_ifs <;> rfl

lemma rowCond_perm (σ : Equiv.Perm (Fin 6)) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6)
    (s : Option (Fin 3 → Fin 6)) :
    rowCond (q.map (mapRow σ)) (mapRow σ r) (s.map (mapRow σ)) ↔ rowCond q r s := by
  rcases q with _ | p <;> rcases s with _ | t <;> simp [rowCond, hrow, okBelow, okTwo, mapRow]

lemma validFrom_perm {n : ℕ} (σ : Equiv.Perm (Fin 6)) (q : Option (Fin 3 → Fin 6)) (g : Fin n → Fin 3 → Fin 6) :
    ValidFrom (q.map (mapRow σ)) (fun i => mapRow σ (g i)) ↔ ValidFrom q g := by
  unfold ValidFrom
  simp only [prevRow_map, nextRow_map, rowCond_perm]

lemma W_perm (σ : Equiv.Perm (Fin 6)) (c : ℕ) (hσ : FixFrom c σ) (n : ℕ) (q : Option (Fin 3 → Fin 6))
    (r : Fin 3 → Fin 6) : W n (q.map (mapRow σ)) (mapRow σ r) c = W n q r c := by
  have hv : ∀ g : Fin (n + 1) → Fin 3 → Fin 6,
      ValidFrom (q.map (mapRow σ)) g ↔ ValidFrom q (fun i => mapRow σ.symm (g i)) := by
    intro g
    have h := validFrom_perm σ q (fun i => mapRow σ.symm (g i))
    simp only [mapRow_symm_apply] at h
    exact h
  unfold W
  refine Finset.card_bij' (fun g _ => fun i => mapRow σ.symm (g i))
    (fun g _ => fun i => mapRow σ (g i)) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨(hv g).1 h1, RGSfrom_perm c σ.symm (fixFrom_symm c σ hσ) g h2, ?_⟩
    show mapRow σ.symm (g 0) = r
    rw [h3, mapRow_apply_symm]
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨(validFrom_perm σ q g).2 h1, RGSfrom_perm c σ hσ g h2, ?_⟩
    show mapRow σ (g 0) = mapRow σ r
    rw [h3]
  · intro g _
    funext i
    exact mapRow_symm_apply σ (g i)
  · intro g _
    funext i
    exact mapRow_apply_symm σ (g i)

/-- The swap of the values a and b, by cases (the kernel evaluates it faster than `Equiv.swap`). -/
def swV (a b v : Fin 6) : Fin 6 := if v = a then b else if v = b then a else v

/-- The pair (p, r) with the values p 0 and 0 exchanged in both rows when p 0 is below c. -/
def ren (c : ℕ) (p r : Fin 3 → Fin 6) : (Fin 3 → Fin 6) × (Fin 3 → Fin 6) :=
  if (p 0).val < c then (fun j => swV (p 0) 0 (p j), fun j => swV (p 0) 0 (r j)) else (p, r)

lemma W_ren (n c : ℕ) (p r : Fin 3 → Fin 6) : W n (some (ren c p r).1) (ren c p r).2 c = W n (some p) r c := by
  unfold ren
  split_ifs with h
  · have hσ : FixFrom c (Equiv.swap (p 0) 0) := by
      intro v hv
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e
        rw [e] at hv
        omega
      · intro e
        rw [e] at hv
        simp at hv
        omega
    have e2 : ((fun j => swV (p 0) 0 (p j)), (fun j => swV (p 0) 0 (r j))) =
        (mapRow (Equiv.swap (p 0) 0) p, mapRow (Equiv.swap (p 0) 0) r) := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        simp only [swV, mapRow, Equiv.swap_apply_def]
    rw [e2]
    exact W_perm _ c hσ n (some p) r
  · rfl

lemma ren_zero (c : ℕ) (p r : Fin 3 → Fin 6) (h : (p 0).val < c) : (ren c p r).1 0 = 0 := by
  unfold ren
  rw [if_pos h]
  simp [swV]

lemma ren_lt (c : ℕ) (p r : Fin 3 → Fin 6) (hp : ∀ j, (p j).val < c) : ∀ j, ((ren c p r).1 j).val < c := by
  intro j
  unfold ren
  rw [if_pos (hp 0)]
  show (swV (p 0) 0 (p j)).val < c
  unfold swV
  split_ifs with h1 h2
  · show 0 < c
    have := hp 0
    omega
  · exact hp 0
  · exact hp j

/-- `ren` applies one permutation to both rows. -/
lemma ren_eq (c : ℕ) (p r : Fin 3 → Fin 6) :
    ∃ σ : Equiv.Perm (Fin 6), ren c p r = (mapRow σ p, mapRow σ r) := by
  unfold ren
  split_ifs with h
  · refine ⟨Equiv.swap (p 0) 0, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩ <;>
      simp only [swV, mapRow, Equiv.swap_apply_def]
  · exact ⟨Equiv.refl _, rfl⟩

/-! ## Renaming the row above in order of first occurrence

`sigP c p` renames the values of the row above p that are below c in order of first occurrence (one
swap per cell, fixing every value from c on); it depends on p alone. `tauV` is the same map by
cases, for the kernel. -/

/-- The swap of v with the label m (mod 6) when v is below c and not below the label; the
identity otherwise. -/
def sw (c m : ℕ) (v : Fin 6) : Equiv.Perm (Fin 6) :=
  if v.val < c ∧ m % 6 ≤ v.val then Equiv.swap v ⟨m % 6, Nat.mod_lt _ (by norm_num)⟩
  else Equiv.refl _

lemma sw_fix (c m : ℕ) (v : Fin 6) : FixFrom c (sw c m v) := by
  intro u hu
  unfold sw
  split_ifs with h
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · intro e
      rw [e] at hu
      omega
    · intro e
      rw [e] at hu
      simp at hu
      omega
  · rfl

lemma fixFrom_mul (c : ℕ) (σ τ : Equiv.Perm (Fin 6)) (hσ : FixFrom c σ) (hτ : FixFrom c τ) :
    FixFrom c (σ * τ) := by
  intro v hv
  rw [Equiv.Perm.mul_apply, hτ v hv, hσ v hv]

/-- The next label after a step whose cell now holds v. -/
def nextMv (c m : ℕ) (v : Fin 6) : ℕ :=
  if v.val < c ∧ v.val = m % 6 then m + 1 else m

/-- The renaming of the row above p. -/
def sigP (c : ℕ) (p : Fin 3 → Fin 6) : Equiv.Perm (Fin 6) :=
  let s1 := sw c 0 (p 0)
  let m1 := nextMv c 0 (s1 (p 0))
  let s2 := sw c m1 (s1 (p 1))
  let m2 := nextMv c m1 (s2 (s1 (p 1)))
  let s3 := sw c m2 (s2 (s1 (p 2)))
  s3 * s2 * s1

lemma sigP_fix (c : ℕ) (p : Fin 3 → Fin 6) : FixFrom c (sigP c p) := by
  unfold sigP
  exact fixFrom_mul c _ _ (fixFrom_mul c _ _ (sw_fix _ _ _) (sw_fix _ _ _)) (sw_fix _ _ _)

/-- `sw` by cases. -/
def swIfV (c m : ℕ) (a v : Fin 6) : Fin 6 :=
  if a.val < c ∧ m % 6 ≤ a.val then swV a ⟨m % 6, Nat.mod_lt _ (by norm_num)⟩ v else v

lemma sw_apply_eq (c m : ℕ) (a v : Fin 6) : sw c m a v = swIfV c m a v := by
  unfold sw swIfV
  split_ifs with h
  · rw [Equiv.swap_apply_def]
    rfl
  · rfl

/-- `sigP` by cases. -/
def tauV (c : ℕ) (p : Fin 3 → Fin 6) (v : Fin 6) : Fin 6 :=
  let a1 := (p 0)
  let m1 := nextMv c 0 (swIfV c 0 a1 a1)
  let a2 := (swIfV c 0 a1 (p 1))
  let m2 := nextMv c m1 (swIfV c m1 a2 a2)
  let a3 := (swIfV c m1 a2 (swIfV c 0 a1 (p 2)))
  swIfV c m2 a3 (swIfV c m1 a2 (swIfV c 0 a1 v))

lemma tauV_eq (c : ℕ) (p : Fin 3 → Fin 6) (v : Fin 6) : tauV c p v = sigP c p v := by
  unfold tauV sigP
  simp only [Equiv.Perm.mul_apply, sw_apply_eq]

/-- The pair with both rows renamed by the renaming of the row above. -/
def renP (c : ℕ) (p r : Fin 3 → Fin 6) : (Fin 3 → Fin 6) × (Fin 3 → Fin 6) :=
  (fun j => tauV c p (p j), fun j => tauV c p (r j))

lemma renP_eq (c : ℕ) (p r : Fin 3 → Fin 6) :
    renP c p r = (mapRow (sigP c p) p, mapRow (sigP c p) r) := by
  unfold renP mapRow
  simp only [tauV_eq]

lemma W_renP (n c : ℕ) (p r : Fin 3 → Fin 6) :
    W n (some (renP c p r).1) (renP c p r).2 c = W n (some p) r c := by
  rw [renP_eq]
  exact W_perm _ c (sigP_fix c p) n (some p) r

/-- The row above is renamed to itself. -/
def isCanonP (c : ℕ) (p : Fin 3 → Fin 6) : Bool :=
  decide (tauV c p (p 0) = p 0) &&
    decide (tauV c p (p 1) = p 1) &&
    decide (tauV c p (p 2) = p 2)

lemma nextRow_eq {R : ℕ} (x : Fin R → Fin 3 → Fin 6) (i i' : Fin R) (h : i'.val = i.val + 1) :
    nextRow x i = some (x i') := by
  unfold nextRow
  rw [dif_pos (by omega)]
  have e : (⟨i.val + 1, by omega⟩ : Fin R) = i' := Fin.ext h.symm
  rw [e]

lemma nextRow_none {R : ℕ} (x : Fin R → Fin 3 → Fin 6) (i : Fin R) (h : ¬ i.val + 1 < R) :
    nextRow x i = none := by
  unfold nextRow
  rw [dif_neg h]

lemma prevRow_eq {R : ℕ} (q : Option (Fin 3 → Fin 6)) (x : Fin R → Fin 3 → Fin 6) (i i' : Fin R)
    (h : i.val = i'.val + 1) : prevRow q x i = some (x i') := by
  rcases i with ⟨_ | k, hi⟩
  · simp at h
  · have e : (⟨k, Nat.lt_of_succ_lt hi⟩ : Fin R) = i' := Fin.ext (by simp only [Fin.val_mk] at h ⊢; omega)
    show some (x ⟨k, Nat.lt_of_succ_lt hi⟩) = some (x i')
    rw [e]

lemma cond_iff {R : ℕ} (x : Fin R → Fin 3 → Fin 6) : Cond x ↔ ValidFrom none x := by
  unfold Cond ValidFrom rowCond
  constructor
  · intro H i
    refine ⟨fun j j' hj => H i i j j' (by omega), ?_, ?_⟩
    · by_cases hlt : i.val + 1 < R
      · rw [nextRow_eq x i ⟨i.val + 1, hlt⟩ rfl]
        intro j j' hj
        exact H i ⟨i.val + 1, hlt⟩ j j'
          (by show (i.val - (i.val + 1)) + ((i.val + 1) - i.val) + ((j.val - j'.val) + (j'.val - j.val)) = 2; omega)
      · rw [nextRow_none x i hlt]
        trivial
    · rcases i with ⟨_ | k, hi⟩
      · trivial
      · by_cases hlt : k + 1 + 1 < R
        · rw [prevRow_eq none x ⟨k + 1, hi⟩ ⟨k, by omega⟩ rfl,
            nextRow_eq x ⟨k + 1, hi⟩ ⟨k + 1 + 1, hlt⟩ rfl]
          intro j
          exact H ⟨k, by omega⟩ ⟨k + 1 + 1, hlt⟩ j j
            (by show (k - (k + 1 + 1)) + ((k + 1 + 1) - k) + ((j.val - j.val) + (j.val - j.val)) = 2; omega)
        · rw [nextRow_none x ⟨k + 1, hi⟩ hlt]
          cases prevRow none x ⟨k + 1, hi⟩ <;> trivial
  · intro V i i' j j' hd
    have hc : (i'.val = i.val ∧ (j'.val = j.val + 2 ∨ j.val = j'.val + 2)) ∨
        (i'.val = i.val + 1 ∧ (j'.val = j.val + 1 ∨ j.val = j'.val + 1)) ∨
        (i.val = i'.val + 1 ∧ (j'.val = j.val + 1 ∨ j.val = j'.val + 1)) ∨
        (i'.val = i.val + 2 ∧ j'.val = j.val) ∨ (i.val = i'.val + 2 ∧ j'.val = j.val) := by omega
    rcases hc with ⟨hi, hj | hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [show i' = i from Fin.ext hi]
      exact (V i).1 j j' hj
    · rw [show i' = i from Fin.ext hi]
      exact fun h => (V i).1 j' j hj h.symm
    · have hb := (V i).2.1
      rw [nextRow_eq x i i' hi] at hb
      exact hb j j' hj
    · have hb := (V i').2.1
      rw [nextRow_eq x i' i hi] at hb
      exact fun h => hb j' j (by omega) h.symm
    · have hm : i.val + 1 < R := by omega
      have hb := (V ⟨i.val + 1, hm⟩).2.2
      rw [prevRow_eq none x ⟨i.val + 1, hm⟩ i rfl,
        nextRow_eq x ⟨i.val + 1, hm⟩ i' (by show i'.val = i.val + 1 + 1; omega)] at hb
      rw [show j' = j from Fin.ext hj]
      exact hb j
    · have hm : i'.val + 1 < R := by omega
      have hb := (V ⟨i'.val + 1, hm⟩).2.2
      rw [prevRow_eq none x ⟨i'.val + 1, hm⟩ i' rfl,
        nextRow_eq x ⟨i'.val + 1, hm⟩ i (by show i.val = i'.val + 1 + 1; omega)] at hb
      rw [show j' = j from Fin.ext hj]
      exact fun h => hb j h.symm

/-! ## Kernel form of the transfer -/

lemma sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin 6) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 6, f s = ∑ x : Fin 6, ∑ t : Fin m → Fin 6, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 6).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma sum_row (f : (Fin 3 → Fin 6) → ℕ) :
    ∑ s : Fin 3 → Fin 6, f s = ∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6, f ![x, y, z] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

lemma row_eta (r : Fin 3 → Fin 6) : r = ![r 0, r 1, r 2] := by
  funext j
  fin_cases j <;> rfl

/-! ## The renamed row above is renamed to itself -/

lemma canon_idemP : ∀ c : Fin 7, ∀ p1 p2 p3 : Fin 6,
    (p1.val < c.val ∧ p2.val < c.val ∧ p3.val < c.val) →
    isCanonP c.val (renP c.val ![p1, p2, p3] ![p1, p2, p3]).1 = true ∧
      ∀ j, ((renP c.val ![p1, p2, p3] ![p1, p2, p3]).1 j).val < c.val := by
  decide +kernel

lemma canon_idemP' (c : ℕ) (hc : c ≤ 6) (p r : Fin 3 → Fin 6) (hp : ∀ j, (p j).val < c) :
    isCanonP c (renP c p r).1 = true ∧ ∀ j, ((renP c p r).1 j).val < c := by
  have h := canon_idemP ⟨c, by omega⟩ (p 0) (p 1) (p 2) ⟨hp 0, hp 1, hp 2⟩
  rw [← row_eta p] at h
  exact h

/-! Fast Boolean forms of the conditions for the kernel checks, tied to the definitions by
`decide` over all small cases. -/

/-- `rowRgs c r` as a Boolean. -/
def rgsB (c : ℕ) (r : Fin 3 → Fin 6) : Bool :=
  decide ((r 0).val ≤ c) &&
    decide ((r 1).val ≤ max c ((r 0).val + 1)) &&
    decide ((r 2).val ≤ max (max c ((r 0).val + 1)) ((r 1).val + 1))

/-- `newc c r` by explicit maxima. -/
def newcB (c : ℕ) (r : Fin 3 → Fin 6) : ℕ :=
  max (max (max c ((r 0).val + 1)) ((r 1).val + 1)) ((r 2).val + 1)

/-- The condition read at cell 0 of the row below. -/
def G0 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (b : Fin 6) : Bool :=
  (match q with | none => true | some p => decide (p 0 ≠ b)) && decide (r 0 ≠ r 2) && decide (r 1 ≠ b)

/-- The condition read at cell 1 of the row below. -/
def G1 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (b : Fin 6) : Bool :=
  (match q with | none => true | some p => decide (p 1 ≠ b)) && decide (r 0 ≠ b) && decide (r 2 ≠ b)

/-- The condition read at cell 2 of the row below. -/
def G2 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (b : Fin 6) : Bool :=
  (match q with | none => true | some p => decide (p 2 ≠ b)) && decide (r 1 ≠ b)

/-- The condition between the row r and the row t below it (the subblocks between them), as a
Boolean. -/
def belowB (r t : Fin 3 → Fin 6) : Bool :=
  decide (r 0 ≠ r 2) &&
    decide (r 0 ≠ t 1) &&
    decide (r 1 ≠ t 0) &&
    decide (r 1 ≠ t 2) &&
    decide (r 2 ≠ t 1)

/-- `rowCond q r (some t)` as a Boolean. -/
def condB (q : Option (Fin 3 → Fin 6)) (r t : Fin 3 → Fin 6) : Bool :=
  G0 q r (t 0) &&
    G1 q r (t 1) &&
    G2 q r (t 2)

/-- `rowCond q r none` as a Boolean. -/
def endB (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) : Bool :=
  decide (r 0 ≠ r 2)

lemma rgsB_eq : ∀ c : Fin 7, ∀ y1 y2 y3 : Fin 6,
    decide (rowRgs c.val ![y1, y2, y3]) = rgsB c.val ![y1, y2, y3] := by
  decide +kernel

lemma newcB_eq : ∀ c : Fin 7, ∀ y1 y2 y3 : Fin 6,
    newc c.val ![y1, y2, y3] = newcB c.val ![y1, y2, y3] := by
  decide +kernel


lemma rgsB_iff (c : ℕ) (hc : c ≤ 6) (r : Fin 3 → Fin 6) : rowRgs c r ↔ rgsB c r = true := by
  rw [row_eta r, ← rgsB_eq ⟨c, by omega⟩, decide_eq_true_iff]

lemma newcB_eq' (c : ℕ) (hc : c ≤ 6) (r : Fin 3 → Fin 6) : newc c r = newcB c r := by
  rw [row_eta r]
  exact newcB_eq ⟨c, by omega⟩ (r 0) (r 1) (r 2)

lemma newcB_le (c : ℕ) (hc : c ≤ 6) (r : Fin 3 → Fin 6) : newcB c r ≤ 6 := by
  rw [← newcB_eq' c hc r]
  exact newc_le c hc r

lemma hrow_iff3 (r : Fin 3 → Fin 6) : hrow r ↔ r 0 ≠ r 2 := by
  constructor
  · intro h
    exact h 0 2 rfl
  · intro h j j' hj
    have := j'.isLt
    obtain rfl : j = 0 := Fin.ext (by show j.val = 0; omega)
    obtain rfl : j' = 2 := Fin.ext (by show j'.val = 2; omega)
    exact h

lemma okBelow_iff3 (r t : Fin 3 → Fin 6) :
    okBelow r (some t) ↔ (r 0 ≠ t 1 ∧ r 1 ≠ t 0 ∧ r 1 ≠ t 2 ∧ r 2 ≠ t 1) := by
  constructor
  · intro h
    exact ⟨h 0 1 (Or.inl rfl), h 1 0 (Or.inr rfl), h 1 2 (Or.inl rfl), h 2 1 (Or.inr rfl)⟩
  · rintro ⟨h01, h10, h12, h21⟩ j j' hj
    have := j.isLt
    have := j'.isLt
    rcases hj with hj | hj
    · rcases (by omega : j.val = 0 ∨ j.val = 1) with e | e
      · obtain rfl : j = 0 := Fin.ext (by show j.val = 0; omega)
        obtain rfl : j' = 1 := Fin.ext (by show j'.val = 1; omega)
        exact h01
      · obtain rfl : j = 1 := Fin.ext (by show j.val = 1; omega)
        obtain rfl : j' = 2 := Fin.ext (by show j'.val = 2; omega)
        exact h12
    · rcases (by omega : j'.val = 0 ∨ j'.val = 1) with e | e
      · obtain rfl : j' = 0 := Fin.ext (by show j'.val = 0; omega)
        obtain rfl : j = 1 := Fin.ext (by show j.val = 1; omega)
        exact h10
      · obtain rfl : j' = 1 := Fin.ext (by show j'.val = 1; omega)
        obtain rfl : j = 2 := Fin.ext (by show j.val = 2; omega)
        exact h21

lemma okTwo_iff3 (p t : Fin 3 → Fin 6) : okTwo (some p) (some t) ↔ (p 0 ≠ t 0 ∧ p 1 ≠ t 1 ∧ p 2 ≠ t 2) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

lemma condB_iff (q : Option (Fin 3 → Fin 6)) (r t : Fin 3 → Fin 6) : rowCond q r (some t) ↔ condB q r t = true := by
  rcases q with _ | p
  · have h2 : okTwo none (some t) := trivial
    simp only [rowCond, hrow_iff3, okBelow_iff3, h2, condB, G0, G1, G2, Bool.and_eq_true,
      Bool.true_and, decide_eq_true_eq, eq_self_iff_true, and_true, true_and]
    tauto
  · simp only [rowCond, hrow_iff3, okBelow_iff3, okTwo_iff3, condB, G0, G1, G2, Bool.and_eq_true,
      decide_eq_true_eq]
    tauto

lemma endB_iff (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) : rowCond q r none ↔ endB q r = true := by
  have h2 : okTwo q none := by rcases q with _ | p <;> trivial
  simp only [rowCond, okBelow, endB, hrow_iff3, h2, and_true, decide_eq_true_eq]

lemma belowB_perm (σ : Equiv.Perm (Fin 6)) (r t : Fin 3 → Fin 6) :
    belowB (mapRow σ r) (mapRow σ t) = belowB r t := by
  simp [belowB, mapRow]

lemma ren_reach (c : ℕ) (p r : Fin 3 → Fin 6) : belowB (renP c p r).1 (renP c p r).2 = belowB p r := by
  rw [renP_eq]
  exact belowB_perm _ p r

/-- One step of the transfer, the rows below r enumerated entry by entry. -/
def T (g : Option (Fin 3 → Fin 6) → (Fin 3 → Fin 6) → ℕ → ℕ) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  if rgsB c r = true then
    ∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6, (if condB q r ![x, y, z] = true then g (some r) ![x, y, z] (newcB c r) else 0)
  else 0

lemma W_succT (n : ℕ) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) (hc : c ≤ 6) :
    W (n + 1) q r c = T (W n) q r c := by
  rw [W_succ, sum_row]
  unfold T
  simp only [rgsB_iff c hc, condB_iff, newcB_eq' c hc]

lemma T_congr (g g' : Option (Fin 3 → Fin 6) → (Fin 3 → Fin 6) → ℕ → ℕ) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ)
    (h : ∀ s, condB q r s = true → g (some r) s (newcB c r) = g' (some r) s (newcB c r)) :
    T g q r c = T g' q r c := by
  unfold T
  by_cases hr : rgsB c r = true
  · rw [if_pos hr, if_pos hr]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    split_ifs with hs
    · exact h _ hs
    · rfl
  · rw [if_neg hr, if_neg hr]

/-- `T` with the sums over the cells of the row below cut as soon as a cell fails the condition. -/
def Tp (g : Option (Fin 3 → Fin 6) → (Fin 3 → Fin 6) → ℕ → ℕ) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  if rgsB c r = true then
    ∑ x : Fin 6, (if G0 q r x = true then (∑ y : Fin 6, (if G1 q r y = true then (∑ z : Fin 6, (if G2 q r z = true then g (some r) ![x, y, z] (newcB c r) else 0)) else 0)) else 0)
  else 0

lemma T_eq_Tp (g : Option (Fin 3 → Fin 6) → (Fin 3 → Fin 6) → ℕ → ℕ) (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) :
    T g q r c = Tp g q r c := by
  unfold T Tp
  by_cases hr : rgsB c r = true
  · rw [if_pos hr, if_pos hr]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h0 : G0 q r x = true
    · rw [if_pos h0]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h1 : G1 q r y = true
      · rw [if_pos h1]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases h2 : G2 q r z = true
        · rw [if_pos h2, if_pos (show condB q r ![x, y, z] = true by simp [condB, h0, h1, h2])]
        · rw [if_neg h2, if_neg (show ¬ condB q r ![x, y, z] = true by simp [condB, h2])]
      · rw [if_neg h1]
        simp [condB, h1]
    · rw [if_neg h0]
      simp [condB, h0]
  · rw [if_neg hr, if_neg hr]

/-- W(0) as a function. -/
def W0f (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  if endB q r = true ∧ rgsB c r = true then 1 else 0

lemma W_zero' (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) (hc : c ≤ 6) : W 0 q r c = W0f q r c := by
  rw [W_zero]
  unfold W0f
  simp only [endB_iff, rgsB_iff c hc]

lemma reach_next (q : Option (Fin 3 → Fin 6)) (r t : Fin 3 → Fin 6) (h : condB q r t = true) : belowB r t = true := by
  simp only [condB, G0, G1, G2, Bool.and_eq_true] at h
  simp only [belowB, Bool.and_eq_true]
  tauto

lemma inv_next (c : ℕ) (hc : c ≤ 6) (q : Option (Fin 3 → Fin 6)) (r t : Fin 3 → Fin 6) (h : condB q r t = true) :
    ∀ p, some r = some p → (∀ j, (p j).val < newcB c r) ∧ belowB p t = true := by
  intro p hp
  rw [← Option.some.inj hp]
  refine ⟨fun j => ?_, reach_next q r t h⟩
  rw [← newcB_eq' c hc r]
  exact (lt_newc c r _).2 (Or.inr ⟨j, le_refl _⟩)

abbrev row1 : List ℕ := [0, 0, 0, 0, 0, 0, 0]
abbrev row2 : List ℕ := [7, 7, 7, 20, 46, 80, 80]
abbrev row3 : List ℕ := [0, 0, 20, 20, 46, 80, 80]
abbrev row4 : List ℕ := [0, 0, 0, 46, 46, 80, 80]
abbrev row5 : List ℕ := [0, 0, 0, 0, 80, 80, 80]
abbrev row6 : List ℕ := [0, 0, 0, 0, 0, 80, 80]
abbrev row7 : List ℕ := [20, 20, 20, 20, 46, 80, 80]
abbrev row8 : List ℕ := [0, 0, 46, 46, 46, 80, 80]
abbrev row9 : List ℕ := [0, 0, 0, 80, 80, 80, 80]
abbrev row10 : List ℕ := [0, 7, 7, 20, 46, 80, 80]
abbrev row11 : List ℕ := [0, 20, 20, 20, 46, 80, 80]
abbrev row12 : List ℕ := [0, 46, 46, 46, 46, 80, 80]
abbrev row13 : List ℕ := [0, 0, 80, 80, 80, 80, 80]
abbrev row14 : List ℕ := [0, 0, 8, 8, 21, 39, 39]
abbrev row15 : List ℕ := [0, 0, 21, 21, 21, 39, 39]
abbrev row16 : List ℕ := [0, 0, 0, 0, 39, 39, 39]
abbrev row17 : List ℕ := [0, 0, 0, 0, 0, 39, 39]
abbrev row18 : List ℕ := [0, 0, 0, 21, 21, 39, 39]
abbrev row19 : List ℕ := [0, 0, 0, 39, 39, 39, 39]
abbrev row20 : List ℕ := [0, 0, 39, 39, 39, 39, 39]
abbrev row21 : List ℕ := [0, 0, 0, 8, 21, 39, 39]
abbrev row22 : List ℕ := [139, 139, 139, 538, 1578, 3120, 3120]
abbrev row23 : List ℕ := [0, 0, 538, 538, 1578, 3120, 3120]
abbrev row24 : List ℕ := [0, 0, 0, 1578, 1578, 3120, 3120]
abbrev row25 : List ℕ := [0, 0, 0, 0, 3120, 3120, 3120]
abbrev row26 : List ℕ := [0, 0, 0, 0, 0, 3120, 3120]
abbrev row27 : List ℕ := [538, 538, 538, 538, 1578, 3120, 3120]
abbrev row28 : List ℕ := [0, 0, 1578, 1578, 1578, 3120, 3120]
abbrev row29 : List ℕ := [0, 0, 0, 3120, 3120, 3120, 3120]
abbrev row30 : List ℕ := [0, 139, 139, 538, 1578, 3120, 3120]
abbrev row31 : List ℕ := [0, 538, 538, 538, 1578, 3120, 3120]
abbrev row32 : List ℕ := [0, 1578, 1578, 1578, 1578, 3120, 3120]
abbrev row33 : List ℕ := [0, 0, 3120, 3120, 3120, 3120, 3120]
abbrev row34 : List ℕ := [0, 0, 258, 258, 765, 1521, 1521]
abbrev row35 : List ℕ := [0, 0, 765, 765, 765, 1521, 1521]
abbrev row36 : List ℕ := [0, 0, 0, 0, 1521, 1521, 1521]
abbrev row37 : List ℕ := [0, 0, 0, 0, 0, 1521, 1521]
abbrev row38 : List ℕ := [0, 0, 0, 765, 765, 1521, 1521]
abbrev row39 : List ℕ := [0, 0, 0, 1521, 1521, 1521, 1521]
abbrev row40 : List ℕ := [0, 0, 1521, 1521, 1521, 1521, 1521]
abbrev row41 : List ℕ := [0, 0, 0, 258, 765, 1521, 1521]
abbrev row42 : List ℕ := [5097, 5097, 5097, 20334, 60894, 121680, 121680]
abbrev row43 : List ℕ := [0, 0, 20334, 20334, 60894, 121680, 121680]
abbrev row44 : List ℕ := [0, 0, 0, 60894, 60894, 121680, 121680]
abbrev row45 : List ℕ := [0, 0, 0, 0, 121680, 121680, 121680]
abbrev row46 : List ℕ := [0, 0, 0, 0, 0, 121680, 121680]
abbrev row47 : List ℕ := [20334, 20334, 20334, 20334, 60894, 121680, 121680]
abbrev row48 : List ℕ := [0, 0, 60894, 60894, 60894, 121680, 121680]
abbrev row49 : List ℕ := [0, 0, 0, 121680, 121680, 121680, 121680]
abbrev row50 : List ℕ := [0, 5097, 5097, 20334, 60894, 121680, 121680]
abbrev row51 : List ℕ := [0, 20334, 20334, 20334, 60894, 121680, 121680]
abbrev row52 : List ℕ := [0, 60894, 60894, 60894, 60894, 121680, 121680]
abbrev row53 : List ℕ := [0, 0, 121680, 121680, 121680, 121680, 121680]
abbrev row54 : List ℕ := [0, 0, 9900, 9900, 29673, 59319, 59319]
abbrev row55 : List ℕ := [0, 0, 29673, 29673, 29673, 59319, 59319]
abbrev row56 : List ℕ := [0, 0, 0, 0, 59319, 59319, 59319]
abbrev row57 : List ℕ := [0, 0, 0, 0, 0, 59319, 59319]
abbrev row58 : List ℕ := [0, 0, 0, 29673, 29673, 59319, 59319]
abbrev row59 : List ℕ := [0, 0, 0, 59319, 59319, 59319, 59319]
abbrev row60 : List ℕ := [0, 0, 59319, 59319, 59319, 59319, 59319]
abbrev row61 : List ℕ := [0, 0, 0, 9900, 29673, 59319, 59319]
/-- W(1, none, r, c) for c <= 6, nested by the entries of r and then c. -/
def LN1 : List (List (List (List ℕ))) :=
  [[[row1, row2, row3, row4, row5, row6], [row1, row2, row7, row4, row5, row6], [row1, row3, row3, row8, row5, row6], [row1, row4, row4, row4, row9, row6], [row1, row5, row5, row5, row5, row5], [row1, row6, row6, row6, row6, row6]], [[row10, row1, row11, row4, row5, row6], [row10, row1, row11, row4, row5, row6], [row11, row1, row11, row12, row5, row6], [row4, row1, row4, row4, row9, row6], [row5, row1, row5, row5, row5, row5], [row6, row1, row6, row6, row6, row6]], [[row3, row3, row1, row8, row5, row6], [row3, row3, row1, row8, row5, row6], [row3, row3, row1, row8, row5, row6], [row8, row8, row1, row8, row13, row6], [row5, row5, row1, row5, row5, row5], [row6, row6, row1, row6, row6, row6]], [[row4, row4, row4, row1, row9, row6], [row4, row4, row4, row1, row9, row6], [row4, row4, row4, row1, row9, row6], [row4, row4, row4, row1, row9, row6], [row9, row9, row9, row1, row9, row9], [row6, row6, row6, row1, row6, row6]], [[row5, row5, row5, row5, row1, row5], [row5, row5, row5, row5, row1, row5], [row5, row5, row5, row5, row1, row5], [row5, row5, row5, row5, row1, row5], [row5, row5, row5, row5, row1, row5], [row5, row5, row5, row5, row1, row5]], [[row6, row6, row6, row6, row6, row1], [row6, row6, row6, row6, row6, row1], [row6, row6, row6, row6, row6, row1], [row6, row6, row6, row6, row6, row1], [row6, row6, row6, row6, row6, row1], [row6, row6, row6, row6, row6, row1]]]

/-- W(1, some p, r, c) at the pairs (p, r) with p 0 = 0 and the values of p below c, nested by the entries of p, of r, and then c (0 elsewhere). -/
def LS1 : List (List (List (List (List (List (List ℕ)))))) :=
  [[[[], [[], [[], [], [[], [], row14, row15, row16, row17], [[], [], row18, row18, row19, row17], [[], [], row16, row16, row16, row16], [[], [], row17, row17, row17, row17]], [[], [], [[], row14, [], row15, row16, row17], [[], row15, [], row15, row20, row17], [[], row16, [], row16, row16, row16], [[], row17, [], row17, row17, row17]], [[], [], [[], row18, row18, [], row19, row17], [[], row18, row18, [], row19, row17], [[], row19, row19, [], row19, row19], [[], row17, row17, [], row17, row17]], [[], [], [[], row16, row16, row16, [], row16], [[], row16, row16, row16, [], row16], [[], row16, row16, row16, [], row16], [[], row16, row16, row16, [], row16]], [[], [], [[], row17, row17, row17, row17], [[], row17, row17, row17, row17], [[], row17, row17, row17, row17], [[], row17, row17, row17, row17]]]], [[], [[[], [], [[], [], row14, row15, row16, row17], [[], [], row18, row18, row19, row17], [[], [], row16, row16, row16, row16], [[], [], row17, row17, row17, row17]], [], [[], [], [row14, [], [], row15, row16, row17], [row15, [], [], row15, row20, row17], [row16, [], [], row16, row16, row16], [row17, [], [], row17, row17, row17]], [[], [], [row18, [], row18, [], row19, row17], [row18, [], row18, [], row19, row17], [row19, [], row19, [], row19, row19], [row17, [], row17, [], row17, row17]], [[], [], [row16, [], row16, row16, [], row16], [row16, [], row16, row16, [], row16], [row16, [], row16, row16, [], row16], [row16, [], row16, row16, [], row16]], [[], [], [row17, [], row17, row17, row17], [row17, [], row17, row17, row17], [row17, [], row17, row17, row17], [row17, [], row17, row17, row17]]], [[[], [[], [], row21, row18, row16, row17], [], [[], [], row18, row18, row19, row17], [[], [], row16, row16, row16, row16], [[], [], row17, row17, row17, row17]], [], [[], [row21, [], [], row18, row16, row17], [], [row18, [], [], row18, row19, row17], [row16, [], [], row16, row16, row16], [row17, [], [], row17, row17, row17]], [[], [row18, [], row18, [], row19, row17], [], [row18, [], row18, [], row19, row17], [row19, [], row19, [], row19, row19], [row17, [], row17, [], row17, row17]], [[], [row16, [], row16, row16, [], row16], [], [row16, [], row16, row16, [], row16], [row16, [], row16, row16, [], row16], [row16, [], row16, row16, [], row16]], [[], [row17, [], row17, row17, row17], [], [row17, [], row17, row17, row17], [row17, [], row17, row17, row17], [row17, [], row17, row17, row17]]]]]]

/-- W(1) as a table. -/
def tab1 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  match q with
  | none => (((LN1.getD (r 0).val []).getD (r 1).val []).getD (r 2).val []).getD c 0
  | some p => ((((((LS1.getD (p 0).val []).getD (p 1).val []).getD (p 2).val []).getD (r 0).val []).getD (r 1).val []).getD (r 2).val []).getD c 0

/-- W(1) read at the renamed pair. -/
def tabc1 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  match q with
  | none => tab1 none r c
  | some p => tab1 (some (renP c p r).1) (renP c p r).2 c

/-- W(2, none, r, c) for c <= 6, nested by the entries of r and then c. -/
def LN2 : List (List (List (List ℕ))) :=
  [[[row1, row22, row23, row24, row25, row26], [row1, row22, row27, row24, row25, row26], [row1, row23, row23, row28, row25, row26], [row1, row24, row24, row24, row29, row26], [row1, row25, row25, row25, row25, row25], [row1, row26, row26, row26, row26, row26]], [[row30, row1, row31, row24, row25, row26], [row30, row1, row31, row24, row25, row26], [row31, row1, row31, row32, row25, row26], [row24, row1, row24, row24, row29, row26], [row25, row1, row25, row25, row25, row25], [row26, row1, row26, row26, row26, row26]], [[row23, row23, row1, row28, row25, row26], [row23, row23, row1, row28, row25, row26], [row23, row23, row1, row28, row25, row26], [row28, row28, row1, row28, row33, row26], [row25, row25, row1, row25, row25, row25], [row26, row26, row1, row26, row26, row26]], [[row24, row24, row24, row1, row29, row26], [row24, row24, row24, row1, row29, row26], [row24, row24, row24, row1, row29, row26], [row24, row24, row24, row1, row29, row26], [row29, row29, row29, row1, row29, row29], [row26, row26, row26, row1, row26, row26]], [[row25, row25, row25, row25, row1, row25], [row25, row25, row25, row25, row1, row25], [row25, row25, row25, row25, row1, row25], [row25, row25, row25, row25, row1, row25], [row25, row25, row25, row25, row1, row25], [row25, row25, row25, row25, row1, row25]], [[row26, row26, row26, row26, row26, row1], [row26, row26, row26, row26, row26, row1], [row26, row26, row26, row26, row26, row1], [row26, row26, row26, row26, row26, row1], [row26, row26, row26, row26, row26, row1], [row26, row26, row26, row26, row26, row1]]]

/-- W(2, some p, r, c) at the pairs (p, r) with p 0 = 0 and the values of p below c, nested by the entries of p, of r, and then c (0 elsewhere). -/
def LS2 : List (List (List (List (List (List (List ℕ)))))) :=
  [[[[], [[], [[], [], [[], [], row34, row35, row36, row37], [[], [], row38, row38, row39, row37], [[], [], row36, row36, row36, row36], [[], [], row37, row37, row37, row37]], [[], [], [[], row34, [], row35, row36, row37], [[], row35, [], row35, row40, row37], [[], row36, [], row36, row36, row36], [[], row37, [], row37, row37, row37]], [[], [], [[], row38, row38, [], row39, row37], [[], row38, row38, [], row39, row37], [[], row39, row39, [], row39, row39], [[], row37, row37, [], row37, row37]], [[], [], [[], row36, row36, row36, [], row36], [[], row36, row36, row36, [], row36], [[], row36, row36, row36, [], row36], [[], row36, row36, row36, [], row36]], [[], [], [[], row37, row37, row37, row37], [[], row37, row37, row37, row37], [[], row37, row37, row37, row37], [[], row37, row37, row37, row37]]]], [[], [[[], [], [[], [], row34, row35, row36, row37], [[], [], row38, row38, row39, row37], [[], [], row36, row36, row36, row36], [[], [], row37, row37, row37, row37]], [], [[], [], [row34, [], [], row35, row36, row37], [row35, [], [], row35, row40, row37], [row36, [], [], row36, row36, row36], [row37, [], [], row37, row37, row37]], [[], [], [row38, [], row38, [], row39, row37], [row38, [], row38, [], row39, row37], [row39, [], row39, [], row39, row39], [row37, [], row37, [], row37, row37]], [[], [], [row36, [], row36, row36, [], row36], [row36, [], row36, row36, [], row36], [row36, [], row36, row36, [], row36], [row36, [], row36, row36, [], row36]], [[], [], [row37, [], row37, row37, row37], [row37, [], row37, row37, row37], [row37, [], row37, row37, row37], [row37, [], row37, row37, row37]]], [[[], [[], [], row41, row38, row36, row37], [], [[], [], row38, row38, row39, row37], [[], [], row36, row36, row36, row36], [[], [], row37, row37, row37, row37]], [], [[], [row41, [], [], row38, row36, row37], [], [row38, [], [], row38, row39, row37], [row36, [], [], row36, row36, row36], [row37, [], [], row37, row37, row37]], [[], [row38, [], row38, [], row39, row37], [], [row38, [], row38, [], row39, row37], [row39, [], row39, [], row39, row39], [row37, [], row37, [], row37, row37]], [[], [row36, [], row36, row36, [], row36], [], [row36, [], row36, row36, [], row36], [row36, [], row36, row36, [], row36], [row36, [], row36, row36, [], row36]], [[], [row37, [], row37, row37, row37], [], [row37, [], row37, row37, row37], [row37, [], row37, row37, row37], [row37, [], row37, row37, row37]]]]]]

/-- W(2) as a table. -/
def tab2 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  match q with
  | none => (((LN2.getD (r 0).val []).getD (r 1).val []).getD (r 2).val []).getD c 0
  | some p => ((((((LS2.getD (p 0).val []).getD (p 1).val []).getD (p 2).val []).getD (r 0).val []).getD (r 1).val []).getD (r 2).val []).getD c 0

/-- W(2) read at the renamed pair. -/
def tabc2 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  match q with
  | none => tab2 none r c
  | some p => tab2 (some (renP c p r).1) (renP c p r).2 c

/-- W(3, none, r, c) for c <= 6, nested by the entries of r and then c. -/
def LN3 : List (List (List (List ℕ))) :=
  [[[row1, row42, row43, row44, row45, row46], [row1, row42, row47, row44, row45, row46], [row1, row43, row43, row48, row45, row46], [row1, row44, row44, row44, row49, row46], [row1, row45, row45, row45, row45, row45], [row1, row46, row46, row46, row46, row46]], [[row50, row1, row51, row44, row45, row46], [row50, row1, row51, row44, row45, row46], [row51, row1, row51, row52, row45, row46], [row44, row1, row44, row44, row49, row46], [row45, row1, row45, row45, row45, row45], [row46, row1, row46, row46, row46, row46]], [[row43, row43, row1, row48, row45, row46], [row43, row43, row1, row48, row45, row46], [row43, row43, row1, row48, row45, row46], [row48, row48, row1, row48, row53, row46], [row45, row45, row1, row45, row45, row45], [row46, row46, row1, row46, row46, row46]], [[row44, row44, row44, row1, row49, row46], [row44, row44, row44, row1, row49, row46], [row44, row44, row44, row1, row49, row46], [row44, row44, row44, row1, row49, row46], [row49, row49, row49, row1, row49, row49], [row46, row46, row46, row1, row46, row46]], [[row45, row45, row45, row45, row1, row45], [row45, row45, row45, row45, row1, row45], [row45, row45, row45, row45, row1, row45], [row45, row45, row45, row45, row1, row45], [row45, row45, row45, row45, row1, row45], [row45, row45, row45, row45, row1, row45]], [[row46, row46, row46, row46, row46, row1], [row46, row46, row46, row46, row46, row1], [row46, row46, row46, row46, row46, row1], [row46, row46, row46, row46, row46, row1], [row46, row46, row46, row46, row46, row1], [row46, row46, row46, row46, row46, row1]]]

/-- W(3, some p, r, c) at the pairs (p, r) with p 0 = 0 and the values of p below c, nested by the entries of p, of r, and then c (0 elsewhere). -/
def LS3 : List (List (List (List (List (List (List ℕ)))))) :=
  [[[[], [[], [[], [], [[], [], row54, row55, row56, row57], [[], [], row58, row58, row59, row57], [[], [], row56, row56, row56, row56], [[], [], row57, row57, row57, row57]], [[], [], [[], row54, [], row55, row56, row57], [[], row55, [], row55, row60, row57], [[], row56, [], row56, row56, row56], [[], row57, [], row57, row57, row57]], [[], [], [[], row58, row58, [], row59, row57], [[], row58, row58, [], row59, row57], [[], row59, row59, [], row59, row59], [[], row57, row57, [], row57, row57]], [[], [], [[], row56, row56, row56, [], row56], [[], row56, row56, row56, [], row56], [[], row56, row56, row56, [], row56], [[], row56, row56, row56, [], row56]], [[], [], [[], row57, row57, row57, row57], [[], row57, row57, row57, row57], [[], row57, row57, row57, row57], [[], row57, row57, row57, row57]]]], [[], [[[], [], [[], [], row54, row55, row56, row57], [[], [], row58, row58, row59, row57], [[], [], row56, row56, row56, row56], [[], [], row57, row57, row57, row57]], [], [[], [], [row54, [], [], row55, row56, row57], [row55, [], [], row55, row60, row57], [row56, [], [], row56, row56, row56], [row57, [], [], row57, row57, row57]], [[], [], [row58, [], row58, [], row59, row57], [row58, [], row58, [], row59, row57], [row59, [], row59, [], row59, row59], [row57, [], row57, [], row57, row57]], [[], [], [row56, [], row56, row56, [], row56], [row56, [], row56, row56, [], row56], [row56, [], row56, row56, [], row56], [row56, [], row56, row56, [], row56]], [[], [], [row57, [], row57, row57, row57], [row57, [], row57, row57, row57], [row57, [], row57, row57, row57], [row57, [], row57, row57, row57]]], [[[], [[], [], row61, row58, row56, row57], [], [[], [], row58, row58, row59, row57], [[], [], row56, row56, row56, row56], [[], [], row57, row57, row57, row57]], [], [[], [row61, [], [], row58, row56, row57], [], [row58, [], [], row58, row59, row57], [row56, [], [], row56, row56, row56], [row57, [], [], row57, row57, row57]], [[], [row58, [], row58, [], row59, row57], [], [row58, [], row58, [], row59, row57], [row59, [], row59, [], row59, row59], [row57, [], row57, [], row57, row57]], [[], [row56, [], row56, row56, [], row56], [], [row56, [], row56, row56, [], row56], [row56, [], row56, row56, [], row56], [row56, [], row56, row56, [], row56]], [[], [row57, [], row57, row57, row57], [], [row57, [], row57, row57, row57], [row57, [], row57, row57, row57], [row57, [], row57, row57, row57]]]]]]

/-- W(3) as a table. -/
def tab3 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  match q with
  | none => (((LN3.getD (r 0).val []).getD (r 1).val []).getD (r 2).val []).getD c 0
  | some p => ((((((LS3.getD (p 0).val []).getD (p 1).val []).getD (p 2).val []).getD (r 0).val []).getD (r 1).val []).getD (r 2).val []).getD c 0

/-- W(3) read at the renamed pair. -/
def tabc3 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) : ℕ :=
  match q with
  | none => tab3 none r c
  | some p => tab3 (some (renP c p r).1) (renP c p r).2 c

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1024 in
lemma checks_all :
    (∀ y1 y2 y3 : Fin 6,
    Tp W0f none ![y1, y2, y3] 0 = tab1 none ![y1, y2, y3] 0) ∧
    (∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp W0f (some ![p1, p2, p3]) ![y1, y2, y3] c.val = tab1 (some ![p1, p2, p3]) ![y1, y2, y3] c.val) ∧
    (∀ y1 y2 y3 : Fin 6,
    Tp tabc1 none ![y1, y2, y3] 0 = tab2 none ![y1, y2, y3] 0) ∧
    (∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp tabc1 (some ![p1, p2, p3]) ![y1, y2, y3] c.val = tab2 (some ![p1, p2, p3]) ![y1, y2, y3] c.val) ∧
    (∀ y1 y2 y3 : Fin 6,
    Tp tabc2 none ![y1, y2, y3] 0 = tab3 none ![y1, y2, y3] 0) ∧
    (∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp tabc2 (some ![p1, p2, p3]) ![y1, y2, y3] c.val = tab3 (some ![p1, p2, p3]) ![y1, y2, y3] c.val) ∧
    (∀ y1 y2 y3 : Fin 6,
    Tp tabc3 none ![y1, y2, y3] 0 + 117 * tabc2 none ![y1, y2, y3] 0 =
      42 * tabc3 none ![y1, y2, y3] 0) ∧
    (∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp tabc3 (some ![p1, p2, p3]) ![y1, y2, y3] c.val + 117 * tabc2 (some ![p1, p2, p3]) ![y1, y2, y3] c.val =
      42 * tabc3 (some ![p1, p2, p3]) ![y1, y2, y3] c.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro c y1
    fin_cases c <;> fin_cases y1 <;> decide +kernel
  · decide +kernel
  · intro c y1
    fin_cases c <;> fin_cases y1 <;> decide +kernel
  · decide +kernel
  · intro c y1
    fin_cases c <;> fin_cases y1 <;> decide +kernel
  · decide +kernel
  · intro c y1
    fin_cases c <;> fin_cases y1 <;> decide +kernel

lemma checkN1 : ∀ y1 y2 y3 : Fin 6,
    Tp W0f none ![y1, y2, y3] 0 = tab1 none ![y1, y2, y3] 0 := checks_all.1

lemma checkS1 : ∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp W0f (some ![p1, p2, p3]) ![y1, y2, y3] c.val = tab1 (some ![p1, p2, p3]) ![y1, y2, y3] c.val := checks_all.2.1

lemma checkN2 : ∀ y1 y2 y3 : Fin 6,
    Tp tabc1 none ![y1, y2, y3] 0 = tab2 none ![y1, y2, y3] 0 := checks_all.2.2.1

lemma checkS2 : ∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp tabc1 (some ![p1, p2, p3]) ![y1, y2, y3] c.val = tab2 (some ![p1, p2, p3]) ![y1, y2, y3] c.val := checks_all.2.2.2.1

lemma checkN3 : ∀ y1 y2 y3 : Fin 6,
    Tp tabc2 none ![y1, y2, y3] 0 = tab3 none ![y1, y2, y3] 0 := checks_all.2.2.2.2.1

lemma checkS3 : ∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp tabc2 (some ![p1, p2, p3]) ![y1, y2, y3] c.val = tab3 (some ![p1, p2, p3]) ![y1, y2, y3] c.val := checks_all.2.2.2.2.2.1

lemma checkN_rel : ∀ y1 y2 y3 : Fin 6,
    Tp tabc3 none ![y1, y2, y3] 0 + 117 * tabc2 none ![y1, y2, y3] 0 =
      42 * tabc3 none ![y1, y2, y3] 0 := checks_all.2.2.2.2.2.2.1

lemma checkS_rel : ∀ c : Fin 7, ∀ y1 : Fin 6,
    ∀ p1 : Fin 6, p1.val < c.val →
    ∀ p2 : Fin 6, p2.val < c.val →
    ∀ p3 : Fin 6, p3.val < c.val →
    isCanonP c.val ![p1, p2, p3] = true →
    ∀ y2 : Fin 6,
    ∀ y3 : Fin 6,
    belowB ![p1, p2, p3] ![y1, y2, y3] = true →
    Tp tabc3 (some ![p1, p2, p3]) ![y1, y2, y3] c.val + 117 * tabc2 (some ![p1, p2, p3]) ![y1, y2, y3] c.val =
      42 * tabc3 (some ![p1, p2, p3]) ![y1, y2, y3] c.val := checks_all.2.2.2.2.2.2.2

lemma W_1 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) (hc : c ≤ 6)
    (hq : ∀ p, q = some p → (∀ j, (p j).val < c) ∧ belowB p r = true) (hn : q = none → c = 0) :
    W 1 q r c = tabc1 q r c := by
  rcases q with _ | p
  · rw [W_succT _ none r c hc,
      T_congr _ W0f none r c (fun s _ => W_zero' _ s _ (newcB_le c hc r))]
    rw [T_eq_Tp, row_eta r]
    rw [hn rfl]
    exact checkN1 (r 0) (r 1) (r 2)
  · have hp := hq p rfl
    obtain ⟨hcan, hlt⟩ := canon_idemP' c hc p r hp.1
    have hb : belowB (renP c p r).1 (renP c p r).2 = true := (ren_reach c p r).trans hp.2
    rw [← W_renP 1 c p r]
    show W 1 (some (renP c p r).1) (renP c p r).2 c = tab1 (some (renP c p r).1) (renP c p r).2 c
    generalize renP c p r = x at hcan hlt hb ⊢
    rw [W_succT _ (some x.1) x.2 c hc,
      T_congr _ W0f (some x.1) x.2 c (fun s _ => W_zero' _ s _ (newcB_le c hc x.2))]
    have hcan' : isCanonP c ![x.1 0, x.1 1, x.1 2] = true := by
      rw [← row_eta x.1]
      exact hcan
    have hb' : belowB ![x.1 0, x.1 1, x.1 2] ![x.2 0, x.2 1, x.2 2] = true := by
      rw [← row_eta x.1, ← row_eta x.2]
      exact hb
    rw [T_eq_Tp, row_eta x.1, row_eta x.2]
    exact checkS1 ⟨c, by omega⟩ (x.2 0) (x.1 0) (hlt 0) (x.1 1) (hlt 1) (x.1 2) (hlt 2) hcan' (x.2 1) (x.2 2) hb'

lemma W_2 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) (hc : c ≤ 6)
    (hq : ∀ p, q = some p → (∀ j, (p j).val < c) ∧ belowB p r = true) (hn : q = none → c = 0) :
    W 2 q r c = tabc2 q r c := by
  rcases q with _ | p
  · rw [show W 2 none r c = W (1 + 1) none r c from rfl, W_succT _ none r c hc,
      T_congr _ tabc1 none r c
        (fun s hs => W_1 _ s _ (newcB_le c hc r) (inv_next c hc none r s hs) (fun h => by cases h))]
    rw [T_eq_Tp, row_eta r]
    rw [hn rfl]
    exact checkN2 (r 0) (r 1) (r 2)
  · have hp := hq p rfl
    obtain ⟨hcan, hlt⟩ := canon_idemP' c hc p r hp.1
    have hb : belowB (renP c p r).1 (renP c p r).2 = true := (ren_reach c p r).trans hp.2
    rw [← W_renP 2 c p r]
    show W 2 (some (renP c p r).1) (renP c p r).2 c = tab2 (some (renP c p r).1) (renP c p r).2 c
    generalize renP c p r = x at hcan hlt hb ⊢
    rw [show W 2 (some x.1) x.2 c = W (1 + 1) (some x.1) x.2 c from rfl, W_succT _ (some x.1) x.2 c hc,
      T_congr _ tabc1 (some x.1) x.2 c
        (fun s hs => W_1 _ s _ (newcB_le c hc x.2) (inv_next c hc (some x.1) x.2 s hs) (fun h => by cases h))]
    have hcan' : isCanonP c ![x.1 0, x.1 1, x.1 2] = true := by
      rw [← row_eta x.1]
      exact hcan
    have hb' : belowB ![x.1 0, x.1 1, x.1 2] ![x.2 0, x.2 1, x.2 2] = true := by
      rw [← row_eta x.1, ← row_eta x.2]
      exact hb
    rw [T_eq_Tp, row_eta x.1, row_eta x.2]
    exact checkS2 ⟨c, by omega⟩ (x.2 0) (x.1 0) (hlt 0) (x.1 1) (hlt 1) (x.1 2) (hlt 2) hcan' (x.2 1) (x.2 2) hb'

lemma W_3 (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ) (hc : c ≤ 6)
    (hq : ∀ p, q = some p → (∀ j, (p j).val < c) ∧ belowB p r = true) (hn : q = none → c = 0) :
    W 3 q r c = tabc3 q r c := by
  rcases q with _ | p
  · rw [show W 3 none r c = W (2 + 1) none r c from rfl, W_succT _ none r c hc,
      T_congr _ tabc2 none r c
        (fun s hs => W_2 _ s _ (newcB_le c hc r) (inv_next c hc none r s hs) (fun h => by cases h))]
    rw [T_eq_Tp, row_eta r]
    rw [hn rfl]
    exact checkN3 (r 0) (r 1) (r 2)
  · have hp := hq p rfl
    obtain ⟨hcan, hlt⟩ := canon_idemP' c hc p r hp.1
    have hb : belowB (renP c p r).1 (renP c p r).2 = true := (ren_reach c p r).trans hp.2
    rw [← W_renP 3 c p r]
    show W 3 (some (renP c p r).1) (renP c p r).2 c = tab3 (some (renP c p r).1) (renP c p r).2 c
    generalize renP c p r = x at hcan hlt hb ⊢
    rw [show W 3 (some x.1) x.2 c = W (2 + 1) (some x.1) x.2 c from rfl, W_succT _ (some x.1) x.2 c hc,
      T_congr _ tabc2 (some x.1) x.2 c
        (fun s hs => W_2 _ s _ (newcB_le c hc x.2) (inv_next c hc (some x.1) x.2 s hs) (fun h => by cases h))]
    have hcan' : isCanonP c ![x.1 0, x.1 1, x.1 2] = true := by
      rw [← row_eta x.1]
      exact hcan
    have hb' : belowB ![x.1 0, x.1 1, x.1 2] ![x.2 0, x.2 1, x.2 2] = true := by
      rw [← row_eta x.1, ← row_eta x.2]
      exact hb
    rw [T_eq_Tp, row_eta x.1, row_eta x.2]
    exact checkS3 ⟨c, by omega⟩ (x.2 0) (x.1 0) (hlt 0) (x.1 1) (hlt 1) (x.1 2) (hlt 2) hcan' (x.2 1) (x.2 2) hb'

lemma W_rec (n : ℕ) : ∀ (q : Option (Fin 3 → Fin 6)) (r : Fin 3 → Fin 6) (c : ℕ), c ≤ 6 →
    (∀ p, q = some p → (∀ j, (p j).val < c) ∧ belowB p r = true) →
    (q = none → c = 0) →
    W (n + 4) q r c + 117 * W (n + 2) q r c = 42 * W (n + 3) q r c := by
  induction n with
  | zero =>
    intro q r c hc hq hn
    rcases q with _ | p
    · rw [show W (0 + 4) none r c = W (3 + 1) none r c from rfl, W_succT 3 none r c hc,
        T_congr _ tabc3 none r c
          (fun s hs => W_3 _ s _ (newcB_le c hc r) (inv_next c hc none r s hs) (fun h => by cases h)),
        show W (0 + 2) none r c = W 2 none r c from rfl, W_2 none r c hc hq hn,
        show W (0 + 3) none r c = W 3 none r c from rfl, W_3 none r c hc hq hn]
      rw [T_eq_Tp, row_eta r]
      rw [hn rfl]
      exact checkN_rel (r 0) (r 1) (r 2)
    · have hp := hq p rfl
      obtain ⟨hcan, hlt⟩ := canon_idemP' c hc p r hp.1
      have hb : belowB (renP c p r).1 (renP c p r).2 = true := (ren_reach c p r).trans hp.2
      rw [show W (0 + 4) (some p) r c = W 4 (some p) r c from rfl, show W (0 + 3) (some p) r c = W 3 (some p) r c from rfl, show W (0 + 2) (some p) r c = W 2 (some p) r c from rfl]
      rw [← W_renP 4 c p r, ← W_renP 3 c p r, ← W_renP 2 c p r]
      generalize renP c p r = x at hcan hlt hb ⊢
      have hx : ∀ p', some x.1 = some p' → (∀ j, (p' j).val < c) ∧ belowB p' x.2 = true := fun p' h => by
        rw [← Option.some.inj h]
        exact ⟨hlt, hb⟩
      rw [show W 4 (some x.1) x.2 c = W (3 + 1) (some x.1) x.2 c from rfl, W_succT 3 (some x.1) x.2 c hc,
        T_congr _ tabc3 (some x.1) x.2 c
          (fun s hs => W_3 _ s _ (newcB_le c hc x.2) (inv_next c hc (some x.1) x.2 s hs) (fun h => by cases h)),
        W_2 (some x.1) x.2 c hc hx (fun h => by cases h),
        W_3 (some x.1) x.2 c hc hx (fun h => by cases h)]
      have hcan' : isCanonP c ![x.1 0, x.1 1, x.1 2] = true := by
        rw [← row_eta x.1]
        exact hcan
      have hb' : belowB ![x.1 0, x.1 1, x.1 2] ![x.2 0, x.2 1, x.2 2] = true := by
        rw [← row_eta x.1, ← row_eta x.2]
        exact hb
      rw [T_eq_Tp, row_eta x.1, row_eta x.2]
      exact checkS_rel ⟨c, by omega⟩ (x.2 0) (x.1 0) (hlt 0) (x.1 1) (hlt 1) (x.1 2) (hlt 2) hcan' (x.2 1) (x.2 2) hb'
  | succ n ih =>
    intro q r c hc hq hn
    rw [W_succT (n + 4) q r c hc, W_succT (n + 3) q r c hc, W_succT (n + 2) q r c hc]
    unfold T
    by_cases h : rgsB c r = true
    · rw [if_pos h, if_pos h, if_pos h]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      split_ifs with hs
      · exact ih _ _ _ (newcB_le c hc r) (inv_next c hc q r _ hs) (fun h => by cases h)
      · simp
    · rw [if_neg h, if_neg h, if_neg h] <;> simp

lemma a_eq (n : ℕ) : a (n + 1) = ∑ r : Fin 3 → Fin 6, W (n) none r 0 := by
  unfold a W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr (fun f _ => ?_))
  rw [cond_iff, rmn_iff, and_assoc]

lemma a_rec (n : ℕ) : a (n + 5) + 117 * a (n + 3) = 42 * a (n + 4) := by
  rw [a_eq, a_eq, a_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact W_rec n none r 0 (by norm_num) (fun _ h => by cases h) (fun _ => rfl)

lemma a_one : a 1 = 3 := by
  rw [a_eq 0, sum_row]
  simp only [W_zero]
  decide +kernel

lemma a_two : a 2 = 34 := by
  have h : ∀ r, W 1 none r 0 = tabc1 none r 0 := fun r => W_1 none r 0 (by norm_num) (fun _ h => by cases h) (fun _ => rfl)
  rw [a_eq 1, sum_row]
  simp only [h]
  decide +kernel

lemma a_three : a 3 = 816 := by
  have h : ∀ r, W 2 none r 0 = tabc2 none r 0 := fun r => W_2 none r 0 (by norm_num) (fun _ h => by cases h) (fun _ => rfl)
  rw [a_eq 2, sum_row]
  simp only [h]
  decide +kernel

lemma a_four : a 4 = 30528 := by
  have h : ∀ r, W 3 none r 0 = tabc3 none r 0 := fun r => W_3 none r 0 (by norm_num) (fun _ h => by cases h) (fun _ => rfl)
  rw [a_eq 3, sum_row]
  simp only [h]
  decide +kernel

/-- Barker's g.f.: Sum_{n >= 1} a(n) x^n = x(3 - 92x - 261x^2 + 234x^3) / ((1 - 3x)(1 - 39x)). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - 3 * X) * (1 - 39 * X)) = X * (3 - 92 * X - 261 * X ^ 2 + 234 * X ^ 3) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - 3 * X) * (1 - 39 * X)) = A - A * X ^ 1 * C 42 + A * X ^ 2 * C 117 := by
    rw [show (C (42 : ℚ) : ℚ⟦X⟧) = 42 from map_ofNat C 42,
      show (C (117 : ℚ) : ℚ⟦X⟧) = 117 from map_ofNat C 117]
    ring
  have e2 : (X * (3 - 92 * X - 261 * X ^ 2 + 234 * X ^ 3) : ℚ⟦X⟧) = X ^ 1 * C 3 - X ^ 2 * C 92 - X ^ 3 * C 261 + X ^ 4 * C 234 := by
    rw [show (C (3 : ℚ) : ℚ⟦X⟧) = 3 from map_ofNat C 3,
      show (C (92 : ℚ) : ℚ⟦X⟧) = 92 from map_ofNat C 92,
      show (C (234 : ℚ) : ℚ⟦X⟧) = 234 from map_ofNat C 234,
      show (C (261 : ℚ) : ℚ⟦X⟧) = 261 from map_ofNat C 261]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | n
  · simp
  · simp [a_one] <;> norm_num
  · simp [a_one, a_two] <;> norm_num
  · simp [a_one, a_two, a_three] <;> norm_num
  · simp [a_one, a_two, a_three, a_four] <;> norm_num
  · have h := a_rec n
    
    have hq : (a (n + 5) : ℚ) + 117 * (a (n + 3) : ℚ) = 42 * (a (n + 4) : ℚ) := by exact_mod_cast h
    simp only [show ¬ (n + 5 = 0) by omega,
      if_false,
      if_true,
      show 1 ≤ n + 5 by omega,
      show n + 5 - 1 = n + 4 by omega,
      show ¬ (n + 4 = 0) by omega,
      show 2 ≤ n + 5 by omega,
      show n + 5 - 2 = n + 3 by omega,
      show ¬ (n + 3 = 0) by omega,
      show ¬ (n + 5 = 1) by omega,
      show ¬ (n + 5 = 2) by omega,
      show ¬ (n + 5 = 3) by omega,
      show ¬ (n + 5 = 4) by omega]
    linear_combination hq

theorem cf (b : ℕ → ℕ) (h3 : b 3 = 816) (h4 : b 4 = 30528)
    (hr : ∀ n, b (n + 5) + 117 * b (n + 3) = 42 * b (n + 4)) :
    ∀ n : ℕ, 2 < n → b n = 4 * 3 ^ (n - 1) + 20 * 39 ^ (n - 2) := by
  have key : ∀ k, b (k + 3) = 4 * 3 ^ (k + 2) + 20 * 39 ^ (k + 1) ∧
      b (k + 4) = 4 * 3 ^ (k + 3) + 20 * 39 ^ (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [h3]; norm_num, by rw [h4]; norm_num⟩
    | succ k ih =>
      refine ⟨by rw [show k + 1 + 3 = k + 4 from rfl, ih.2], ?_⟩
      have h := hr k
      rw [ih.1, ih.2] at h
      have e1 : 3 ^ (k + 3) = 3 * 3 ^ (k + 2) := by ring
      have e2 : 39 ^ (k + 2) = 39 * 39 ^ (k + 1) := by ring
      have e3 : 3 ^ (k + 1 + 3) = 9 * 3 ^ (k + 2) := by ring
      have e4 : 39 ^ (k + 1 + 2) = 1521 * 39 ^ (k + 1) := by ring
      rw [e1, e2] at h
      rw [show k + 1 + 4 = k + 5 from rfl, e3, e4]
      omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [(key k).1, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]

/-- Barker's closed form. -/
theorem closed_form : ∀ n : ℕ, 2 < n → a n = 4 * 3 ^ (n - 1) + 20 * 39 ^ (n - 2) :=
  cf a a_three a_four a_rec

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - 3 * X) * (1 - 39 * X)) = X * (3 - 92 * X - 261 * X ^ 2 + 234 * X ^ 3) ∧
    ∀ n : ℕ, 2 < n → a n = 4 * 3 ^ (n - 1) + 20 * 39 ^ (n - 2) :=
  ⟨gf, closed_form⟩

/-- Controls: the entry's terms a(1..10), from the recurrence and the first values. -/
theorem controls : a 1 = 3 ∧ a 2 = 34 ∧ a 3 = 816 ∧ a 4 = 30528 ∧ a 5 = 1186704 ∧ a 6 = 46269792 ∧ a 7 = 1804486896 ∧ a 8 = 70374883968 ∧ a 9 = 2744620159824 ∧ a 10 = 107040185288352 := by
  have r0 := a_rec 0; have r1 := a_rec 1; have r2 := a_rec 2; have r3 := a_rec 3; have r4 := a_rec 4; have r5 := a_rec 5
  have h1 := a_one; have h2 := a_two; have h3 := a_three; have h4 := a_four
  norm_num at r0 r1 r2 r3 r4 r5
  omega

end OMA.S_oeis_a222869

theorem OMA.solution : type_of% @OMA.S_oeis_a222869.main :=
  OMA.S_oeis_a222869.conjecture
