import OMAStatements.S_arxiv_1812_00871

open OMA.S_arxiv_1812_00871

private abbrev Slot (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

private def pack {n : ℕ} (a b : Fin n) : Slot n :=
  ⟨(min a b, max a b), (min_le_left _ _).trans (le_max_left _ _)⟩

private theorem slotCount (n : ℕ) : Fintype.card (Slot n) = (n+1).choose 2 := by
  let e : Slot n ≃ (j : Fin n) × Fin (j.val+1) :=
    { toFun := fun x => ⟨x.1.2, ⟨x.1.1.val, by have := x.2; omega⟩⟩
      invFun := fun ⟨j,i⟩ => ⟨(⟨i.val, by omega⟩, j), by change i.val ≤ j.val; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x+1) n]
  induction n with
  | zero => decide
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n+1) 1]; simp; omega

private theorem packed {n : ℕ} {a b c d : Fin n} (h : pack a b = pack c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 := congrArg (fun x : Slot n => x.1.1.val) h
  have h2 := congrArg (fun x : Slot n => x.1.2.val) h
  simp only [pack, min_def, max_def] at h1 h2
  split_ifs at h1 h2 <;> simp only [Fin.ext_iff] <;> omega

private theorem endsMeet {n : ℕ} {x y : Arc n} (h : x.1.1 = y.1.2) : hasHom x y := by
  simp [hasHom,h]

private theorem sameArc {n : ℕ} (x : Arc n) : hasHom x x := by
  simp [hasHom,distance]

private theorem packInj {n m : ℕ} {s : Fin m → Arc n} (h : forward s) :
    Function.Injective (fun i => pack (s i).1.1 (s i).1.2) := by
  intro i j eq
  obtain hsame|hswap := packed eq
  · have he : s i = s j := Subtype.ext (Prod.ext hsame.1 hsame.2)
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (h i j hij (he ▸ sameArc (s j)))
    · exact hij
    · exact False.elim (h j i hij (he ▸ sameArc (s j)))
  · rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (h i j hij (endsMeet hswap.1))
    · exact hij
    · exact False.elim (h j i hij (endsMeet hswap.2.symm))

private def stepVertex {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

private theorem backwardFull {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    distance (stepVertex i) i + 1 = n := by
  unfold stepVertex distance
  split <;> split <;> simp_all [Fin.le_def] <;> omega

private theorem differentStep {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : stepVertex i ≠ i := by
  intro h
  have e := backwardFull hn i
  rw [h] at e
  simp [distance] at e
  omega

private theorem upper {n m : ℕ} (hn : 3 ≤ n) {s : Fin m → Arc n} (hf : forward s) :
    m ≤ (n+1).choose 2 - 1 := by
  classical
  let f := fun i => pack (s i).1.1 (s i).1.2
  have inj : Function.Injective f := packInj hf
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,slotCount] at le
  by_contra! bad
  have eq : Fintype.card (Fin m) = Fintype.card (Slot n) := by rw [Fintype.card_fin, slotCount]; omega
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2
  have edge (a : Fin n) : ∃ i, (s i).1 = (a,stepVertex a) := by
    obtain ⟨i,hi⟩ := surj (pack a (stepVertex a))
    rcases packed hi with H|H
    · exact ⟨i,Prod.ext H.1 H.2⟩
    · have impossible := (s i).2
      rw [H.1,H.2,backwardFull hn] at impossible
      omega
  choose pos hp using edge
  have ord (a : Fin n) : pos a < pos (stepVertex a) := by
    rcases lt_trichotomy (pos a) (pos (stepVertex a)) with h|h|h
    · exact h
    · have h' := congrArg (fun j => (s j).1.1) h
      simp only [hp] at h'
      exact False.elim (differentStep hn a h'.symm)
    · exfalso
      apply hf _ _ h
      apply endsMeet
      simp only [hp]
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image pos Finset.univ_nonempty
  exact (not_lt_of_ge (ha _ (Finset.mem_univ _))) (ord a)

private def col {n : ℕ} (x : Slot n) := x.1.1.val + x.1.2.val
private def code {n : ℕ} (x : Slot n) := col x * (n+1) + (n-x.1.1.val)

private theorem colLE {n : ℕ} (x y : Slot n) (h : code x ≤ code y) : col x ≤ col y := by
  by_contra! bad
  have H := Nat.mul_le_mul_right (n+1) (show col y + 1 ≤ col x by omega)
  rw [Nat.add_mul, Nat.one_mul] at H
  unfold code at h
  omega

private theorem codeInj (n : ℕ) : Function.Injective (@code n) := by
  intro x y eq
  have hh := Nat.le_antisymm (colLE x y eq.le) (colLE y x eq.ge)
  unfold code at eq
  rw [hh] at eq
  unfold col at hh
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

private def corner {n : ℕ} (h : 3 ≤ n) : Slot n :=
  ⟨(⟨0,by omega⟩,⟨n-1,by omega⟩),by change 0 ≤ n-1; omega⟩

private theorem available {n : ℕ} (hn : 3 ≤ n) (x : Slot n) :
    distance x.1.1 x.1.2 + 1 < n ↔ x ≠ corner hn := by
  simp only [distance, if_pos x.2]
  constructor
  · rintro h rfl
    simp [corner] at h
    omega
  · intro h
    by_contra! bad
    apply h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · change x.1.1.val = 0
      omega
    · change x.1.2.val = n-1
      omega

private theorem sortedPair {n : ℕ} {x y : Arc n}
    (hx : x.1.1 ≤ x.1.2) (hy : y.1.1 ≤ y.1.2)
    (less : code ⟨x.1,hx⟩ < code ⟨y.1,hy⟩) :
    ¬hasHom x y ∧ diagramOrder x y := by
  have le := colLE ⟨x.1,hx⟩ ⟨y.1,hy⟩ less.le
  unfold code at less
  simp only [col] at less le
  have before : x.1.1.val + x.1.2.val < y.1.1.val + y.1.2.val ∨
    (x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val ∧ y.1.1.val < x.1.1.val) := by
    rcases lt_or_eq_of_le le with h|h
    · exact Or.inl h
    · right
      refine ⟨h,?_⟩
      rw [h] at less
      omega
  have hx' : x.1.1.val ≤ x.1.2.val := hx
  have hy' : y.1.1.val ≤ y.1.2.val := hy
  constructor
  · intro hom
    simp only [hasHom, distance, if_pos hx, if_pos hy] at hom
    split at hom <;> simp only [Fin.le_def] at * <;> omega
  · simp only [diagramOrder,distance,if_pos hx,if_pos hy]
    omega

private structure OrderedSlot (n : ℕ) where
  val : Slot n
  deriving Fintype, DecidableEq

private def boxEq (n : ℕ) : Slot n ≃ OrderedSlot n :=
  ⟨OrderedSlot.mk,OrderedSlot.val,fun _ => rfl, fun _ => rfl⟩

private instance (n : ℕ) : LinearOrder (OrderedSlot n) :=
  LinearOrder.lift' (fun x => code x.val)
    (fun a b eq => (boxEq n).symm.injective (codeInj n eq))
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00871.main := by
  classical
  intro n hn
  refine ⟨fun m s h => upper hn h.1, ?_⟩
  let slots : Finset (OrderedSlot n) := Finset.univ.erase ⟨corner hn⟩
  have count : slots.card = (n+1).choose 2 - 1 := by
    rw [show slots.card = Fintype.card (OrderedSlot n) - 1 by simp [slots, Finset.card_erase_of_mem],
      ← Fintype.card_congr (boxEq n), slotCount]
  let e := slots.orderIsoOfFin count
  have good (i) : distance (e i).val.val.val.1 (e i).val.val.val.2 + 1 < n := by
    apply (available hn _).mpr
    intro eq
    exact (Finset.mem_erase.mp (e i).property).1 ((boxEq n).symm.injective eq)
  let seq := fun i => (⟨(e i).val.val.val,good i⟩ : Arc n)
  have straight (i) : (seq i).1.1 ≤ (seq i).1.2 := (e i).val.val.property
  have order (i j) (h : i < j) : ¬hasHom (seq i) (seq j) ∧ diagramOrder (seq i) (seq j) := by
    have horder := e.strictMono h
    change code (e i).val.val < code (e j).val.val at horder
    exact sortedPair (straight i) (straight j) horder
  refine ⟨seq, ⟨fun i j h => (order i j h).1, fun k t _ h _ => upper hn h⟩, ?_, fun i j h => (order i j h).2⟩
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    exact straight i
  · intro hx
    let a : Slot n := ⟨x.val,hx⟩
    have hm : (⟨a⟩ : OrderedSlot n) ∈ slots := Finset.mem_erase.mpr
      ⟨fun eq => (available hn a).mp x.2 (congrArg OrderedSlot.val eq),Finset.mem_univ _⟩
    refine ⟨e.symm ⟨⟨a⟩,hm⟩, ?_⟩
    apply Subtype.ext
    change (e (e.symm ⟨⟨a⟩,hm⟩)).val.val.val = x.val
    rw [e.apply_symm_apply]
