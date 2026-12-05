import OMAStatements.S_arxiv_2610_36179
import Mathlib

namespace OMA.R_arxiv_2610_36179_R1
open OMA.S_arxiv_2610_36179

private lemma mutate_skew (B : QuiverMatrix) (h : ∀ i j, B i j = -B j i) (k : Fin 4) :
    ∀ i j, mutate B k i j = -mutate B k j i := by
  intro i j
  by_cases hi : i = k
  · simp [mutate, hi, h k j]
  by_cases hj : j = k
  · simp [mutate, hi, hj, h i k]
  simp only [mutate, hi, hj, or_false, ↓reduceIte]
  rw [h i j, h i k, h k j]
  simp only [neg_neg]
  ring

private lemma mutate_involutive (B : QuiverMatrix) (k : Fin 4) :
    mutate (mutate B k) k = B := by
  ext i j
  by_cases hi : i = k
  · simp [mutate, hi]
  by_cases hj : j = k
  · simp [mutate, hj]
  simp only [mutate, hi, hj, or_false, ↓reduceIte, or_true, neg_neg]
  ring

private lemma height_bound_iff (B : QuiverMatrix) (h : ℕ) :
    height B ≤ h ↔ ∀ i j, (B i j).natAbs ≤ h := by
  simp only [height, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h i j => h (i,j), fun h p => h p.1 p.2⟩

private lemma cube_card (h : ℕ) :
    Finite {B : QuiverMatrix // (∀ i j, B i j = -B j i) ∧ height B ≤ h} ∧
    Nat.card {B : QuiverMatrix // (∀ i j, B i j = -B j i) ∧ height B ≤ h} ≤
      (2 * h + 1) ^ 6 := by
  let pair : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let encode (B : {B : QuiverMatrix // (∀ i j, B i j = -B j i) ∧ height B ≤ h})
      (k : Fin 6) : Fin (2 * h + 1) :=
    ⟨(B.val (pair k).1 (pair k).2 + (h : ℤ)).toNat, by
      have hb := (height_bound_iff B.val h).mp B.property.2 (pair k).1 (pair k).2
      omega⟩
  have left_le (B : {B : QuiverMatrix // (∀ i j, B i j = -B j i) ∧ height B ≤ h})
      (k : Fin 6) : 0 ≤ B.val (pair k).1 (pair k).2 + (h : ℤ) := by
    have hb := (height_bound_iff B.val h).mp B.property.2 (pair k).1 (pair k).2
    omega
  have inj : Function.Injective encode := by
    intro B C heq
    apply Subtype.ext
    have edge (k : Fin 6) : B.val (pair k).1 (pair k).2 = C.val (pair k).1 (pair k).2 := by
      have hv := congrArg (fun z : Fin 6 → Fin (2*h+1) => (z k).val) heq
      change (B.val (pair k).1 (pair k).2 + (h : ℤ)).toNat =
        (C.val (pair k).1 (pair k).2 + (h : ℤ)).toNat at hv
      have hB := left_le B k
      have hC := left_le C k
      omega
    ext i j
    by_cases hij : i = j
    · subst j
      have hB := B.property.1 i i
      have hC := C.property.1 i i
      omega
    have up (i j : Fin 4) (hlt : i < j) : B.val i j = C.val i j := by
      fin_cases i <;> fin_cases j <;> first
      | exact edge 0 | exact edge 1 | exact edge 2 | exact edge 3 | exact edge 4 | exact edge 5
      | exact False.elim ((by decide : ¬ _ < _) hlt)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact up _ _ hlt
    · rw [B.property.1 i j, C.property.1 i j, up _ _ hlt]
  refine ⟨Finite.of_injective encode inj, ?_⟩
  calc
    _ ≤ Nat.card (Fin 6 → Fin (2 * h + 1)) := Nat.card_le_card_of_injective encode inj
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma word_append (B : QuiverMatrix) (u v : List (Fin 4)) :
    runMutations B (u ++ v) = runMutations (runMutations B u) v := by
  simp only [runMutations, List.foldl_append]

private lemma word_cons (B : QuiverMatrix) (k : Fin 4) (v : List (Fin 4)) :
    runMutations B (k :: v) = runMutations (mutate B k) v := rfl

private lemma word_nil (B : QuiverMatrix) : runMutations B [] = B := rfl

private lemma word_single (B : QuiverMatrix) (k : Fin 4) :
    runMutations B [k] = mutate B k := rfl

private lemma word_skew (B : QuiverMatrix) (hs : ∀ i j, B i j = -B j i) (u : List (Fin 4)) :
    ∀ i j, runMutations B u i j = -runMutations B u j i := by
  induction u generalizing B with
  | nil => exact hs
  | cons k u ih => exact ih _ (mutate_skew B hs k)


/-- A feasible word can be shortened to a simple path in the finite mutation graph. -/
theorem short_word (B : QuiverMatrix) (hs : ∀ i j, B i j = -B j i) (h : ℕ)
    (u : List (Fin 4)) (hu : ∀ t ≤ u.length, height (runMutations B (u.take t)) ≤ h) :
    ∃ v : List (Fin 4), v.length < (2 * h + 1) ^ 6 ∧ runMutations B v = runMutations B u ∧
      ∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ h := by
  classical
  let V := {B : QuiverMatrix // (∀ i j, B i j = -B j i) ∧ height B ≤ h}
  have : Finite V := (cube_card h).1
  let _ := Fintype.ofFinite V
  let G : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ ∃ k : Fin 4, mutate x.val k = y.val
      symm := ⟨by
        intro x y hxy
        obtain ⟨hne,k,hk⟩ := hxy
        exact ⟨hne.symm,k,by rw [← hk, mutate_involutive]⟩⟩
      loopless := ⟨fun _ hc => hc.1 rfl⟩ }
  let final (x : V) (w : List (Fin 4))
      (hw : ∀ t ≤ w.length, height (runMutations x.val (w.take t)) ≤ h) : V :=
    ⟨runMutations x.val w, word_skew x.val x.property.1 w, by simpa using hw w.length le_rfl⟩
  have reach (x : V) (w : List (Fin 4))
      (hw : ∀ t ≤ w.length, height (runMutations x.val (w.take t)) ≤ h) :
      G.Reachable x (final x w hw) := by
    induction w generalizing x with
    | nil =>
      have hxx : final x [] hw = x := Subtype.ext rfl
      rw [hxx]
    | cons k w ih =>
      have hk : height (mutate x.val k) ≤ h := by
        simpa [word_single] using hw 1 (by simp)
      let y : V := ⟨mutate x.val k, mutate_skew x.val x.property.1 k, hk⟩
      have hy (t : ℕ) (ht : t ≤ w.length) :
          height (runMutations y.val (w.take t)) ≤ h := by
        simpa only [y, List.take_succ_cons, word_cons, Nat.succ_eq_add_one] using
          hw (t+1) (by simpa using Nat.succ_le_succ ht)
      have hz : final x (k :: w) hw = final y w hy := Subtype.ext rfl
      rw [hz]
      have hxy : G.Reachable x y := by
        by_cases hne : x = y
        · rw [← hne]
        · have ha : G.Adj x y := ⟨hne,k,rfl⟩
          exact ⟨SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil⟩
      exact hxy.trans (ih y hy)
  have read {x y : V} (p : G.Walk x y) : ∃ w : List (Fin 4),
      w.length = p.length ∧ runMutations x.val w = y.val ∧
        ∀ t ≤ w.length, height (runMutations x.val (w.take t)) ≤ h := by
    induction p with
    | @nil x => exact ⟨[],rfl,rfl,fun t _ => by simpa [word_nil] using x.property.2⟩
    | @cons x y z hxy p ih =>
      obtain ⟨w,hw,heq,hbound⟩ := ih
      obtain ⟨_, k, hk⟩ := hxy
      refine ⟨k :: w, by simpa using hw, ?_, ?_⟩
      · rw [word_cons,hk,heq]
      · intro t ht
        cases t with
        | zero => simpa [word_nil] using x.property.2
        | succ t =>
          rw [List.take_succ_cons, word_cons, hk]
          exact hbound _ (by simpa using ht)
  let x : V := ⟨B, hs, by simpa [word_nil] using hu 0 (Nat.zero_le _)⟩
  obtain ⟨p,hp⟩ := (reach x u hu).exists_isPath
  obtain ⟨v,hlen,heq,hv⟩ := read p
  have hc := (cube_card h).2
  change Nat.card V ≤ _ at hc
  rw [Nat.card_eq_fintype_card] at hc
  exact ⟨v, hlen ▸ hp.length_lt.trans_le hc, heq, hv⟩


/-- Follow the word until its first step outside the smaller box.
Only matrices adjacent to the outer shell need a replacement path. -/
private lemma eliminate_first_exit (h : ℕ)
    (shell : ∀ B : QuiverMatrix, (∀ i j, B i j = -B j i) → height B ≤ h →
      ∀ k : Fin 4, height (mutate B k) = h + 1 →
      (∃ u : List (Fin 4), u.length < (2 * (h + 1) + 1) ^ 6 ∧
        Acyclic (runMutations (mutate B k) u) ∧
        ∀ t ≤ u.length, height (runMutations (mutate B k) (u.take t)) ≤ h + 1) →
      ∃ v : List (Fin 4), v.length < (2 * h + 1) ^ 6 ∧
        Acyclic (runMutations B v) ∧
        ∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ h)
    (B : QuiverMatrix) (hs : ∀ i j, B i j = -B j i) (hh : height B ≤ h)
    (u : List (Fin 4)) (ha : Acyclic (runMutations B u))
    (hb : ∀ t ≤ u.length, height (runMutations B (u.take t)) ≤ h + 1) :
    ∃ v : List (Fin 4), Acyclic (runMutations B v) ∧
      ∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ h := by
  induction u generalizing B with
  | nil => exact ⟨[], ha, fun t _ => by simpa [word_nil] using hh⟩
  | cons k u ih =>
    have ht (t : ℕ) (ht : t ≤ u.length) :
        height (runMutations (mutate B k) (u.take t)) ≤ h + 1 := by
      simpa only [List.take_succ_cons, word_cons, Nat.succ_eq_add_one] using
        hb (t + 1) (by simpa using Nat.succ_le_succ ht)
    by_cases hstep : height (mutate B k) ≤ h
    · obtain ⟨v, hv, hbound⟩ := ih _ (mutate_skew B hs k) hstep ha ht
      refine ⟨k :: v, hv, ?_⟩
      intro t ht'
      cases t with
      | zero => simpa [word_nil] using hh
      | succ t =>
        rw [List.take_succ_cons, word_cons]
        exact hbound t (by simpa using ht')
    · have hcap : height (mutate B k) ≤ h + 1 := by
        simpa [word_nil] using ht 0 (Nat.zero_le _)
      obtain ⟨v, hlen, heq, hv⟩ := short_word (mutate B k) (mutate_skew B hs k) (h + 1) u ht
      obtain ⟨w, _, hw, hw'⟩ := shell B hs hh k (by omega) ⟨v, hlen, heq ▸ ha, hv⟩
      exact ⟨w, hw, hw'⟩

/-- Finite search stability at the small heights. A word witnessing reachability
in the larger box needs fewer steps than the number of matrices in that box. -/
def H1 : Prop :=
  ∀ h : ℕ, h ≤ 7 → ∀ B : QuiverMatrix, (∀ i j, B i j = -B j i) → height B ≤ h →
    ∀ k : Fin 4, height (mutate B k) = h + 1 →
    (∃ u : List (Fin 4), u.length < (2 * (h + 1) + 1) ^ 6 ∧
      Acyclic (runMutations (mutate B k) u) ∧
      ∀ t ≤ u.length, height (runMutations (mutate B k) (u.take t)) ≤ h + 1) →
    ∃ v : List (Fin 4), v.length < (2 * h + 1) ^ 6 ∧
      Acyclic (runMutations B v) ∧
      ∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ h

/-- Finite search stability for consecutive boxes above the small-height range. -/
def H2 : Prop :=
  ∀ h : ℕ, 7 < h → ∀ B : QuiverMatrix, (∀ i j, B i j = -B j i) → height B ≤ h →
    ∀ k : Fin 4, height (mutate B k) = h + 1 →
    (∃ u : List (Fin 4), u.length < (2 * (h + 1) + 1) ^ 6 ∧
      Acyclic (runMutations (mutate B k) u) ∧
      ∀ t ≤ u.length, height (runMutations (mutate B k) (u.take t)) ≤ h + 1) →
    ∃ v : List (Fin 4), v.length < (2 * h + 1) ^ 6 ∧
      Acyclic (runMutations B v) ∧
      ∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ h

/-- Repeatedly shrink a finite box that contains a path to an acyclic matrix. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_36179.main := by
  intro low high B hs
  rintro ⟨u, hu⟩
  have descend (h : ℕ) (hh : height B ≤ h) (w : List (Fin 4))
      (ha : Acyclic (runMutations B w))
      (hb : ∀ t ≤ w.length, height (runMutations B (w.take t)) ≤ h) :
      ∃ v : List (Fin 4), Acyclic (runMutations B v) ∧
        ∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ height B := by
    induction h generalizing w with
    | zero =>
      exact ⟨w, ha, fun t ht => (hb t ht).trans (Nat.zero_le _)⟩
    | succ h ih =>
      by_cases hEq : height B = h + 1
      · exact ⟨w, ha, fun t ht => hEq ▸ hb t ht⟩
      have hsmall : height B ≤ h := by omega
      have shrink := if hc : h ≤ 7 then low h hc else high h (by omega)
      obtain ⟨v, hv, hv'⟩ := eliminate_first_exit h shrink B hs hsmall w ha hb
      exact ih hsmall v hv hv'
  let bound := (Finset.range (u.length + 1)).sup (fun t => height (runMutations B (u.take t)))
  have within (t : ℕ) (ht : t ≤ u.length) : height (runMutations B (u.take t)) ≤ bound :=
    Finset.le_sup (f := fun t => height (runMutations B (u.take t)))
      (Finset.mem_range.mpr (by omega))
  exact descend bound (by simpa [word_nil] using within 0 (Nat.zero_le _)) u hu within

/-- The conjecture implies both finite search stability statements as well. -/
theorem finite_conditions (hm : type_of% @OMA.S_arxiv_2610_36179.main) : H1 ∧ H2 := by
  have aux (h : ℕ) (B : QuiverMatrix) (hs : ∀ i j, B i j = -B j i)
      (hh : height B ≤ h) (k : Fin 4) (w : List (Fin 4))
      (hw : Acyclic (runMutations (mutate B k) w)) :
      ∃ v : List (Fin 4), v.length < (2 * h + 1) ^ 6 ∧ Acyclic (runMutations B v) ∧
        ∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ h := by
    obtain ⟨v, hv, hb⟩ := hm B hs ⟨k :: w, hw⟩
    obtain ⟨v', hl, heq, hb'⟩ := short_word B hs h v (fun t ht => (hb t ht).trans hh)
    exact ⟨v', hl, heq ▸ hv, hb'⟩
  constructor <;> rintro h _ B hs hh k _ ⟨w, _, hw, _⟩ <;> exact aux h B hs hh k w hw

end OMA.R_arxiv_2610_36179_R1
