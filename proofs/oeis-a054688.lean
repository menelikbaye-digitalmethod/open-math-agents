import OMAStatements.S_oeis_a054688
import Mathlib

namespace OMA.P_oeis_a054688

private def nthD {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthD d xs i

@[simp] private lemma nthD_nil {α : Type*} (d : α) (i : ℕ) : nthD d [] i = d := by
  cases i <;> rfl

@[simp] private lemma nthD_cons_zero {α : Type*} (d x : α) (xs : List α) :
    nthD d (x :: xs) 0 = x := rfl

@[simp] private lemma nthD_cons_succ {α : Type*} (d x : α) (xs : List α) (i : ℕ) :
    nthD d (x :: xs) (i + 1) = nthD d xs i := rfl

private lemma nthD_eq_getElem {α : Type*} (d : α) (l : List α) (i : ℕ) (hi : i < l.length) :
    nthD d l i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [nthD_cons_succ, List.getElem_cons_succ]
      exact ih i' (by simpa using hi)

private lemma list_sorted_nthD_le {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : nthD 0 l i ≤ nthD 0 l j := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    simp only [List.pairwise_cons] at hs
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [nthD_cons_zero, nthD_cons_succ]
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        rw [nthD_eq_getElem 0 t j' hj]
        exact hs.1 _ (List.getElem_mem hj)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [nthD_cons_succ]
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        exact ih hs.2 (Nat.le_of_succ_le_succ hij) hj

private lemma list_sorted_mem_getLastD {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {x : ℕ}
    (hx : x ∈ l) : x ≤ l.getLastD 0 := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      simp
    | cons b t' =>
      have hs' := List.pairwise_cons.mp hs
      have hlast : (a :: b :: t').getLastD 0 = (b :: t').getLastD 0 := rfl
      rw [hlast]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans (hs'.1 b (by simp)) (ih hs'.2 (by simp))
      · exact ih hs'.2 hxt

private lemma list_getLastD_eq_nthD {l : List ℕ} (hl : l ≠ []) :
    l.getLastD 0 = nthD 0 l (l.length - 1) := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have ht : b :: t' ≠ [] := by simp
      simpa [List.getLastD] using ih ht

private def insertIntoRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | y :: ys =>
    if x < y then (x :: ys, some y)
    else
      let res := insertIntoRow x ys
      (y :: res.1, res.2)

private def bumpIdx (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => if x < y then 0 else bumpIdx x ys + 1

private def uninsertFromRow (y : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([], none)
  | x :: xs =>
    let res := uninsertFromRow y xs
    match res.2 with
    | some x' => (x :: res.1, some x')
    | none => if x < y then (y :: xs, some x) else (x :: xs, none)

private lemma bumpIdx_le_length (x : ℕ) (r : List ℕ) : bumpIdx x r ≤ r.length := by
  induction r with
  | nil => simp [bumpIdx]
  | cons y ys ih =>
    simp only [bumpIdx, List.length_cons]
    split_ifs <;> omega

private lemma insertIntoRow_none_spec {x : ℕ} {r r' : List ℕ}
    (h : insertIntoRow x r = (r', none)) :
    r' = r ++ [x] ∧ bumpIdx x r = r.length ∧ ∀ y ∈ r, y ≤ x := by
  induction r generalizing r' with
  | nil =>
    simp [insertIntoRow] at h
    subst h
    simp [bumpIdx]
  | cons y ys ih =>
    simp only [insertIntoRow] at h
    split_ifs at h with hxy
    · cases h
    · cases hys : insertIntoRow x ys with
      | mk ys' ob =>
        rw [hys] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hconcat, hidx, hmem⟩ := ih hys
        refine ⟨by rw [hconcat, List.cons_append], by simp [bumpIdx, hxy, hidx], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzys
        · omega
        · exact hmem z hzys

private lemma insertIntoRow_some_spec {x : ℕ} {r r' : List ℕ} {y : ℕ}
    (h : insertIntoRow x r = (r', some y)) :
    bumpIdx x r < r.length ∧
    r'.length = r.length ∧
    x < y ∧
    nthD 0 r (bumpIdx x r) = y ∧
    nthD 0 r' (bumpIdx x r) = x ∧
    (∀ c < bumpIdx x r, nthD 0 r c ≤ x) ∧
    (∀ c, c ≠ bumpIdx x r → nthD 0 r' c = nthD 0 r c) ∧
    (∀ c, nthD 0 r' c ≤ nthD 0 r c) := by
  induction r generalizing r' with
  | nil => simp [insertIntoRow] at h
  | cons z zs ih =>
    simp only [insertIntoRow] at h
    split_ifs at h with hxz
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [bumpIdx, hxz], by simp, hxz, by simp [bumpIdx, hxz], by simp [bumpIdx, hxz],
        fun c hc => by simp [bumpIdx, hxz] at hc, fun c hc => ?_, fun c => ?_⟩
      · simp only [bumpIdx, hxz, ↓reduceIte] at hc
        cases c with
        | zero => contradiction
        | succ c' => simp
      · cases c with
        | zero => simp; omega
        | succ c' => simp
    · cases hzs : insertIntoRow x zs with
      | mk zs' ob =>
        rw [hzs] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlt, hlen, hxy, hry, hr'x, hpre, hother, hle⟩ := ih hzs
        refine ⟨by simp [bumpIdx, hxz, hlt], by simp [hlen], hxy,
          by simp [bumpIdx, hxz, hry], by simp [bumpIdx, hxz, hr'x], ?_, ?_, ?_⟩
        · intro c hc
          simp only [bumpIdx, hxz, ↓reduceIte] at hc
          cases c with
          | zero => simp; omega
          | succ c' => simp only [nthD_cons_succ]; exact hpre c' (by omega)
        · intro c hc
          simp only [bumpIdx, hxz, ↓reduceIte] at hc
          cases c with
          | zero => simp
          | succ c' => simp only [nthD_cons_succ]; exact hother c' (by omega)
        · intro c
          cases c with
          | zero => simp
          | succ c' => simp only [nthD_cons_succ]; exact hle c'

private lemma bumpIdx_le_of_lt {x : ℕ} {r : List ℕ} {c : ℕ}
    (hc : c < r.length) (hlt : x < nthD 0 r c) : bumpIdx x r ≤ c := by
  induction r generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpIdx]
    split_ifs with hxy
    · exact Nat.zero_le c
    · cases c with
      | zero => simp at hlt; omega
      | succ c' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hc
        simp only [nthD_cons_succ] at hlt
        exact Nat.succ_le_succ (ih hc hlt)

private lemma insertIntoRow_sorted {x : ℕ} {r : List ℕ} (hs : r.Pairwise (· ≤ ·)) :
    (insertIntoRow x r).1.Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [insertIntoRow]
  | cons y ys ih =>
    simp only [List.pairwise_cons] at hs
    simp only [insertIntoRow]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hs.2⟩
      exact le_trans (le_of_lt hxy) (hs.1 z hz)
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hs.2⟩
      cases hres : insertIntoRow x ys with
      | mk ys' ob =>
        rw [hres] at hz
        cases ob with
        | none =>
          obtain ⟨rfl, _, _⟩ := insertIntoRow_none_spec hres
          rcases List.mem_append.mp hz with hzs | hzx
          · exact hs.1 z hzs
          · simp only [List.mem_singleton] at hzx
            subst hzx; omega
        | some b =>
          dsimp only at hz
          obtain ⟨hlt, hlen, _, _, hr'x, _, hother, _⟩ := insertIntoRow_some_spec hres
          obtain ⟨c, hclt, rfl⟩ := List.mem_iff_getElem.mp hz
          rw [← nthD_eq_getElem 0 _ c hclt]
          by_cases hcb : c = bumpIdx x ys
          · rw [hcb, hr'x]; omega
          · rw [hother c hcb]
            have hclt' : c < ys.length := by rw [← hlen]; exact hclt
            rw [nthD_eq_getElem 0 ys c hclt']
            exact hs.1 _ (List.getElem_mem hclt')

private lemma insertIntoRow_nonempty (x : ℕ) (r : List ℕ) :
    (insertIntoRow x r).1 ≠ [] := by
  cases r with
  | nil => simp [insertIntoRow]
  | cons y ys =>
    simp only [insertIntoRow]
    split_ifs <;> simp

private lemma insertIntoRow_bump_mono {x₁ x₂ : ℕ} {r r₁ : List ℕ}
    (hs : r.Pairwise (· ≤ ·)) (hle : x₁ ≤ x₂)
    (h1 : (insertIntoRow x₁ r).1 = r₁) :
    bumpIdx x₁ r < bumpIdx x₂ r₁ ∧
    (∀ y₁ y₂, (insertIntoRow x₁ r).2 = some y₁ → (insertIntoRow x₂ r₁).2 = some y₂ → y₁ ≤ y₂) := by
  subst h1
  induction r with
  | nil =>
    have hnot : ¬ (x₂ < x₁) := by omega
    simp [insertIntoRow, bumpIdx, hnot]
  | cons z zs ih =>
    simp only [List.pairwise_cons] at hs
    simp only [insertIntoRow]
    split_ifs with h1z
    · simp only [bumpIdx, h1z, ↓reduceIte]
      have hnot : ¬ (x₂ < x₁) := by omega
      simp only [hnot, ↓reduceIte]
      refine ⟨Nat.zero_lt_succ _, ?_⟩
      intro y₁ y₂ hy1 hy2
      simp only [Option.some.injEq] at hy1
      subst hy1
      simp only [insertIntoRow, hnot, ↓reduceIte] at hy2
      cases h2 : insertIntoRow x₂ zs with
      | mk zs' ob =>
        rw [h2] at hy2
        cases ob with
        | none => simp at hy2
        | some b =>
          simp only [Option.some.injEq] at hy2
          subst hy2
          obtain ⟨hlt, _, _, hry, _, _, _, _⟩ := insertIntoRow_some_spec h2
          rw [← hry, nthD_eq_getElem 0 zs _ hlt]
          exact hs.1 _ (List.getElem_mem hlt)
    · have hnot : ¬ (x₂ < z) := by omega
      simp only [bumpIdx, h1z, hnot, ↓reduceIte]
      obtain ⟨hlt, hys⟩ := ih hs.2
      refine ⟨Nat.succ_lt_succ hlt, ?_⟩
      intro y₁ y₂ hy1 hy2
      simp only [insertIntoRow, hnot, ↓reduceIte] at hy2
      exact hys y₁ y₂ hy1 hy2

private lemma uninsertFromRow_none_of_ge {y : ℕ} {r : List ℕ}
    (h : ∀ x ∈ r, y ≤ x) : uninsertFromRow y r = (r, none) := by
  induction r with
  | nil => simp [uninsertFromRow]
  | cons x xs ih =>
    have h1 : y ≤ x := h x (by simp)
    have h2 : ∀ z ∈ xs, y ≤ z := fun z hz => h z (by simp [hz])
    simp only [uninsertFromRow, ih h2]
    have hnot : ¬ (x < y) := by omega
    simp [hnot]

private lemma uninsertFromRow_mem {y x : ℕ} {r r' : List ℕ}
    (h : uninsertFromRow y r = (r', some x)) : x ∈ r := by
  induction r generalizing r' with
  | nil => simp [uninsertFromRow] at h
  | cons z zs ih =>
    simp only [uninsertFromRow] at h
    cases hres : uninsertFromRow y zs with
    | mk zs' ob =>
      rw [hres] at h
      cases ob with
      | some x' =>
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact List.mem_cons_of_mem z (ih hres)
      | none =>
        split_ifs at h with hzy
        · simp only [Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h
          simp
        · simp at h

private lemma uninsertFromRow_some_of_lt {y : ℕ} {r : List ℕ}
    (h : ∃ x ∈ r, x < y) : (uninsertFromRow y r).2.isSome := by
  induction r with
  | nil => simp at h
  | cons a t ih =>
    simp only [uninsertFromRow]
    cases hres : (uninsertFromRow y t).2 with
    | some x' => simp
    | none =>
      rcases h with ⟨x, hx, hxy⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · simp [hxy]
      · have := ih ⟨x, hxt, hxy⟩
        simp [hres] at this

private lemma uninsertFromRow_none_iff {y : ℕ} {r : List ℕ} :
    (uninsertFromRow y r).2 = none ↔ (uninsertFromRow y r).1 = r ∧ ∀ x ∈ r, y ≤ x := by
  constructor
  · intro hnone
    have hge : ∀ x ∈ r, y ≤ x := by
      intro x hx
      by_contra! hlt
      have := uninsertFromRow_some_of_lt ⟨x, hx, hlt⟩
      simp [hnone] at this
    exact ⟨by rw [uninsertFromRow_none_of_ge hge], hge⟩
  · intro ⟨_, hge⟩
    rw [uninsertFromRow_none_of_ge hge]

private lemma uninsertFromRow_insertIntoRow {x y : ℕ} {r r' : List ℕ}
    (hs : r.Pairwise (· ≤ ·)) (h : insertIntoRow x r = (r', some y)) :
    uninsertFromRow y r' = (r, some x) := by
  induction r generalizing r' with
  | nil => simp [insertIntoRow] at h
  | cons z zs ih =>
    simp only [List.pairwise_cons] at hs
    simp only [insertIntoRow] at h
    split_ifs at h with hxz
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [uninsertFromRow, uninsertFromRow_none_of_ge hs.1, hxz, ↓reduceIte]
    · cases hzs : insertIntoRow x zs with
      | mk zs' ob =>
        rw [hzs] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih' := ih hs.2 hzs
        simp only [uninsertFromRow, ih']

private lemma uninsertFromRow_some_spec {y x : ℕ} {r r' : List ℕ}
    (hs : r.Pairwise (· ≤ ·)) (h : uninsertFromRow y r = (r', some x)) :
    x < y ∧ r'.length = r.length ∧ r'.Pairwise (· ≤ ·) ∧
    (∃ c, c < r.length ∧ nthD 0 r c = x ∧ nthD 0 r' c = y ∧
      (∀ d < c, nthD 0 r' d = nthD 0 r d) ∧
      (∀ d > c, nthD 0 r' d = nthD 0 r d) ∧
      (∀ d, c < d → d < r'.length → y ≤ nthD 0 r' d) ∧
      (∀ d < c, nthD 0 r d ≤ x)) := by
  induction r generalizing r' with
  | nil => simp [uninsertFromRow] at h
  | cons z zs ih =>
    simp only [List.pairwise_cons] at hs
    simp only [uninsertFromRow] at h
    cases hres : uninsertFromRow y zs with
    | mk zs' ob =>
      rw [hres] at h
      cases ob with
      | some x' =>
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hxy, hlen, hsort, c, hclt, hrc, hr'c, hlt, hgt, hyge, hle⟩ := ih hs.2 hres
        have hzx : z ≤ x' := hs.1 x' (uninsertFromRow_mem hres)
        refine ⟨hxy, by simp [hlen], ?_, c + 1, by simp [hclt], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, hsort⟩
          obtain ⟨d, hdlt, rfl⟩ := List.mem_iff_getElem.mp hw
          rw [← nthD_eq_getElem 0 zs' d hdlt]
          by_cases hdc : d = c
          · rw [hdc, hr'c]; omega
          · rcases Nat.lt_or_gt_of_ne hdc with hdc' | hdc'
            · rw [hlt d hdc', nthD_eq_getElem 0 zs d (by omega)]
              exact hs.1 _ (List.getElem_mem (by omega))
            · rw [hgt d hdc', nthD_eq_getElem 0 zs d (by omega)]
              exact hs.1 _ (List.getElem_mem (by omega))
        · simpa using hrc
        · simpa using hr'c
        · intro d hd
          cases d with
          | zero => simp
          | succ d' => simp only [nthD_cons_succ]; exact hlt d' (by omega)
        · intro d hd
          cases d with
          | zero => omega
          | succ d' => simp only [nthD_cons_succ]; exact hgt d' (by omega)
        · intro d hd hdlen
          cases d with
          | zero => omega
          | succ d' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hdlen
            simp only [nthD_cons_succ]
            exact hyge d' (by omega) hdlen
        · intro d hd
          cases d with
          | zero => simpa using hzx
          | succ d' => simp only [nthD_cons_succ]; exact hle d' (by omega)
      | none =>
        split_ifs at h with hzy
        · simp only [Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hnone : (uninsertFromRow y zs).2 = none := by rw [hres]
          obtain ⟨hxs, hmem⟩ := uninsertFromRow_none_iff.mp hnone
          rw [hres] at hxs
          dsimp only at hxs
          refine ⟨hzy, by simp, ?_, 0, by simp, rfl, rfl, fun _ hd => by omega,
              fun d hd => ?_, fun d hd hdlen => ?_, fun _ hd => by omega⟩
          · refine List.pairwise_cons.mpr ⟨fun w hw => hmem w hw, hs.2⟩
          · cases d with
            | zero => omega
            | succ d' => simp
          · cases d with
            | zero => omega
            | succ d' =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hdlen
              simp only [nthD_cons_succ]
              rw [nthD_eq_getElem 0 zs d' hdlen]
              exact hmem _ (List.getElem_mem hdlen)
        · simp at h

private lemma insertIntoRow_uninsertFromRow {y x : ℕ} {r r' : List ℕ}
    (hs : r.Pairwise (· ≤ ·)) (h : uninsertFromRow y r = (r', some x)) :
    insertIntoRow x r' = (r, some y) := by
  induction r generalizing r' with
  | nil => simp [uninsertFromRow] at h
  | cons z zs ih =>
    simp only [List.pairwise_cons] at hs
    simp only [uninsertFromRow] at h
    cases hres : uninsertFromRow y zs with
    | mk zs' ob =>
      rw [hres] at h
      cases ob with
      | some x' =>
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hzx : z ≤ x' := hs.1 x' (uninsertFromRow_mem hres)
        have hnot : ¬ (x' < z) := by omega
        simp only [insertIntoRow, hnot, ↓reduceIte, ih hs.2 hres]
      | none =>
        split_ifs at h with hzy
        · simp only [Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [insertIntoRow, hzy]
        · simp at h

-- Section 5: Row-list tableaux and RSK insertion/extraction

private lemma sortedGE_of_adj {l : List ℕ}
    (h : ∀ i, i + 1 < l.length → nthD 0 l (i + 1) ≤ nthD 0 l i) : l.SortedGE := by
  suffices l.Pairwise (· ≥ ·) from this.sortedGE
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih fun i hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      clear hb
      induction j with
      | zero =>
        have h0 := h 0 (by simpa using hj)
        simp only [nthD_cons_zero, nthD_cons_succ, nthD_eq_getElem 0 t 0 hj] at h0
        exact h0
      | succ j' ihj =>
        have hstep := h (j' + 1) (by simp; omega)
        simp only [nthD_cons_succ, nthD_eq_getElem 0 t (j' + 1) hj,
          nthD_eq_getElem 0 t j' (by omega)] at hstep
        exact ge_trans (ihj (by omega)) hstep
    · simpa using h (i + 1) (by simpa using hi)

private structure IsRowTab (rows : List (List ℕ)) : Prop where
  nonempty : ∀ r ∈ rows, r ≠ []
  row_sorted : ∀ r ∈ rows, r.Pairwise (· ≤ ·)
  lens_sorted : ∀ i, i + 1 < rows.length → (nthD [] rows (i + 1)).length ≤ (nthD [] rows i).length
  col_strict : ∀ i j, i + 1 < rows.length → j < (nthD [] rows (i + 1)).length →
    nthD 0 (nthD [] rows i) j < nthD 0 (nthD [] rows (i + 1)) j

private lemma isRowTab_nil : IsRowTab [] :=
  ⟨by simp, by simp, by simp, by simp⟩

private lemma isRowTab_tail {r : List ℕ} {rs : List (List ℕ)} (h : IsRowTab (r :: rs)) :
    IsRowTab rs where
  nonempty := fun s hs => h.nonempty s (List.mem_cons_of_mem r hs)
  row_sorted := fun s hs => h.row_sorted s (List.mem_cons_of_mem r hs)
  lens_sorted := fun i hi => by simpa using h.lens_sorted (i + 1) (by simpa using hi)
  col_strict := fun i j hi hj => by simpa using h.col_strict (i + 1) j (by simpa using hi) (by simpa using hj)

private lemma nthD_eq_default_of_le {α : Type*} (d : α) (l : List α) (i : ℕ) (hi : l.length ≤ i) :
    nthD d l i = d := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i' => exact ih i' (by simpa using hi)

private lemma isRowTab_lens_le_succ {rows : List (List ℕ)} (h : IsRowTab rows) (i : ℕ) :
    (nthD [] rows (i + 1)).length ≤ (nthD [] rows i).length := by
  by_cases hi : i + 1 < rows.length
  · exact h.lens_sorted i hi
  · rw [nthD_eq_default_of_le [] rows (i + 1) (Nat.not_lt.mp hi)]
    simp

private lemma isRowTab_lens_mono {rows : List (List ℕ)} (h : IsRowTab rows) {i₁ i₂ : ℕ}
    (hle : i₁ ≤ i₂) : (nthD [] rows i₂).length ≤ (nthD [] rows i₁).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih => exact le_trans (isRowTab_lens_le_succ h (i₁ + k)) (ih (by omega))

private lemma isRowTab_row_nonempty_of_lt {rows : List (List ℕ)} (h : IsRowTab rows) {i : ℕ}
    (hi : i < rows.length) : 0 < (nthD [] rows i).length := by
  rw [nthD_eq_getElem [] rows i hi]
  exact List.length_pos_of_ne_nil (h.nonempty _ (List.getElem_mem hi))

private lemma isRowTab_col_strict_lt {rows : List (List ℕ)} (h : IsRowTab rows) {i₁ i₂ j : ℕ}
    (hi : i₁ < i₂) (hi2 : i₂ < rows.length) (hj : j < (nthD [] rows i₂).length) :
    nthD 0 (nthD [] rows i₁) j < nthD 0 (nthD [] rows i₂) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  induction k generalizing j with
  | zero => exact h.col_strict i₁ j hi2 hj
  | succ k ih =>
    have hlt1 : i₁ + k + 1 < rows.length := by omega
    have hj1 : j < (nthD [] rows (i₁ + k + 1)).length :=
      lt_of_lt_of_le hj (isRowTab_lens_le_succ h (i₁ + k + 1))
    exact lt_trans (ih (by omega) hlt1 hj1) (h.col_strict (i₁ + k + 1) j hi2 hj)

private def appendLen (i : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | l :: ls =>
    match i with
    | 0 => (l + 1) :: ls
    | i + 1 => l :: appendLen i ls

private def popLen : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, l :: ls => if l ≤ 1 then ls else (l - 1) :: ls
  | i + 1, l :: ls => l :: popLen i ls

private def appendAtRow (i q : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[q]]
  | r :: rs =>
    match i with
    | 0 => (r ++ [q]) :: rs
    | i + 1 => r :: appendAtRow i q rs

private def popLast? : List ℕ → Option (List ℕ × ℕ)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: zs =>
    match popLast? (y :: zs) with
    | none => none
    | some (zs', last) => some (x :: zs', last)

private def popRowEnd (i : ℕ) : List (List ℕ) → Option (List (List ℕ) × ℕ)
  | [] => none
  | r :: rs =>
    match i with
    | 0 =>
      match popLast? r with
      | none => none
      | some (r', q) => some (if r'.isEmpty then rs else r' :: rs, q)
    | i + 1 =>
      match popRowEnd i rs with
      | none => none
      | some (rs', q) => some (r :: rs', q)

private def rskInsertRows (x : ℕ) : List (List ℕ) → List (List ℕ) × (ℕ × ℕ)
  | [] => ([[x]], (0, 0))
  | r :: rs =>
    let res := insertIntoRow x r
    match res.2 with
    | none => (res.1 :: rs, (0, r.length))
    | some y =>
      let res' := rskInsertRows y rs
      (res.1 :: res'.1, (res'.2.1 + 1, res'.2.2))

private def rskExtractRows : List (List ℕ) → ℕ → Option (List (List ℕ) × ℕ)
  | [], _ => none
  | r :: rs, 0 =>
    match popLast? r with
    | none => none
    | some (r', y) => some (if r'.isEmpty then rs else r' :: rs, y)
  | r :: rs, i + 1 =>
    match rskExtractRows rs i with
    | none => none
    | some (rs', y) =>
      let res := uninsertFromRow y r
      match res.2 with
      | none => none
      | some x => some (res.1 :: rs', x)

private lemma popLast?_some_spec {r r' : List ℕ} {x : ℕ} (h : popLast? r = some (r', x)) :
    r = r' ++ [x] ∧ r'.length + 1 = r.length := by
  induction r generalizing r' with
  | nil => simp [popLast?] at h
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [popLast?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | cons b t' =>
      simp only [popLast?] at h
      cases hpop : popLast? (b :: t') with
      | none => rw [hpop] at h; simp at h
      | some p =>
        rw [hpop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨heq, hlen⟩ := ih hpop
        refine ⟨by rw [heq]; rfl, by simp [hlen]⟩

private lemma popLast?_of_ne_nil {r : List ℕ} (hr : r ≠ []) :
    ∃ r' x, popLast? r = some (r', x) := by
  induction r with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact ⟨[], a, rfl⟩
    | cons b t' =>
      obtain ⟨r', x, hx⟩ := ih (by simp)
      exact ⟨a :: r', x, by simp [popLast?, hx]⟩

private lemma popLast?_append_singleton (r : List ℕ) (x : ℕ) :
    popLast? (r ++ [x]) = some (r, x) := by
  induction r with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have : (a :: b :: t') ++ [x] = a :: b :: (t' ++ [x]) := rfl
      rw [this]
      rw [List.cons_append] at ih
      simp only [popLast?, ih]

private lemma appendLen_length (i : ℕ) (ls : List ℕ) (hi : i ≤ ls.length) :
    (appendLen i ls).length = if i < ls.length then ls.length else ls.length + 1 := by
  induction ls generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [appendLen]
  | cons l ls' ih =>
    cases i with
    | zero => simp [appendLen]
    | succ i' =>
      simp only [appendLen, List.length_cons, Nat.succ_lt_succ_iff]
      rw [ih i' (by simpa using hi)]
      by_cases hlt : i' < ls'.length
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]

private lemma appendLen_nthD_zero (i : ℕ) (ls : List ℕ) :
    nthD 0 (appendLen i ls) 0 =
      match ls with
      | [] => 1
      | l :: _ => if i = 0 then l + 1 else l := by
  cases ls with
  | nil => simp [appendLen]
  | cons l ls' =>
    cases i with
    | zero => simp [appendLen]
    | succ i' => simp [appendLen]

private lemma appendAtRow_map_length (i q : ℕ) (rows : List (List ℕ)) (hi : i ≤ rows.length) :
    (appendAtRow i q rows).map List.length = appendLen i (rows.map List.length) := by
  induction rows generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [appendAtRow, appendLen]
  | cons r rs ih =>
    cases i with
    | zero => simp [appendAtRow, appendLen]
    | succ i' =>
      simp only [appendAtRow, appendLen, List.map_cons, List.cons.injEq, true_and]
      exact ih i' (by simpa using hi)

private lemma appendAtRow_nthD_last (i q : ℕ) (rows : List (List ℕ)) (hi : i ≤ rows.length) :
    (nthD [] (appendAtRow i q rows) i).getLastD 0 = q := by
  induction rows generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [appendAtRow]
  | cons r rs ih =>
    cases i with
    | zero => simp [appendAtRow]
    | succ i' =>
      simp only [appendAtRow, nthD_cons_succ]
      exact ih i' (by simpa using hi)

private lemma appendAtRow_nthD_ne (i k q : ℕ) (rows : List (List ℕ))
    (hi : i ≤ rows.length) (hik : k ≠ i) :
    nthD [] (appendAtRow i q rows) k = nthD [] rows k := by
  induction rows generalizing i k with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases k with
    | zero => contradiction
    | succ k' => simp [appendAtRow]
  | cons r rs ih =>
    cases i with
    | zero =>
      cases k with
      | zero => contradiction
      | succ k' => simp [appendAtRow]
    | succ i' =>
      cases k with
      | zero => simp [appendAtRow]
      | succ k' => simp only [appendAtRow, nthD_cons_succ]; exact ih i' k' (by simpa using hi) (by omega)

private lemma rskInsertRows_col_le {rows : List (List ℕ)} (h : IsRowTab rows) (x c₀ : ℕ)
    (hc : rows = [] ∨ (nthD [] rows 0).length ≤ c₀ ∨ x < nthD 0 (nthD [] rows 0) c₀) :
    (rskInsertRows x rows).2.2 ≤ c₀ := by
  induction rows generalizing x c₀ with
  | nil => simp [rskInsertRows]
  | cons r rs ih =>
    simp only [rskInsertRows]
    have hc1 : bumpIdx x r ≤ c₀ := by
      rcases hc with hnil | hlen | hlt
      · cases hnil
      · simp only [nthD_cons_zero] at hlen
        exact le_trans (bumpIdx_le_length x r) hlen
      · simp only [nthD_cons_zero] at hlt
        by_cases hrc : c₀ < r.length
        · exact bumpIdx_le_of_lt hrc hlt
        · exact le_trans (bumpIdx_le_length x r) (Nat.not_lt.mp hrc)
    cases hres : insertIntoRow x r with
    | mk r' ob =>
      dsimp only
      cases ob with
      | none =>
        obtain ⟨_, hidx, _⟩ := insertIntoRow_none_spec hres
        simpa [← hidx] using hc1
      | some y =>
        have hrs := isRowTab_tail h
        have hspec := insertIntoRow_some_spec hres
        have hy : nthD 0 r (bumpIdx x r) = y := hspec.2.2.2.1
        refine le_trans (ih hrs y (bumpIdx x r) ?_) hc1
        cases rs with
        | nil => left; rfl
        | cons r₁ rs₁ =>
          right
          by_cases hlt : bumpIdx x r < r₁.length
          · right
            have hcol := h.col_strict 0 (bumpIdx x r) (by simp) (by simpa using hlt)
            simpa [hy] using hcol
          · left
            simpa using Nat.not_lt.mp hlt

private lemma rskInsertRows_spec {rows : List (List ℕ)} (h : IsRowTab rows) (x : ℕ) :
    let res := rskInsertRows x rows
    IsRowTab res.1 ∧
    res.2.1 ≤ rows.length ∧
    res.2.2 = (nthD [] rows res.2.1).length ∧
    res.1.map List.length = appendLen res.2.1 (rows.map List.length) ∧
    (∀ v ∈ res.1.flatten, v = x ∨ v ∈ rows.flatten) := by
  induction rows generalizing x with
  | nil =>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp [rskInsertRows], by simp [rskInsertRows],
      by simp [rskInsertRows, appendLen], ?_⟩
    · intro r hr; simp only [rskInsertRows, List.mem_singleton] at hr; subst hr; simp
    · intro r hr; simp only [rskInsertRows, List.mem_singleton] at hr; subst hr; simp
    · intro i hi; simp [rskInsertRows] at hi
    · intro i j hi; simp [rskInsertRows] at hi
    · intro v hv; simp [rskInsertRows] at hv; left; exact hv
  | cons r rs ih =>
    simp only [rskInsertRows]
    have hrs := isRowTab_tail h
    have hr_ne : r ≠ [] := h.nonempty r (by simp)
    have hr_sort : r.Pairwise (· ≤ ·) := h.row_sorted r (by simp)
    cases hres : insertIntoRow x r with
    | mk r' ob =>
      dsimp only
      have hr'_ne : r' ≠ [] := by
        have := insertIntoRow_nonempty x r
        rw [hres] at this
        exact this
      have hr'_sort : r'.Pairwise (· ≤ ·) := by
        have := insertIntoRow_sorted (x := x) hr_sort
        rw [hres] at this
        exact this
      cases ob with
      | none =>
        obtain ⟨rfl, _, _⟩ := insertIntoRow_none_spec hres
        refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp, by simp, by simp [appendLen], ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hss
          · exact hr'_ne
          · exact hrs.nonempty s hss
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hss
          · exact hr'_sort
          · exact hrs.row_sorted s hss
        · intro i hi
          cases i with
          | zero =>
            simp only [nthD_cons_zero, nthD_cons_succ, List.length_append, List.length_singleton]
            have h0 := h.lens_sorted 0 (by simpa using hi)
            simp only [nthD_cons_zero, nthD_cons_succ] at h0
            omega
          | succ i' =>
            simp only [nthD_cons_succ]
            exact hrs.lens_sorted i' (by simpa using hi)
        · intro i j hi hj
          cases i with
          | zero =>
            simp only [nthD_cons_zero, nthD_cons_succ] at hj ⊢
            have hjr : j < r.length := lt_of_lt_of_le hj (by
              have h0 := h.lens_sorted 0 (by simpa using hi)
              simpa using h0)
            have hget : nthD 0 (r ++ [x]) j = nthD 0 r j := by
              rw [nthD_eq_getElem 0 (r ++ [x]) j (by simp; omega),
                  nthD_eq_getElem 0 r j hjr, List.getElem_append_left hjr]
            rw [hget]
            exact h.col_strict 0 j (by simpa using hi) (by simpa using hj)
          | succ i' =>
            simp only [nthD_cons_succ] at hj ⊢
            exact hrs.col_strict i' j (by simpa using hi) hj
        · intro v hv
          simp only [List.flatten_cons, List.mem_append, List.mem_singleton] at hv ⊢
          rcases hv with (hvr | rfl) | hvrs
          · right; left; exact hvr
          · left; rfl
          · right; right; exact hvrs
      | some y =>
        obtain ⟨hb_lt, hr'len, hxy, hry, hr'x, hpre, hother, hle⟩ := insertIntoRow_some_spec hres
        obtain ⟨ih_tab, ih_i, ih_j, ih_map, ih_mem⟩ := ih hrs y
        have hcol_le : (rskInsertRows y rs).2.2 ≤ bumpIdx x r := by
          refine rskInsertRows_col_le hrs y (bumpIdx x r) ?_
          cases rs with
          | nil => left; rfl
          | cons r₁ rs₁ =>
            right
            by_cases hlt : bumpIdx x r < r₁.length
            · right
              have hcol := h.col_strict 0 (bumpIdx x r) (by simp) (by simpa using hlt)
              simpa [hry] using hcol
            · left
              simpa using Nat.not_lt.mp hlt
        have hrs'_len : (nthD [] (rskInsertRows y rs).1 0).length ≤ r'.length := by
          have h0_len : (nthD [] (rskInsertRows y rs).1 0).length =
              nthD 0 (appendLen (rskInsertRows y rs).2.1 (rs.map List.length)) 0 := by
            rw [← ih_map]
            cases (rskInsertRows y rs).1 with
            | nil => simp
            | cons a as => simp
          rw [h0_len, appendLen_nthD_zero, hr'len]
          have hr_pos : 0 < r.length := List.length_pos_of_ne_nil hr_ne
          cases rs with
          | nil => simp; exact hr_pos
          | cons r₁ rs₁ =>
            simp only [List.map_cons]
            split_ifs with h0
            · rw [h0] at ih_j
              simp only [nthD_cons_zero] at ih_j
              omega
            · have h0' := h.lens_sorted 0 (by simp)
              simp only [nthD_cons_zero, nthD_cons_succ] at h0'
              exact h0'
        refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp [ih_i], by simpa using ih_j,
          by simp [appendLen, hr'len, ih_map], ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hss
          · exact hr'_ne
          · exact ih_tab.nonempty s hss
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hss
          · exact hr'_sort
          · exact ih_tab.row_sorted s hss
        · intro i hi
          cases i with
          | zero => simpa using hrs'_len
          | succ i' =>
            simp only [nthD_cons_succ]
            exact ih_tab.lens_sorted i' (by simpa using hi)
        · intro i j hi hj
          cases i with
          | zero =>
            simp only [nthD_cons_zero, nthD_cons_succ] at hj ⊢
            cases rs with
            | nil =>
              simp only [rskInsertRows, nthD_cons_zero, List.length_singleton] at hj ⊢
              have hj0 : j = 0 := by omega
              subst hj0
              by_cases hb0 : bumpIdx x r = 0
              · have hr'0 : nthD 0 r' 0 = x := by
                  calc nthD 0 r' 0 = nthD 0 r' (bumpIdx x r) := by rw [hb0]
                    _ = x := hr'x
                rw [hr'0]; exact hxy
              · have h0lt : 0 < bumpIdx x r := Nat.pos_of_ne_zero hb0
                rw [hother 0 (Ne.symm hb0)]
                exact lt_of_le_of_lt (hpre 0 h0lt) hxy
            | cons r₁ rs₁ =>
              cases hres1 : insertIntoRow y r₁ with
              | mk r₁' ob1 =>
                have hrow0 : nthD [] (rskInsertRows y (r₁ :: rs₁)).1 0 = r₁' := by
                  simp only [rskInsertRows, hres1]
                  cases ob1 <;> rfl
                rw [hrow0] at hj ⊢
                cases ob1 with
                | none =>
                  obtain ⟨rfl, _, hmem1⟩ := insertIntoRow_none_spec hres1
                  have hj_lt : j < r₁.length + 1 := by simpa using hj
                  by_cases hjl : j = r₁.length
                  · subst hjl
                    have hget : nthD 0 (r₁ ++ [y]) r₁.length = y := by
                      rw [nthD_eq_getElem 0 (r₁ ++ [y]) r₁.length (by simp)]
                      simp
                    rw [hget]
                    have hr1_le_b : r₁.length ≤ bumpIdx x r := by
                      by_contra! hlt
                      have hcol := h.col_strict 0 (bumpIdx x r) (by simp) (by simpa using hlt)
                      simp only [nthD_cons_zero, nthD_cons_succ, hry] at hcol
                      have hmem_y : nthD 0 r₁ (bumpIdx x r) ≤ y := by
                        rw [nthD_eq_getElem 0 r₁ (bumpIdx x r) hlt]
                        exact hmem1 _ (List.getElem_mem hlt)
                      omega
                    rcases eq_or_lt_of_le hr1_le_b with heq | hlt
                    · rw [heq, hr'x]; exact hxy
                    · rw [hother r₁.length (ne_of_lt hlt)]
                      exact lt_of_le_of_lt (hpre r₁.length hlt) hxy
                  · have hjr1 : j < r₁.length := by omega
                    have hget : nthD 0 (r₁ ++ [y]) j = nthD 0 r₁ j := by
                      rw [nthD_eq_getElem 0 (r₁ ++ [y]) j (by simp; omega),
                          nthD_eq_getElem 0 r₁ j hjr1, List.getElem_append_left hjr1]
                    rw [hget]
                    have hcol := h.col_strict 0 j (by simp) (by simpa using hjr1)
                    simp only [nthD_cons_zero, nthD_cons_succ] at hcol
                    exact lt_of_le_of_lt (hle j) hcol
                | some z =>
                  obtain ⟨hb1_lt, hr1'len, hyz, hr1z, hr1'y, _, hother1, _⟩ := insertIntoRow_some_spec hres1
                  rw [hr1'len] at hj
                  by_cases hjb : j = bumpIdx y r₁
                  · rw [hjb, hr1'y]
                    have hb1_le : bumpIdx y r₁ ≤ bumpIdx x r := by
                      by_cases hbr1 : bumpIdx x r < r₁.length
                      · refine bumpIdx_le_of_lt hbr1 ?_
                        have hcol := h.col_strict 0 (bumpIdx x r) (by simp) (by simpa using hbr1)
                        simpa [hry] using hcol
                      · exact le_trans (le_of_lt hb1_lt) (Nat.not_lt.mp hbr1)
                    rcases eq_or_lt_of_le hb1_le with heq | hlt
                    · rw [heq, hr'x]; exact hxy
                    · rw [hother (bumpIdx y r₁) (ne_of_lt hlt)]
                      exact lt_of_le_of_lt (hpre (bumpIdx y r₁) hlt) hxy
                  · rw [hother1 j hjb]
                    have hcol := h.col_strict 0 j (by simp) (by simpa using hj)
                    simp only [nthD_cons_zero, nthD_cons_succ] at hcol
                    exact lt_of_le_of_lt (hle j) hcol
          | succ i' =>
            simp only [nthD_cons_succ] at hj ⊢
            exact ih_tab.col_strict i' j (by simpa using hi) hj
        · intro v hv
          simp only [List.flatten_cons, List.mem_append] at hv ⊢
          rcases hv with hvr' | hvrs'
          · obtain ⟨c, hclt, rfl⟩ := List.mem_iff_getElem.mp hvr'
            rw [← nthD_eq_getElem 0 r' c hclt]
            by_cases hcb : c = bumpIdx x r
            · left; rw [hcb, hr'x]
            · rw [hother c hcb]
              have hclt' : c < r.length := by rw [← hr'len]; exact hclt
              rw [nthD_eq_getElem 0 r c hclt']
              right; left; exact List.getElem_mem hclt'
          · rcases ih_mem v hvrs' with rfl | hvrs
            · right; left
              rw [← hry, nthD_eq_getElem 0 r (bumpIdx x r) hb_lt]
              exact List.getElem_mem hb_lt
            · right; right; exact hvrs

private lemma rskInsertRows_bump_mono {rows : List (List ℕ)} (h : IsRowTab rows)
    {x₁ x₂ : ℕ} (hle : x₁ ≤ x₂) :
    let r1 := rskInsertRows x₁ rows
    let r2 := rskInsertRows x₂ r1.1
    r2.2.1 ≤ r1.2.1 ∧ r1.2.2 < r2.2.2 := by
  induction rows generalizing x₁ x₂ with
  | nil =>
    have hnot : ¬ (x₂ < x₁) := by omega
    simp [rskInsertRows, insertIntoRow, hnot]
  | cons r rs ih =>
    simp only [rskInsertRows]
    have hrs := isRowTab_tail h
    have hr_sort : r.Pairwise (· ≤ ·) := h.row_sorted r (by simp)
    have hmono := insertIntoRow_bump_mono hr_sort hle (rfl : (insertIntoRow x₁ r).1 = _)
    cases h1 : insertIntoRow x₁ r with
    | mk r₁ o₁ =>
      dsimp only
      cases o₁ with
      | none =>
        obtain ⟨rfl, _, hmem⟩ := insertIntoRow_none_spec h1
        have h2 : (insertIntoRow x₂ (r ++ [x₁])).2 = none := by
          by_contra hsome
          cases h2' : insertIntoRow x₂ (r ++ [x₁]) with
          | mk r₂ ob2 =>
            rw [h2'] at hsome
            cases ob2 with
            | none => simp at hsome
            | some y₂ =>
              obtain ⟨hlt2, _, hxy2, hry2, _, _, _, _⟩ := insertIntoRow_some_spec h2'
              have hy2_mem : y₂ ∈ r ++ [x₁] := by
                rw [← hry2, nthD_eq_getElem 0 (r ++ [x₁]) _ hlt2]
                exact List.getElem_mem hlt2
              rcases List.mem_append.mp hy2_mem with hyr | hyx1
              · have := hmem y₂ hyr; omega
              · simp only [List.mem_singleton] at hyx1; omega
        cases h2' : insertIntoRow x₂ (r ++ [x₁]) with
        | mk r₂ ob2 =>
          rw [h2'] at h2
          dsimp only at h2
          subst h2
          simp [rskInsertRows, h2']
      | some y₁ =>
        obtain ⟨hb1_lt, hr1_len, _, hry1, _, _, _, _⟩ := insertIntoRow_some_spec h1
        cases h2 : insertIntoRow x₂ r₁ with
        | mk r₂ ob2 =>
          dsimp only
          cases ob2 with
          | none =>
            have hj1 : (rskInsertRows y₁ rs).2.2 ≤ bumpIdx x₁ r := by
              refine rskInsertRows_col_le hrs y₁ (bumpIdx x₁ r) ?_
              cases rs with
              | nil => left; rfl
              | cons r' rs' =>
                right
                by_cases hlt : bumpIdx x₁ r < r'.length
                · right
                  have hcol := h.col_strict 0 (bumpIdx x₁ r) (by simp) (by simpa using hlt)
                  simpa [hry1] using hcol
                · left
                  simpa using Nat.not_lt.mp hlt
            simp only [rskInsertRows, h2, hr1_len]
            exact ⟨Nat.zero_le _, lt_of_le_of_lt hj1 hb1_lt⟩
          | some y₂ =>
            have hy12 : y₁ ≤ y₂ := hmono.2 y₁ y₂ (by simp [h1]) (by simp [h1, h2])
            obtain ⟨hi, hj⟩ := ih hrs hy12
            simp only [rskInsertRows, h2]
            exact ⟨Nat.succ_le_succ hi, hj⟩

-- Section 6: Extraction, round-trips, and full RSK fold/unfold

private lemma popLen_appendLen (i : ℕ) (ls : List ℕ) (hi : i ≤ ls.length) (hpos : ∀ l ∈ ls, 0 < l) :
    popLen i (appendLen i ls) = ls := by
  induction ls generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [appendLen, popLen]
  | cons l ls' ih =>
    cases i with
    | zero =>
      have hl : 0 < l := hpos l (by simp)
      have hnot : ¬ (l + 1 ≤ 1) := by omega
      simp [appendLen, popLen, hnot]
    | succ i' =>
      simp only [appendLen, popLen, List.cons.injEq, true_and]
      exact ih i' (by simpa using hi) (fun m hm => hpos m (List.mem_cons_of_mem l hm))

private lemma appendLen_popLen (i : ℕ) (ls : List ℕ) (hi : i < ls.length)
    (hpos : ∀ l ∈ ls, 0 < l) (hdec : i + 1 < ls.length → nthD 0 ls (i + 1) < nthD 0 ls i) :
    appendLen i (popLen i ls) = ls := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons l ls' ih =>
    cases i with
    | zero =>
      simp only [popLen]
      split_ifs with hl1
      · have hl : l = 1 := by have := hpos l (by simp); omega
        cases ls' with
        | nil => simp [appendLen, hl]
        | cons l₁ ls'' =>
          have h0 := hdec (by simp)
          simp only [nthD_cons_zero, nthD_cons_succ] at h0
          have hl₁ : 0 < l₁ := hpos l₁ (by simp)
          omega
      · simp only [appendLen]
        congr 1
        omega
    | succ i' =>
      simp only [popLen, appendLen, List.cons.injEq, true_and]
      exact ih i' (by simpa using hi) (fun m hm => hpos m (List.mem_cons_of_mem l hm))
        (fun hlt => by simpa using hdec (by simpa using hlt))

private lemma popRowEnd_map_length {rows rows' : List (List ℕ)} {i q : ℕ}
    (h : popRowEnd i rows = some (rows', q)) :
    rows'.map List.length = popLen i (rows.map List.length) := by
  induction rows generalizing i rows' with
  | nil => simp [popRowEnd] at h
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [popRowEnd] at h
      cases hpop : popLast? r with
      | none => rw [hpop] at h; simp at h
      | some p =>
        rw [hpop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨heq, hlen⟩ := popLast?_some_spec hpop
        simp only [List.map_cons, popLen]
        cases hp1 : p.1 with
        | nil =>
          have hr1 : r.length = 1 := by simp [hp1] at hlen; omega
          simp [hr1]
        | cons a t =>
          have hnot : ¬ r.length ≤ 1 := by simp [hp1] at hlen; omega
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, hnot]
          congr 1
          rw [← hlen, hp1]; simp
    | succ i' =>
      simp only [popRowEnd] at h
      cases hpop : popRowEnd i' rs with
      | none => rw [hpop] at h; simp at h
      | some p =>
        rw [hpop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.map_cons, popLen, List.cons.injEq, true_and]
        exact ih hpop

private lemma popRowEnd_flatten_length {rows rows' : List (List ℕ)} {i q : ℕ}
    (h : popRowEnd i rows = some (rows', q)) :
    rows'.flatten.length + 1 = rows.flatten.length := by
  induction rows generalizing i rows' with
  | nil => simp [popRowEnd] at h
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [popRowEnd] at h
      cases hpop : popLast? r with
      | none => rw [hpop] at h; simp at h
      | some p =>
        rw [hpop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨heq, _⟩ := popLast?_some_spec hpop
        cases hp1 : p.1 with
        | nil => simp [heq, hp1]
        | cons a t => simp [heq, hp1]; omega
    | succ i' =>
      simp only [popRowEnd] at h
      cases hpop : popRowEnd i' rs with
      | none => rw [hpop] at h; simp at h
      | some p =>
        rw [hpop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := ih hpop
        simp only [List.flatten_cons, List.length_append]
        omega

private lemma popRowEnd_appendAtRow {rows : List (List ℕ)} (h : IsRowTab rows) (i q : ℕ)
    (hi : i ≤ rows.length) :
    popRowEnd i (appendAtRow i q rows) = some (rows, q) := by
  induction rows generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [appendAtRow, popRowEnd, popLast?]
  | cons r rs ih =>
    cases i with
    | zero =>
      have hr_ne : r ≠ [] := h.nonempty r (by simp)
      simp only [appendAtRow, popRowEnd, popLast?_append_singleton]
      have hnot : r.isEmpty = false := List.isEmpty_eq_false_iff.mpr hr_ne
      simp [hnot]
    | succ i' =>
      have hrs := isRowTab_tail h
      simp only [appendAtRow, popRowEnd, ih hrs i' (by simpa using hi)]

private lemma appendAtRow_popRowEnd {rows rows' : List (List ℕ)} (h : IsRowTab rows) {i q : ℕ}
    (hi : i < rows.length)
    (hcorner : i + 1 < rows.length → (nthD [] rows (i + 1)).length < (nthD [] rows i).length)
    (hpop : popRowEnd i rows = some (rows', q)) :
    appendAtRow i q rows' = rows := by
  induction rows generalizing i rows' with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [popRowEnd] at hpop
      cases hlast : popLast? r with
      | none => rw [hlast] at hpop; simp at hpop
      | some p =>
        rw [hlast] at hpop
        simp only [Option.some.injEq, Prod.mk.injEq] at hpop
        obtain ⟨rfl, rfl⟩ := hpop
        obtain ⟨heq, hlen⟩ := popLast?_some_spec hlast
        cases hp1 : p.1 with
        | nil =>
          have hr1 : r.length = 1 := by simp [hp1] at hlen; omega
          cases rs with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, appendAtRow]
            rw [heq, hp1]; rfl
          | cons r₁ rs₁ =>
            have hc := hcorner (by simp)
            simp only [nthD_cons_zero, nthD_cons_succ] at hc
            have hr₁_pos : 0 < r₁.length := List.length_pos_of_ne_nil (h.nonempty r₁ (by simp))
            omega
        | cons a t =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, appendAtRow]
          rw [heq, hp1]
    | succ i' =>
      have hrs := isRowTab_tail h
      simp only [popRowEnd] at hpop
      cases hpop' : popRowEnd i' rs with
      | none => rw [hpop'] at hpop; simp at hpop
      | some p =>
        rw [hpop'] at hpop
        simp only [Option.some.injEq, Prod.mk.injEq] at hpop
        obtain ⟨rfl, rfl⟩ := hpop
        have ih' := ih hrs (by simpa using hi) (fun hlt => by simpa using hcorner (by simpa using hlt)) hpop'
        simp only [appendAtRow, ih']

private def maxRowVal : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => max (r.getLastD 0) (maxRowVal rs)

private def firstRowWith (q : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => if r.getLastD 0 = q then 0 else firstRowWith q rs + 1

private def maxRowIdx (rows : List (List ℕ)) : ℕ :=
  firstRowWith (maxRowVal rows) rows

private lemma maxRowVal_ge_mem {rows : List (List ℕ)} (h : IsRowTab rows) :
    ∀ r ∈ rows, ∀ x ∈ r, x ≤ maxRowVal rows := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    intro s hs x hx
    rcases List.mem_cons.mp hs with rfl | hss
    · exact le_trans (list_sorted_mem_getLastD (h.row_sorted s (by simp)) hx) (le_max_left _ _)
    · exact le_trans (ih (isRowTab_tail h) s hss x hx) (le_max_right _ _)

private lemma maxRowVal_ge_getLastD (rows : List (List ℕ)) (i : ℕ) :
    (nthD [] rows i).getLastD 0 ≤ maxRowVal rows := by
  induction rows generalizing i with
  | nil => simp [maxRowVal]
  | cons r rs ih =>
    cases i with
    | zero => simp [maxRowVal]
    | succ i' => exact le_trans (ih i') (le_max_right _ _)

private lemma maxRowVal_exists {rows : List (List ℕ)} (hne : rows ≠ []) :
    ∃ r ∈ rows, r.getLastD 0 = maxRowVal rows := by
  induction rows with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil => exact ⟨r, by simp, by simp [maxRowVal]⟩
    | cons r₁ rs₁ =>
      obtain ⟨s, hs, hsq⟩ := ih (by simp)
      rw [maxRowVal]
      rcases le_total (r.getLastD 0) (maxRowVal (r₁ :: rs₁)) with hle | hle
      · rw [max_eq_right hle]
        exact ⟨s, List.mem_cons_of_mem r hs, hsq⟩
      · rw [max_eq_left hle]
        exact ⟨r, by simp, rfl⟩

private lemma firstRowWith_spec {q : ℕ} {rows : List (List ℕ)}
    (hex : ∃ r ∈ rows, r.getLastD 0 = q) :
    firstRowWith q rows < rows.length ∧
    (nthD [] rows (firstRowWith q rows)).getLastD 0 = q ∧
    ∀ k < firstRowWith q rows, (nthD [] rows k).getLastD 0 ≠ q := by
  induction rows with
  | nil => simp at hex
  | cons r rs ih =>
    simp only [firstRowWith]
    split_ifs with hq
    · exact ⟨by simp, by simpa using hq, fun k hk => by omega⟩
    · have hex' : ∃ s ∈ rs, s.getLastD 0 = q := by
        rcases hex with ⟨s, hs, hsq⟩
        rcases List.mem_cons.mp hs with rfl | hss
        · contradiction
        · exact ⟨s, hss, hsq⟩
      obtain ⟨hlt, hlast, hne⟩ := ih hex'
      refine ⟨by simp [hlt], by simpa using hlast, fun k hk => ?_⟩
      cases k with
      | zero => simpa using hq
      | succ k' => simpa using hne k' (by omega)

private lemma maxRowIdx_spec {rows : List (List ℕ)} (h : IsRowTab rows) (hne : rows ≠ []) :
    let i := maxRowIdx rows
    let q := maxRowVal rows
    i < rows.length ∧
    (nthD [] rows i).getLastD 0 = q ∧
    (∀ k < i, (nthD [] rows k).getLastD 0 < q) ∧
    (i + 1 < rows.length → (nthD [] rows (i + 1)).length < (nthD [] rows i).length) := by
  have hex := maxRowVal_exists hne
  obtain ⟨hlt, hlast, hne_lt⟩ := firstRowWith_spec hex
  dsimp only [maxRowIdx]
  refine ⟨hlt, hlast, fun k hk => ?_, fun hsucc => ?_⟩
  · exact lt_of_le_of_ne (maxRowVal_ge_getLastD rows k) (hne_lt k hk)
  · have hle := h.lens_sorted (firstRowWith (maxRowVal rows) rows) hsucc
    by_contra! hge
    have heq : (nthD [] rows (firstRowWith (maxRowVal rows) rows + 1)).length =
        (nthD [] rows (firstRowWith (maxRowVal rows) rows)).length :=
      le_antisymm hle hge
    have hpos : 0 < (nthD [] rows (firstRowWith (maxRowVal rows) rows)).length :=
      isRowTab_row_nonempty_of_lt h hlt
    have hcol := h.col_strict (firstRowWith (maxRowVal rows) rows)
      ((nthD [] rows (firstRowWith (maxRowVal rows) rows)).length - 1)
      hsucc (by rw [heq]; omega)
    have hne1 : nthD [] rows (firstRowWith (maxRowVal rows) rows) ≠ [] := by
      rw [nthD_eq_getElem [] rows _ hlt]
      exact h.nonempty _ (List.getElem_mem hlt)
    have hne2 : nthD [] rows (firstRowWith (maxRowVal rows) rows + 1) ≠ [] := by
      rw [nthD_eq_getElem [] rows _ hsucc]
      exact h.nonempty _ (List.getElem_mem hsucc)
    have hl1 := list_getLastD_eq_nthD hne1
    have hl2 := list_getLastD_eq_nthD hne2
    rw [← hl1, hlast, ← heq, ← hl2] at hcol
    have hle2 := maxRowVal_ge_getLastD rows (firstRowWith (maxRowVal rows) rows + 1)
    omega

private lemma popRowEnd_tab {rows rows' : List (List ℕ)} (h : IsRowTab rows) {i q : ℕ}
    (hi : i < rows.length)
    (hcorner : i + 1 < rows.length → (nthD [] rows (i + 1)).length < (nthD [] rows i).length)
    (hpop : popRowEnd i rows = some (rows', q)) :
    IsRowTab rows' ∧ (∀ v ∈ rows'.flatten, v ∈ rows.flatten) ∧
    (∀ k < i, nthD [] rows' k = nthD [] rows k) ∧
    (∀ k, i < k → nthD [] rows' k = nthD [] rows k) := by
  induction rows generalizing i rows' with
  | nil => simp at hi
  | cons r rs ih =>
    have hrs := isRowTab_tail h
    have hr_sort : r.Pairwise (· ≤ ·) := h.row_sorted r (by simp)
    cases i with
    | zero =>
      simp only [popRowEnd] at hpop
      cases hlast : popLast? r with
      | none => rw [hlast] at hpop; simp at hpop
      | some p =>
        rw [hlast] at hpop
        simp only [Option.some.injEq, Prod.mk.injEq] at hpop
        obtain ⟨rfl, hq_eq⟩ := hpop
        subst hq_eq
        obtain ⟨heq, hlen⟩ := popLast?_some_spec hlast
        have hr'_sort : p.1.Pairwise (· ≤ ·) := by
          rw [heq] at hr_sort
          exact hr_sort.sublist (List.sublist_append_left p.1 [p.2])
        cases hp1 : p.1 with
        | nil =>
          have hr1 : r.length = 1 := by simp [hp1] at hlen; omega
          have hrs_nil : rs = [] := by
            cases rs with
            | nil => rfl
            | cons r₁ rs₁ =>
              have hc := hcorner (by simp)
              simp only [nthD_cons_zero, nthD_cons_succ] at hc
              have hr₁_pos : 0 < r₁.length := List.length_pos_of_ne_nil (h.nonempty r₁ (by simp))
              omega
          subst hrs_nil
          refine ⟨isRowTab_nil, by simp, fun _ hk => by omega, fun k hk => ?_⟩
          cases k with
          | zero => omega
          | succ k' => simp
        | cons a t =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun _ hk => by omega, fun k hk => ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hss
            · simp
            · exact hrs.nonempty s hss
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hss
            · rw [← hp1]; exact hr'_sort
            · exact hrs.row_sorted s hss
          · intro k hk
            cases k with
            | zero =>
              have hc := hcorner (by simpa using hk)
              simp only [nthD_cons_zero, nthD_cons_succ] at hc ⊢
              rw [hp1] at hlen
              omega
            | succ k' =>
              simp only [nthD_cons_succ]
              exact hrs.lens_sorted k' (by simpa using hk)
          · intro k j hk hj
            cases k with
            | zero =>
              simp only [nthD_cons_zero, nthD_cons_succ] at hj ⊢
              have hjr' : j < p.1.length := by
                have hc := hcorner (by simpa using hk)
                simp only [nthD_cons_zero, nthD_cons_succ] at hc
                rw [hp1] at hlen ⊢
                omega
              have hget : nthD 0 p.1 j = nthD 0 r j := by
                rw [heq, nthD_eq_getElem 0 p.1 j hjr', nthD_eq_getElem 0 (p.1 ++ [p.2]) j (by simp; omega),
                    List.getElem_append_left hjr']
              rw [hp1] at hget
              rw [hget]
              exact h.col_strict 0 j (by simpa using hk) (by simpa using hj)
            | succ k' =>
              simp only [nthD_cons_succ] at hj ⊢
              exact hrs.col_strict k' j (by simpa using hk) hj
          · intro v hv
            simp only [List.flatten_cons, List.mem_append] at hv ⊢
            rcases hv with hva | hvrs
            · left; rw [heq, hp1]; exact List.mem_append_left [p.2] hva
            · right; exact hvrs
          · cases k with
            | zero => omega
            | succ k' => simp
    | succ i' =>
      simp only [popRowEnd] at hpop
      cases hpop' : popRowEnd i' rs with
      | none => rw [hpop'] at hpop; simp at hpop
      | some p =>
        rw [hpop'] at hpop
        simp only [Option.some.injEq, Prod.mk.injEq] at hpop
        obtain ⟨rfl, hq_eq⟩ := hpop
        subst hq_eq
        obtain ⟨ih_tab, ih_mem, ih_lt, ih_gt⟩ := ih hrs (by simpa using hi)
          (fun hlt => by simpa using hcorner (by simpa using hlt)) hpop'
        have hr0_len : (nthD [] p.1 0).length ≤ r.length := by
          have hrs_pos : 0 < rs.length := by simp at hi; omega
          have h0 := h.lens_sorted 0 (by simp; exact hrs_pos)
          simp only [nthD_cons_zero, nthD_cons_succ] at h0
          have hmap := popRowEnd_map_length hpop'
          have hlen_p : (nthD [] p.1 0).length = nthD 0 (p.1.map List.length) 0 := by
            cases p.1 <;> simp
          have hlen_r : (nthD [] rs 0).length = nthD 0 (rs.map List.length) 0 := by
            cases rs <;> simp
          rw [hlen_p, hmap]
          have hle_pop : nthD 0 (popLen i' (rs.map List.length)) 0 ≤ nthD 0 (rs.map List.length) 0 := by
            cases hrs_eq : rs with
            | nil => rw [hrs_eq] at hi; simp at hi
            | cons r₁ rs₁ =>
              cases i' with
              | zero =>
                simp only [List.map_cons, popLen]
                split_ifs with hr1
                · cases rs₁ with
                  | nil => simp
                  | cons r₂ rs₂ =>
                    have h1 := hrs.lens_sorted 0 (by rw [hrs_eq]; simp)
                    simp only [hrs_eq, nthD_cons_zero, nthD_cons_succ] at h1
                    exact h1
                · simp only [nthD_cons_zero]; omega
              | succ i'' => simp [popLen]
          rw [← hlen_r] at hle_pop
          exact le_trans hle_pop h0
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun k hk => ?_, fun k hk => ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with heq_s | hss
          · subst heq_s; exact h.nonempty s (by simp)
          · exact ih_tab.nonempty s hss
        · intro s hs
          rcases List.mem_cons.mp hs with heq_s | hss
          · subst heq_s; exact hr_sort
          · exact ih_tab.row_sorted s hss
        · intro k hk
          cases k with
          | zero => simpa using hr0_len
          | succ k' =>
            simp only [nthD_cons_succ]
            exact ih_tab.lens_sorted k' (by simpa using hk)
        · intro k j hk hj
          cases k with
          | zero =>
            simp only [nthD_cons_zero, nthD_cons_succ] at hj ⊢
            by_cases hi0 : 0 < i'
            · rw [ih_lt 0 hi0] at hj ⊢
              have hrs_pos : 0 < rs.length := by simp at hi; omega
              exact h.col_strict 0 j (by simp; exact hrs_pos) (by simpa using hj)
            · have hi'0 : i' = 0 := by omega
              subst hi'0
              cases hrs_eq : rs with
              | nil => rw [hrs_eq] at hi; simp at hi
              | cons r₁ rs₁ =>
                rw [hrs_eq] at hpop'
                simp only [popRowEnd] at hpop'
                cases hlast1 : popLast? r₁ with
                | none => rw [hlast1] at hpop'; simp at hpop'
                | some p1 =>
                  rw [hlast1] at hpop'
                  simp only [Option.some.injEq] at hpop'
                  have hp1_eq := congrArg Prod.fst hpop'
                  rw [← hp1_eq] at hj ⊢
                  obtain ⟨heq1, hlen1⟩ := popLast?_some_spec hlast1
                  cases hp11 : p1.1 with
                  | nil =>
                    have hc1 : 0 + 1 < rs.length → (nthD [] rs 1).length < (nthD [] rs 0).length :=
                      fun hlt => hcorner (by simp at hlt ⊢; exact hlt)
                    have hrs1_nil : rs₁ = [] := by
                      cases rs₁ with
                      | nil => rfl
                      | cons r₂ rs₂ =>
                        have hc := hc1 (by rw [hrs_eq]; simp)
                        simp only [hrs_eq, nthD_cons_zero, nthD_cons_succ] at hc
                        have hr2_pos : 0 < r₂.length := List.length_pos_of_ne_nil (hrs.nonempty r₂ (by rw [hrs_eq]; simp))
                        have hr1_len : r₁.length = 1 := by simp [hp11] at hlen1; omega
                        omega
                    rw [hp11, hrs1_nil] at hj
                    simp at hj
                  | cons a t =>
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, nthD_cons_zero] at hj ⊢
                    have hget : nthD 0 p1.1 j = nthD 0 r₁ j := by
                      have hj' : j < p1.1.length := by simpa [hp11] using hj
                      rw [heq1, nthD_eq_getElem 0 p1.1 j hj', nthD_eq_getElem 0 (p1.1 ++ [p1.2]) j (by simp; omega),
                          List.getElem_append_left hj']
                    rw [hp11] at hget
                    rw [hget]
                    have hjr1 : j < r₁.length := by
                      have hj' : j < p1.1.length := by simpa [hp11] using hj
                      omega
                    have hcol := h.col_strict 0 j (by rw [hrs_eq]; simp) (by simpa [hrs_eq] using hjr1)
                    simpa [hrs_eq] using hcol
          | succ k' =>
            simp only [nthD_cons_succ] at hj ⊢
            exact ih_tab.col_strict k' j (by simpa using hk) hj
        · intro v hv
          simp only [List.flatten_cons, List.mem_append] at hv ⊢
          rcases hv with hvr | hvp
          · left; exact hvr
          · right; exact ih_mem v hvp
        · cases k with
          | zero => simp
          | succ k' => simp only [nthD_cons_succ]; exact ih_lt k' (by omega)
        · cases k with
          | zero => omega
          | succ k' => simp only [nthD_cons_succ]; exact ih_gt k' (by omega)

private lemma list_getLastD_append_singleton (r : List ℕ) (x : ℕ) :
    (r ++ [x]).getLastD 0 = x := by
  induction r with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      have ih' : (b :: (bs ++ [x])).getLastD 0 = x := by simpa using ih
      simp only [List.cons_append, List.getLastD] at ih' ⊢
      exact ih'

private lemma rskExtractRows_spec {rows : List (List ℕ)} (h : IsRowTab rows) {i : ℕ}
    (hi : i < rows.length)
    (hcorner : i + 1 < rows.length → (nthD [] rows (i + 1)).length < (nthD [] rows i).length) :
    ∃ rows' y, rskExtractRows rows i = some (rows', y) ∧
      IsRowTab rows' ∧
      rows'.map List.length = popLen i (rows.map List.length) ∧
      (∀ v ∈ rows'.flatten, v ∈ rows.flatten) ∧
      y ∈ rows.flatten ∧
      (∀ d < (nthD [] rows' 0).length, nthD 0 (nthD [] rows 0) d ≤ nthD 0 (nthD [] rows' 0) d) ∧
      (∀ (_ : 0 < rows.length), ∃ c < (nthD [] rows 0).length,
        nthD 0 (nthD [] rows 0) c = y ∧
        ∀ d, c ≤ d → d < (nthD [] rows' 0).length → y < nthD 0 (nthD [] rows' 0) d) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    have hrs := isRowTab_tail h
    have hr_ne : r ≠ [] := h.nonempty r (by simp)
    have hr_sort : r.Pairwise (· ≤ ·) := h.row_sorted r (by simp)
    cases i with
    | zero =>
      obtain ⟨r', y, hlast⟩ := popLast?_of_ne_nil hr_ne
      obtain ⟨heq, hlen⟩ := popLast?_some_spec hlast
      have hpop : popRowEnd 0 (r :: rs) = some (if r'.isEmpty then rs else r' :: rs, y) := by
        simp [popRowEnd, hlast]
      obtain ⟨htab, hmem, _, _⟩ := popRowEnd_tab h hi hcorner hpop
      have hmap := popRowEnd_map_length hpop
      refine ⟨if r'.isEmpty then rs else r' :: rs, y, ?_, htab, hmap, hmem, ?_, ?_, ?_⟩
      · simp [rskExtractRows, hlast]
      · simp only [List.flatten_cons, List.mem_append]; left; rw [heq]; simp
      · intro d hd
        cases hp1 : r' with
        | nil =>
          have hr1 : r.length = 1 := by rw [hp1] at hlen; simpa using hlen.symm
          have hrs_nil : rs = [] := by
            cases rs with
            | nil => rfl
            | cons r₁ rs₁ =>
              have hc := hcorner (by simp)
              simp only [nthD_cons_zero, nthD_cons_succ] at hc
              have hr₁_pos : 0 < r₁.length := List.length_pos_of_ne_nil (h.nonempty r₁ (by simp))
              omega
          simp only [hp1, hrs_nil, List.isEmpty_nil, ↓reduceIte, nthD_nil, List.length_nil] at hd
          omega
        | cons a t =>
          simp only [hp1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, nthD_cons_zero] at hd ⊢
          have hd' : d < r'.length := by rw [hp1]; exact hd
          rw [heq, nthD_eq_getElem 0 (r' ++ [y]) d (by simp; omega), List.getElem_append_left hd',
              ← hp1, nthD_eq_getElem 0 r' d hd']
      · intro _
        refine ⟨r.length - 1, by simp [List.length_pos_of_ne_nil hr_ne], ?_, fun d hd hdlen => ?_⟩
        · simp only [nthD_cons_zero]
          rw [← list_getLastD_eq_nthD hr_ne, heq, list_getLastD_append_singleton]
        · exfalso
          cases hp1 : r' with
          | nil =>
            have hr1 : r.length = 1 := by rw [hp1] at hlen; simpa using hlen.symm
            have hrs_nil : rs = [] := by
              cases rs with
              | nil => rfl
              | cons r₁ rs₁ =>
                have hc := hcorner (by simp)
                simp only [nthD_cons_zero, nthD_cons_succ] at hc
                have hr₁_pos : 0 < r₁.length := List.length_pos_of_ne_nil (h.nonempty r₁ (by simp))
                omega
            simp only [hp1, hrs_nil, List.isEmpty_nil, ↓reduceIte, nthD_nil, List.length_nil] at hdlen
            omega
          | cons a t =>
            simp only [hp1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, nthD_cons_zero,
              List.length_cons] at hdlen
            rw [hp1] at hlen
            simp only [List.length_cons] at hlen
            omega
    | succ i' =>
      obtain ⟨rs', y, hex, ih_tab, ih_map, ih_mem, iy_mem, ih_le, ih_c⟩ :=
        ih hrs (by simpa using hi) (fun hlt => by simpa using hcorner (by simpa using hlt))
      have hrs_pos : 0 < rs.length := by simp at hi; omega
      obtain ⟨c₁, hc1_lt, hc1_eq, hc1_gt⟩ := ih_c hrs_pos
      have hc1_lt_r : c₁ < r.length := by
        have h0 := h.lens_sorted 0 (by simp; exact hrs_pos)
        simp only [nthD_cons_zero, nthD_cons_succ] at h0
        omega
      have hcol_c1 : nthD 0 r c₁ < y := by
        have hcol := h.col_strict 0 c₁ (by simp; exact hrs_pos) (by simpa using hc1_lt)
        simpa [hc1_eq] using hcol
      have hmem_c1 : nthD 0 r c₁ ∈ r := by
        rw [nthD_eq_getElem 0 r c₁ hc1_lt_r]
        exact List.getElem_mem hc1_lt_r
      have hsome := uninsertFromRow_some_of_lt ⟨nthD 0 r c₁, hmem_c1, hcol_c1⟩
      cases hres : uninsertFromRow y r with
      | mk r' ob =>
        rw [hres] at hsome
        cases ob with
        | none => simp at hsome
        | some x =>
          obtain ⟨hxy, hr'len, hr'sort, c, hc_lt, hrc, hr'y, hlt, hgt, hyge, _⟩ :=
            uninsertFromRow_some_spec hr_sort hres
          have hc1_le_c : c₁ ≤ c := by
            by_contra! hlt_c
            have hge := hyge c₁ hlt_c (by rw [hr'len]; exact hc1_lt_r)
            rw [hgt c₁ hlt_c] at hge
            omega
          have hrs'_len : (nthD [] rs' 0).length ≤ r'.length := by
            have h0 := h.lens_sorted 0 (by simp; exact hrs_pos)
            simp only [nthD_cons_zero, nthD_cons_succ] at h0
            rw [hr'len]
            have hlen_rs' : (nthD [] rs' 0).length = nthD 0 (rs'.map List.length) 0 := by
              cases rs' <;> rfl
            have hlen_rs : (nthD [] rs 0).length = nthD 0 (rs.map List.length) 0 := by
              cases rs <;> rfl
            have hle_pop : nthD 0 (popLen i' (rs.map List.length)) 0 ≤ nthD 0 (rs.map List.length) 0 := by
              cases hrs_eq : rs with
              | nil => simp [hrs_eq] at hrs_pos
              | cons r₁ rs₁ =>
                cases i' with
                | zero =>
                  simp only [List.map_cons, popLen]
                  split_ifs with hr1
                  · cases rs₁ with
                    | nil => simp
                    | cons r₂ rs₂ =>
                      have h1 := hrs.lens_sorted 0 (by rw [hrs_eq]; simp)
                      simp only [hrs_eq, nthD_cons_zero, nthD_cons_succ] at h1
                      exact h1
                  · simp only [nthD_cons_zero]; omega
                | succ i'' => simp [popLen]
            rw [hlen_rs', ih_map]
            rw [← hlen_rs] at hle_pop
            exact le_trans hle_pop h0
          refine ⟨r' :: rs', x, by simp [rskExtractRows, hex, hres], ⟨?_, ?_, ?_, ?_⟩,
            by simp [popLen, hr'len, ih_map], ?_, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hss
            · exact List.ne_nil_of_length_pos (by rw [hr'len]; exact List.length_pos_of_ne_nil hr_ne)
            · exact ih_tab.nonempty s hss
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hss
            · exact hr'sort
            · exact ih_tab.row_sorted s hss
          · intro k hk
            cases k with
            | zero => simpa using hrs'_len
            | succ k' => simp only [nthD_cons_succ]; exact ih_tab.lens_sorted k' (by simpa using hk)
          · intro k j hk hj
            cases k with
            | zero =>
              simp only [nthD_cons_zero, nthD_cons_succ] at hj ⊢
              by_cases hjc : j = c
              · subst hjc
                rw [hr'y]
                exact hc1_gt j hc1_le_c hj
              · have hj_rs : j < (nthD [] rs 0).length := by
                  have hlen_rs' : (nthD [] rs' 0).length = nthD 0 (rs'.map List.length) 0 := by
                    cases rs' <;> rfl
                  have hlen_rs : (nthD [] rs 0).length = nthD 0 (rs.map List.length) 0 := by
                    cases rs <;> rfl
                  have hle_pop : nthD 0 (popLen i' (rs.map List.length)) 0 ≤ nthD 0 (rs.map List.length) 0 := by
                    cases hrs_eq : rs with
                    | nil => simp [hrs_eq] at hrs_pos
                    | cons r₁ rs₁ =>
                      cases i' with
                      | zero =>
                        simp only [List.map_cons, popLen]
                        split_ifs with hr1
                        · cases rs₁ with
                          | nil => simp
                          | cons r₂ rs₂ =>
                            have h1 := hrs.lens_sorted 0 (by rw [hrs_eq]; simp)
                            simp only [hrs_eq, nthD_cons_zero, nthD_cons_succ] at h1
                            exact h1
                        · simp only [nthD_cons_zero]; omega
                      | succ i'' => simp [popLen]
                  rw [hlen_rs', ih_map] at hj
                  rw [hlen_rs]
                  exact lt_of_lt_of_le hj hle_pop
                have hcol := h.col_strict 0 j (by simp; exact hrs_pos) (by simpa using hj_rs)
                rcases Nat.lt_or_gt_of_ne hjc with hjl | hjg
                · rw [hlt j hjl]
                  exact lt_of_lt_of_le (by simpa using hcol) (ih_le j hj)
                · rw [hgt j hjg]
                  exact lt_of_lt_of_le (by simpa using hcol) (ih_le j hj)
            | succ k' =>
              simp only [nthD_cons_succ] at hj ⊢
              exact ih_tab.col_strict k' j (by simpa using hk) hj
          · intro v hv
            simp only [List.flatten_cons, List.mem_append] at hv ⊢
            rcases hv with hvr' | hvrs'
            · obtain ⟨d, hdlt, rfl⟩ := List.mem_iff_getElem.mp hvr'
              rw [← nthD_eq_getElem 0 r' d hdlt]
              by_cases hdc : d = c
              · rw [hdc, hr'y]; right; exact iy_mem
              · rcases Nat.lt_or_gt_of_ne hdc with hdl | hdg
                · rw [hlt d hdl, nthD_eq_getElem 0 r d (by omega)]
                  left; exact List.getElem_mem (by omega)
                · rw [hgt d hdg, nthD_eq_getElem 0 r d (by omega)]
                  left; exact List.getElem_mem (by omega)
            · right; exact ih_mem v hvrs'
          · simp only [List.flatten_cons, List.mem_append]
            left; rw [← hrc, nthD_eq_getElem 0 r c hc_lt]; exact List.getElem_mem hc_lt
          · intro d hd
            simp only [nthD_cons_zero] at hd ⊢
            by_cases hdc : d = c
            · rw [hdc, hrc, hr'y]; exact le_of_lt hxy
            · rcases Nat.lt_or_gt_of_ne hdc with hdl | hdg
              · rw [hlt d hdl]
              · rw [hgt d hdg]
          · intro _
            refine ⟨c, hc_lt, hrc, fun d hdc hdlen => ?_⟩
            simp only [nthD_cons_zero] at hdlen ⊢
            rcases eq_or_lt_of_le hdc with rfl | hdgt
            · rw [hr'y]; exact hxy
            · exact lt_of_lt_of_le hxy (hyge d hdgt hdlen)

private lemma rskExtractRows_rskInsertRows {rows : List (List ℕ)} (h : IsRowTab rows) (x : ℕ) :
    let res := rskInsertRows x rows
    rskExtractRows res.1 res.2.1 = some (rows, x) := by
  induction rows generalizing x with
  | nil => simp [rskInsertRows, rskExtractRows, popLast?]
  | cons r rs ih =>
    have hrs := isRowTab_tail h
    have hr_ne : r ≠ [] := h.nonempty r (by simp)
    have hr_sort : r.Pairwise (· ≤ ·) := h.row_sorted r (by simp)
    simp only [rskInsertRows]
    cases hres : insertIntoRow x r with
    | mk r' ob =>
      dsimp only
      cases ob with
      | none =>
        obtain ⟨rfl, _, _⟩ := insertIntoRow_none_spec hres
        simp only [rskExtractRows, popLast?_append_singleton]
        have hnot : r.isEmpty = false := List.isEmpty_eq_false_iff.mpr hr_ne
        simp [hnot]
      | some y =>
        have hun := uninsertFromRow_insertIntoRow hr_sort hres
        simp only [rskExtractRows, ih hrs y, hun]

private lemma insertIntoRow_append_singleton (x : ℕ) (r : List ℕ) (h : ∀ y ∈ r, y ≤ x) :
    insertIntoRow x r = (r ++ [x], none) := by
  induction r with
  | nil => simp [insertIntoRow]
  | cons a t ih =>
    have ha : a ≤ x := h a (by simp)
    have hnot : ¬ (x < a) := by omega
    simp only [insertIntoRow, hnot, ↓reduceIte, ih fun y hy => h y (List.mem_cons_of_mem a hy)]
    rfl

private lemma rskInsertRows_rskExtractRows {rows rows' : List (List ℕ)} (h : IsRowTab rows)
    {i x : ℕ} (hi : i < rows.length)
    (hcorner : i + 1 < rows.length → (nthD [] rows (i + 1)).length < (nthD [] rows i).length)
    (hex : rskExtractRows rows i = some (rows', x)) :
    rskInsertRows x rows' = (rows, (i, (nthD [] rows' i).length)) := by
  induction rows generalizing i rows' x with
  | nil => simp at hi
  | cons r rs ih =>
    have hrs := isRowTab_tail h
    have hr_sort : r.Pairwise (· ≤ ·) := h.row_sorted r (by simp)
    cases i with
    | zero =>
      simp only [rskExtractRows] at hex
      cases hlast : popLast? r with
      | none => rw [hlast] at hex; simp at hex
      | some p =>
        rw [hlast] at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        obtain ⟨heq, hlen⟩ := popLast?_some_spec hlast
        have hmem : ∀ z ∈ p.1, z ≤ p.2 := by
          rw [heq] at hr_sort
          have hr' := List.pairwise_append.mp hr_sort
          exact fun z hz => hr'.2.2 z hz p.2 (by simp)
        have hins := insertIntoRow_append_singleton p.2 p.1 hmem
        cases hp1 : p.1 with
        | nil =>
          have hr1 : r.length = 1 := by rw [hp1] at hlen; simpa using hlen.symm
          have hrs_nil : rs = [] := by
            cases rs with
            | nil => rfl
            | cons r₁ rs₁ =>
              have hc := hcorner (by simp)
              simp only [nthD_cons_zero, nthD_cons_succ] at hc
              have hr₁_pos : 0 < r₁.length := List.length_pos_of_ne_nil (h.nonempty r₁ (by simp))
              omega
          subst hrs_nil
          simp only [List.isEmpty_nil, ↓reduceIte, rskInsertRows, nthD_nil, List.length_nil]
          rw [heq, hp1]; rfl
        | cons a t =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, rskInsertRows, nthD_cons_zero]
          rw [← hp1, hins]
          simp [← heq]
    | succ i' =>
      simp only [rskExtractRows] at hex
      cases hex' : rskExtractRows rs i' with
      | none => rw [hex'] at hex; simp at hex
      | some p =>
        rw [hex'] at hex
        dsimp only at hex
        cases hun : uninsertFromRow p.2 r with
        | mk r' ob =>
          rw [hun] at hex
          cases ob with
          | none => simp at hex
          | some x' =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            obtain ⟨rfl, rfl⟩ := hex
            have hins := insertIntoRow_uninsertFromRow hr_sort hun
            have ih' := ih hrs (by simpa using hi) (fun hlt => by simpa using hcorner (by simpa using hlt)) hex'
            simp only [rskInsertRows, hins, ih', nthD_cons_succ]

private lemma rskExtractRows_two_le {P₁ P₂ P₃ : List (List ℕ)} {i₁ i₂ y₁ y₂ : ℕ}
    (h1 : IsRowTab P₁)
    (hi1 : i₁ < P₁.length)
    (hc1 : i₁ + 1 < P₁.length → (nthD [] P₁ (i₁ + 1)).length < (nthD [] P₁ i₁).length)
    (hex1 : rskExtractRows P₁ i₁ = some (P₂, y₁))
    (hle_i : i₁ ≤ i₂) (hi2 : i₂ < P₂.length)
    (hex2 : rskExtractRows P₂ i₂ = some (P₃, y₂)) :
    y₂ ≤ y₁ := by
  induction i₁ generalizing P₁ P₂ P₃ i₂ y₁ y₂ with
  | zero =>
    cases P₁ with
    | nil => simp at hi1
    | cons r₁ rs₁ =>
      simp only [rskExtractRows] at hex1
      cases hlast : popLast? r₁ with
      | none => rw [hlast] at hex1; simp at hex1
      | some p =>
        rw [hlast] at hex1
        simp only [Option.some.injEq, Prod.mk.injEq] at hex1
        obtain ⟨rfl, rfl⟩ := hex1
        obtain ⟨heq, hlen⟩ := popLast?_some_spec hlast
        have hr1_sort := h1.row_sorted r₁ (by simp)
        rw [heq] at hr1_sort
        have hmem_le : ∀ v ∈ p.1, v ≤ p.2 :=
          fun v hv => (List.pairwise_append.mp hr1_sort).2.2 v hv p.2 (by simp)
        cases hp1 : p.1 with
        | nil =>
          have hr1 : r₁.length = 1 := by rw [hp1] at hlen; simpa using hlen.symm
          have hrs_nil : rs₁ = [] := by
            cases rs₁ with
            | nil => rfl
            | cons r₂ rs₂ =>
              have hc := hc1 (by simp)
              simp only [nthD_cons_zero, nthD_cons_succ] at hc
              have hr2_pos : 0 < r₂.length := List.length_pos_of_ne_nil (h1.nonempty r₂ (by simp))
              omega
          simp only [hp1, hrs_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil] at hi2
          omega
        | cons a t =>
          rw [hp1] at hex2
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hex2
          have hy2_mem : y₂ ∈ p.1 := by
            cases i₂ with
            | zero =>
              simp only [rskExtractRows] at hex2
              cases hlast2 : popLast? (a :: t) with
              | none => rw [hlast2] at hex2; simp at hex2
              | some p2 =>
                rw [hlast2] at hex2
                simp only [Option.some.injEq, Prod.mk.injEq] at hex2
                obtain ⟨_, rfl⟩ := hex2
                obtain ⟨heq2, _⟩ := popLast?_some_spec hlast2
                rw [hp1, heq2]; simp
            | succ i2' =>
              simp only [rskExtractRows] at hex2
              cases hex2' : rskExtractRows rs₁ i2' with
              | none => rw [hex2'] at hex2; simp at hex2
              | some p2 =>
                rw [hex2'] at hex2
                dsimp only at hex2
                cases hun2 : uninsertFromRow p2.2 (a :: t) with
                | mk r'' ob =>
                  rw [hun2] at hex2
                  cases ob with
                  | none => simp at hex2
                  | some x' =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex2
                    obtain ⟨_, rfl⟩ := hex2
                    rw [hp1]
                    exact uninsertFromRow_mem hun2
          exact hmem_le y₂ hy2_mem
  | succ k ih =>
    cases P₁ with
    | nil => simp at hi1
    | cons r₁ rs₁ =>
      have hrs₁ := isRowTab_tail h1
      have hr1_sort := h1.row_sorted r₁ (by simp)
      simp only [rskExtractRows] at hex1
      cases hex1' : rskExtractRows rs₁ k with
      | none => rw [hex1'] at hex1; simp at hex1
      | some p1 =>
        rw [hex1'] at hex1
        dsimp only at hex1
        cases hun1 : uninsertFromRow p1.2 r₁ with
        | mk r₁' ob1 =>
          rw [hun1] at hex1
          cases ob1 with
          | none => simp at hex1
          | some y1' =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hex1
            obtain ⟨rfl, rfl⟩ := hex1
            cases i₂ with
            | zero => omega
            | succ i₂' =>
              simp only [rskExtractRows] at hex2
              cases hex2' : rskExtractRows p1.1 i₂' with
              | none => rw [hex2'] at hex2; simp at hex2
              | some p2 =>
                rw [hex2'] at hex2
                dsimp only at hex2
                cases hun2 : uninsertFromRow p2.2 r₁' with
                | mk r₁'' ob2 =>
                  rw [hun2] at hex2
                  cases ob2 with
                  | none => simp at hex2
                  | some y2' =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex2
                    obtain ⟨rfl, rfl⟩ := hex2
                    have hy21' : p2.2 ≤ p1.2 :=
                      ih hrs₁ (by simpa using hi1)
                        (fun hlt => by simpa using hc1 (by simpa using hlt))
                        hex1' (by omega) (by simpa using hi2) hex2'
                    obtain ⟨_, hr1'len, hr1'sort, c₁, hc1_lt, hrc1, hr1'y, hlt1, _, hyge1, _⟩ :=
                      uninsertFromRow_some_spec hr1_sort hun1
                    obtain ⟨_, _, _, c₂, hc2_lt, hr'c2, _, _, _, _, _⟩ :=
                      uninsertFromRow_some_spec hr1'sort hun2
                    have hc2_lt_c1 : c₂ < c₁ := by
                      by_contra! hge
                      rcases eq_or_lt_of_le hge with rfl | hgt_c
                      · rw [hr1'y] at hr'c2
                        have hlt_y := (uninsertFromRow_some_spec hr1'sort hun2).1
                        omega
                      · have hge_y := hyge1 c₂ hgt_c hc2_lt
                        have hlt_y := (uninsertFromRow_some_spec hr1'sort hun2).1
                        omega
                    rw [← hr'c2, hlt1 c₂ hc2_lt_c1, ← hrc1]
                    exact list_sorted_nthD_le hr1_sort (le_of_lt hc2_lt_c1) hc1_lt

private lemma appendAtRow_nthD_eq {Q : List (List ℕ)} {i q j : ℕ} (hi : i ≤ Q.length) :
    nthD 0 (nthD [] (appendAtRow i q Q) i) j =
      if j < (nthD [] Q i).length then nthD 0 (nthD [] Q i) j
      else if j = (nthD [] Q i).length then q else 0 := by
  induction Q generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases j with
    | zero => simp [appendAtRow]
    | succ j' => simp [appendAtRow]
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [appendAtRow, nthD_cons_zero]
      by_cases hj : j < a.length
      · simp only [hj, ↓reduceIte]
        rw [nthD_eq_getElem 0 (a ++ [q]) j (by simp; omega), nthD_eq_getElem 0 a j hj, List.getElem_append_left hj]
      · simp only [hj, ↓reduceIte]
        by_cases hjeq : j = a.length
        · subst hjeq; simp [nthD_eq_getElem 0 (a ++ [q]) a.length (by simp)]
        · simp only [hjeq, ↓reduceIte]
          exact nthD_eq_default_of_le 0 (a ++ [q]) j (by simp; omega)
    | succ i' =>
      simp only [appendAtRow, nthD_cons_succ]
      exact ih (by simpa using hi)

private lemma appendAtRow_nthD_length {Q : List (List ℕ)} {i q : ℕ} (hi : i ≤ Q.length) :
    (nthD [] (appendAtRow i q Q) i).length = (nthD [] Q i).length + 1 := by
  induction Q generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [appendAtRow]
  | cons a t ih =>
    cases i with
    | zero => simp [appendAtRow]
    | succ i' => simp only [appendAtRow, nthD_cons_succ]; exact ih (by simpa using hi)

private lemma appendAtRow_tab {Q : List (List ℕ)} (hQ : IsRowTab Q) {i q : ℕ}
    (hi : i ≤ Q.length)
    (hlen : ∀ k, k + 1 < (appendAtRow i q Q).length →
      (nthD [] (appendAtRow i q Q) (k + 1)).length ≤ (nthD [] (appendAtRow i q Q) k).length)
    (hmax : ∀ v ∈ Q.flatten, v ≤ q)
    (hprev : ∀ k < i, (nthD [] Q k).getLastD 0 < q) :
    IsRowTab (appendAtRow i q Q) := by
  refine ⟨?_, ?_, hlen, ?_⟩
  · intro r hr
    clear hlen hmax hprev
    induction Q generalizing i with
    | nil =>
      simp only [List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [appendAtRow, List.mem_singleton] at hr
      subst hr; simp
    | cons a t ih =>
      cases i with
      | zero =>
        simp only [appendAtRow, List.mem_cons] at hr
        rcases hr with rfl | hrt
        · simp
        · exact hQ.nonempty r (List.mem_cons_of_mem a hrt)
      | succ i' =>
        simp only [appendAtRow, List.mem_cons] at hr
        rcases hr with rfl | hrt
        · exact hQ.nonempty r (by simp)
        · exact ih (isRowTab_tail hQ) (by simpa using hi) hrt
  · intro r hr
    clear hlen hprev
    induction Q generalizing i with
    | nil =>
      simp only [List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [appendAtRow, List.mem_singleton] at hr
      subst hr; simp
    | cons a t ih =>
      cases i with
      | zero =>
        simp only [appendAtRow, List.mem_cons] at hr
        rcases hr with rfl | hrt
        · exact List.pairwise_append.mpr ⟨hQ.row_sorted a (by simp), List.pairwise_singleton _ _,
            fun x hx y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hmax x (by simp [hx])⟩
        · exact hQ.row_sorted r (List.mem_cons_of_mem a hrt)
      | succ i' =>
        simp only [appendAtRow, List.mem_cons] at hr
        rcases hr with rfl | hrt
        · exact hQ.row_sorted r (by simp)
        · exact ih (isRowTab_tail hQ) (by simpa using hi) (fun v hv => hmax v (by simp [hv])) hrt
  · intro k j hk hj
    have hlen_app : (appendAtRow i q Q).length = if i < Q.length then Q.length else Q.length + 1 := by
      have := congrArg List.length (appendAtRow_map_length i q Q hi)
      simp only [List.length_map] at this
      rw [this, appendLen_length i (Q.map List.length) (by simpa using hi)]
      simp
    by_cases hki : k = i
    · subst hki
      have hk_lt : k + 1 < Q.length := by
        rw [hlen_app] at hk
        split_ifs at hk with hlt
        · exact hk
        · omega
      rw [appendAtRow_nthD_ne k (k + 1) q Q hi (by omega)] at hj ⊢
      have hj_k : j < (nthD [] Q k).length := lt_of_lt_of_le hj (hQ.lens_sorted k hk_lt)
      rw [appendAtRow_nthD_eq hi, if_pos hj_k]
      exact hQ.col_strict k j hk_lt hj
    · by_cases hk1i : k + 1 = i
      · subst hk1i
        have hk_lt : k + 1 < (appendAtRow (k + 1) q Q).length := hk
        rw [appendAtRow_nthD_ne (k + 1) k q Q hi (by omega)]
        rw [appendAtRow_nthD_length hi] at hj
        rw [appendAtRow_nthD_eq hi]
        by_cases hj_lt : j < (nthD [] Q (k + 1)).length
        · simp only [hj_lt, ↓reduceIte]
          have hk1_lt : k + 1 < Q.length := by
            by_contra! hge
            rw [nthD_eq_default_of_le [] Q (k + 1) hge] at hj_lt
            simp at hj_lt
          exact hQ.col_strict k j hk1_lt hj_lt
        · have hjeq : j = (nthD [] Q (k + 1)).length := by omega
          subst hjeq
          rw [if_neg hj_lt, if_pos rfl]
          have hlen_k := hlen k hk_lt
          rw [appendAtRow_nthD_ne (k + 1) k q Q hi hki, appendAtRow_nthD_length hi] at hlen_k
          have hj_k : (nthD [] Q (k + 1)).length < (nthD [] Q k).length := by omega
          have hk_Q : k < Q.length := by omega
          have hmem_k : nthD 0 (nthD [] Q k) (nthD [] Q (k + 1)).length ∈ nthD [] Q k := by
            rw [nthD_eq_getElem 0 (nthD [] Q k) _ hj_k]
            exact List.getElem_mem hj_k
          have hsort_k : (nthD [] Q k).Pairwise (· ≤ ·) := by
            rw [nthD_eq_getElem [] Q k hk_Q]
            exact hQ.row_sorted _ (List.getElem_mem hk_Q)
          exact lt_of_le_of_lt (list_sorted_mem_getLastD hsort_k hmem_k) (hprev k (by omega))
      · rw [appendAtRow_nthD_ne i k q Q hi hki]
        rw [appendAtRow_nthD_ne i (k + 1) q Q hi hk1i] at hj ⊢
        have hk_lt : k + 1 < Q.length := by
          rw [hlen_app] at hk
          split_ifs at hk with hlt
          · exact hk
          · have : i = Q.length := by omega
            omega
        exact hQ.col_strict k j hk_lt hj

private def rskStep (qp : ℕ × ℕ) (st : List (List ℕ) × List (List ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let res := rskInsertRows qp.2 st.1
  (res.1, appendAtRow res.2.1 qp.1 st.2)

private def rskFold (L : List (ℕ × ℕ)) : List (List ℕ) × List (List ℕ) :=
  L.foldl (fun st qp => rskStep qp st) ([], [])

private def rskExtractStep (P Q : List (List ℕ)) :
    Option ((ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) :=
  if Q.isEmpty then none
  else
    let i := maxRowIdx Q
    match popRowEnd i Q, rskExtractRows P i with
    | some (Q', q), some (P', p) => some ((q, p), (P', Q'))
    | _, _ => none

private lemma rskExtractStep_pos {P Q : List (List ℕ)} {qp : ℕ × ℕ} {P' Q' : List (List ℕ)}
    (h : rskExtractStep P Q = some (qp, (P', Q'))) :
    Q'.flatten.length + 1 = Q.flatten.length := by
  simp only [rskExtractStep] at h
  by_cases hne : Q.isEmpty
  · simp [hne] at h
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    cases hpop : popRowEnd (maxRowIdx Q) Q with
    | none => rw [hpop] at h; simp at h
    | some p =>
      rw [hpop] at h
      cases hex : rskExtractRows P (maxRowIdx Q) with
      | none => rw [hex] at h; simp at h
      | some r =>
        rw [hex] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        exact popRowEnd_flatten_length hpop

private def rskUnfold (P Q : List (List ℕ)) : List (ℕ × ℕ) :=
  match _h : rskExtractStep P Q with
  | none => []
  | some (qp, (P', Q')) =>
    rskUnfold P' Q' ++ [qp]
termination_by Q.flatten.length
decreasing_by
  have := rskExtractStep_pos ‹_›
  omega

private def LexLe (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private lemma lexLe_trans {a b c : ℕ × ℕ} (hab : LexLe a b) (hbc : LexLe b c) : LexLe a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, le_trans h2 h4⟩

private lemma rskFold_concat (L : List (ℕ × ℕ)) (qp : ℕ × ℕ) :
    rskFold (L ++ [qp]) = rskStep qp (rskFold L) := by
  simp [rskFold]

private lemma appendAtRow_ne_nil (i q : ℕ) (Q : List (List ℕ)) :
    appendAtRow i q Q ≠ [] := by
  cases Q with
  | nil => simp [appendAtRow]
  | cons a t => cases i <;> simp [appendAtRow]

private lemma appendAtRow_flatten_mem {i q : ℕ} {Q : List (List ℕ)} (hi : i ≤ Q.length)
    {v : ℕ} (hv : v ∈ (appendAtRow i q Q).flatten) : v = q ∨ v ∈ Q.flatten := by
  induction Q generalizing i with
  | nil =>
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [appendAtRow, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at hv
    left; exact hv
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [appendAtRow, List.flatten_cons, List.mem_append, List.mem_singleton] at hv ⊢
      rcases hv with (hva | rfl) | hvt
      · right; left; exact hva
      · left; rfl
      · right; right; exact hvt
    | succ i' =>
      simp only [appendAtRow, List.flatten_cons, List.mem_append] at hv ⊢
      rcases hv with hva | hvt
      · right; left; exact hva
      · rcases ih (by simpa using hi) hvt with rfl | hvt'
        · left; rfl
        · right; right; exact hvt'

private lemma nthD_length_eq_map (R : List (List ℕ)) (k : ℕ) :
    (nthD [] R k).length = nthD 0 (R.map List.length) k := by
  induction R generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' => simp [ih]

private lemma rskFold_fst_tab (L : List (ℕ × ℕ)) : IsRowTab (rskFold L).1 := by
  induction L using List.reverseRecOn with
  | nil => exact isRowTab_nil
  | append_singleton L' qp ih =>
    rw [rskFold_concat]
    exact (rskInsertRows_spec ih qp.2).1

private lemma rskFold_spec (L : List (ℕ × ℕ)) (hL : L.Pairwise LexLe) :
    let P := (rskFold L).1
    let Q := (rskFold L).2
    IsRowTab P ∧ IsRowTab Q ∧ P.map List.length = Q.map List.length ∧
    P.flatten.length = L.length ∧ Q.flatten.length = L.length ∧
    (∀ v ∈ P.flatten, ∃ a ∈ L, a.2 = v) ∧
    (∀ v ∈ Q.flatten, ∃ a ∈ L, a.1 = v) ∧
    (∀ L' q p, L = L' ++ [(q, p)] →
      let P' := (rskFold L').1
      let res := rskInsertRows p P'
      maxRowVal Q = q ∧ maxRowIdx Q = res.2.1 ∧ P = res.1 ∧
      Q = appendAtRow res.2.1 q (rskFold L').2) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨isRowTab_nil, isRowTab_nil, rfl, rfl, rfl, by simp [rskFold], by simp [rskFold], fun L' q p h => ?_⟩
    cases L' <;> simp at h
  | append_singleton L' qp ih =>
    rcases qp with ⟨q, p⟩
    have hpair := List.pairwise_append.mp hL
    obtain ⟨ih_P, ih_Q, ih_map, ih_lenP, ih_lenQ, ih_memP, ih_memQ, ih_last⟩ := ih hpair.1
    have hlex : ∀ a ∈ L', LexLe a (q, p) := fun a ha => hpair.2.2 a ha (q, p) (by simp)
    have hmax_Q : ∀ v ∈ (rskFold L').2.flatten, v ≤ q := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := ih_memQ v hv
      rcases hlex a ha with h1 | ⟨h1, _⟩ <;> omega
    have hfold : rskFold (L' ++ [(q, p)]) = rskStep (q, p) (rskFold L') := rskFold_concat L' (q, p)
    obtain ⟨hP_tab, hi_le, _, hP_map, hP_mem⟩ := rskInsertRows_spec ih_P p
    set P' := (rskFold L').1
    set Q' := (rskFold L').2
    set res := rskInsertRows p P'
    have hi_le_Q : res.2.1 ≤ Q'.length := by
      have := congrArg List.length ih_map
      simp only [List.length_map] at this
      omega
    have hQ_map : (appendAtRow res.2.1 q Q').map List.length = res.1.map List.length := by
      rw [appendAtRow_map_length res.2.1 q Q' hi_le_Q, ← ih_map, hP_map]
    have hQ_lens : ∀ k, k + 1 < (appendAtRow res.2.1 q Q').length →
        (nthD [] (appendAtRow res.2.1 q Q') (k + 1)).length ≤
          (nthD [] (appendAtRow res.2.1 q Q') k).length := by
      intro k hk
      have hlen_eq : (appendAtRow res.2.1 q Q').length = res.1.length := by
        simpa using congrArg List.length hQ_map
      have hk' : k + 1 < res.1.length := by rw [← hlen_eq]; exact hk
      have hs := hP_tab.lens_sorted k hk'
      rw [nthD_length_eq_map (appendAtRow res.2.1 q Q') (k + 1),
        nthD_length_eq_map (appendAtRow res.2.1 q Q') k, hQ_map,
        ← nthD_length_eq_map res.1 (k + 1), ← nthD_length_eq_map res.1 k]
      exact hs
    have hprev : ∀ k < res.2.1, (nthD [] Q' k).getLastD 0 < q := by
      intro k hk
      by_contra! hge
      have hk_Q' : k < Q'.length := by omega
      have hne_k : nthD [] Q' k ≠ [] := by
        rw [nthD_eq_getElem [] Q' k hk_Q']
        exact ih_Q.nonempty _ (List.getElem_mem hk_Q')
      have hmem_k : (nthD [] Q' k).getLastD 0 ∈ Q'.flatten := by
        rw [list_getLastD_eq_nthD hne_k]
        refine List.mem_flatten.mpr ⟨nthD [] Q' k, ?_, ?_⟩
        · rw [nthD_eq_getElem [] Q' k hk_Q']; exact List.getElem_mem hk_Q'
        · rw [nthD_eq_getElem 0 (nthD [] Q' k) _ (by simp [List.length_pos_of_ne_nil hne_k])]
          exact List.getElem_mem _
      have hle_q := hmax_Q _ hmem_k
      have heq_q : (nthD [] Q' k).getLastD 0 = q := le_antisymm hle_q hge
      obtain ⟨a, ha, ha1⟩ := ih_memQ q (by rwa [← heq_q])
      cases L' using List.reverseRecOn with
      | nil => simp at ha
      | append_singleton L'' ap =>
        rcases ap with ⟨q₀, p₀⟩
        have hpair' := List.pairwise_append.mp hpair.1
        have ha_le : LexLe a (q₀, p₀) := by
          rcases List.mem_append.mp ha with haL'' | ha_eq
          · exact hpair'.2.2 a haL'' (q₀, p₀) (by simp)
          · simp only [List.mem_singleton] at ha_eq; subst ha_eq; right; exact ⟨rfl, le_refl _⟩
        have hq0_le : q ≤ q₀ := by
          rcases ha_le with h1 | ⟨h1, _⟩ <;> omega
        have hlex0 := hlex (q₀, p₀) (by simp)
        have hq0 : q₀ = q := by rcases hlex0 with h1 | ⟨h1, _⟩ <;> omega
        have hp0 : p₀ ≤ p := by
          rcases hlex0 with h1 | ⟨_, h2⟩
          · exfalso; omega
          · exact h2
        obtain ⟨hmval, hmidx, hP'_eq, hQ'_eq⟩ := ih_last L'' q₀ p₀ rfl
        rw [hq0] at hmval
        have hQ'_ne : Q' ≠ [] := by
          rw [hQ'_eq]; exact appendAtRow_ne_nil _ _ _
        obtain ⟨_, _, hk_lt, _⟩ := maxRowIdx_spec ih_Q hQ'_ne
        have hi0_le_k : (rskInsertRows p₀ (rskFold L'').1).2.1 ≤ k := by
          by_contra! hk_lt_i0
          rw [← hmidx] at hk_lt_i0
          have hlt := hk_lt k hk_lt_i0
          omega
        have hbump := rskInsertRows_bump_mono (rskFold_fst_tab L'') hp0
        have hP'_fold : P' = (rskInsertRows p₀ (rskFold L'').1).1 := hP'_eq
        have hres_le : res.2.1 ≤ (rskInsertRows p₀ (rskFold L'').1).2.1 := by
          have := hbump.1
          simpa [res, P', hP'_fold] using this
        omega
    have hQ_tab : IsRowTab (appendAtRow res.2.1 q Q') :=
      appendAtRow_tab ih_Q hi_le_Q hQ_lens hmax_Q hprev
    have hQ_ne : appendAtRow res.2.1 q Q' ≠ [] := appendAtRow_ne_nil _ _ _
    have hQ_max : maxRowVal (appendAtRow res.2.1 q Q') = q := by
      refine le_antisymm ?_ ?_
      · obtain ⟨s, hs, hsq⟩ := maxRowVal_exists hQ_ne
        rw [← hsq]
        have hs_ne := hQ_tab.nonempty s hs
        have hmem_last : s.getLastD 0 ∈ (appendAtRow res.2.1 q Q').flatten := by
          rw [list_getLastD_eq_nthD hs_ne]
          refine List.mem_flatten.mpr ⟨s, hs, ?_⟩
          rw [nthD_eq_getElem 0 s _ (by simp [List.length_pos_of_ne_nil hs_ne])]
          exact List.getElem_mem _
        rcases appendAtRow_flatten_mem hi_le_Q hmem_last with rfl | hmemQ
        · exact le_refl _
        · exact hmax_Q _ hmemQ
      · calc q = (nthD [] (appendAtRow res.2.1 q Q') res.2.1).getLastD 0 :=
            (appendAtRow_nthD_last res.2.1 q Q' hi_le_Q).symm
          _ ≤ maxRowVal (appendAtRow res.2.1 q Q') := maxRowVal_ge_getLastD _ _
    have hQ_idx : maxRowIdx (appendAtRow res.2.1 q Q') = res.2.1 := by
      have hi_lt : res.2.1 < (appendAtRow res.2.1 q Q').length := by
        have hlen_app := congrArg List.length (appendAtRow_map_length res.2.1 q Q' hi_le_Q)
        simp only [List.length_map] at hlen_app
        rw [hlen_app, appendLen_length res.2.1 (Q'.map List.length) (by simpa using hi_le_Q)]
        simp only [List.length_map]
        split_ifs <;> omega
      have hex : ∃ s ∈ appendAtRow res.2.1 q Q', s.getLastD 0 = q := by
        refine ⟨nthD [] (appendAtRow res.2.1 q Q') res.2.1, ?_,
          appendAtRow_nthD_last res.2.1 q Q' hi_le_Q⟩
        rw [nthD_eq_getElem [] (appendAtRow res.2.1 q Q') res.2.1 hi_lt]
        exact List.getElem_mem hi_lt
      obtain ⟨hlt_idx, hlast_idx, hne_idx⟩ := firstRowWith_spec hex
      dsimp only [maxRowIdx]
      rw [hQ_max]
      by_contra hne_i
      rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
      · have hp := hprev (firstRowWith q (appendAtRow res.2.1 q Q')) hlt
        rw [← appendAtRow_nthD_ne res.2.1 (firstRowWith q (appendAtRow res.2.1 q Q')) q Q'
          hi_le_Q (ne_of_lt hlt), hlast_idx] at hp
        omega
      · have hk := hne_idx res.2.1 hgt
        exact hk (appendAtRow_nthD_last res.2.1 q Q' hi_le_Q)
    have hlen_P : res.1.flatten.length = (L' ++ [(q, p)]).length := by
      simp only [List.length_flatten, hP_map]
      clear hQ_tab hQ_ne hQ_max hQ_idx hprev hQ_lens hQ_map hP_mem hP_tab
      have hsum_app : ∀ (ls : List ℕ) (i : ℕ), i ≤ ls.length →
          (appendLen i ls).sum = ls.sum + 1 := by
        intro ls i hi
        induction ls generalizing i with
        | nil =>
          simp only [List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0; simp [appendLen]
        | cons l ls' ih =>
          cases i with
          | zero => simp [appendLen]; omega
          | succ i' =>
            simp only [appendLen, List.sum_cons]
            rw [ih i' (by simpa using hi)]
            omega
      rw [hsum_app _ res.2.1 (by simpa using hi_le)]
      simp only [← List.length_flatten, ih_lenP, List.length_append, List.length_singleton]
    have hlen_Q : (appendAtRow res.2.1 q Q').flatten.length = (L' ++ [(q, p)]).length := by
      simp only [List.length_flatten, hQ_map]
      simpa [List.length_flatten] using hlen_P
    rw [hfold]
    refine ⟨hP_tab, hQ_tab, hQ_map.symm, hlen_P, hlen_Q, ?_, ?_, ?_⟩
    · intro v hv
      rcases hP_mem v hv with hv_eq | hvP'
      · exact ⟨(q, p), by simp, hv_eq.symm⟩
      · obtain ⟨a, ha, rfl⟩ := ih_memP v hvP'
        exact ⟨a, List.mem_append_left [(q, p)] ha, rfl⟩
    · intro v hv
      rcases appendAtRow_flatten_mem hi_le_Q hv with hv_eq | hvQ'
      · exact ⟨(q, p), by simp, hv_eq.symm⟩
      · obtain ⟨a, ha, rfl⟩ := ih_memQ v hvQ'
        exact ⟨a, List.mem_append_left [(q, p)] ha, rfl⟩
    · intro L'' q' p' heqL
      have hrev := congrArg List.reverse heqL
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.cons.injEq, Prod.mk.injEq] at hrev
      obtain ⟨⟨rfl, rfl⟩, hrevL⟩ := hrev
      have hL'' : L' = L'' := List.reverse_inj.mp hrevL
      subst hL''
      exact ⟨hQ_max, hQ_idx, rfl, rfl⟩

private lemma rskUnfold_rskFold (L : List (ℕ × ℕ)) (hL : L.Pairwise LexLe) :
    rskUnfold (rskFold L).1 (rskFold L).2 = L := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [rskUnfold]
    simp [rskFold, rskExtractStep]
  | append_singleton L' qp ih =>
    rcases qp with ⟨q, p⟩
    have hpair := List.pairwise_append.mp hL
    have ih' := ih hpair.1
    obtain ⟨hP, hQ, _, _, _, _, _, hlast⟩ := rskFold_spec (L' ++ [(q, p)]) hL
    obtain ⟨ih_P, ih_Q, ih_map, _, _, _, _, _⟩ := rskFold_spec L' hpair.1
    obtain ⟨hmval, hmidx, hP_eq, hQ_eq⟩ := hlast L' q p rfl
    have hi_le : (rskInsertRows p (rskFold L').1).2.1 ≤ (rskFold L').2.length := by
      have h1 := (rskInsertRows_spec ih_P p).2.1
      have h2 := congrArg List.length ih_map
      simp only [List.length_map] at h2
      omega
    have hQ_ne : (rskFold (L' ++ [(q, p)])).2 ≠ [] := by
      rw [hQ_eq]; exact appendAtRow_ne_nil _ _ _
    have hex_step : rskExtractStep (rskFold (L' ++ [(q, p)])).1 (rskFold (L' ++ [(q, p)])).2 =
        some ((q, p), (rskFold L').1, (rskFold L').2) := by
      simp only [rskExtractStep, List.isEmpty_eq_false_iff.mpr hQ_ne, Bool.false_eq_true, ↓reduceIte]
      have hpop : popRowEnd (rskInsertRows p (rskFold L').1).2.1
          (rskFold (L' ++ [(q, p)])).2 = some ((rskFold L').2, q) := by
        rw [hQ_eq]
        exact popRowEnd_appendAtRow ih_Q _ q hi_le
      have hex : rskExtractRows (rskFold (L' ++ [(q, p)])).1
          (rskInsertRows p (rskFold L').1).2.1 = some ((rskFold L').1, p) := by
        rw [hP_eq]
        exact rskExtractRows_rskInsertRows ih_P p
      rw [hmidx, hpop, hex]
    rw [rskUnfold, hex_step]
    simp [ih']

private lemma popRowEnd_of_lt {rows : List (List ℕ)} (h : IsRowTab rows) {i : ℕ}
    (hi : i < rows.length) :
    ∃ rows' q, popRowEnd i rows = some (rows', q) ∧ (nthD [] rows i).getLastD 0 = q := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      obtain ⟨r', q, hlast⟩ := popLast?_of_ne_nil (h.nonempty r (by simp))
      obtain ⟨heq, _⟩ := popLast?_some_spec hlast
      refine ⟨if r'.isEmpty then rs else r' :: rs, q, by simp [popRowEnd, hlast], ?_⟩
      simp only [nthD_cons_zero]
      rw [heq, list_getLastD_append_singleton]
    | succ i' =>
      obtain ⟨rs', q, hpop', hlast'⟩ := ih (isRowTab_tail h) (by simpa using hi)
      exact ⟨r :: rs', q, by simp [popRowEnd, hpop'], by simpa using hlast'⟩

private lemma rskUnfold_spec (N : ℕ) (P Q : List (List ℕ))
    (hN : Q.flatten.length ≤ N) (hP : IsRowTab P) (hQ : IsRowTab Q)
    (hmap : P.map List.length = Q.map List.length) :
    let L := rskUnfold P Q
    rskFold L = (P, Q) ∧
    L.Pairwise LexLe ∧
    L.length = Q.flatten.length ∧
    (∀ a ∈ L, a.1 ∈ Q.flatten ∧ a.2 ∈ P.flatten) ∧
    (∀ (_ : Q ≠ []), ∃ L' p, L = L' ++ [(maxRowVal Q, p)] ∧
      rskExtractRows P (maxRowIdx Q) = some ((rskFold L').1, p)) := by
  induction N generalizing P Q with
  | zero =>
    have hQ0 : Q.flatten.length = 0 := by omega
    have hQ_nil : Q = [] := by
      cases Q with
      | nil => rfl
      | cons r rs =>
        have hr := hQ.nonempty r (by simp)
        have hpos : 0 < (r :: rs).flatten.length := by
          simp [List.length_pos_of_ne_nil hr]
        omega
    subst hQ_nil
    have hP_nil : P = [] := by
      cases P <;> simp at hmap ⊢
    subst hP_nil
    have hunf : rskUnfold [] [] = [] := by
      rw [rskUnfold]
      simp [rskExtractStep]
    rw [hunf]
    refine ⟨rfl, List.Pairwise.nil, rfl, by simp, fun hne => absurd rfl hne⟩
  | succ N' ih =>
    by_cases hQ_nil : Q = []
    · subst hQ_nil
      have hP_nil : P = [] := by cases P <;> simp at hmap ⊢
      subst hP_nil
      have hunf : rskUnfold [] [] = [] := by
        rw [rskUnfold]
        simp [rskExtractStep]
      rw [hunf]
      refine ⟨rfl, List.Pairwise.nil, rfl, by simp, fun hne => absurd rfl hne⟩
    · obtain ⟨hi_Q, hmval, hlt_prev, hcorner_Q⟩ := maxRowIdx_spec hQ hQ_nil
      have hlen_eq : P.length = Q.length := by
        simpa using congrArg List.length hmap
      have hi_P : maxRowIdx Q < P.length := by omega
      have hcorner_P : maxRowIdx Q + 1 < P.length →
          (nthD [] P (maxRowIdx Q + 1)).length < (nthD [] P (maxRowIdx Q)).length := by
        intro hlt
        rw [nthD_length_eq_map P (maxRowIdx Q + 1), nthD_length_eq_map P (maxRowIdx Q), hmap,
          ← nthD_length_eq_map Q (maxRowIdx Q + 1), ← nthD_length_eq_map Q (maxRowIdx Q)]
        exact hcorner_Q (by omega)
      obtain ⟨P', p, hexP, hP'_tab, hP'_map, hP'_mem, hp_mem, _, _⟩ :=
        rskExtractRows_spec hP hi_P hcorner_P
      obtain ⟨Q', q, hpopQ, hlast_q⟩ := popRowEnd_of_lt hQ hi_Q
      have hq_eq : q = maxRowVal Q := by rw [← hlast_q, hmval]
      obtain ⟨hQ'_tab, hQ'_mem, hQ'_lt, _⟩ := popRowEnd_tab hQ hi_Q hcorner_Q hpopQ
      have hQ'_map := popRowEnd_map_length hpopQ
      have hmap' : P'.map List.length = Q'.map List.length := by
        rw [hP'_map, hQ'_map, hmap]
      have hlen_Q' := popRowEnd_flatten_length hpopQ
      have hN' : Q'.flatten.length ≤ N' := by omega
      obtain ⟨ih_fold, ih_lex, ih_len, ih_mem, ih_last⟩ := ih P' Q' hN' hP'_tab hQ'_tab hmap'
      have hex_step : rskExtractStep P Q = some ((q, p), (P', Q')) := by
        simp only [rskExtractStep, List.isEmpty_eq_false_iff.mpr hQ_nil, Bool.false_eq_true,
          ↓reduceIte, hpopQ, hexP]
      have hunf : rskUnfold P Q = rskUnfold P' Q' ++ [(q, p)] := by
        rw [rskUnfold, hex_step]
      rw [hunf]
      have hfold_eq : rskFold (rskUnfold P' Q' ++ [(q, p)]) = (P, Q) := by
        rw [rskFold_concat, ih_fold, rskStep]
        dsimp only
        have hins := rskInsertRows_rskExtractRows hP hi_P hcorner_P hexP
        have happ := appendAtRow_popRowEnd hQ hi_Q hcorner_Q hpopQ
        rw [hins, happ]
      have hlex_all : (rskUnfold P' Q' ++ [(q, p)]).Pairwise LexLe := by
        refine List.pairwise_append.mpr ⟨ih_lex, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        have hQ'_ne : Q' ≠ [] := by
          intro hnil
          have h0 : (rskUnfold P' Q').length = 0 := by rw [ih_len, hnil]; simp
          have hnil_u : rskUnfold P' Q' = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil_u] at ha
          simp at ha
        obtain ⟨L', p', hL'_eq, hexP'⟩ := ih_last hQ'_ne
        have hlex_a : LexLe a (maxRowVal Q', p') := by
          rw [hL'_eq] at ha ih_lex
          rcases List.mem_append.mp ha with ha' | ha_eq
          · exact (List.pairwise_append.mp ih_lex).2.2 a ha' _ (by simp)
          · simp only [List.mem_singleton] at ha_eq; subst ha_eq; right; exact ⟨rfl, le_refl _⟩
        have hq'_le : maxRowVal Q' ≤ q := by
          obtain ⟨s, hs, hsq⟩ := maxRowVal_exists hQ'_ne
          rw [← hsq, hq_eq]
          have hs_ne := hQ'_tab.nonempty s hs
          have hs_mem : s.getLastD 0 ∈ Q'.flatten := by
            rw [list_getLastD_eq_nthD hs_ne]
            refine List.mem_flatten.mpr ⟨s, hs, ?_⟩
            rw [nthD_eq_getElem 0 s _ (by simp [List.length_pos_of_ne_nil hs_ne])]
            exact List.getElem_mem _
          exact maxRowVal_ge_mem hQ _ (List.mem_flatten.mp (hQ'_mem _ hs_mem)).choose_spec.1 _
            (List.mem_flatten.mp (hQ'_mem _ hs_mem)).choose_spec.2
        have hq'_step : LexLe (maxRowVal Q', p') (q, p) := by
          rcases lt_or_eq_of_le hq'_le with hlt | heq_q
          · left; exact hlt
          · right
            refine ⟨heq_q, ?_⟩
            have hi_le_i' : maxRowIdx Q ≤ maxRowIdx Q' := by
              by_contra! hlt_i
              obtain ⟨_, hlast', _, _⟩ := maxRowIdx_spec hQ'_tab hQ'_ne
              have hq_lt := hlt_prev (maxRowIdx Q') hlt_i
              rw [hQ'_lt (maxRowIdx Q') hlt_i, heq_q, hq_eq] at hlast'
              omega
            obtain ⟨hi_Q', _, _, _⟩ := maxRowIdx_spec hQ'_tab hQ'_ne
            have hlen_P' : P'.length = Q'.length := by simpa using congrArg List.length hmap'
            have hi_P' : maxRowIdx Q' < P'.length := by omega
            exact rskExtractRows_two_le hP hi_P hcorner_P hexP hi_le_i' hi_P' hexP'
        exact lexLe_trans hlex_a hq'_step
      have hlen_eq' : (rskUnfold P' Q' ++ [(q, p)]).length = Q.flatten.length := by
        rw [List.length_append, List.length_singleton, ih_len, hlen_Q']
      have hmem' : ∀ a ∈ rskUnfold P' Q' ++ [(q, p)], a.1 ∈ Q.flatten ∧ a.2 ∈ P.flatten := by
        intro a ha
        rcases List.mem_append.mp ha with ha' | ha_eq
        · obtain ⟨h1, h2⟩ := ih_mem a ha'
          exact ⟨hQ'_mem _ h1, hP'_mem _ h2⟩
        · simp only [List.mem_singleton] at ha_eq; subst ha_eq
          refine ⟨?_, hp_mem⟩
          rw [← hlast_q]
          have hne_i : nthD [] Q (maxRowIdx Q) ≠ [] := by
            rw [nthD_eq_getElem [] Q _ hi_Q]
            exact hQ.nonempty _ (List.getElem_mem hi_Q)
          rw [list_getLastD_eq_nthD hne_i]
          refine List.mem_flatten.mpr ⟨nthD [] Q (maxRowIdx Q), ?_, ?_⟩
          · rw [nthD_eq_getElem [] Q _ hi_Q]; exact List.getElem_mem hi_Q
          · rw [nthD_eq_getElem 0 (nthD [] Q (maxRowIdx Q)) _ (by simp [List.length_pos_of_ne_nil hne_i])]
            exact List.getElem_mem _
      refine ⟨hfold_eq, hlex_all, hlen_eq', hmem', fun _ => ?_⟩
      refine ⟨rskUnfold P' Q', p, by rw [hq_eq], ?_⟩
      simpa [ih_fold] using hexP

/-! ## Section 7: Combinatorial Equivalences and Counting Formula -/

private lemma lexLe_antisymm {a b : ℕ × ℕ} (hab : LexLe a b) (hba : LexLe b a) : a = b := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
  · omega
  · omega
  · omega
  · exact Prod.ext h1 (le_antisymm h2 h4)

private def LexLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private lemma lexLt_lexLe {a b : ℕ × ℕ} (h : LexLt a b) : LexLe a b := by
  rcases h with h1 | ⟨h1, h2⟩
  · left; exact h1
  · right; exact ⟨h1, le_of_lt h2⟩

private lemma lexLt_ne {a b : ℕ × ℕ} (h : LexLt a b) : a ≠ b := by
  intro heq; subst heq
  rcases h with h1 | ⟨_, h2⟩ <;> omega

private def coords (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

private lemma mem_coords {n : ℕ} {p : ℕ × ℕ} : p ∈ coords n ↔ p.1 < n ∧ p.2 < n := by
  simp only [coords, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨hi, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, Prod.ext rfl rfl⟩

private lemma coords_pairwise_lexLt (n : ℕ) : (coords n).Pairwise LexLt := by
  rw [coords, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro j1 j2 _ _ hj
    simp only [List.getElem_map, List.getElem_range]
    exact show LexLt (i, j1) (i, j2) from Or.inr ⟨rfl, hj⟩
  · exact List.pairwise_lt_range.imp fun h a ha b hb => by
      simp only [List.mem_map, List.mem_range] at ha hb
      obtain ⟨j1, _, rfl⟩ := ha
      obtain ⟨j2, _, rfl⟩ := hb
      exact Or.inl h

private lemma coords_nodup (n : ℕ) : (coords n).Nodup :=
  (coords_pairwise_lexLt n).imp lexLt_ne

private lemma pairwise_replicate_lexLe (k : ℕ) (x : ℕ × ℕ) :
    (List.replicate k x).Pairwise LexLe := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun y hy => by rw [List.mem_replicate.mp hy |>.2]; right; exact ⟨rfl, le_refl _⟩, ih⟩

private lemma count_flatMap_replicate {cs : List (ℕ × ℕ)} (hnod : cs.Nodup)
    (f : ℕ × ℕ → ℕ) (q : ℕ × ℕ) :
    (cs.flatMap fun p => List.replicate (f p) p).count q = if q ∈ cs then f q else 0 := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp_not, hps_nod⟩ := List.nodup_cons.mp hnod
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hps_nod,
      List.mem_cons]
    by_cases hqp : q = p
    · subst hqp
      simp [hp_not]
    · have hne : (p == q) = false := beq_false_of_ne (Ne.symm hqp)
      simp [hne, hqp]

private def MatrixSum (n : ℕ) : Type :=
  {M : Matrix (Fin n) (Fin n) ℕ // ∑ i : Fin n, ∑ j : Fin n, M i j = n}

private def TwoLine (n : ℕ) : Type :=
  {L : List (ℕ × ℕ) // L.length = n ∧ L.Pairwise LexLe ∧ ∀ a ∈ L, a.1 < n ∧ a.2 < n}

private def toTwoLine {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : List (ℕ × ℕ) :=
  (coords n).flatMap fun p =>
    if h : p.1 < n ∧ p.2 < n then List.replicate (M ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) p else []

private def fromTwoLine {n : ℕ} (L : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => L.count (i.1, j.1)

private lemma toTwoLine_pairwise {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (toTwoLine M).Pairwise LexLe := by
  rw [toTwoLine, List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, (coords_pairwise_lexLt n).imp fun {_ _} h a ha b hb => ?_⟩
  · split_ifs
    · exact pairwise_replicate_lexLe _ _
    · exact List.Pairwise.nil
  · split_ifs at ha hb
    · rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
      exact lexLt_lexLe h
    all_goals simp at ha hb

private lemma toTwoLine_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    {a : ℕ × ℕ} (ha : a ∈ toTwoLine M) : a.1 < n ∧ a.2 < n := by
  simp only [toTwoLine, List.mem_flatMap] at ha
  obtain ⟨p, _, hp⟩ := ha
  split_ifs at hp with h
  · rw [(List.mem_replicate.mp hp).2]
    exact h
  · simp at hp

private lemma toTwoLine_length {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (toTwoLine M).length = ∑ i : Fin n, ∑ j : Fin n, M i j := by
  let f : ℕ × ℕ → ℕ := fun p => if h : p.1 < n ∧ p.2 < n then M ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0
  have hlen : (toTwoLine M).length = ((coords n).map f).sum := by
    simp only [toTwoLine, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    split_ifs with h
    · simp [f, h]
    · simp [f, h]
  rw [hlen, ← List.sum_toFinset f (coords_nodup n)]
  have hfin : (coords n).toFinset = Finset.range n ×ˢ Finset.range n := by
    ext p
    simp [mem_coords]
  rw [hfin, Finset.sum_product]
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  rw [dif_pos hi', Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n := Finset.mem_range.mp hj
  rw [dif_pos hj']
  simp [hi', hj']

private lemma toTwoLine_count {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (q : ℕ × ℕ) :
    (toTwoLine M).count q = if h : q.1 < n ∧ q.2 < n then M ⟨q.1, h.1⟩ ⟨q.2, h.2⟩ else 0 := by
  let f : ℕ × ℕ → ℕ := fun p => if h : p.1 < n ∧ p.2 < n then M ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0
  have hflat : toTwoLine M = (coords n).flatMap fun p => List.replicate (f p) p := by
    simp only [toTwoLine]
    congr 1
    ext p
    split_ifs with h <;> simp [f, h]
  rw [hflat, count_flatMap_replicate (coords_nodup n) f q]
  by_cases hq : q.1 < n ∧ q.2 < n
  · simp [mem_coords, f, hq]
  · simp [mem_coords, hq]

private lemma fromTwoLine_toTwoLine {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    fromTwoLine (toTwoLine M) = M := by
  ext i j
  simp only [fromTwoLine, toTwoLine_count]
  rw [dif_pos ⟨i.isLt, j.isLt⟩]

private lemma toTwoLine_fromTwoLine {n : ℕ} {L : List (ℕ × ℕ)} (hpair : L.Pairwise LexLe)
    (hmem : ∀ a ∈ L, a.1 < n ∧ a.2 < n) :
    toTwoLine (fromTwoLine (n := n) L) = L := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => lexLe_antisymm hab hba)
    (toTwoLine_pairwise _) hpair ?_
  rw [List.perm_iff_count]
  intro q
  rw [toTwoLine_count]
  split_ifs with hq
  · rfl
  · symm
    exact List.count_eq_zero.mpr fun hqL => hq (hmem q hqL)

private def matrixEquivTwoLine (n : ℕ) : MatrixSum n ≃ TwoLine n where
  toFun M := ⟨toTwoLine M.1, by rw [toTwoLine_length, M.2], toTwoLine_pairwise M.1,
    fun _ ha => toTwoLine_mem M.1 ha⟩
  invFun L := ⟨fromTwoLine L.1, by
    calc ∑ i : Fin n, ∑ j : Fin n, fromTwoLine L.1 i j
        = (toTwoLine (fromTwoLine L.1)).length := (toTwoLine_length _).symm
      _ = L.1.length := by rw [toTwoLine_fromTwoLine L.2.2.1 L.2.2.2]
      _ = n := L.2.1⟩
  left_inv M := Subtype.ext (fromTwoLine_toTwoLine M.1)
  right_inv L := Subtype.ext (toTwoLine_fromTwoLine L.2.2.1 L.2.2.2)

private def RSKOut (n : ℕ) : Type :=
  {pq : List (List ℕ) × List (List ℕ) //
    IsRowTab pq.1 ∧ IsRowTab pq.2 ∧ pq.1.map List.length = pq.2.map List.length ∧
    pq.1.flatten.length = n ∧ (∀ v ∈ pq.1.flatten, v < n) ∧ (∀ v ∈ pq.2.flatten, v < n)}

private def twoLineEquivRSKOut (n : ℕ) : TwoLine n ≃ RSKOut n where
  toFun L :=
    let h := rskFold_spec L.1 L.2.2.1
    ⟨rskFold L.1, h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1, L.2.1],
      fun v hv => by
        obtain ⟨a, ha, rfl⟩ := h.2.2.2.2.2.1 v hv
        exact (L.2.2.2 a ha).2,
      fun v hv => by
        obtain ⟨a, ha, rfl⟩ := h.2.2.2.2.2.2.1 v hv
        exact (L.2.2.2 a ha).1⟩
  invFun pq :=
    let h := rskUnfold_spec pq.1.2.flatten.length pq.1.1 pq.1.2 le_rfl pq.2.1 pq.2.2.1 pq.2.2.2.1
    ⟨rskUnfold pq.1.1 pq.1.2, by
      rw [h.2.2.1, List.length_flatten, ← pq.2.2.2.1, ← List.length_flatten, pq.2.2.2.2.1],
      h.2.1,
      fun a ha => by
        obtain ⟨h1, h2⟩ := h.2.2.2.1 a ha
        exact ⟨pq.2.2.2.2.2.2 _ h1, pq.2.2.2.2.2.1 _ h2⟩⟩
  left_inv L := Subtype.ext (rskUnfold_rskFold L.1 L.2.2.1)
  right_inv pq := by
    have h := rskUnfold_spec pq.1.2.flatten.length pq.1.1 pq.1.2 le_rfl pq.2.1 pq.2.2.1 pq.2.2.2.1
    exact Subtype.ext (by simp [h.1])

private def ShapeList (n : ℕ) : Type :=
  {w : List ℕ // w.SortedGE ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = n}

private def ListSSYT (n : ℕ) (w : List ℕ) : Type :=
  {P : List (List ℕ) // IsRowTab P ∧ P.map List.length = w ∧ ∀ v ∈ P.flatten, v < n}

private lemma pairwise_ge_of_adj (l : List ℕ)
    (h : ∀ k, k + 1 < l.length → nthD 0 l (k + 1) ≤ nthD 0 l k) :
    l.Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih fun k hk => by simpa using h (k + 1) (by simpa using hk)⟩
    cases t with
    | nil => simp at hb
    | cons c cs =>
      have hac : c ≤ a := by simpa using h 0 (by simp)
      have hcs : (c :: cs).Pairwise (· ≥ ·) :=
        ih fun k hk => by simpa using h (k + 1) (by simpa using hk)
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hac
      · exact le_trans ((List.pairwise_cons.mp hcs).1 b hb') hac

private lemma isRowTab_sortedGE {P : List (List ℕ)} (hP : IsRowTab P) :
    (P.map List.length).SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  refine pairwise_ge_of_adj (P.map List.length) fun k hk => ?_
  rw [← nthD_length_eq_map, ← nthD_length_eq_map]
  exact hP.lens_sorted k (by simpa using hk)

private def rskOutEquivSigma (n : ℕ) :
    RSKOut n ≃ (w : ShapeList n) × (ListSSYT n w.1 × ListSSYT n w.1) where
  toFun pq :=
    let w : ShapeList n := ⟨pq.1.1.map List.length, isRowTab_sortedGE pq.2.1,
      fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact List.length_pos_of_ne_nil (pq.2.1.nonempty r hr),
      by simpa [List.length_flatten] using pq.2.2.2.2.1⟩
    ⟨w, ⟨pq.1.1, pq.2.1, rfl, pq.2.2.2.2.2.1⟩,
      ⟨pq.1.2, pq.2.2.1, pq.2.2.2.1.symm, pq.2.2.2.2.2.2⟩⟩
  invFun s :=
    ⟨(s.2.1.1, s.2.2.1), s.2.1.2.1, s.2.2.2.1, s.2.1.2.2.1.trans s.2.2.2.2.1.symm,
      by rw [List.length_flatten, s.2.1.2.2.1, s.1.2.2.2],
      s.2.1.2.2.2, s.2.2.2.2.2⟩
  left_inv pq := by rcases pq with ⟨⟨P, Q⟩, h⟩; rfl
  right_inv s := by
    cases s with
    | mk w pq =>
      cases w with
      | mk wv hwp =>
        cases pq with
        | mk P Q =>
          cases P with
          | mk Pv hP =>
            have hmap : Pv.map List.length = wv := hP.2.1
            cases hmap
            rfl

private def partEquivShape (n : ℕ) : Nat.Partition n ≃ ShapeList n where
  toFun p := ⟨p.parts.sort (· ≥ ·), (p.parts.pairwise_sort (· ≥ ·)).sortedGE,
    fun x hx => p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx),
    by calc (p.parts.sort (· ≥ ·)).sum
        = (↑(p.parts.sort (· ≥ ·)) : Multiset ℕ).sum := (Multiset.sum_coe _).symm
      _ = p.parts.sum := by rw [Multiset.sort_eq]
      _ = n := p.parts_sum⟩
  invFun w := ⟨↑w.1, fun hx => w.2.2.1 _ (Multiset.mem_coe.mp hx),
    by rw [Multiset.sum_coe]; exact w.2.2.2⟩
  left_inv p := Nat.Partition.ext (Multiset.sort_eq p.parts (· ≥ ·))
  right_inv w := by
    refine Subtype.ext ?_
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) ?_ ?_ ?_
    · exact ((↑w.1 : Multiset ℕ).pairwise_sort (· ≥ ·))
    · exact List.sortedGE_iff_pairwise.mp w.2.1
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

private lemma nthD_of_length_le {α : Type*} (d : α) (l : List α) {k : ℕ} (hk : l.length ≤ k) :
    nthD d l k = d := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp at hk
    | succ k' => exact ih (by simpa using hk)

private lemma nthD_map_range {α : Type*} (d : α) (m : ℕ) (f : ℕ → α) (k : ℕ) :
    nthD d ((List.range m).map f) k = if k < m then f k else d := by
  split_ifs with h
  · rw [nthD_eq_getElem d ((List.range m).map f) k (by simpa using h)]
    simp
  · exact nthD_of_length_le d _ (by simp; omega)

private lemma isRowTab_col_strict_lt' {P : List (List ℕ)} (hP : IsRowTab P) :
    ∀ {i1 i2 j : ℕ}, i1 < i2 → i2 < P.length → j < (nthD [] P i2).length →
      nthD 0 (nthD [] P i1) j < nthD 0 (nthD [] P i2) j := by
  intro i1 i2 j hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction d with
  | zero =>
    intro hi hj
    exact hP.col_strict i1 j hi hj
  | succ d ih =>
    intro hi hj
    have heq_idx : i1 + (d + 1) + 1 = i1 + d + 1 + 1 := by omega
    rw [heq_idx] at hj ⊢
    have hk_lt : i1 + d + 1 < P.length := by omega
    have hj_mid : j < (nthD [] P (i1 + d + 1)).length := by
      have hlen := hP.lens_sorted (i1 + d + 1) (by omega)
      omega
    have hstep : nthD 0 (nthD [] P (i1 + d + 1)) j < nthD 0 (nthD [] P (i1 + d + 1 + 1)) j :=
      hP.col_strict (i1 + d + 1) j (by omega) hj
    exact lt_trans (ih (by omega) hk_lt hj_mid) hstep

private def SSYTBound (n : ℕ) (μ : YoungDiagram) : Type :=
  {T : SemistandardYoungTableau μ // ∀ c ∈ μ, T c.1 c.2 < n}

private def ssytOfList {n : ℕ} {w : ShapeList n} (P : ListSSYT n w.1) :
    SSYTBound n (YoungDiagram.ofRowLens w.1 w.2.1) :=
  let μ := YoungDiagram.ofRowLens w.1 w.2.1
  ⟨⟨fun i j => if (i, j) ∈ μ then nthD 0 (nthD [] P.1 i) j else 0,
    fun {i j1 j2} hj hmem2 => by
      have hmem1 : (i, j1) ∈ μ := μ.up_left_mem (le_refl i) (le_of_lt hj) hmem2
      rw [if_pos hmem1, if_pos hmem2]
      obtain ⟨hi_w, hj2_w⟩ := YoungDiagram.mem_ofRowLens.mp hmem2
      dsimp only at hj2_w
      have hi_P : i < P.1.length := by
        have hlenP : P.1.length = w.1.length := by simpa using congrArg List.length P.2.2.1
        omega
      have hrow_len : (nthD [] P.1 i).length = w.1[i] := by
        rw [nthD_length_eq_map, P.2.2.1, nthD_eq_getElem 0 w.1 i hi_w]
      have hsort : (nthD [] P.1 i).Pairwise (· ≤ ·) := by
        rw [nthD_eq_getElem [] P.1 i hi_P]
        exact P.2.1.row_sorted _ (List.getElem_mem hi_P)
      exact list_sorted_nthD_le hsort (le_of_lt hj) (by omega),
    fun {i1 i2 j} hi hmem2 => by
      have hmem1 : (i1, j) ∈ μ := μ.up_left_mem (le_of_lt hi) (le_refl j) hmem2
      rw [if_pos hmem1, if_pos hmem2]
      obtain ⟨hi2_w, hj_w⟩ := YoungDiagram.mem_ofRowLens.mp hmem2
      dsimp only at hi2_w hj_w
      have hi2_P : i2 < P.1.length := by
        have hlenP : P.1.length = w.1.length := by simpa using congrArg List.length P.2.2.1
        omega
      have hj_P : j < (nthD [] P.1 i2).length := by
        rw [nthD_length_eq_map, P.2.2.1, nthD_eq_getElem 0 w.1 i2 hi2_w]
        exact hj_w
      exact isRowTab_col_strict_lt' P.2.1 hi hi2_P hj_P,
    fun {i j} hnot => if_neg hnot⟩,
    fun c hc => by
      change (if (c.1, c.2) ∈ μ then nthD 0 (nthD [] P.1 c.1) c.2 else 0) < n
      rw [if_pos hc]
      obtain ⟨hi_w, hj_w⟩ := YoungDiagram.mem_ofRowLens.mp hc
      have hi_P : c.1 < P.1.length := by
        have hlenP : P.1.length = w.1.length := by simpa using congrArg List.length P.2.2.1
        omega
      have hj_P : c.2 < (nthD [] P.1 c.1).length := by
        rw [nthD_length_eq_map, P.2.2.1, nthD_eq_getElem 0 w.1 c.1 hi_w]
        exact hj_w
      have hmem_flat : nthD 0 (nthD [] P.1 c.1) c.2 ∈ P.1.flatten := by
        refine List.mem_flatten.mpr ⟨nthD [] P.1 c.1, ?_, ?_⟩
        · rw [nthD_eq_getElem [] P.1 c.1 hi_P]; exact List.getElem_mem hi_P
        · rw [nthD_eq_getElem 0 (nthD [] P.1 c.1) c.2 hj_P]; exact List.getElem_mem hj_P
      exact P.2.2.2 _ hmem_flat⟩

private lemma ssytOfList_apply {n : ℕ} {w : ShapeList n} (P : ListSSYT n w.1) (i j : ℕ) :
    (ssytOfList P).1 i j =
      if (i, j) ∈ YoungDiagram.ofRowLens w.1 w.2.1 then nthD 0 (nthD [] P.1 i) j else 0 := rfl

private def listOfSSYT {n : ℕ} {w : ShapeList n}
    (T : SSYTBound n (YoungDiagram.ofRowLens w.1 w.2.1)) : ListSSYT n w.1 :=
  let rows := (List.range w.1.length).map fun i =>
    (List.range (nthD 0 w.1 i)).map fun j => T.1 i j
  have hmap : rows.map List.length = w.1 := by
    refine List.ext_getElem (by simp [rows]) fun i _ hi2 => ?_
    simp [rows, nthD_eq_getElem 0 w.1 i hi2]
  have hnth : ∀ i j (hi : i < w.1.length), j < w.1[i] →
      nthD 0 (nthD [] rows i) j = T.1 i j := by
    intro i j hi hj
    simp only [rows, nthD_map_range [] w.1.length _ i, hi, ↓reduceIte,
      nthD_map_range 0 (nthD 0 w.1 i) _ j]
    rw [nthD_eq_getElem 0 w.1 i hi]
    simp [hj]
  ⟨rows,
    ⟨fun r hr => by
      simp only [rows, List.mem_map, List.mem_range] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have hpos : 0 < nthD 0 w.1 i := by
        rw [nthD_eq_getElem 0 w.1 i hi]
        exact w.2.2.1 _ (List.getElem_mem hi)
      intro hnil
      have h0 := congrArg List.length hnil
      simp at h0
      omega,
    fun r hr => by
      simp only [rows, List.mem_map, List.mem_range] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      rw [List.pairwise_iff_getElem]
      intro j1 j2 hj1 hj2 hj
      simp only [List.length_map, List.length_range, nthD_eq_getElem 0 w.1 i hi] at hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      exact T.1.row_weak' hj (YoungDiagram.mem_ofRowLens.mpr ⟨hi, hj2⟩),
    fun k hk => by
      rw [nthD_length_eq_map, nthD_length_eq_map, hmap]
      have hk' : k + 1 < w.1.length := by simpa [rows] using hk
      rw [nthD_eq_getElem 0 w.1 (k + 1) hk', nthD_eq_getElem 0 w.1 k (by omega)]
      exact (List.pairwise_iff_getElem.mp (List.sortedGE_iff_pairwise.mp w.2.1)) k (k + 1)
        (by omega) hk' (Nat.lt_succ_self k),
    fun k j hk hj => by
      have hk' : k + 1 < w.1.length := by simpa [rows] using hk
      have hj' : j < w.1[k + 1] := by
        rwa [nthD_length_eq_map, hmap, nthD_eq_getElem 0 w.1 (k + 1) hk'] at hj
      have hj_k : j < w.1[k] := by
        have hge := (List.pairwise_iff_getElem.mp (List.sortedGE_iff_pairwise.mp w.2.1)) k (k + 1)
          (by omega) hk' (Nat.lt_succ_self k)
        omega
      rw [hnth k j (by omega) hj_k, hnth (k + 1) j hk' hj']
      exact T.1.col_strict' (Nat.lt_succ_self k) (YoungDiagram.mem_ofRowLens.mpr ⟨hk', hj'⟩)⟩,
    hmap,
    fun v hv => by
      rw [List.mem_flatten] at hv
      obtain ⟨r, hr, hvr⟩ := hv
      simp only [rows, List.mem_map, List.mem_range] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      simp only [List.mem_map, List.mem_range, nthD_eq_getElem 0 w.1 i hi] at hvr
      obtain ⟨j, hj, rfl⟩ := hvr
      exact T.2 (i, j) (YoungDiagram.mem_ofRowLens.mpr ⟨hi, hj⟩)⟩

private def listSSYTEquivSSYT (n : ℕ) (w : ShapeList n) :
    ListSSYT n w.1 ≃ SSYTBound n (YoungDiagram.ofRowLens w.1 w.2.1) where
  toFun := ssytOfList
  invFun := listOfSSYT
  left_inv P := by
    have hlenP : P.1.length = w.1.length := by simpa using congrArg List.length P.2.2.1
    refine Subtype.ext (List.ext_getElem (by simp [listOfSSYT, hlenP]) fun i _ hi2 => ?_)
    have hi_w : i < w.1.length := hlenP ▸ hi2
    have hlen_i : (nthD [] P.1 i).length = w.1[i] := by
      rw [nthD_length_eq_map, P.2.2.1, nthD_eq_getElem 0 w.1 i hi_w]
    refine List.ext_getElem (by simp [listOfSSYT, nthD_eq_getElem 0 w.1 i hi_w,
        ← nthD_eq_getElem [] P.1 i hi2, hlen_i]) fun j hj1 _ => ?_
    have hj_w : j < w.1[i] := by simpa [listOfSSYT, nthD_eq_getElem 0 w.1 i hi_w] using hj1
    have hmem : (i, j) ∈ YoungDiagram.ofRowLens w.1 w.2.1 :=
      YoungDiagram.mem_ofRowLens.mpr ⟨hi_w, hj_w⟩
    simp only [listOfSSYT, List.getElem_map, List.getElem_range, ssytOfList_apply, if_pos hmem]
    have h1 : nthD [] P.1 i = P.1[i] := nthD_eq_getElem [] P.1 i hi2
    have h2 : nthD 0 P.1[i] j = P.1[i][j] := nthD_eq_getElem 0 P.1[i] j (by omega)
    rw [h1, h2]
  right_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    rw [ssytOfList_apply]
    split_ifs with hmem
    · obtain ⟨hi_w, hj_w⟩ := YoungDiagram.mem_ofRowLens.mp hmem
      simp [listOfSSYT, nthD_map_range, hi_w, nthD_eq_getElem 0 w.1 i hi_w, hj_w]
    · exact (T.1.zeros hmem).symm

private lemma finite_ssytBound (n : ℕ) (μ : YoungDiagram) : Finite (SSYTBound n μ) := by
  let f : SSYTBound n μ → (μ.cells → Fin n) :=
    fun T c => ⟨T.1 c.1.1 c.1.2, T.2 c.1 ((YoungDiagram.mem_cells c.1).mp c.2)⟩
  refine Finite.of_injective f fun T1 T2 h => Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
  by_cases hmem : (i, j) ∈ μ
  · exact congrArg (fun g => (g ⟨(i, j), (YoungDiagram.mem_cells (i, j)).mpr hmem⟩).1) h
  · rw [T1.1.zeros hmem, T2.1.zeros hmem]

private def toDiagramLocal {n : ℕ} (p : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·)) (p.parts.pairwise_sort (· ≥ ·)).sortedGE

private noncomputable def ssytCountLocal (n : ℕ) (μ : YoungDiagram) : ℕ :=
  Nat.card (SSYTBound n μ)

private lemma main_formula (n : ℕ) :
    Nat.card (MatrixSum n) = ∑ p : Nat.Partition n, (ssytCountLocal n (toDiagramLocal p)) ^ 2 := by
  have : ∀ p : Nat.Partition n, Finite (SSYTBound n (toDiagramLocal p) × SSYTBound n (toDiagramLocal p)) :=
    fun p => letI := finite_ssytBound n (toDiagramLocal p); inferInstance
  let e1 : MatrixSum n ≃ RSKOut n := (matrixEquivTwoLine n).trans (twoLineEquivRSKOut n)
  let e2 : RSKOut n ≃ (w : ShapeList n) × (ListSSYT n w.1 × ListSSYT n w.1) := rskOutEquivSigma n
  let e3 : (w : ShapeList n) × (ListSSYT n w.1 × ListSSYT n w.1) ≃
      (p : Nat.Partition n) × (SSYTBound n (toDiagramLocal p) × SSYTBound n (toDiagramLocal p)) :=
    (Equiv.sigmaCongr (partEquivShape n) fun p =>
      Equiv.prodCongr (listSSYTEquivSSYT n (partEquivShape n p)).symm
        (listSSYTEquivSSYT n (partEquivShape n p)).symm).symm
  let e : MatrixSum n ≃
      (p : Nat.Partition n) × (SSYTBound n (toDiagramLocal p) × SSYTBound n (toDiagramLocal p)) :=
    e1.trans (e2.trans e3)
  calc Nat.card (MatrixSum n)
      = Nat.card ((p : Nat.Partition n) × (SSYTBound n (toDiagramLocal p) × SSYTBound n (toDiagramLocal p))) :=
          Nat.card_congr e
    _ = ∑ p : Nat.Partition n, Nat.card (SSYTBound n (toDiagramLocal p) × SSYTBound n (toDiagramLocal p)) :=
          Nat.card_sigma
    _ = ∑ p : Nat.Partition n, (ssytCountLocal n (toDiagramLocal p)) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Nat.card_prod, ssytCountLocal, sq]

private lemma solution_aux (n : ℕ) :
    OMA.S_oeis_a054688.a n =
      ∑ p : Nat.Partition n, (OMA.S_oeis_a054688.ssytCount n (OMA.S_oeis_a054688.toDiagram p)) ^ 2 :=
  main_formula n

end OMA.P_oeis_a054688

theorem OMA.solution : type_of% @OMA.S_oeis_a054688.main := by
  intro n
  exact OMA.P_oeis_a054688.solution_aux n
