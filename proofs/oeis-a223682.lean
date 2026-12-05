import OMAStatements.S_oeis_a223682

/-!
Proof of Barker's two conjectures for OEIS A223682, by an exact transfer-matrix count.

Each line condition (unimodal, nondecreasing) is recognised by a small automaton reading the line
from its first to its last entry. Adding a bottom row to an array extends every column, the
diagonals and antidiagonals ending in that row, and finalises nothing else, so the states of
the lines meeting the bottom row form a finite summary that is updated row by row. The number of
ways to complete a summary to an array with t more rows satisfies a linear recursion over the
294 reachable summaries; the kernel checks the explicit successor table, the count tables up
to t = 11, and the order-9 recurrence for every summary at t = 2, which then propagates
to all t by linearity. The generating function follows from the recurrence and the initial terms.
-/

namespace OMA.S_oeis_a223682

open PowerSeries Finset

abbrev Q : ℕ := 2
abbrev K : ℕ := 4
abbrev κr : ℕ := 0
abbrev κc : ℕ := 1
abbrev κd : ℕ := 0
abbrev κa : ℕ := 1

/-! ## Line automata -/

abbrev LS := Option (Fin Q × Bool)

/-- Kinds: 1 unimodal, 2 nondecreasing, anything else no condition. -/
def δ (κ : ℕ) (s : LS) (b : Fin Q) : Option LS :=
  match κ, s with
  | 1, none => some (some (b, false))
  | 1, some (h, false) => some (some (b, decide (b < h)))
  | 1, some (h, true) => if b ≤ h then some (some (b, true)) else none
  | 2, none => some (some (b, false))
  | 2, some (h, _) => if h ≤ b then some (some (b, false)) else none
  | _, _ => some none

def lrun (κ : ℕ) (l : List (Fin Q)) : Option LS :=
  l.foldl (fun o b => o.bind fun s => δ κ s b) (some none)

def LP (κ : ℕ) (l : List (Fin Q)) : Prop :=
  match κ with
  | 1 => Unimodal l
  | 2 => l.IsChain (· ≤ ·)
  | _ => True

theorem lrun_append (κ : ℕ) (l : List (Fin Q)) (b : Fin Q) :
    lrun κ (l ++ [b]) = (lrun κ l).bind fun s => δ κ s b := by
  simp [lrun, List.foldl_append]

theorem nd_append (l : List (Fin Q)) (b : Fin Q) :
    (l ++ [b]).IsChain (· ≤ ·) ↔ l.IsChain (· ≤ ·) ∧ ∀ h ∈ l.getLast?, h ≤ b := by
  rw [List.isChain_append]
  simp

theorem ni_append (l : List (Fin Q)) (b : Fin Q) :
    (l ++ [b]).IsChain (· ≥ ·) ↔ l.IsChain (· ≥ ·) ∧ ∀ h ∈ l.getLast?, b ≤ h := by
  rw [List.isChain_append]
  simp

theorem unimodal_iff (l : List (Fin Q)) :
    Unimodal l ↔ ∃ m ≤ l.length, (l.take m).IsChain (· ≤ ·) ∧ (l.drop m).IsChain (· ≥ ·) := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, by omega, h⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨⟨m, by omega⟩, h⟩

theorem getLast?_drop' (l : List (Fin Q)) (m : ℕ) (hm : m < l.length) :
    (l.drop m).getLast? = l.getLast? := by
  rw [List.getLast?_drop]
  simp [show ¬ l.length ≤ m by omega]

theorem unimodal_append (l : List (Fin Q)) (b : Fin Q) :
    Unimodal (l ++ [b]) ↔ Unimodal l ∧ (l.IsChain (· ≤ ·) ∨ ∀ h ∈ l.getLast?, b ≤ h) := by
  rw [unimodal_iff, unimodal_iff]
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    simp only [List.length_append, List.length_singleton] at hm
    rcases Nat.lt_or_ge l.length m with hlt | hle
    · have hm' : m = l.length + 1 := by omega
      subst hm'
      rw [List.take_of_length_le (by simp)] at h1
      have hl := ((nd_append l b).1 h1).1
      refine ⟨⟨l.length, le_rfl, by rw [List.take_of_length_le le_rfl]; exact hl, by simp⟩, Or.inl hl⟩
    · rw [List.take_append_of_le_length hle] at h1
      rw [List.drop_append_of_le_length hle] at h2
      have h2' := (ni_append _ b).1 h2
      refine ⟨⟨m, hle, h1, h2'.1⟩, ?_⟩
      rcases Nat.lt_or_ge m l.length with hlt2 | hge
      · right
        rw [← getLast?_drop' l m hlt2]
        exact h2'.2
      · left
        rw [List.take_of_length_le hge] at h1
        exact h1
  · rintro ⟨⟨m, hm, h1, h2⟩, hor⟩
    rcases hor with hnd | hb
    · refine ⟨l.length, by simp, ?_, ?_⟩
      · rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
        exact hnd
      · rw [List.drop_append_of_le_length le_rfl]
        simp
    · refine ⟨m, by simp; omega, ?_, ?_⟩
      · rw [List.take_append_of_le_length hm]
        exact h1
      · rw [List.drop_append_of_le_length hm]
        refine (ni_append _ b).2 ⟨h2, ?_⟩
        intro h hh
        rcases Nat.lt_or_ge m l.length with hlt2 | hge
        · rw [getLast?_drop' l m hlt2] at hh
          exact hb h hh
        · simp [List.drop_of_length_le hge] at hh

theorem gl (l : List (Fin Q)) (h : Fin Q) : (l ++ [h]).getLast? = some h := by simp

theorem lrun1 (l : List (Fin Q)) :
    lrun 1 l = if Unimodal l then some (l.getLast?.map fun h => (h, !decide (l.IsChain (· ≤ ·)))) else none := by
  induction l using List.reverseRecOn with
  | nil => simp [lrun, Unimodal]
  | append_singleton l b ih =>
    rw [lrun_append, ih]
    by_cases hu : Unimodal l
    · rw [if_pos hu]
      simp only [Option.bind_some]
      rcases List.eq_nil_or_concat' l with hl | ⟨l', h, rfl⟩
      · subst hl
        simp [δ, Unimodal]
      · simp only [gl, Option.map_some]
        by_cases hnd : (l' ++ [h]).IsChain (· ≤ ·)
        · have hu2 : Unimodal (l' ++ [h] ++ [b]) := (unimodal_append _ b).2 ⟨hu, Or.inl hnd⟩
          rw [if_pos hu2]
          simp only [decide_eq_true hnd, Bool.not_true, δ, gl, Option.map_some]
          congr 3
          have e : (l' ++ [h] ++ [b]).IsChain (· ≤ ·) ↔ h ≤ b := by rw [nd_append]; simp [hnd]
          by_cases hhb : h ≤ b
          · simp [e.2 hhb, not_lt.2 hhb, hnd, hhb]
          · simp [mt e.1 hhb, lt_of_not_ge hhb]
        · have hnd2 : ¬ (l' ++ [h] ++ [b]).IsChain (· ≤ ·) := fun h2 => hnd ((nd_append _ b).1 h2).1
          simp only [decide_eq_false hnd, Bool.not_false, δ, decide_eq_false hnd2, gl, Option.map_some, Bool.not_false]
          by_cases hb : b ≤ h
          · rw [if_pos hb, if_pos ((unimodal_append _ b).2 ⟨hu, Or.inr (by simpa using hb)⟩)]
          · rw [if_neg hb, if_neg]
            intro h2
            rcases ((unimodal_append _ b).1 h2).2 with h3 | h3
            · exact hnd h3
            · exact hb (by simpa using h3)
    · rw [if_neg hu, if_neg (fun h2 => hu ((unimodal_append l b).1 h2).1)]
      rfl

theorem lrun2 (l : List (Fin Q)) :
    lrun 2 l = if l.IsChain (· ≤ ·) then some (l.getLast?.map fun h => (h, false)) else none := by
  induction l using List.reverseRecOn with
  | nil => simp [lrun]
  | append_singleton l b ih =>
    rw [lrun_append, ih]
    by_cases hu : l.IsChain (· ≤ ·)
    · rw [if_pos hu]
      simp only [Option.bind_some]
      rcases List.eq_nil_or_concat' l with hl | ⟨l', h, rfl⟩
      · subst hl
        simp [δ]
      · simp only [gl, Option.map_some, δ]
        by_cases hb : h ≤ b
        · rw [if_pos hb, if_pos ((nd_append _ b).2 ⟨hu, by simpa using hb⟩)]
        · rw [if_neg hb, if_neg]
          intro h2
          exact hb (by simpa using ((nd_append _ b).1 h2).2)
    · rw [if_neg hu, if_neg (fun h2 => hu ((nd_append l b).1 h2).1)]
      rfl

theorem lrun0 (κ : ℕ) (hκ : κ ≠ 1 ∧ κ ≠ 2) (l : List (Fin Q)) : lrun κ l = some none := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [lrun_append, ih]
    simp only [Option.bind_some]
    rcases hκ with ⟨h1, h2⟩
    unfold δ
    split <;> simp_all

theorem alive_iff (κ : ℕ) (l : List (Fin Q)) : (lrun κ l).isSome ↔ LP κ l := by
  by_cases h1 : κ = 1
  · subst h1; rw [lrun1]; split_ifs with h <;> simp [LP, h]
  by_cases h2 : κ = 2
  · subst h2; rw [lrun2]; split_ifs with h <;> simp [LP, h]
  rw [lrun0 κ ⟨h1, h2⟩]
  unfold LP
  split <;> simp_all



/-! ## Arrays built row by row -/

abbrev Row := Fin K → Fin Q
abbrev St := (Fin K → LS) × (Fin K → LS) × (Fin K → LS)

def colE {t : ℕ} (y : Fin t → Row) (j : Fin K) : List (Fin Q) := List.ofFn fun i => y i j

def dgE {t : ℕ} (y : Fin t → Row) (c : ℤ) : List (Fin Q) :=
  (List.finRange t).filterMap fun i : Fin t =>
    if h : 0 ≤ (i : ℤ) - c ∧ (i : ℤ) - c < K then some (y i ⟨((i : ℤ) - c).toNat, by omega⟩) else none

def adE {t : ℕ} (y : Fin t → Row) (c : ℤ) : List (Fin Q) :=
  (List.finRange t).filterMap fun i : Fin t =>
    if h : 0 ≤ c - (i : ℤ) ∧ c - (i : ℤ) < K then some (y i ⟨(c - (i : ℤ)).toNat, by omega⟩) else none

def rowOK (r : Row) : Bool := (lrun κr (List.ofFn r)).isSome

def G {t : ℕ} (y : Fin t → Row) : Prop :=
  (∀ i, rowOK (y i) = true) ∧ (∀ j, (lrun κc (colE y j)).isSome = true) ∧
    (∀ c, (lrun κd (dgE y c)).isSome = true) ∧ (∀ c, (lrun κa (adE y c)).isSome = true)

noncomputable instance {t : ℕ} : DecidablePred (@G t) := fun _ => Classical.dec _

def Sm {t : ℕ} (y : Fin t → Row) : St :=
  (fun j => (lrun κc (colE y j)).getD none,
   fun p => (lrun κd (dgE y ((t : ℤ) - 1 - (p : ℕ)))).getD none,
   fun p => (lrun κa (adE y ((t : ℤ) - 1 + (p : ℕ)))).getD none)

def optPi (f : Fin K → Option LS) : Option (Fin K → LS) :=
  if ∀ j, (f j).isSome = true then some (fun j => (f j).getD none) else none

def prevD (s : Fin K → LS) (p : Fin K) : LS := if h : (p : ℕ) = 0 then none else s ⟨(p : ℕ) - 1, by omega⟩

def prevA (s : Fin K → LS) (p : Fin K) : LS := if h : (p : ℕ) + 1 < K then s ⟨(p : ℕ) + 1, h⟩ else none

def step (s : St) (r : Row) : Option St :=
  if rowOK r = true then
    match optPi (fun j => δ κc (s.1 j) (r j)), optPi (fun p => δ κd (prevD s.2.1 p) (r p)),
      optPi (fun p => δ κa (prevA s.2.2 p) (r p)) with
    | some u, some v, some w => some (u, v, w)
    | _, _, _ => none
  else none

def init : St := (fun _ => none, fun _ => none, fun _ => none)

def RunO (o : Option St) (l : List Row) : Option St := l.foldl (fun o r => o.bind fun s => step s r) o

theorem RunO_none (l : List Row) : RunO none l = none := by
  induction l with
  | nil => rfl
  | cons r l ih => exact ih

theorem lrun_gen (κ : ℕ) (l m : List (Fin Q)) :
    lrun κ (l ++ m) = m.foldl (fun o b => o.bind fun s => δ κ s b) (lrun κ l) := by
  simp [lrun, List.foldl_append]

theorem foldl_none (κ : ℕ) (m : List (Fin Q)) :
    m.foldl (fun o b => o.bind fun s => δ κ s b) (none : Option LS) = none := by
  induction m with
  | nil => rfl
  | cons r l ih => exact ih

theorem alive_prefix (κ : ℕ) (l m : List (Fin Q)) (h : (lrun κ (l ++ m)).isSome = true) :
    (lrun κ l).isSome = true := by
  rw [lrun_gen] at h
  cases hl : lrun κ l with
  | none => rw [hl, foldl_none] at h; exact absurd h (by simp)
  | some s => rfl

theorem colE_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (j : Fin K) :
    colE (Fin.snoc y r : Fin (t + 1) → Row) j = colE y j ++ [r j] := by
  unfold colE
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem dgE_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (c : ℤ) :
    dgE (Fin.snoc y r : Fin (t + 1) → Row) c = dgE y c ++
      (if h : 0 ≤ (t : ℤ) - c ∧ (t : ℤ) - c < K then [r ⟨((t : ℤ) - c).toNat, by omega⟩] else []) := by
  unfold dgE
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  congr 1
  · apply List.filterMap_congr
    intro i _
    simp only [Function.comp, Fin.coe_castSucc, Fin.snoc_castSucc]
  · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last, Fin.snoc_last]
    split_ifs <;> rfl

theorem adE_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (c : ℤ) :
    adE (Fin.snoc y r : Fin (t + 1) → Row) c = adE y c ++
      (if h : 0 ≤ c - (t : ℤ) ∧ c - (t : ℤ) < K then [r ⟨(c - (t : ℤ)).toNat, by omega⟩] else []) := by
  unfold adE
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  congr 1
  · apply List.filterMap_congr
    intro i _
    simp only [Function.comp, Fin.coe_castSucc, Fin.snoc_castSucc]
  · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last, Fin.snoc_last]
    split_ifs <;> rfl

theorem dgE_ge {t : ℕ} (y : Fin t → Row) (c : ℤ) (hc : (t : ℤ) ≤ c) : dgE y c = [] := by
  unfold dgE
  rw [List.filterMap_eq_nil_iff]
  intro i _
  rw [dif_neg]
  have := i.isLt
  omega

theorem adE_ge {t : ℕ} (y : Fin t → Row) (c : ℤ) (hc : (t : ℤ) - 1 + K ≤ c) : adE y c = [] := by
  unfold adE
  rw [List.filterMap_eq_nil_iff]
  intro i _
  rw [dif_neg]
  have := i.isLt
  omega

theorem dgE_at {t : ℕ} (y : Fin t → Row) (r : Row) (p : Fin K) :
    dgE (Fin.snoc y r : Fin (t + 1) → Row) ((t : ℤ) - (p : ℕ)) = dgE y ((t : ℤ) - (p : ℕ)) ++ [r p] := by
  rw [dgE_snoc, dif_pos (by have := p.isLt; omega)]
  congr 3
  ext
  simp

theorem adE_at {t : ℕ} (y : Fin t → Row) (r : Row) (p : Fin K) :
    adE (Fin.snoc y r : Fin (t + 1) → Row) ((t : ℤ) + (p : ℕ)) = adE y ((t : ℤ) + (p : ℕ)) ++ [r p] := by
  rw [adE_snoc, dif_pos (by have := p.isLt; omega)]
  congr 3
  ext
  simp

theorem getD_of_isSome {s : Option LS} (h : s.isSome = true) : s = some (s.getD none) := by
  cases s with
  | none => simp at h
  | some v => rfl

/-- Under G y, the previous diagonal state of position p of a new bottom row. -/
theorem hD {t : ℕ} (y : Fin t → Row) (hy : G y) (p : Fin K) :
    lrun κd (dgE y ((t : ℤ) - (p : ℕ))) = some (prevD (Sm y).2.1 p) := by
  unfold prevD
  split_ifs with h0
  · rw [dgE_ge y _ (by omega)]; rfl
  · have e : (t : ℤ) - (p : ℕ) = (t : ℤ) - 1 - ((⟨(p : ℕ) - 1, by omega⟩ : Fin K) : ℕ) := by
      simp only; omega
    rw [e]
    exact getD_of_isSome (hy.2.2.1 _)

theorem hA {t : ℕ} (y : Fin t → Row) (hy : G y) (p : Fin K) :
    lrun κa (adE y ((t : ℤ) + (p : ℕ))) = some (prevA (Sm y).2.2 p) := by
  unfold prevA
  split_ifs with h0
  · have e : (t : ℤ) + (p : ℕ) = (t : ℤ) - 1 + ((⟨(p : ℕ) + 1, h0⟩ : Fin K) : ℕ) := by
      simp only; omega
    rw [e]
    exact getD_of_isSome (hy.2.2.2 _)
  · rw [adE_ge y _ (by omega)]; rfl

theorem hC {t : ℕ} (y : Fin t → Row) (hy : G y) (j : Fin K) :
    lrun κc (colE y j) = some ((Sm y).1 j) := getD_of_isSome (hy.2.1 j)

theorem G_snoc_imp {t : ℕ} (y : Fin t → Row) (r : Row) (h : G (Fin.snoc y r : Fin (t + 1) → Row)) : G y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => ?_, fun j => ?_, fun c => ?_, fun c => ?_⟩
  · have := h1 i.castSucc; rwa [Fin.snoc_castSucc] at this
  · have := h2 j; rw [colE_snoc] at this; exact alive_prefix _ _ _ this
  · have := h3 c; rw [dgE_snoc] at this; exact alive_prefix _ _ _ this
  · have := h4 c; rw [adE_snoc] at this; exact alive_prefix _ _ _ this

theorem optPi_eq (f : Fin K → Option LS) :
    optPi f = if ∀ j, (f j).isSome = true then some (fun j => (f j).getD none) else none := rfl

theorem G_snoc_iff {t : ℕ} (y : Fin t → Row) (r : Row) (hy : G y) :
    G (Fin.snoc y r : Fin (t + 1) → Row) ↔ rowOK r = true ∧
      (∀ j, (δ κc ((Sm y).1 j) (r j)).isSome = true) ∧
      (∀ p, (δ κd (prevD (Sm y).2.1 p) (r p)).isSome = true) ∧
      (∀ p, (δ κa (prevA (Sm y).2.2 p) (r p)).isSome = true) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, fun j => ?_, fun p => ?_, fun p => ?_⟩
    · have := h1 (Fin.last t); rwa [Fin.snoc_last] at this
    · have := h2 j; rwa [colE_snoc, lrun_append, hC y hy] at this
    · have := h3 ((t : ℤ) - (p : ℕ)); rwa [dgE_at, lrun_append, hD y hy] at this
    · have := h4 ((t : ℤ) + (p : ℕ)); rwa [adE_at, lrun_append, hA y hy] at this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ?_, fun j => ?_, fun c => ?_, fun c => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact h1
      · rw [Fin.snoc_castSucc]; exact hy.1 i
    · rw [colE_snoc, lrun_append, hC y hy]; exact h2 j
    · by_cases hc : 0 ≤ (t : ℤ) - c ∧ (t : ℤ) - c < K
      · obtain ⟨p, rfl⟩ : ∃ p : Fin K, c = (t : ℤ) - (p : ℕ) := ⟨⟨((t : ℤ) - c).toNat, by omega⟩, by simp only; omega⟩
        rw [dgE_at, lrun_append, hD y hy]; exact h3 p
      · rw [dgE_snoc, dif_neg hc, List.append_nil]; exact hy.2.2.1 c
    · by_cases hc : 0 ≤ c - (t : ℤ) ∧ c - (t : ℤ) < K
      · obtain ⟨p, rfl⟩ : ∃ p : Fin K, c = (t : ℤ) + (p : ℕ) := ⟨⟨(c - (t : ℤ)).toNat, by omega⟩, by simp only; omega⟩
        rw [adE_at, lrun_append, hA y hy]; exact h4 p
      · rw [adE_snoc, dif_neg hc, List.append_nil]; exact hy.2.2.2 c

theorem Sm_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (hy : G y) :
    Sm (Fin.snoc y r : Fin (t + 1) → Row) =
      (fun j => (δ κc ((Sm y).1 j) (r j)).getD none,
       fun p => (δ κd (prevD (Sm y).2.1 p) (r p)).getD none,
       fun p => (δ κa (prevA (Sm y).2.2 p) (r p)).getD none) := by
  have e1 : ∀ p : Fin K, ((t + 1 : ℕ) : ℤ) - 1 - (p : ℕ) = (t : ℤ) - (p : ℕ) := fun p => by push_cast; ring
  have e2 : ∀ p : Fin K, ((t + 1 : ℕ) : ℤ) - 1 + (p : ℕ) = (t : ℤ) + (p : ℕ) := fun p => by push_cast; ring
  unfold Sm
  simp only [e1, e2]
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
  · simp only; rw [colE_snoc, lrun_append, hC y hy]; rfl
  · simp only; rw [dgE_at, lrun_append, hD y hy]; rfl
  · simp only; rw [adE_at, lrun_append, hA y hy]; rfl

theorem step_spec {t : ℕ} (y : Fin t → Row) (r : Row) (hy : G y) :
    step (Sm y) r = if G (Fin.snoc y r : Fin (t + 1) → Row) then some (Sm (Fin.snoc y r : Fin (t + 1) → Row)) else none := by
  rw [Sm_snoc y r hy]
  by_cases hg : G (Fin.snoc y r : Fin (t + 1) → Row)
  · rw [if_pos hg]
    obtain ⟨h1, h2, h3, h4⟩ := (G_snoc_iff y r hy).1 hg
    unfold step
    rw [if_pos h1, optPi_eq, optPi_eq, optPi_eq, if_pos h2, if_pos h3, if_pos h4]
  · rw [if_neg hg]
    unfold step
    split_ifs with h1
    · rw [optPi_eq, optPi_eq, optPi_eq]
      split_ifs with h2 h3 h4 <;> first | rfl | exact absurd ((G_snoc_iff y r hy).2 ⟨h1, h2, h3, h4⟩) hg
    · rfl

theorem ofFn_snoc {t : ℕ} (y : Fin t → Row) (r : Row) :
    List.ofFn (Fin.snoc y r : Fin (t + 1) → Row) = List.ofFn y ++ [r] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem INV : ∀ (t : ℕ) (y : Fin t → Row), RunO (some init) (List.ofFn y) = if G y then some (Sm y) else none := by
  intro t
  induction t with
  | zero =>
    intro y
    have hg : G y := ⟨fun i => i.elim0, fun j => by simp [colE, lrun], fun c => by simp [dgE, lrun],
      fun c => by simp [adE, lrun]⟩
    rw [if_pos hg]
    have : Sm y = init := by
      unfold Sm init
      simp [colE, dgE, adE, lrun]
    rw [this]
    rfl
  | succ t ih =>
    intro y
    obtain ⟨y', r, rfl⟩ : ∃ (y' : Fin t → Row) (r : Row), y = (Fin.snoc y' r : Fin (t + 1) → Row) :=
      ⟨Fin.init y, y (Fin.last t), (Fin.snoc_init_self y).symm⟩
    rw [ofFn_snoc]
    unfold RunO
    rw [List.foldl_append]
    change ((RunO (some init) (List.ofFn y')).bind fun s => step s r) = _
    rw [ih y']
    by_cases hy : G y'
    · rw [if_pos hy, Option.bind_some, step_spec y' r hy]
    · rw [if_neg hy, if_neg (fun h => hy (G_snoc_imp y' r h))]
      rfl

/-! ## Counting continuations -/

def E (t : ℕ) (s : St) : ℕ := (univ.filter fun z : Fin t → Row => (RunO (some s) (List.ofFn z)).isSome = true).card

theorem E_zero (s : St) : E 0 s = 1 := by
  unfold E
  rw [Finset.filter_true_of_mem (fun z _ => by simp [RunO])]
  simp

theorem E_succ (t : ℕ) (s : St) :
    E (t + 1) s = ∑ r : Row, (match step s r with | none => 0 | some s' => E t s') := by
  unfold E
  rw [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [show ∀ y : Fin t → Row, (Fin.consEquiv (fun _ => Row)) (r, y) = Fin.cons r y from fun _ => rfl,
    List.ofFn_cons]
  have hR : ∀ l : List Row, RunO (some s) (r :: l) = RunO (step s r) l := fun l => by
    simp [RunO, List.foldl_cons]
  simp only [hR]
  cases step s r with
  | none => simp [RunO_none]
  | some s' => exact (Finset.card_filter _ _).symm

theorem a_eq_E (n : ℕ) : (univ.filter fun y : Fin n → Row => G y).card = E n init := by
  unfold E
  refine congrArg Finset.card (Finset.filter_congr (fun y _ => ?_))
  rw [INV]
  split_ifs with h <;> simp [h]


theorem dg_cells {n : ℕ} (x : Fin n → Row) (P : List (Fin Q) → Prop) (h0 : P []) :
    (∀ c, P (dgE x c)) ↔ ∀ (i : Fin n) (j : Fin K), P (dgE x ((i : ℤ) - (j : ℕ))) := by
  refine ⟨fun h i j => h _, fun h c => ?_⟩
  by_cases hc : ∃ (i : Fin n) (j : Fin K), c = (i : ℤ) - (j : ℕ)
  · obtain ⟨i, j, rfl⟩ := hc; exact h i j
  · convert h0
    unfold dgE
    rw [List.filterMap_eq_nil_iff]
    intro i _
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    exact hc ⟨i, ⟨((i : ℤ) - c).toNat, by omega⟩, by simp only; omega⟩

theorem ad_cells {n : ℕ} (x : Fin n → Row) (P : List (Fin Q) → Prop) (h0 : P []) :
    (∀ c, P (adE x c)) ↔ ∀ (i : Fin n) (j : Fin K), P (adE x ((i : ℤ) + (j : ℕ))) := by
  refine ⟨fun h i j => h _, fun h c => ?_⟩
  by_cases hc : ∃ (i : Fin n) (j : Fin K), c = (i : ℤ) + (j : ℕ)
  · obtain ⟨i, j, rfl⟩ := hc; exact h i j
  · convert h0
    unfold adE
    rw [List.filterMap_eq_nil_iff]
    intro i _
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    exact hc ⟨i, ⟨(c - (i : ℤ)).toNat, by omega⟩, by simp only; omega⟩

theorem ad_cellsT {n : ℕ} (y : Fin n → Row) (P : List (Fin Q) → Prop) (h0 : P []) :
    (∀ c, P (adE y c)) ↔ ∀ (i : Fin K) (j : Fin n), P (adE y ((i : ℕ) + (j : ℤ))) := by
  rw [ad_cells y P h0]
  constructor
  · intro h i j; have := h j i; rwa [add_comm] at this
  · intro h i j; have := h j i; rwa [add_comm] at this

theorem LP_nil (κ : ℕ) : LP κ [] := by
  unfold LP
  split
  · exact ⟨0, by simp, by simp⟩
  · simp
  · trivial

theorem LP1 (l : List (Fin Q)) : LP 1 l ↔ Unimodal l := Iff.rfl
theorem LP2 (l : List (Fin Q)) : LP 2 l ↔ l.IsChain (· ≤ ·) := Iff.rfl
theorem LP0 (l : List (Fin Q)) : LP 0 l ↔ True := Iff.rfl

theorem good_iff {n : ℕ} (x : Fin K → Fin n → Fin Q) : good x ↔ G (fun j i => x i j) := by
  unfold good G rowOK
  simp only [alive_iff, κr, κc, κd, κa]
  rw [ad_cellsT _ _ (LP_nil _)]
  simp only [LP0, LP1, LP2, colE]
  simp only [show ∀ c, adE (fun j i => x i j) c = antidiag x c from fun _ => rfl]
  all_goals simp

theorem card_bridge (n : ℕ) : a n = (univ.filter fun y : Fin n → Row => G y).card := by
  unfold a
  refine Finset.card_bij (fun x _ => fun j i => x i j) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (good_iff x).1 hx
  · intro x _ x' _ h
    funext i j
    exact congrFun (congrFun h j) i
  · intro y hy
    refine ⟨fun i j => y j i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (good_iff _).2 hy

/-! ## The explicit automaton, checked by the kernel -/

def lsD (v : ℕ) : LS :=
  if v = 0 then none else some (⟨(v - 1) / 2 % Q, Nat.mod_lt _ (by decide)⟩, decide ((v - 1) % 2 = 1))

def decS (code : ℕ) : St :=
  (fun j => lsD (code / (2 * Q + 1) ^ (j : ℕ) % (2 * Q + 1)),
   fun p => lsD (code / (2 * Q + 1) ^ (K + (p : ℕ)) % (2 * Q + 1)),
   fun p => lsD (code / (2 * Q + 1) ^ (2 * K + (p : ℕ)) % (2 * Q + 1)))

abbrev M : ℕ := 294
abbrev NR : ℕ := Q ^ K

/-- Codes of the reachable states, 28 bits each. -/
instance decFK : DecidableEq (Fin K → LS) := inferInstance
instance decSt : DecidableEq St := instDecidableEqProd

def RS : ℕ := 0x3a1d6543a1d6533a1d64f3adc2123a1d64e3a1d63b3a1d63a3dd710a3a1d6363adc1fe3e95ccd3dd71093adc1f93a1d635a2cbaac45a9c75a2cbaab45a9c743c5997c3c5997b3a7cc353adc2173a7cc343a7cc303a7cc2f3a7cc1c3a7cc1b4d1d23b3e366eb3a7cc174d1d23a3e366ea3a7cc16a08f784436d94da08f783436d94c973f48b3a1d5d7973f48a3a1d5d6a08f77f436d948973f4863a1d5d2a14e342a08f77e442c50b436d94797fe049973f4853adc1953a1d5d13c599953c59994a26c4d0454a699a26c4cf454a6983bfa3b93bfa3b83bfa3a03bfa39fa2cbab145a9c7aa32b093a2cbab0460925c45a9c79a26c4cb454a694a32b08ea26c4ca4609257454a6933e367043c5999a3e367033cb8f7c3c599993dd71233bfa3b43e95ce63dd71223cb8f773bfa3b33c599813cb8f633c599803bfa39b3cb8f5e3bfa39aa2cbac54ef9fa045a9c8ea2cbac44ef9f9f45a9c8da0eed6543ccf2ea14e347a0eed64442c51043ccf2da0eed6043ccf29a0eed5f43ccf28ac1bdd7997b7cc4ef9f233c59918ac1bdd6997b7cb4ef9f223c59917979ea6c3a7cbb897fe04e979ea6b3adc19a3a7cbb7979ea673a7cbb3979ea663a7cbb2a26c4e94e9a9c4454a6b2a26c4e84e9a9c3454a6b1a08f76b4cbdc5f436d934a08f76a4cbdc5e436d933abbc7fb991c1f04e9a9473bfa33cabbc7fa991c1ef4e9a9463bfa33ba9dfa96973f4724cbdbe23a1d5bea9dfa95973f4714cbdbe13a1d5bda4a8834a2cbaca4ef9fa547869fd45a9c93a4a8833a32b0aca2cbac94f595874ef9fa447869fc460927545a9c92a449253a26c4e44e9a9bf472741c454a6ada507e16a449252a32b0a7a26c4e34f595824e9a9be47e5fdf472741b4609270454a6aca4a881ba0eed4c50d6d0f4d1d24047869e443ccf15a4a881aa14e32ea0eed4b50d6d0e4d7c8224d1d23f47869e3442c4f743ccf14a44923aa08f766507772e4cbdc5a4727403436d92fa507dfda449239a14e329a08f76551362f1507772d4d7c81d4cbdc5947e5fc64727402442c4f2436d92eac1bddc9b5853b997b7d14ef9f283e366873c5991dac7b3beac1bddb9b5853a99dadb3997b7d04f5950a4ef9f273e366863cb8eff3c5991cabbc7f69af8f5a991c1eb4e9a9423dd70a63bfa337ac7b3b9abbc7f59bb7b1d9af8f5999dadae991c1ea4f595054e9a9413e95c693dd70a53cb8efa3bfa336adf8b46aa3f0779b58522979ea5350d6c924d1d1c33e3666e3a7cb9fadf8b45aa9e659aa3f0769b5852197fe035979ea5250d6c914d7c7a54d1d1c23e3666d3adc1813a7cb9ead99565a9dfa919af8f41973f46d50776b14cbdbdd3dd708d3a1d5b9ae58128ad99564aa9e654a9dfa909bb7b049af8f4097fe030973f46c513627450776b04d7c7a04cbdbdc3e95c503dd708c3adc17c3a1d5b80000000

/-- Successor table: entry i * NR + c is 0 (dead) or 1 + the index of the successor, 9 bits each. -/
def TRT : ℕ := 0x1260000000000000000000000000000000223250000000000000000000000000000035801240000000000000000000000000006a35a47240000000000000000000000000006a34e47220000000000000000000000000a100000012100000000000000000000000cc9e000023b20000000000000000000001b8006d00428010d0000000000000000000017c005e0047c011e00000000000000000000000cca1000023b210000000000000000002b9b8cc6d8e42a3b0d0000000000000000002b99ccc658e41e3b0c0000000000000000002b97caa5e8e47e351e0000000000000000002b958aa548e46e35190000000ba0000001180000000c90000001170000000000000000000000000c90000001140000000b60000001160000000c60000001150000000000000000000000000c6000000113000000000000000000001b8010b0042801090000000000000000000019c01080041c01060000000000000000000000000000000001260000000000000000000000000000000223260000000000000000000000000000000223250000000000000000000000000000035801240000000000000000000000000006a34e47220000000000000000000000000a100000012100000000000000000000000cc9e000023b200000000000000000000017c007d0035800d5000000000000000000001b8006d00428010d0000000000000000000017c005e0047c011e0000000000000000002b958ec756a34da4d10000000000000000002b99ccc658e41e3b0c0000000000000000002b958aa548e46e35190000000000000000a80000000000000000a60000000000000000000000000000000000eb000000000000010ca50000000000000102a300000000000000000000000000000001b0ea0000000000000001050000000000000001040000000000000001010000000000000001000000000000000185030000000000000181020000000000000160ff000000000000015cfe00000000000000007e00000000000000007b0000000000000000000000000000000000d5000000000001fc00fd000000000001f000fc000000000000f800fb000000000000ec00fa00000000000000f07e00000000000000e47b00000000000000f07700000000000000e47100000000000000000000000000000001a4d500000000000000000000000000000001a4d10000000003d1fdf2fd0000000003a1f1eefc0000000003d1e5f2f80000000003a1cdeef60000000001b8f9eafb000000000188ede6fa0000000001b8d9eaf4000000000188c1e6f20000000000000000000000000000036c010f00000000000000000000000000000364010e00000004f0000000e700000008a0000000e600000000000000000000000008a0000000d00000000480000000e40000000830000000e20000000000000000000000000830000000ce00000000000000000000000000000000011200000000000000000000000000000000011000000000000000000000000006d00000010d00000000000000000000000006500000010c00000004f0000000e700000008a0000000e600000000000000000000000008a0000000d000000004f0000000e700000008a0000000e60000000480000000e40000000830000000e200000000000000000000000008a0000000d00000000000000000000000000830000000ce0000000ba0000001180000000c90000001170000000000000000000000000c90000001140000000ba0000001180000000c90000001170000000b60000001160000000c60000001150000000000000000000000000c90000001140000000000000000000000000c60000001130000000000000000000000000000036c01120000000000000000000000000000000001120000000000000000000000000006a36623100000000000000000000000000000000001120000000000000000000000000000000001100000000000000000000000000000036c01120000000000000000000000000000036c010f0000000000000000000000000006a36e23120000000000000000000000000006a36623100000000000000000000000000000036c010f00000000000000000000000000000364010e00000000000000000000000006d00000010d00000000000000000000000006d00000010d00000000000000000000000006500000010c000000000000000000001b8010b004280109000000000000000000001b8010b0042801090000000000000000000019c01080041c01060000000000000000ca0000000000000000c8000000000000000000001b800c90036c00f10000000000000000000000000000000000f10000000000000000c70000000000000000c50000000000000000000019c00c60036400f00000000000000000000000000000000000f00000000000000000a80000000000000000a60000000000000000000000000000000000eb000000000000010ca80000000000000102a6000000000000010ca50000000000000102a300000000000000000000000000000001b0eb00000000000000000000000000000001b0ea00000000000000007e00000000000000007b0000000000000000000000000000000000d500000000000000f07700000000000000e47100000000000000000000000000000001a4d1000b400ba0023000ca001b800c90022400c80000000000023000be0000000000022400bd000b400ba0013800b9000a400b80012c00b70000000000013800ac0000000000012c00ab0009400b60021c00c70019c00c60020800c50000000000021c00bc0000000000020800bb0009400b60011c00b50007c00b40010800b30000000000011c00aa0000000000010800a9000000000000000105000000000000000104000000000000000101000000000000000100000000000000018505000000000000018104000000000000018503000000000000018102000000000000016101000000000000015d000000000000000160ff000000000000015cfe000000000001fc00fd000000000001f000fc000000000000f800fb000000000000ec00fa0000000003d1e5f2f80000000003a1cdeef60000000001b8d9eaf4000000000188c1e6f200000000000000008b00000000000000008800000000000000000000000008a0000000da0000000000000000000000000000000000da0000000000000000850000000000000000800000000000000000000000000830000000d70000000000000000000000000000000000d700000009c0000000ef0000000a70000000ee0000000000000000000000000a70000000eb0000000000000000000000000a70000000e900000929800001caed0000108a400001c6ec0000000000000000000000108a400001b0ea0000000000000000000000108a4000019ee800000004f00000008b00000008a0000000880000000000000000c40000000000000000c300000004f00000004d00000004c00000004a0000000000000000b20000000000000000b10000000480000000850000000830000000800000000000000000c10000000000000000bf0000000480000000450000000430000000400000000000000000af0000000000000000ad00000009c0000000a80000000a70000000a60000000940000000a20000000a10000000a000000009c00000009b00000009a000000099000000094000000093000000092000000091000009298000010ca50000108a40000102a300000489000000d29f00000cc9e00000c69d000009298000008c9700000889600000829500000489000000428f000003c8e00000368d00000000000000008b00000000000000008800000000000000008b00000000000000008800000000000000000000000008a0000000da0000000000000000000000000000000000da0000000000000000000000000000000000da000000000000010c8500000000000001028000000000000000008b00000000000000008800000000000000008500000000000000008000000000000000000000000008a0000000da0000000000000000000000000830000000d700000000000000000000000000000001b0d70000000000000000000000000000000000da0000000000000000000000000000000000d700000000000000008b0000000000000000880000000000000000ca0000000000000000c8000000000000000000001b800c90036c00f10000000000000000000000000000000000da0000000000000000000000000000000000f1000000000000010c8b000000000000010288000000000000010c850000000000000102800000000000000000ca0000000000000000c80000000000000000c70000000000000000c5000000000000000000001b800c90036c00f10000000000000000000019c00c60036400f000000000000000000000000000000001b0da00000000000000000000000000000001b0d70000000000000000000000000000000000f10000000000000000000000000000000000f000000004f0000000e700000008a0000000e600000009c0000000ef0000000a70000000ee000000000000000000001b8008a0036c00da0000000000000000000000000a70000000eb00000000000000000000000008a0000000d00000000000000000000000000a70000000e900000924800001cae400001088300001c6e200000929c00001caef0000108a700001c6ee00000929800001caed0000108a400001c6ec0000000000000000002b99d08836a365b0d70000000000000000000000108a700001b0eb0000000000000000000000108a400001b0ea000000000000000000000010883000019ece0000000000000000000000108a7000019ee90000000000000000000000108a4000019ee800000004f0000000e700000008a0000000e600000003f0000000e100000007d0000000e0000000000000000000001b8008a0036c00da0000000000000000000017c007d0035800d500000000000000000000000008a0000000d000000000000000000000000007d0000000cd00000924f00001cae700001088a00001c6e600000924800001cae400001088300001c6e200000723f00001bee100000ec7d00001bae000000723800001bede00000ec7500001badc0000000000000000002b9b9088a6a36db0da0000000000000000002b99d08836a365b0d70000000000000000002b97cec7d6a359a4d50000000000000000002b958ec756a34da4d100000000000000000000001088a000019ed0000000000000000000000010883000019ece00000000000000000000000ec7d0000198cd00000000000000000000000ec750000198cb00000004f00000008b00000008a0000000880000000000023000c40000000000022400c30000000000000000c40000000000000000c300000004f00000004d00000004c00000004a0000000000013800b20000000000012c00b10000000000000000b20000000000000000b100000004f00000008b00000008a0000000880000000480000000850000000830000000800000000003d21d84c10000000003a20980bf0000000000000000c40000000000000000c30000000000000000c10000000000000000bf00000004f00000004d00000004c00000004a0000000480000000450000000430000000400000000001b91d60af000000000189095cad0000000000000000b20000000000000000b10000000000000000af0000000000000000ad000b400ba0023000ca001b800c90022400c80000000000023000c40000000000022400c30000000000023000be0000000000022400bd000b400ba0013800b9000a400b80012c00b70000000000013800b20000000000012c00b10000000000013800ac0000000000012c00ab000b400ba0023000ca001b800c90022400c80009400b60021c00c70019c00c60020800c50000000003d23184c40000000003a22580c30000000003d21d84c10000000003a20980bf0000000000023000be0000000000022400bd0000000000021c00bc0000000000020800bb000b400ba0013800b9000a400b80012c00b70009400b60011c00b50007c00b40010800b30000000001b93960b20000000001892d5cb10000000001b91d60af000000000189095cad0000000000013800ac0000000000012c00ab0000000000011c00aa0000000000010800a9000b4004f00230008b001b8008a00224008800000009c0000000a80000000a70000000a6000b4002c001c0006f001b8006d001b0006b0000000940000000a20000000a10000000a0000b4004f00138004d000a4004c0012c004a00000009c00000009b00000009a000000099000b4002c000ac002a000a400280009c00260000000940000000930000000920000000910889492483d21d0c852b99d08833a209028000000929c000010ca80000108a70000102a6000009298000010ca50000108a40000102a30889448232d9a8d2682b99ccc6529990c66200000489400000d2a200000cca100000c6a000000489000000d29f00000cc9e00000c69d0889492481b91c8c450487c884318908824000000929c000008c9b00000889a000008299000009298000008c970000088960000082950889448230688842200487c3c1d02870361a000004894000004293000003c9200000369100000489000000428f000003c8e00000368d000b4004f00230008b001b8008a00224008800064003f001fc007e0017c007d001f0007b000b4002c001c0006f001b8006d001b0006b0006400180018400600017c005e00174005c000b4004f00138004d000a4004c0012c004a00064003f000f8003d00054003c000ec003a000b4002c000ac002a000a400280009c00260006400180005c00160005400140004c0012088b4924f3d2310c8b2b9b9088a3a22502880889492483d21d0c852b99d08833a209028008864723f3d1fcf07e2b97cec7d3a1f0e47b0884072383d1e4f0772b958ec753a1cce471088b4482c2d9c0d26f2b9b8cc6d299b0c66b0889448232d9a8d2682b99ccc6529990c662088641e182d984b2602b97caa5e29974a25c088401e0e2d968b2582b958aa5429948a250088b4924f1b9388c4d048a4884c1892c824a0889492481b91c8c450487c884318908824008864723f1b8f86a3d04854663c188ec5e3a0884072381b8d86a34048206632188c05e2e088b4482c068ac422a048a43c280289c36260889448230688842200487c3c1d02870361a088641e180685c1616048540e140284c0612088401e0e06830160a048200e06028100602088401e0e06830160a048200e06028100602

def dec (i : ℕ) : St := decS (RS / 2 ^ (28 * i) % 2 ^ 28)
def tr (i c : ℕ) : ℕ := TRT / 2 ^ (9 * (i * NR + c)) % 2 ^ 9
def rowOf (c : ℕ) : Row := fun j => ⟨c / Q ^ (j : ℕ) % Q, Nat.mod_lt _ (by decide)⟩

theorem chk0 : ∀ i < 200, ∀ c < NR, step (dec (0 + i)) (rowOf c) = (if tr (0 + i) c = 0 then none else some (dec (tr (0 + i) c - 1))) ∧
    tr (0 + i) c ≤ M := by
  decide +kernel

theorem chk1 : ∀ i < 94, ∀ c < NR, step (dec (200 + i)) (rowOf c) = (if tr (200 + i) c = 0 then none else some (dec (tr (200 + i) c - 1))) ∧
    tr (200 + i) c ≤ M := by
  decide +kernel

theorem chk : ∀ i < M, ∀ c < NR, step (dec i) (rowOf c) = (if tr i c = 0 then none else some (dec (tr i c - 1))) ∧
    tr i c ≤ M := by
  intro i hi
  have hi' : i < 294 := hi
  by_cases h0 : i < 200
  · have := chk0 (i - 0) (by omega); rwa [show 0 + (i - 0) = i by omega] at this
  have := chk1 (i - 200) (by omega); rwa [show 200 + (i - 200) = i by omega] at this

theorem dec0 : dec 0 = init := by decide +kernel

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, g => sumN n g + g n

theorem sumN_eq (n : ℕ) (g : ℕ → ℕ) : sumN n g = ∑ c ∈ Finset.range n, g c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, ih, Finset.sum_range_succ]

def nxt (f : ℕ → ℕ) (i : ℕ) : ℕ := sumN NR fun c => if tr i c = 0 then 0 else f (tr i c - 1)

def E' : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t + 1, i => nxt (E' t) i

theorem sum_row (g : Row → ℕ) : ∑ r : Row, g r = ∑ c ∈ Finset.range NR, g (rowOf c) := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => g (rowOf c)) NR]
  rw [← (finFunctionFinEquiv (m := Q) (n := K)).symm.sum_comp g]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  all_goals funext j
  all_goals ext
  all_goals simp [rowOf, finFunctionFinEquiv_symm_apply_val]

theorem E_E' : ∀ t, ∀ i < M, E t (dec i) = E' t i := by
  intro t
  induction t with
  | zero => intro i _; rw [E_zero]; rfl
  | succ t ih =>
    intro i hi
    rw [E_succ, sum_row]
    show _ = sumN NR _
    rw [sumN_eq]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    obtain ⟨h1, h2⟩ := chk i hi c (Finset.mem_range.1 hc)
    rw [h1]
    split_ifs with h0
    · rfl
    · exact ih _ (by omega)

theorem nxt_congr (f g : ℕ → ℕ) (h : ∀ j < M, f j = g j) : ∀ i < M, nxt f i = nxt g i := by
  intro i hi
  unfold nxt
  rw [sumN_eq, sumN_eq]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have := (chk i hi c (Finset.mem_range.1 hc)).2
  split_ifs with h0
  · rfl
  · exact h _ (by omega)

/-! ## Count tables -/


def TT : List ℕ := [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x2211082210844210820882210221088221084421020904211082090842084842102110441042211044208441108210824084422104210844210440888110484108412090441104410422108421108108221048212084208822088221084421081084109042108410884408484108841082121082109084208421084210821210842108410842108221044220422110212084410884210422108410882208822090422084410882108421084211084210842108421084210, 0x20402030200408030200c120c06040090202408080800203020102004080301810120c080030081804030203020030101820060301008120c0c0800404030080c02004040404030080c0601008120404824080400c020c00808060404830080802010101008080060c0100c2402018040c06010080602030103c06180405a0c2408006040483018100304030400180c0203018041803020600c080480c1804048181808048301810090c030400180c06010081806030180c04010080c060c008080c060180c18120100804020603012030201030180c0780c0604020100c090241804040603024120603c1e120201010080240c03060300809048600606060306004040780c0618030201e168483006060c09024180404018048781824060c0204e09048f024181e03018600c080180f0784824180c0803f2712cb45a3c1b120603c1e12090603020100, 0x80700e07018807050070188190d42c85d93c0880702c8320622c80080400e01c188070500700e0310ea2c89e0040020200180400e040188050080241400a0140200601b0482808c0070380700381c0160040200702c0700381c03801c058440381102c81c0640100081c002010020070200700381c00e01c0b0310622c80281c008014220080080040400800400c028040140302a0091640a05c01235e280020070180400e0310120a0121180080100080400a0080e00400e0e0048120200100e0070200201181c0200700e0310401c01f9180080100200100202002004008014018010040100281c0020100400800a0140e04400400c020080380700800400e01c1c038070150040090240380901c0880400e0070380e01c08813a0d42a04d0ea0380903809c04004004038064038100200800200803808c578070381500400916406414054170060100090242c8d786415e0a0500350201340e06a0382ec188f3040080b98540e08881c03f93e2bc8c0350a81343a86a1642ec9e0a41e6388a30fc2e66252915b4447ad742c293f2d3f87f0, 0x400b002c03701e400b014803701e402c03dc1f7088045e034004d061c0f601e42b70004005002c00b01e400b014803700dc07904e01f71178005000400b0014005002c01501a4009001c00e0148012005800e008c02a00f41890d0800b0134037002c03c006c001001c00b00c4037002c03700f000b006c0d001340d0061c04d03d800500040370004007001400b0064037002c04d002c00b00c407901e42b70024037001c00d034001c0014001002800b000800500240070058023030c00e07dc052096c0211bf420b001400b003c01500cc069003805200f434200140050004006002400400dc005002c0730038026006400500dc00b006c00b015c041006403700dc07900d00e1023834200140050014001000400b001400600140090014001001000500240370004007002800b002400d00dc0d00008005001c01c00dc0370064005002c00b01cc06e01cc0c3002800e00980160098037034001900dc00b013406e01cc1a0095c063030c09f04e0016009809a050c019002800500dc02c002c019006c02a001400b00dc05706d000b01040c3002800e07dc02c01480c3096c01e00a800e00841f71bf40d006d0052082c063006409f00dc0f700dc22001e426900c80340e440a503846ed01b808e48981d40d08063030c09f04e00f707dc220117815f09a421f0edc22c0e444461d143a91bb45a92abc9384899325997a65e, 0x100100010006001000010009600600100004601f004aa05190c69021700b005a8038701000850000100060010001001000010009600600060010002d504aa0c69000600010010000800060010001c00c00010000b00160096002000390016005800420075033707fe001000b000600010007b003a0001000b00100060006000100060007b0010003a021700b0021705a800b003870006000100600001000b0006001000240060001000b000100010006001000100085000100060000b00290217004d00060001000c0010000200080010000b00390058018c001604aa00960690004916b8055d000600100012001c005200c000160096007507fe000600060001000a0010000700600006001000db0016004a0024000600600010002e001000be007e00240060006001000052019b011e07fe0006000600060001000100100006000a000600100008000100070006001000600001000b000c0010001000290060021700020008000b004d00600060002400060010001000db00c000db018c000c0016004a0020004a0060021700240060001000b000c000db042e07bf00a6018c011e02d50020004a016004370024000c00060060004600100024002e003800060010006000be038c0010007e018c000c001604aa00460096018c0690002400380016004904aa16b80176038c0096055d00a60024011e006001f0006005190100055c0048005207a60120019b124800c0011e3777041907fe00a6018c011e02d501f004aa05190c690298055c04640968042407a60a13138c084612480dba1fc8189e37773c088ab58ab5, 0x20016000b0026803c80016007f0026803c8006801c10272815621e4102598058023ac0a6700f2055d000020007000b0005803c80016007f00268013401e402f6827283c82000700008006000180007000b000980280001b00080008801fc0036004880080018000660076818442294001600b000268002c00f300380000400200016005600268002c009a00798005800e004b300b0012cc23ac016005338001c0002009a000080040000e0016001880268002c0160000b00058015801e400f2055d00036009a0008001d8096600b0000380004001c00180001000300036001000488030005b0002204e5003f8203a00a91f2b030dc000e0016000a8009800f401400011003f801da114a00038001c00020011000d8002c01340007000b006340044008600188001c0134001600278006002f400dc001880268013401e4004000b040428114a00038001c000e0001000080060000e001100038006c0018000100058001c0036009a000080040001c0018000d801d8013404b3000100030002000b0004d0026800620007000b00058031a013400c680b60001c00220043000b0010c009a0259800c40134001600b0004d0031a09660b448040805b001d402f6800b0010c02c005e3800c4001c0007004d001a0002c0031002780130000e0018004d005e80d3c0016006e00b60001c002204e5001a001fc02d8080e800a8009800220054827287cac0266034f003f8186e010200188075001340382004d02ac403c80acc0031002001dd801ce01608a7d00268021447d58209422940102016c007500bda038204e502ac43c82047f0566020ac2ae0072607760546c5edc109414fa07490a360389247d5a786b3c179e0b, 0x8001d0003a003a001a48001d0032c003a001a48009300bc404af00a29041d90130a009f8188681a27006920c3400000800080003a0007401a48001d0032c003a0007400349016d004af020ec8000800002000900008800080003a000d000fa8002b0002c000cc00cb00056002a2000b000bb00099003b602a7411140001d004fc003a0000e801cd0018e00004000b0001d00240003a0000e800e80039a00074006380985004fc0261418868027e0344e000200000800e8000020005800040001d00080003a0000e8027e0003a00074009000349006920c3400015800e80002c0049804c28016000010000040008000240000400044001580016002a2005d8026c00033025780065811df0017512dfa0648400040001d00030000d00056001f5000660065800ed82228000100002000008001c00056000400074000080003a00ad40019800e4000800002000740001d0010c00090015e8016600080003a00074003490018c0121401d2822280001000020000400001000020009000040001c00010000ac00088000100020000200015800e8000020005800080002400056004980074009850000400044000b00160001d0003a00020000080003a00074015a801d00056a01360000800033001c8000e80072000e80130a0010000740001d004fc00740015a8130a07524005ec026c002cb016d0000e80072004fc0394a00100000800008001d00024c000e800400010c001a0000400024001d000af405b78001d002cc01360000800033025780024c00cb004d80477c000c0003400033002ea04af04b7e803b2016de006580c908017b0008000b2c0074005e2001d00514801a48141f00100003180d8e802b80090a15bc800e8003a52949403b4811140017b009b000b2c05b4005e2025780514820ec8074c0283e03818167600b7c0363a0a1b8353501e6d0ade40e0845e31074a6294945bca21a9fc353f, 0x100025000250014d00559000250026c0014d00559000c80094d0215d023d30834f011c3004310787703a5500559064d50000100009000250002500559000250026c0014d0014d00559014830215d0834f00009000010003500017000090002500047002ed000410001d0004a0026c00082002c70003a0029b000de003900118403ef200025004310014d00025003450014b000010001d00025001c90014d000250014d00345000250014b011c300431011c3078770043103a5500009000010014d000010001d0000900025000510014d00025004310002500025001c90055900559064d5000410014d0001d00286011c30027e000090000100012000350000200017000410001d002c70029b007c50004a0215d0026c048f5002fc14c3902fda00009000250001b00047000e9002ed0004a0026c0039003ef20000900009000010002c00041000160014d0000900025004920004a0017000051000090014d00025000dd00035004cd00229000510014d0014d005590012e0072c0061a03ef2000090000900009000010000100035000090002c000090004100017000010001600009000410014d000010001d000120003500041002860014d011c300002000170001d0027e0014d0014d00051000090002500025004920029a00492007c5000120004a001700004a001700014d011c3000510014d00025004310029a004920238608a3a00215007c50040d014830004a001700086203e860005100012000090014d000c80002500051000dd0008e00009000350014d004cd012a60002500229007c5000120004a0215d000c80026c007c5048f5000360008e0004a002fc0215d14c390056e012a60026c02fda00215000510040d0014d0094d0014d023d30055902333000a20012e02e8d003e70072c0a69d0029a0061a2b5450193303ef200215007c50040d014830094d0215d023d30834f00b3f023330169f057cf0117802e8d0482b0dfc3034350a69d0645518f310dd882b545306e79dd079dd07, 0x20002e00017000730010880002e001c800073001088001080070400e0500770c0f43600f83001a9821b0807698004220303d0000020000a000170000b8010880002e001c800073000398008440116f00e0501e86c0000a000008001300003c0000a00017000180008700005e000128001a000720000bc002b1000128008ac001380033f006e580db780002e003530007300005c005ae001050000040004a0002e0015b0007300005c001cc002d70000b80041401f0600353007c1821b08006a603b4c00002800002001cc00000800094000140002e000320007300005c006a6000170000b80056c00844004220303d0000bc001cc0001280141003e0c0043100005000004000280004c00001000078000bc00025002b1001158017c00006801c0a000e4011600005ae152840156d8000140002e0000f000180002640043800034000e4000cfc06dbc0000500002800002000420002f000074003980000a00017001de8000d00023800032000028003980002e000b00001300101000334000320007300039800844000e2002c48013a806dbc000050000280001400001000008001300001400042000050001780003c000010000e800028000bc001cc00000800094000280004c0002f0014100039801f06000010000780004a00431000e6000730000c80000a000170000b800ef400398003bd002f8000028000680011c00017000470001cc00f83000190003980002e00353000e6000ef403e0c09645000b50017c0005a40116f0001700047000d4c03e9f000190000280000a000e60004200005c00064000b0000300000140004c000e600202003a200002e0019a002f80000280006801c0a0004200072000be0045800000f00018000068002d700e05054a10007b000e88000e400ab6c002d4000320016900039800e08000e600ee180108803a700006400071009888005640058904afc000730009d42a4e900a2680db78002d4005f0001690045bc00e0801c0a00ee181e86c010a001d38008ae0143b0019740262201e6a8379b0054ec095f802a41062bf018a502a4e917b2c2a93cd549e6, 0x4000380000e000268003100000380014500026800310000154005180059e40179181ad0e00cd6000a1008b8880dffa00310015b080000040000b0000e00003800310000038001450002680009a000c4000e228059e406b4380000b0000040006a0000980000b0000e0000800017a0000830000b80008e001450001060026e00005c001b50001aa002cf8029ce02db1000038002840002680000e000976000c50000010000b800038000fe0002680000e0002680025d800038000c50033580028400335808b88800a10037fe80000b000004002680000040002e00002c000380001e4002680000e000a100000e000038000fe000c4000310015b0800020c002680000b80093500cd60006a600002c000010000580006a0000080002600020c0002e0026e0006d40045c80008e0167900051403e7d400a22143e700920a00002c0003800008400080000620005e800023800514002cf80b6c400002c0000b0000040005f00020c000250009a00000b0000e000bde0002380034c0001e40000b0009a0000380008740006a0033a0004980001e4002680009a000c40000a58010ae003d400b6c400002c0000b00002c000010000040006a00002c0005f00002c00083000098000010000940000b00020c002680000040002e0000580006a00020c009350009a003358000008000260000b8006a60009a0002680001e40000b0000e000038002f78004d0002f78011720000580008e000d3000070000d300026800cd60000790009a000038002840004d0002f78066b00985e8003bc0045c80079a00e22800070000d300142003a828000790000580000b0009a0001540000e0000790008740010000002c0006a0009a000ce800ae9000038001260011720000580008e016790001540014500117203e7d4000420004000008e002888059e4143e7000a9000ae9000514024828003bc0001e40079a0009a0014600009a005e4600310005cda0003c80029601e060007380042b8200f800134000f5026f22803e9e02db10003bc0045c80079a00e2280146001679005e4606b438017bf0173680332b046eb8023d201e0600c3a60d2670084400803e010f48171400299f426f228ae874abd9aaaf66a, 0x800043000086000c90008c4800043000e18000c90008c48001ad0039540229f8047c282ceea00a284003aa021db4818e600023120943b80000080000c00008600010c008c4800043000e18000c900019200118900b02e0229f81677500000c0000020002400001780000c0000860002a0004088000b10000700002f4003860001620021180001c00052400023700252c00f55809278000043001d50000c9000021800f2a0008f60000040001c000043000b44000c9000021800324001e5400010c0023d805142001d5001450821db4800ea8031cc0000030000008003240000020000e000006000043000120000c9000021800ea800008600010c002d10011890023120943b800058800324000070003f6c028a1000a100000180000040000c0000900000040000bc0005880003800211800292000c660000bd0114fc001c300d60200111c12606603ba98000060000430000480002a0000f600081100017a001c300094b0124f0000018000030000008000840001620000b80019200000c0000860049380005e8004be0001200000300019200004300064800024000a03800668000120000c900019200118900076800625800b958124f000001800003000006000001000002000240000060000840000180002c40001780000100005c000030000588003240000020000e00000c000090000162003f6c001920051420000040000bc0001c000a10000648000c900004800000c00008600010c0092700064800249c0063300000c0000bd00097c0002180025f00032400a28400024000192000043001d500019200092700a28409195600134400c660009f900b02e0002180025f001d50033a100002400000c00000c0006480006b4000218000900006480005400000600009000064800501c01fc3800043000cd00063300000c0000bd0114fc0006b4003860018cc035808000120000a80000bd0022380229f849819800e28007f0e001c30077530004d10001200027e400192001caa000648023e14008c4808e23000240000ed005b6380096c00312c0d21c80032400172b222252017484092780004d10031980027e402c0b801caa0114fc023e14167750020f4011c460123a80ee110030fc016d8e04b99c2f9c100c69f0690e406891c523fe0434e22222524c5cf28fdbd51fb7a]

/-- Slot width of row `t` of `TT`. -/
def widT : ℕ → ℕ
  | 0 => 1 | 1 => 5 | 2 => 9 | 3 => 11 | 4 => 14 | 5 => 16
  | 6 => 17 | 7 => 19 | 8 => 20 | 9 => 21 | 10 => 22 | _ => 23

def tb (t i : ℕ) : ℕ := TT.getD t 0 / 2 ^ (widT t * i) % 2 ^ widT t

theorem tb0 : ∀ i < M, tb 0 i = 1 := by decide +kernel

theorem tbs0 : ∀ i < M, nxt (tb 0) i = tb 1 i := by decide +kernel
theorem tbs1 : ∀ i < M, nxt (tb 1) i = tb 2 i := by decide +kernel
theorem tbs2 : ∀ i < M, nxt (tb 2) i = tb 3 i := by decide +kernel
theorem tbs3 : ∀ i < M, nxt (tb 3) i = tb 4 i := by decide +kernel
theorem tbs4 : ∀ i < M, nxt (tb 4) i = tb 5 i := by decide +kernel
theorem tbs5 : ∀ i < M, nxt (tb 5) i = tb 6 i := by decide +kernel
theorem tbs6 : ∀ i < M, nxt (tb 6) i = tb 7 i := by decide +kernel
theorem tbs7 : ∀ i < M, nxt (tb 7) i = tb 8 i := by decide +kernel
theorem tbs8 : ∀ i < M, nxt (tb 8) i = tb 9 i := by decide +kernel
theorem tbs9 : ∀ i < M, nxt (tb 9) i = tb 10 i := by decide +kernel
theorem tbs10 : ∀ i < M, nxt (tb 10) i = tb 11 i := by decide +kernel
theorem tbs : ∀ t < 11, ∀ i < M, nxt (tb t) i = tb (t + 1) i := by
  intro t ht
  interval_cases t
  · exact tbs0
  · exact tbs1
  · exact tbs2
  · exact tbs3
  · exact tbs4
  · exact tbs5
  · exact tbs6
  · exact tbs7
  · exact tbs8
  · exact tbs9
  · exact tbs10

theorem E'_tb : ∀ t ≤ 11, ∀ i < M, E' t i = tb t i := by
  intro t
  induction t with
  | zero => intro _ i hi; rw [tb0 i hi]; rfl
  | succ t ih =>
    intro ht i hi
    show nxt (E' t) i = _
    rw [nxt_congr _ _ (ih (by omega)) i hi, tbs t (by omega) i hi]

/-! ## The linear recurrence, state by state -/


def cf (l : ℕ) : ℤ := match l with | 0 => -1 | 1 => 9 | 2 => -36 | 3 => 84 | 4 => -126 | 5 => 126 | 6 => -84 | 7 => 36 | 8 => -9 | 9 => 1 | _ => 0

def V (t i : ℕ) : ℤ := ∑ l ∈ Finset.range (9 + 1), cf l * (E' (t + l) i : ℤ)

def Vtb (t i : ℕ) : ℤ := ∑ l ∈ Finset.range (9 + 1), cf l * (tb (t + l) i : ℤ)

theorem Vbase : ∀ i < M, Vtb 2 i = 0 := by decide +kernel

theorem V_succ (t i : ℕ) :
    V (t + 1) i = ∑ c ∈ Finset.range NR, if tr i c = 0 then 0 else V t (tr i c - 1) := by
  unfold V
  have e : ∀ l, E' (t + 1 + l) i = nxt (E' (t + l)) i := fun l => by
    rw [show t + 1 + l = (t + l) + 1 by omega]; rfl
  simp only [e, nxt, sumN_eq, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases h0 : tr i c = 0 <;> simp [h0]

theorem V_zero : ∀ t, 2 ≤ t → ∀ i < M, V t i = 0 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i hi
    rw [← Vbase i hi]
    unfold V Vtb
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [E'_tb _ (by have := Finset.mem_range.1 hl; omega) i hi]
  | succ t _ ih =>
    intro i hi
    rw [V_succ]
    refine Finset.sum_eq_zero (fun c hc => ?_)
    have := (chk i hi c (Finset.mem_range.1 hc)).2
    split_ifs with h0
    · rfl
    · exact ih _ (by omega)

theorem a_E' (n : ℕ) : a n = E' n 0 := by
  rw [← E_E' n 0 (by decide), dec0, ← a_eq_E]
  exact card_bridge n

theorem a_rec (n : ℕ) (hn : 2 + 9 ≤ n) : ∑ l ∈ Finset.range (9 + 1), cf l * (a (n - 9 + l) : ℤ) = 0 := by
  have := V_zero (n - 9) (by omega) 0 (by decide)
  unfold V at this
  simpa only [a_E'] using this

theorem a_tb (n : ℕ) (hn : n ≤ 11) : a n = tb n 0 := by
  rw [a_E', E'_tb n hn 0 (by decide)]


theorem rec_small : ∀ n < 11, 9 < n → (tb n 0 : ℤ) = 9 * (tb (n - 1) 0 : ℤ) - 36 * (tb (n - 2) 0 : ℤ) + 84 * (tb (n - 3) 0 : ℤ) - 126 * (tb (n - 4) 0 : ℤ) + 126 * (tb (n - 5) 0 : ℤ) - 84 * (tb (n - 6) 0 : ℤ) + 36 * (tb (n - 7) 0 : ℤ) - 9 * (tb (n - 8) 0 : ℤ) + (tb (n - 9) 0 : ℤ) := by
  decide +kernel

theorem recurrence (n : ℕ) (hn : 9 < n) : (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  rcases Nat.lt_or_ge n 11 with h | h
  · have := rec_small n (by omega) hn
    rw [a_tb n (by omega), a_tb (n - 1) (by omega), a_tb (n - 2) (by omega), a_tb (n - 3) (by omega), a_tb (n - 4) (by omega), a_tb (n - 5) (by omega), a_tb (n - 6) (by omega), a_tb (n - 7) (by omega), a_tb (n - 8) (by omega), a_tb (n - 9) (by omega)]
    exact this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have hr := a_rec (m + 9) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cf, Nat.add_sub_cancel, add_zero] at hr
    simp only [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    linarith

theorem gf_of (f : ℕ → ℕ) (hr : ∀ n, 11 ≤ n → (f n : ℤ) = 9 * f (n - 1) - 36 * f (n - 2) + 84 * f (n - 3) - 126 * f (n - 4) + 126 * f (n - 5) - 84 * f (n - 6) + 36 * f (n - 7) - 9 * f (n - 8) + f (n - 9))
    (hv : ∀ n < 11, f n = tb n 0) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) * (1 - X) ^ 9 =
      X * (16 + 112 * X + 304 * X ^ 2 - 594 * X ^ 3 + 775 * X ^ 4 - 442 * X ^ 5 + 216 * X ^ 6 - 36 * X ^ 7 + 9 * X ^ 8) := by
  have v1 : (f 1 : ℚ) = 16 := by exact_mod_cast (hv 1 (by norm_num)).trans (by decide +kernel : tb 1 0 = 16)
  have v2 : (f 2 : ℚ) = 256 := by exact_mod_cast (hv 2 (by norm_num)).trans (by decide +kernel : tb 2 0 = 256)
  have v3 : (f 3 : ℚ) = 2032 := by exact_mod_cast (hv 3 (by norm_num)).trans (by decide +kernel : tb 3 0 = 2032)
  have v4 : (f 4 : ℚ) = 9822 := by exact_mod_cast (hv 4 (by norm_num)).trans (by decide +kernel : tb 4 0 = 9822)
  have v5 : (f 5 : ℚ) = 35509 := by exact_mod_cast (hv 5 (by norm_num)).trans (by decide +kernel : tb 5 0 = 35509)
  have v6 : (f 6 : ℚ) = 105995 := by exact_mod_cast (hv 6 (by norm_num)).trans (by decide +kernel : tb 6 0 = 105995)
  have v7 : (f 7 : ℚ) = 275775 := by exact_mod_cast (hv 7 (by norm_num)).trans (by decide +kernel : tb 7 0 = 275775)
  have v8 : (f 8 : ℚ) = 646407 := by exact_mod_cast (hv 8 (by norm_num)).trans (by decide +kernel : tb 8 0 = 646407)
  have v9 : (f 9 : ℚ) = 1395174 := by exact_mod_cast (hv 9 (by norm_num)).trans (by decide +kernel : tb 9 0 = 1395174)
  have v10 : (f 10 : ℚ) = 2815594 := by exact_mod_cast (hv 10 (by norm_num)).trans (by decide +kernel : tb 10 0 = 2815594)
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 9 = A - C 9 * (A * X ^ 1) + C 36 * (A * X ^ 2) - C 84 * (A * X ^ 3) + C 126 * (A * X ^ 4) - C 126 * (A * X ^ 5) + C 84 * (A * X ^ 6) - C 36 * (A * X ^ 7) + C 9 * (A * X ^ 8) - (A * X ^ 9) := by
    simp only [map_ofNat]; ring
  have e2 : (X * (16 + 112 * X + 304 * X ^ 2 - 594 * X ^ 3 + 775 * X ^ 4 - 442 * X ^ 5 + 216 * X ^ 6 - 36 * X ^ 7 + 9 * X ^ 8) : ℚ⟦X⟧) = X ^ 1 * C 16 + X ^ 2 * C 112 + X ^ 3 * C 304 - X ^ 4 * C 594 + X ^ 5 * C 775 - X ^ 6 * C 442 + X ^ 7 * C 216 - X ^ 8 * C 36 + X ^ 9 * C 9 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℚ) else (f k : ℚ) := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have h := hr (m + 11) (by omega)
    simp only [show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega] at h ⊢
    simp only [show ¬ (m + 11 = 0) by omega, show 1 ≤ m + 11 by omega, show ¬ (m + 10 = 0) by omega, show 2 ≤ m + 11 by omega, show ¬ (m + 9 = 0) by omega, show 3 ≤ m + 11 by omega, show ¬ (m + 8 = 0) by omega, show 4 ≤ m + 11 by omega, show ¬ (m + 7 = 0) by omega, show 5 ≤ m + 11 by omega, show ¬ (m + 6 = 0) by omega, show 6 ≤ m + 11 by omega, show ¬ (m + 5 = 0) by omega, show 7 ≤ m + 11 by omega, show ¬ (m + 4 = 0) by omega, show 8 ≤ m + 11 by omega, show ¬ (m + 3 = 0) by omega, show 9 ≤ m + 11 by omega, show ¬ (m + 2 = 0) by omega, show ¬ (m + 11 = 1) by omega, show ¬ (m + 11 = 2) by omega, show ¬ (m + 11 = 3) by omega, show ¬ (m + 11 = 4) by omega, show ¬ (m + 11 = 5) by omega, show ¬ (m + 11 = 6) by omega, show ¬ (m + 11 = 7) by omega, show ¬ (m + 11 = 8) by omega, show ¬ (m + 11 = 9) by omega, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero]
    have h' : ((f (m + 11) : ℤ) : ℚ) = (((9 * (f (m + 10) : ℤ) - 36 * (f (m + 9) : ℤ) + 84 * (f (m + 8) : ℤ) - 126 * (f (m + 7) : ℤ) + 126 * (f (m + 6) : ℤ) - 84 * (f (m + 5) : ℤ) + 36 * (f (m + 4) : ℤ) - 9 * (f (m + 3) : ℤ) + (f (m + 2) : ℤ) : ℤ)) : ℚ) := congrArg _ h
    push_cast at h'
    linarith

theorem solution_main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (16 + 112 * X + 304 * X ^ 2 - 594 * X ^ 3 + 775 * X ^ 4 - 442 * X ^ 5 + 216 * X ^ 6 - 36 * X ^ 7 + 9 * X ^ 8) ∧
    ∀ n : ℕ, 9 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) :=
  ⟨gf_of a (fun n hn => recurrence n (by omega)) (fun n hn => a_tb n (by omega)), recurrence⟩

end OMA.S_oeis_a223682

theorem OMA.solution : type_of% @OMA.S_oeis_a223682.main :=
  OMA.S_oeis_a223682.solution_main
