import OMAStatements.S_mo_412727
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Ring

namespace OMA.P_mo_412727

open OMA.S_mo_412727

/-! ### Section 1: Basic lemmas on `word`, `revWord`, `canonical`, and `oddAscents` -/

def revWord {n : ℕ} (cs : List (Cycle n)) : List (Fin n) :=
  cs.flatMap (fun c => c.2 ++ [c.1])

lemma word_nil {n : ℕ} : word ([] : List (Cycle n)) = [] := rfl

lemma word_cons {n : ℕ} (c : Cycle n) (rest : List (Cycle n)) :
    word (c :: rest) = c.1 :: (c.2 ++ word rest) := by
  simp [word]

lemma word_append {n : ℕ} (cs₁ cs₂ : List (Cycle n)) :
    word (cs₁ ++ cs₂) = word cs₁ ++ word cs₂ := by
  simp [word]

lemma revWord_nil {n : ℕ} : revWord ([] : List (Cycle n)) = [] := rfl

lemma revWord_cons {n : ℕ} (c : Cycle n) (rest : List (Cycle n)) :
    revWord (c :: rest) = c.2 ++ c.1 :: revWord rest := by
  simp [revWord]

lemma revWord_append {n : ℕ} (cs₁ cs₂ : List (Cycle n)) :
    revWord (cs₁ ++ cs₂) = revWord cs₁ ++ revWord cs₂ := by
  simp [revWord]

lemma word_perm_revWord {n : ℕ} (cs : List (Cycle n)) :
    (word cs).Perm (revWord cs) := by
  induction cs with
  | nil => simp [word_nil, revWord_nil]
  | cons c rest ih =>
    rw [word_cons, revWord_cons]
    have h1 : (c.1 :: c.2).Perm (c.2 ++ [c.1]) :=
      (List.perm_append_singleton c.1 c.2).symm
    have h2 := h1.append ih
    simpa [List.append_assoc] using h2

lemma canonical_nodup {n : ℕ} {cs : List (Cycle n)} (h : canonical cs) :
    (word cs).Nodup :=
  h.1.nodup_iff.mpr (List.nodup_finRange n)

lemma canonical_revWord_nodup {n : ℕ} {cs : List (Cycle n)} (h : canonical cs) :
    (revWord cs).Nodup :=
  (word_perm_revWord cs).nodup_iff.mp (canonical_nodup h)

lemma canonical_mem_word {n : ℕ} {cs : List (Cycle n)} (h : canonical cs) (x : Fin n) :
    x ∈ word cs :=
  h.1.mem_iff.mpr (List.mem_finRange x)

lemma mem_word_of_mem_heads {n : ℕ} {cs : List (Cycle n)} {x : Fin n}
    (hx : x ∈ cs.map Prod.fst) : x ∈ word cs := by
  rw [List.mem_map] at hx
  rcases hx with ⟨c, hc, rfl⟩
  rw [word, List.mem_flatMap]
  exact ⟨c, hc, List.mem_cons_self⟩

lemma canonical_head_lt_rest {n : ℕ} {c : Cycle n} {rest : List (Cycle n)}
    (h2 : ∀ d ∈ c :: rest, ∀ x ∈ d.2, d.1 < x)
    (h3 : (c :: rest).Pairwise (fun a b => a.1 < b.1)) :
    ∀ x ∈ c.2 ++ word rest, c.1 < x := by
  rw [List.pairwise_cons] at h3
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact h2 c List.mem_cons_self x hx
  · rw [word, List.mem_flatMap] at hx
    rcases hx with ⟨d, hd, hxd⟩
    have hcd : c.1 < d.1 := h3.1 d hd
    rw [List.mem_cons] at hxd
    rcases hxd with rfl | hxd
    · exact hcd
    · exact lt_trans hcd (h2 d (List.mem_cons_of_mem c hd) x hxd)

lemma canonical_head_lt_revWord_rest {n : ℕ} {c : Cycle n} {rest : List (Cycle n)}
    (h2 : ∀ d ∈ c :: rest, ∀ x ∈ d.2, d.1 < x)
    (h3 : (c :: rest).Pairwise (fun a b => a.1 < b.1)) :
    ∀ x ∈ revWord rest, c.1 < x := by
  intro x hx
  have hx' : x ∈ word rest := (word_perm_revWord rest).mem_iff.mpr hx
  exact canonical_head_lt_rest h2 h3 x (List.mem_append_right _ hx')

lemma canonical_cons_zero {n : ℕ} {cs : List (Cycle (n + 1))} (h : canonical cs) :
    ∃ p rest, cs = (0, p) :: rest := by
  cases cs with
  | nil =>
    have h0 := canonical_mem_word h 0
    simp [word] at h0
  | cons c rest =>
    have h0 := canonical_mem_word h 0
    rw [word_cons, List.mem_cons] at h0
    rcases h0 with h0 | h0
    · exact ⟨c.2, rest, by cases c; simp_all⟩
    · exfalso
      have hlt := canonical_head_lt_rest h.2.1 h.2.2 0 h0
      exact Fin.not_lt_zero c.1 hlt

lemma list_cycle_zero_eq_nil (cs : List (Cycle 0)) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c _ => exact Fin.elim0 c.1

lemma list_colCycle_zero_eq_nil (cs : List (Cycle 0 × Bool)) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c _ => exact Fin.elim0 c.1.1

lemma nodup_split_unique {α : Type*} {a₁ a₂ b₁ b₂ : List α} {x : α}
    (hnd : (a₁ ++ x :: b₁).Nodup) (heq : a₁ ++ x :: b₁ = a₂ ++ x :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hlen : a₁.length = a₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[a₁.length]?) heq
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
      have hmem : x ∈ a₂ := (Option.some.inj hget) ▸ List.getElem_mem hlt
      rw [heq] at hnd
      exact (List.nodup_append.mp hnd).2.2 x hmem x List.mem_cons_self rfl
    · have hget := congrArg (fun l => l[a₂.length]?) heq.symm
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt] at hget
      have hmem : x ∈ a₁ := (Option.some.inj hget) ▸ List.getElem_mem hgt
      exact (List.nodup_append.mp hnd).2.2 x hmem x List.mem_cons_self rfl
  have hsp := List.append_inj heq hlen
  exact ⟨hsp.1, (List.cons.inj hsp.2).2⟩

lemma list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => by
    have := (hmem b).mpr List.mem_cons_self
    simp at this
  | a :: _, [], _, _, hmem => by
    have := (hmem a).mp List.mem_cons_self
    simp at this
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have ha : a ∈ b :: t₂ := (hmem a).mp List.mem_cons_self
    have hb : b ∈ a :: t₁ := (hmem b).mpr List.mem_cons_self
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ha with rfl | h
      · exact le_rfl
      · exact le_of_lt (hp₂.1 a h)
    have hab : a ≤ b := by
      rcases List.mem_cons.mp hb with rfl | h
      · exact le_rfl
      · exact le_of_lt (hp₁.1 b h)
    have heq : a = b := le_antisymm hab hba
    subst heq
    congr 1
    apply list_eq_of_pairwise_lt_of_mem_iff hp₁.2 hp₂.2
    intro x
    have hx := hmem x
    simp only [List.mem_cons] at hx
    constructor
    · intro hx1
      have hne : x ≠ a := ne_of_gt (hp₁.1 x hx1)
      rcases hx.mp (Or.inr hx1) with rfl | hx2
      · exact (hne rfl).elim
      · exact hx2
    · intro hx2
      have hne : x ≠ a := ne_of_gt (hp₂.1 x hx2)
      rcases hx.mpr (Or.inr hx2) with rfl | hx1
      · exact (hne rfl).elim
      · exact hx1

lemma eq_of_word_eq_of_heads_eq {n : ℕ} :
    ∀ {cs₁ cs₂ : List (Cycle n)},
      word cs₁ = word cs₂ →
      (word cs₁).Nodup →
      cs₁.map Prod.fst = cs₂.map Prod.fst →
      cs₁ = cs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hw, _, _ => by rw [word_nil, word_cons] at hw; exact absurd hw (by simp)
  | _ :: _, [], hw, _, _ => by rw [word_cons, word_nil] at hw; exact absurd hw (by simp)
  | (a₁, l₁) :: r₁, (a₂, l₂) :: r₂, hw, hnd, hhd => by
    rw [word_cons, word_cons, List.cons.injEq] at hw
    simp only [List.map_cons, List.cons.injEq] at hhd
    rcases hw with ⟨rfl, hw'⟩
    rcases hhd with ⟨_, hhd'⟩
    have hnd' : (l₁ ++ word r₁).Nodup := by
      rw [word_cons, List.nodup_cons] at hnd
      exact hnd.2
    have hlen : l₁.length = l₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · cases r₁ with
        | nil =>
          have h1 : r₂ = [] := by
            cases r₂ with
            | nil => rfl
            | cons _ _ => simp at hhd'
          subst h1
          rw [word_nil, List.append_nil, List.append_nil] at hw'
          dsimp only at hw'
          rw [hw'] at hlt
          exact lt_irrefl _ hlt
        | cons c₁ r₁' =>
          have hmem_l2 : c₁.1 ∈ l₂ := by
            have hget := congrArg (fun l => l[l₁.length]?) hw'
            rw [word_cons, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
                List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
            exact (Option.some.inj hget) ▸ List.getElem_mem hlt
          have hmem_wr2 : c₁.1 ∈ word r₂ := by
            apply mem_word_of_mem_heads
            rw [← hhd']
            simp
          rw [hw'] at hnd'
          exact (List.nodup_append.mp hnd').2.2 c₁.1 hmem_l2 c₁.1 hmem_wr2 rfl
      · cases r₂ with
        | nil =>
          have h1 : r₁ = [] := by
            cases r₁ with
            | nil => rfl
            | cons _ _ => simp at hhd'
          subst h1
          rw [word_nil, List.append_nil, List.append_nil] at hw'
          dsimp only at hw'
          rw [hw'] at hgt
          exact lt_irrefl _ hgt
        | cons c₂ r₂' =>
          have hmem_l1 : c₂.1 ∈ l₁ := by
            have hget := congrArg (fun l => l[l₂.length]?) hw'.symm
            rw [word_cons, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
                List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt] at hget
            exact (Option.some.inj hget) ▸ List.getElem_mem hgt
          have hmem_wr1 : c₂.1 ∈ word r₁ := by
            apply mem_word_of_mem_heads
            rw [hhd']
            simp
          exact (List.nodup_append.mp hnd').2.2 c₂.1 hmem_l1 c₂.1 hmem_wr1 rfl
    have hsplit := List.append_inj hw' hlen
    rcases hsplit with ⟨rfl, hwr⟩
    have hnd_r1 : (word r₁).Nodup := (List.nodup_append.mp hnd').2.1
    have hr := eq_of_word_eq_of_heads_eq hwr hnd_r1 hhd'
    rw [hr]

lemma oddAscents_map_strictMono {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) :
    ∀ (r : ℕ) (l : List (Fin m)), oddAscents r (l.map f) = oddAscents r l
  | _, [] => rfl
  | r, x :: xs => by
    simp only [List.map_cons, oddAscents, List.all_map]
    have hall : (xs.all ((fun y => decide (f x < y)) ∘ f)) = (xs.all fun y => decide (x < y)) := by
      congr 1
      funext y
      simp [hf.lt_iff_lt]
    rw [hall]
    split_ifs
    · rw [oddAscents_map_strictMono hf 0 xs]
    · rw [oddAscents_map_strictMono hf (r + 1) xs]

lemma oddAscents_cons_lt {n : ℕ} (r : ℕ) (x : Fin n) (xs : List (Fin n))
    (h : ∀ y ∈ xs, x < y) :
    oddAscents r (x :: xs) = (r + 1) % 2 + oddAscents 0 xs := by
  simp only [oddAscents]
  have hall : xs.all (fun y => decide (x < y)) = true := by
    rw [List.all_eq_true]
    intro y hy
    simp [h y hy]
  rw [hall]
  simp

lemma oddAscents_append_gt {n : ℕ} (mn : Fin n) (xs : List (Fin n)) :
    ∀ (r : ℕ) (p : List (Fin n)), (∀ x ∈ p, mn < x) →
      oddAscents r (p ++ mn :: xs) = oddAscents (r + p.length) (mn :: xs)
  | r, [], _ => by simp
  | r, x :: p, hp => by
    rw [List.cons_append]
    conv_lhs => rw [oddAscents]
    have hfalse : (p ++ mn :: xs).all (fun y => decide (x < y)) = false := by
      rw [List.all_eq_false]
      refine ⟨mn, by simp, ?_⟩
      have hlt : mn < x := hp x List.mem_cons_self
      simp [not_lt.mpr (le_of_lt hlt)]
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [oddAscents_append_gt mn xs (r + 1) p (fun z hz => hp z (List.mem_cons_of_mem x hz))]
    congr 1
    simp only [List.length_cons]
    omega

lemma oddAscents_revWord {n : ℕ} :
    ∀ (bs : List (Cycle n)),
      (∀ c ∈ bs, ∀ x ∈ c.2, c.1 < x) →
      bs.Pairwise (fun c d => c.1 < d.1) →
      oddAscents 0 (revWord bs) = (bs.map (fun c => (c.2.length + 1) % 2)).sum
  | [], _, _ => by simp [revWord, oddAscents]
  | (mn, pref) :: rest, h2, h3 => by
    rw [revWord_cons]
    rw [oddAscents_append_gt mn (revWord rest) 0 pref (fun x hx => h2 (mn, pref) List.mem_cons_self x hx)]
    rw [oddAscents_cons_lt (0 + pref.length) mn (revWord rest) (canonical_head_lt_revWord_rest h2 h3)]
    rw [oddAscents_revWord rest (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) (List.pairwise_cons.mp h3).2]
    simp

/-! ### Section 2: Order-preserving embedding / pullback utilities -/

def mapCycle {k m : ℕ} (f : Fin k → Fin m) (c : Cycle k) : Cycle m :=
  (f c.1, c.2.map f)

def mapCycles {k m : ℕ} (f : Fin k → Fin m) (cs : List (Cycle k)) : List (Cycle m) :=
  cs.map (mapCycle f)

def mapColCycles {k m : ℕ} (f : Fin k → Fin m) (cs : List (Cycle k × Bool)) :
    List (Cycle m × Bool) :=
  cs.map (fun c => (mapCycle f c.1, c.2))

noncomputable def unmapList {k m : ℕ} (e : Fin k ↪o Fin m) (l : List (Fin m)) : List (Fin k) :=
  if h : 0 < k then
    let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    l.map (Function.invFun e)
  else []

noncomputable def unmapCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle m)) :
    List (Cycle k) :=
  if h : 0 < k then
    let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    mapCycles (Function.invFun e) cs
  else []

noncomputable def unmapColCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle m × Bool)) :
    List (Cycle k × Bool) :=
  if h : 0 < k then
    let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    mapColCycles (Function.invFun e) cs
  else []

lemma word_mapCycles {k m : ℕ} (f : Fin k → Fin m) (cs : List (Cycle k)) :
    word (mapCycles f cs) = (word cs).map f := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [mapCycles, List.map_cons, word_cons, word_cons, List.map_cons, List.map_append]
    exact congrArg (fun l => f c.1 :: (c.2.map f ++ l)) ih

lemma map_fst_mapColCycles {k m : ℕ} (f : Fin k → Fin m) (cs : List (Cycle k × Bool)) :
    (mapColCycles f cs).map Prod.fst = mapCycles f (cs.map Prod.fst) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [mapColCycles, mapCycles, List.map_cons, List.cons.injEq, true_and]
    exact ih

lemma map_fst_unmapColCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle m × Bool)) :
    (unmapColCycles e cs).map Prod.fst = unmapCycles e (cs.map Prod.fst) := by
  unfold unmapColCycles unmapCycles
  split_ifs
  · exact map_fst_mapColCycles _ cs
  · rfl

lemma unmapList_map {k m : ℕ} (e : Fin k ↪o Fin m) (l : List (Fin k)) :
    unmapList e (l.map e) = l := by
  unfold unmapList
  split_ifs with h
  · let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    rw [List.map_map]
    have hcomp : Function.invFun e ∘ e = id := funext (Function.leftInverse_invFun e.injective)
    rw [hcomp, List.map_id]
  · cases l with
    | nil => rfl
    | cons x _ => exact False.elim (h (Nat.zero_lt_of_lt x.isLt))

lemma map_invFun_eq {k m : ℕ} (e : Fin k ↪o Fin m) [Nonempty (Fin k)]
    (l : List (Fin m)) (hl : ∀ x ∈ l, x ∈ Set.range e) :
    (l.map (Function.invFun e)).map e = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Function.invFun_eq (hl x List.mem_cons_self),
      ih (fun z hz => hl z (List.mem_cons_of_mem x hz))]

lemma map_unmapList {k m : ℕ} (e : Fin k ↪o Fin m) (l : List (Fin m))
    (hl : ∀ x ∈ l, x ∈ Set.range e) :
    (unmapList e l).map e = l := by
  unfold unmapList
  split_ifs with h
  · let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    exact map_invFun_eq e l hl
  · cases l with
    | nil => rfl
    | cons x _ =>
      rcases hl x List.mem_cons_self with ⟨y, _⟩
      exact False.elim (h (Nat.zero_lt_of_lt y.isLt))

lemma unmapCycles_mapCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle k)) :
    unmapCycles e (mapCycles e cs) = cs := by
  unfold unmapCycles
  split_ifs with h
  · let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    have hinv : ∀ x : Fin k, Function.invFun e (e x) = x :=
      Function.leftInverse_invFun e.injective
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [mapCycles, List.map_cons, mapCycle] at ih ⊢
      refine congrArg₂ List.cons ?_ ih
      rcases c with ⟨a, l⟩
      simp only [Prod.mk.injEq, hinv, true_and, List.map_map]
      have : Function.invFun e ∘ e = id := funext hinv
      rw [this, List.map_id]
  · cases k with
    | zero => exact (list_cycle_zero_eq_nil cs).symm
    | succ _ => exact False.elim (h (Nat.succ_pos _))

lemma mapCycles_unmapCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle m))
    (hcs : ∀ x ∈ word cs, x ∈ Set.range e) :
    mapCycles e (unmapCycles e cs) = cs := by
  unfold unmapCycles
  split_ifs with h
  · let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [mapCycles, List.map_cons, mapCycle]
      have hc1 : c.1 ∈ Set.range e := hcs c.1 (by rw [word_cons]; exact List.mem_cons_self)
      have hc2 : ∀ x ∈ c.2, x ∈ Set.range e := fun x hx =>
        hcs x (by rw [word_cons]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have hrest : ∀ x ∈ word rest, x ∈ Set.range e := fun x hx =>
        hcs x (by rw [word_cons]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      refine congrArg₂ List.cons ?_ (ih hrest)
      rcases c with ⟨a, l⟩
      simp only [Prod.mk.injEq, Function.invFun_eq hc1, true_and]
      exact map_invFun_eq e l hc2
  · cases cs with
    | nil => rfl
    | cons c _ =>
      rcases hcs c.1 (by rw [word_cons]; exact List.mem_cons_self) with ⟨y, _⟩
      exact False.elim (h (Nat.zero_lt_of_lt y.isLt))

lemma unmapColCycles_mapColCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle k × Bool)) :
    unmapColCycles e (mapColCycles e cs) = cs := by
  unfold unmapColCycles
  split_ifs with h
  · let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    have hinv : ∀ x : Fin k, Function.invFun e (e x) = x :=
      Function.leftInverse_invFun e.injective
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [mapColCycles, List.map_cons, mapCycle] at ih ⊢
      refine congrArg₂ List.cons ?_ ih
      rcases c with ⟨⟨a, l⟩, b⟩
      simp only [Prod.mk.injEq, hinv, true_and, and_true, List.map_map]
      have : Function.invFun e ∘ e = id := funext hinv
      rw [this, List.map_id]
  · cases k with
    | zero => exact (list_colCycle_zero_eq_nil cs).symm
    | succ _ => exact False.elim (h (Nat.succ_pos _))

lemma mapColCycles_unmapColCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle m × Bool))
    (hcs : ∀ x ∈ word (cs.map Prod.fst), x ∈ Set.range e) :
    mapColCycles e (unmapColCycles e cs) = cs := by
  unfold unmapColCycles
  split_ifs with h
  · let _ : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [mapColCycles, List.map_cons, mapCycle]
      have hc1 : c.1.1 ∈ Set.range e :=
        hcs c.1.1 (by rw [List.map_cons, word_cons]; exact List.mem_cons_self)
      have hc2 : ∀ x ∈ c.1.2, x ∈ Set.range e := fun x hx =>
        hcs x (by rw [List.map_cons, word_cons]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have hrest : ∀ x ∈ word (rest.map Prod.fst), x ∈ Set.range e := fun x hx =>
        hcs x (by rw [List.map_cons, word_cons]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      refine congrArg₂ List.cons ?_ (ih hrest)
      rcases c with ⟨⟨a, l⟩, b⟩
      simp only [Prod.mk.injEq, Function.invFun_eq hc1, true_and, and_true]
      exact map_invFun_eq e l hc2
  · cases cs with
    | nil => rfl
    | cons c _ =>
      rcases hcs c.1.1 (by rw [List.map_cons, word_cons]; exact List.mem_cons_self) with ⟨y, _⟩
      exact False.elim (h (Nat.zero_lt_of_lt y.isLt))

lemma canonical_iff_mapCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle k)) :
    canonical cs ↔
      (word (mapCycles e cs)).Perm ((List.finRange k).map e) ∧
      (∀ c ∈ mapCycles e cs, ∀ x ∈ c.2, c.1 < x) ∧
      (mapCycles e cs).Pairwise (fun c d => c.1 < d.1) := by
  rw [canonical, word_mapCycles]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h; exact h.map e
    · intro h
      rw [← unmapList_map e (word cs), ← unmapList_map e (List.finRange k)]
      unfold unmapList
      split_ifs
      · exact h.map _
      · exact List.Perm.refl _
  · constructor
    · intro h c hc x hx
      rw [mapCycles, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩
      simp only [mapCycle, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact e.lt_iff_lt.mpr (h c₀ hc₀ y hy)
    · intro h c hc x hx
      have hlt := h (mapCycle e c) (List.mem_map_of_mem hc) (e x) (List.mem_map_of_mem hx)
      exact e.lt_iff_lt.mp hlt
  · rw [mapCycles, List.pairwise_map]
    constructor
    · intro h
      exact h.imp (fun {c d} hcd => e.lt_iff_lt.mpr hcd)
    · intro h
      exact h.imp (fun {c d} hcd => e.lt_iff_lt.mp hcd)

lemma canonical_unmapCycles {k m : ℕ} (e : Fin k ↪o Fin m) (cs : List (Cycle m))
    (h1 : (word cs).Perm ((List.finRange k).map e))
    (h2 : ∀ c ∈ cs, ∀ x ∈ c.2, c.1 < x)
    (h3 : cs.Pairwise (fun c d => c.1 < d.1)) :
    canonical (unmapCycles e cs) ∧ mapCycles e (unmapCycles e cs) = cs := by
  have hmem : ∀ x ∈ word cs, x ∈ Set.range e := by
    intro x hx
    have hx' := h1.mem_iff.mp hx
    rw [List.mem_map] at hx'
    rcases hx' with ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  have hmap : mapCycles e (unmapCycles e cs) = cs := mapCycles_unmapCycles e cs hmem
  refine ⟨?_, hmap⟩
  rw [canonical_iff_mapCycles e, hmap]
  exact ⟨h1, h2, h3⟩

lemma finRange_perm_succAbove {n : ℕ} (a : Fin (n + 1)) :
    (List.finRange (n + 1)).Perm (a :: (List.finRange n).map a.succAbove) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).mpr ?_
  · rw [List.nodup_cons]
    refine ⟨?_, (List.nodup_finRange n).map (Fin.succAbove_right_injective)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨j, _, hj⟩
    exact Fin.succAbove_ne a j hj
  · intro x
    simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_and, true_iff]
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (Fin.exists_succAbove_eq hxa)

def emb1 {m : ℕ} (a : Fin (m + 1)) : Fin m ↪o Fin (m + 2) :=
  (Fin.succAboveOrderEmb a).trans (Fin.succOrderEmb (m + 1))

lemma emb1_eq {m : ℕ} (a : Fin (m + 1)) :
    (emb1 a : Fin m → Fin (m + 2)) = Fin.succ ∘ a.succAbove := by
  funext x; rfl

lemma finRange_perm_emb1 {m : ℕ} (a : Fin (m + 1)) :
    (List.finRange (m + 2)).Perm (0 :: a.succ :: (List.finRange m).map (emb1 a)) := by
  rw [List.finRange_succ, emb1_eq]
  refine List.Perm.cons 0 ?_
  have h := (finRange_perm_succAbove a).map Fin.succ
  simpa [List.map_map] using h

def pairEmb {m : ℕ} (a : Fin (m + 2)) (b : Fin (m + 1)) : Fin (m + 3) × Fin (m + 3) :=
  (a.succ, (a.succAbove b).succ)

def emb2 {m : ℕ} (a : Fin (m + 2)) (b : Fin (m + 1)) : Fin (m + 1) ↪o Fin (m + 3) :=
  (Fin.succAboveOrderEmb b.succ).trans (Fin.succAboveOrderEmb a.succ)

lemma emb2_eq {m : ℕ} (a : Fin (m + 2)) (b : Fin (m + 1)) :
    (emb2 a b : Fin (m + 1) → Fin (m + 3)) = a.succ.succAbove ∘ b.succ.succAbove := by
  funext x; rfl

lemma emb2_zero {m : ℕ} (a : Fin (m + 2)) (b : Fin (m + 1)) :
    emb2 a b 0 = 0 := by
  simp [emb2]

lemma finRange_perm_emb2 {m : ℕ} (a : Fin (m + 2)) (b : Fin (m + 1)) :
    (List.finRange (m + 3)).Perm
      ((pairEmb a b).1 :: (pairEmb a b).2 :: (List.finRange (m + 1)).map (emb2 a b)) := by
  rw [emb2_eq]
  have h1 := finRange_perm_succAbove a.succ
  have h2 := (finRange_perm_succAbove b.succ).map a.succ.succAbove
  have h3 : ((List.finRange (m + 2)).map a.succ.succAbove).Perm
      ((a.succAbove b).succ :: (List.finRange (m + 1)).map (a.succ.succAbove ∘ b.succ.succAbove)) := by
    simpa [List.map_map, Fin.succ_succAbove_succ] using h2
  exact h1.trans (List.Perm.cons a.succ h3)

/-! ### Section 3: `ColouredBlocks` and the bijection `Permutations (m + 1) ≃ ColouredBlocks m` -/

abbrev ColouredBlocks (m : ℕ) :=
  {cs : List (Cycle m × Bool) // canonical (cs.map Prod.fst)}

def cbWeight {m : ℕ} (cs : List (Cycle m × Bool)) : ℕ :=
  1 + (cs.map (fun c => (c.1.2.length + 1) % 2)).sum

lemma cbWeight_mapColCycles {k m : ℕ} (f : Fin k → Fin m) (cs : List (Cycle k × Bool)) :
    cbWeight (mapColCycles f cs) = cbWeight cs := by
  simp [cbWeight, mapColCycles, mapCycle, Function.comp_def]

def buildCycles {m : ℕ} (cur : Cycle (m + 1)) : List (Cycle m × Bool) → List (Cycle (m + 1))
  | [] => [cur]
  | ((mn, pref), false) :: rest =>
      buildCycles (cur.1, cur.2 ++ pref.map Fin.succ ++ [mn.succ]) rest
  | ((mn, pref), true) :: rest =>
      (cur.1, cur.2 ++ pref.map Fin.succ) :: buildCycles (mn.succ, []) rest

lemma word_buildCycles {m : ℕ} :
    ∀ (cur : Cycle (m + 1)) (bs : List (Cycle m × Bool)),
      word (buildCycles cur bs) = cur.1 :: (cur.2 ++ (revWord (bs.map Prod.fst)).map Fin.succ)
  | cur, [] => by simp [buildCycles, word, revWord]
  | cur, ((mn, pref), false) :: rest => by
    rw [buildCycles, word_buildCycles, List.map_cons, revWord_cons,
      List.map_append, List.map_cons]
    simp [List.append_assoc]
  | cur, ((mn, pref), true) :: rest => by
    rw [buildCycles, word_cons, word_buildCycles, List.map_cons, revWord_cons,
      List.map_append, List.map_cons]
    simp [List.append_assoc]

lemma heads_buildCycles {m : ℕ} :
    ∀ (cur : Cycle (m + 1)) (bs : List (Cycle m × Bool)),
      (buildCycles cur bs).map Prod.fst =
        cur.1 :: (bs.filter Prod.snd).map (fun b => b.1.1.succ)
  | cur, [] => by simp [buildCycles]
  | cur, ((mn, pref), false) :: rest => by
    simp [buildCycles, heads_buildCycles]
  | cur, ((mn, pref), true) :: rest => by
    simp [buildCycles, heads_buildCycles]

lemma head_le_of_mem_buildCycles {m : ℕ} (cur : Cycle (m + 1)) (bs : List (Cycle m × Bool))
    (hlt : ∀ b ∈ bs, cur.1 < b.1.1.succ) :
    ∀ d ∈ buildCycles cur bs, cur.1 ≤ d.1 := by
  intro d hd
  have hmem : d.1 ∈ (buildCycles cur bs).map Prod.fst := List.mem_map_of_mem hd
  rw [heads_buildCycles] at hmem
  rcases List.mem_cons.mp hmem with h | h
  · rw [h]
  · rw [List.mem_map] at h
    rcases h with ⟨b, hb, hbd⟩
    rw [List.mem_filter] at hb
    rw [← hbd]
    exact le_of_lt (hlt b hb.1)

lemma buildCycles_order {m : ℕ} :
    ∀ (cur : Cycle (m + 1)) (bs : List (Cycle m × Bool)),
      (∀ x ∈ cur.2, cur.1 < x) →
      (∀ b ∈ bs, cur.1 < b.1.1.succ) →
      (∀ b ∈ bs, ∀ x ∈ b.1.2, b.1.1 < x) →
      (bs.map Prod.fst).Pairwise (fun c d => c.1 < d.1) →
      (∀ c ∈ buildCycles cur bs, ∀ x ∈ c.2, c.1 < x) ∧
        (buildCycles cur bs).Pairwise (fun c d => c.1 < d.1)
  | cur, [], hcur, _, _, _ => by
    simp only [buildCycles, List.mem_singleton, forall_eq, List.pairwise_singleton, and_true]
    exact hcur
  | cur, ((mn, pref), false) :: rest, hcur, hlt, h2, h3 => by
    simp only [buildCycles]
    apply buildCycles_order
    · intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with (hx | ⟨y, hy, rfl⟩) | rfl
      · exact hcur x hx
      · exact lt_trans (hlt _ List.mem_cons_self)
          (Fin.succ_lt_succ_iff.mpr (h2 _ List.mem_cons_self y hy))
      · exact hlt _ List.mem_cons_self
    · intro b hb
      exact hlt b (List.mem_cons_of_mem _ hb)
    · intro b hb
      exact h2 b (List.mem_cons_of_mem _ hb)
    · exact (List.pairwise_cons.mp h3).2
  | cur, ((mn, pref), true) :: rest, hcur, hlt, h2, h3 => by
    simp only [buildCycles]
    have h3' := List.pairwise_cons.mp h3
    have hmn : cur.1 < mn.succ := hlt _ List.mem_cons_self
    have hrest_lt : ∀ b ∈ rest, mn.succ < b.1.1.succ := by
      intro b hb
      exact Fin.succ_lt_succ_iff.mpr (h3'.1 b.1 (List.mem_map_of_mem hb))
    have ih := buildCycles_order (mn.succ, []) rest (by simp) hrest_lt
      (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) h3'.2
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · intro x hx
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨y, hy, rfl⟩
        · exact hcur x hx
        · exact lt_trans hmn (Fin.succ_lt_succ_iff.mpr (h2 _ List.mem_cons_self y hy))
      · exact ih.1 c hc
    · rw [List.pairwise_cons]
      refine ⟨?_, ih.2⟩
      intro d hd
      exact lt_of_lt_of_le hmn (head_le_of_mem_buildCycles (mn.succ, []) rest hrest_lt d hd)

lemma canonical_buildCycles {m : ℕ} {bs : List (Cycle m × Bool)}
    (hbs : canonical (bs.map Prod.fst)) :
    canonical (buildCycles (0, []) bs) := by
  have hord := buildCycles_order (0, []) bs (by simp)
    (fun b _ => Fin.succ_pos b.1.1)
    (fun b hb => hbs.2.1 b.1 (List.mem_map_of_mem hb))
    hbs.2.2
  refine ⟨?_, hord.1, hord.2⟩
  rw [word_buildCycles, List.nil_append, List.finRange_succ]
  exact List.Perm.cons 0 (((word_perm_revWord (bs.map Prod.fst)).symm.trans hbs.1).map Fin.succ)

def splitAtMin {m : ℕ} : (u : List (Fin m)) → u ≠ [] → List (Fin m) × Fin m × List (Fin m)
  | [x], _ => ([], x, [])
  | x :: y :: rest, _ =>
      let res := splitAtMin (y :: rest) (by simp)
      if x < res.2.1 then ([], x, y :: rest)
      else (x :: res.1, res.2.1, res.2.2)

lemma splitAtMin_eq {m : ℕ} :
    ∀ (u : List (Fin m)) (h : u ≠ []),
      (splitAtMin u h).1 ++ (splitAtMin u h).2.1 :: (splitAtMin u h).2.2 = u
  | [x], _ => rfl
  | x :: y :: rest, _ => by
    simp only [splitAtMin]
    split_ifs
    · rfl
    · simp [splitAtMin_eq (y :: rest) (by simp)]

lemma splitAtMin_le {m : ℕ} :
    ∀ (u : List (Fin m)) (h : u ≠ []),
      ∀ z ∈ u, (splitAtMin u h).2.1 ≤ z
  | [x], _, z, hz => by
    simp only [List.mem_singleton] at hz
    subst hz
    exact le_rfl
  | x :: y :: rest, _, z, hz => by
    simp only [splitAtMin]
    have ih := splitAtMin_le (y :: rest) (by simp)
    split_ifs with hlt
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · exact le_trans (le_of_lt hlt) (ih z hz')
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact not_lt.mp hlt
      · exact ih z hz'

lemma splitAtMin_unique {m : ℕ} {u p r : List (Fin m)} {mn : Fin m}
    (hnd : u.Nodup) (heq : p ++ mn :: r = u) (hmin : ∀ z ∈ u, mn ≤ z) :
    splitAtMin u (by rw [← heq]; simp) = (p, mn, r) := by
  have hu : u ≠ [] := by rw [← heq]; simp
  set res := splitAtMin u hu
  have hreq : res.1 ++ res.2.1 :: res.2.2 = u := splitAtMin_eq u hu
  have hrmin : ∀ z ∈ u, res.2.1 ≤ z := splitAtMin_le u hu
  have hmn_eq : res.2.1 = mn := by
    apply le_antisymm
    · exact hrmin mn (by rw [← heq]; simp)
    · exact hmin res.2.1 (by rw [← hreq]; simp)
  have hconcat : res.1 ++ mn :: res.2.2 = p ++ mn :: r := by
    rw [← hmn_eq, hreq, ← heq, hmn_eq]
  have hnd' : (res.1 ++ mn :: res.2.2).Nodup := by
    rw [← hmn_eq, hreq]; exact hnd
  have hsp := nodup_split_unique hnd' hconcat
  rcases res with ⟨p', mn', r'⟩
  simp only at hmn_eq hsp
  simp [hsp.1, hmn_eq, hsp.2]

def toBlocks {m : ℕ} (u : List (Fin m)) : List (Cycle m) :=
  if h : u = [] then []
  else
    let res := splitAtMin u h
    (res.2.1, res.1) :: toBlocks res.2.2
termination_by u.length
decreasing_by
  have heq := splitAtMin_eq u h
  have := congrArg List.length heq
  simp at this
  omega

lemma revWord_toBlocks {m : ℕ} (u : List (Fin m)) :
    revWord (toBlocks u) = u := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    unfold toBlocks
    split_ifs with h
    · subst h; rfl
    · have heq := splitAtMin_eq u h
      have hlt : (splitAtMin u h).2.2.length < k := by
        have := congrArg List.length heq
        simp at this
        omega
      rw [revWord_cons, ih _ hlt _ rfl]
      exact heq

lemma toBlocks_order {m : ℕ} (u : List (Fin m)) (hnd : u.Nodup) :
    (∀ c ∈ toBlocks u, ∀ x ∈ c.2, c.1 < x) ∧
      (toBlocks u).Pairwise (fun c d => c.1 < d.1) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    unfold toBlocks
    split_ifs with h
    · simp
    · set res := splitAtMin u h
      have heq : res.1 ++ res.2.1 :: res.2.2 = u := splitAtMin_eq u h
      have hmin : ∀ z ∈ u, res.2.1 ≤ z := splitAtMin_le u h
      have hnd' : (res.1 ++ res.2.1 :: res.2.2).Nodup := heq.symm ▸ hnd
      have hnd_r : res.2.2.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2
      have hlt : res.2.2.length < k := by
        have := congrArg List.length heq
        simp at this
        omega
      have ihr := ih _ hlt _ hnd_r rfl
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro x hx
          have hle : res.2.1 ≤ x := hmin x (by rw [← heq]; exact List.mem_append_left _ hx)
          have hne : res.2.1 ≠ x := fun hEq =>
            (List.nodup_append.mp hnd').2.2 x hx res.2.1 List.mem_cons_self hEq.symm
          exact lt_of_le_of_ne hle hne
        · exact ihr.1 c hc
      · rw [List.pairwise_cons]
        refine ⟨?_, ihr.2⟩
        intro d hd
        have hd_mem : d.1 ∈ res.2.2 := by
          rw [← revWord_toBlocks res.2.2]
          rw [revWord, List.mem_flatMap]
          exact ⟨d, hd, by simp⟩
        have hle : res.2.1 ≤ d.1 := hmin d.1 (by rw [← heq]; simp [hd_mem])
        have hne : res.2.1 ≠ d.1 := fun hEq =>
          (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (hEq ▸ hd_mem)
        exact lt_of_le_of_ne hle hne

lemma toBlocks_revWord {m : ℕ} :
    ∀ (cs : List (Cycle m)),
      (revWord cs).Nodup →
      (∀ c ∈ cs, ∀ x ∈ c.2, c.1 < x) →
      cs.Pairwise (fun c d => c.1 < d.1) →
      toBlocks (revWord cs) = cs
  | [], _, _, _ => by
    unfold toBlocks
    simp [revWord]
  | (mn, pref) :: rest, hnd, h2, h3 => by
    have hu : revWord ((mn, pref) :: rest) = pref ++ mn :: revWord rest := revWord_cons _ _
    have hmin : ∀ z ∈ revWord ((mn, pref) :: rest), mn ≤ z := by
      intro z hz
      rw [hu, List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact le_of_lt (h2 (mn, pref) List.mem_cons_self z hz)
      · exact le_rfl
      · exact le_of_lt (canonical_head_lt_revWord_rest h2 h3 z hz)
    have hne : revWord ((mn, pref) :: rest) ≠ [] := by rw [hu]; simp
    have hsp := splitAtMin_unique hnd hu.symm hmin
    conv_lhs => unfold toBlocks
    simp only [hne, ↓reduceDIte, hsp]
    congr 1
    rw [hu] at hnd
    have hnd_r : (revWord rest).Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    exact toBlocks_revWord rest hnd_r
      (fun c hc => h2 c (List.mem_cons_of_mem _ hc))
      (List.pairwise_cons.mp h3).2

noncomputable def tailWord {m : ℕ} (cs : List (Cycle (m + 1))) : List (Fin m) :=
  unmapList (Fin.succOrderEmb m) (word cs).tail

lemma word_eq_zero_cons_tailWord {m : ℕ} {cs : List (Cycle (m + 1))} (h : canonical cs) :
    word cs = 0 :: (tailWord cs).map Fin.succ ∧ (tailWord cs).Perm (List.finRange m) := by
  obtain ⟨p, rest, rfl⟩ := canonical_cons_zero h
  have hw : word ((0, p) :: rest) = 0 :: (p ++ word rest) := word_cons _ _
  have hperm_tail : (p ++ word rest).Perm ((List.finRange m).map Fin.succ) := by
    have h1 := h.1
    rw [hw, List.finRange_succ] at h1
    exact (List.perm_cons 0).mp h1
  have hrange : ∀ x ∈ p ++ word rest, x ∈ Set.range (Fin.succOrderEmb m) := by
    intro x hx
    have hx' := hperm_tail.mem_iff.mp hx
    rw [List.mem_map] at hx'
    rcases hx' with ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  have hmap : (tailWord ((0, p) :: rest)).map Fin.succ = p ++ word rest := by
    simpa [tailWord, hw] using map_unmapList (Fin.succOrderEmb m) (p ++ word rest) hrange
  refine ⟨by rw [hw, hmap], ?_⟩
  have hperm_map : ((tailWord ((0, p) :: rest)).map (Fin.succOrderEmb m)).Perm
      ((List.finRange m).map (Fin.succOrderEmb m)) := by
    simpa [hmap] using hperm_tail
  rw [← unmapList_map (Fin.succOrderEmb m) (tailWord ((0, p) :: rest)),
      ← unmapList_map (Fin.succOrderEmb m) (List.finRange m)]
  unfold unmapList
  split_ifs
  · exact hperm_map.map _
  · exact List.Perm.refl _

lemma canonical_toBlocks_tailWord {m : ℕ} {cs : List (Cycle (m + 1))} (h : canonical cs) :
    canonical (toBlocks (tailWord cs)) := by
  have ht := (word_eq_zero_cons_tailWord h).2
  have hnd : (tailWord cs).Nodup := ht.nodup_iff.mpr (List.nodup_finRange m)
  have hord := toBlocks_order (tailWord cs) hnd
  refine ⟨?_, hord.1, hord.2⟩
  exact (word_perm_revWord _).trans (by rw [revWord_toBlocks]; exact ht)

lemma canonical_tail_head_mem_toBlocks {m : ℕ} {cs : List (Cycle (m + 1))} (h : canonical cs)
    {d : Cycle (m + 1)} (hd : d ∈ cs) (hd0 : d.1 ≠ 0) :
    ∃ b ∈ toBlocks (tailWord cs), b.1.succ = d.1 := by
  have htw := word_eq_zero_cons_tailWord h
  have hcan_b : canonical (toBlocks (tailWord cs)) := canonical_toBlocks_tailWord h
  have hd_mem : d.1 ∈ word cs := mem_word_of_mem_heads (List.mem_map_of_mem hd)
  rw [htw.1, List.mem_cons] at hd_mem
  rcases hd_mem with h0 | hd_tail
  · exact (hd0 h0).elim
  · rw [List.mem_map] at hd_tail
    rcases hd_tail with ⟨y, hy, hyd⟩
    rw [← revWord_toBlocks (tailWord cs), revWord, List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hyb⟩
    rw [List.mem_append, List.mem_singleton] at hyb
    rcases hyb with hyb | rfl
    · exfalso
      obtain ⟨bs₁, bs₂, hbs⟩ := List.append_of_mem hb
      obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hyb
      have hrev : revWord (toBlocks (tailWord cs)) =
          (revWord bs₁ ++ p₁) ++ y :: (p₂ ++ b.1 :: revWord bs₂) := by
        rw [hbs, revWord_append, revWord_cons, hp]
        simp [List.append_assoc]
      have hw1 : word cs =
          (0 :: (revWord bs₁ ++ p₁).map Fin.succ) ++
            d.1 :: (p₂ ++ b.1 :: revWord bs₂).map Fin.succ := by
        rw [htw.1, ← revWord_toBlocks (tailWord cs), hrev]
        simp [hyd]
      obtain ⟨cs₁, cs₂, hcs⟩ := List.append_of_mem hd
      have hw2 : word cs = word cs₁ ++ d.1 :: (d.2 ++ word cs₂) := by
        rw [hcs, word_append, word_cons]
      have hnd : ((0 :: (revWord bs₁ ++ p₁).map Fin.succ) ++
          d.1 :: (p₂ ++ b.1 :: revWord bs₂).map Fin.succ).Nodup := by
        rw [← hw1]; exact canonical_nodup h
      have hsp := nodup_split_unique hnd (hw1.symm.trans hw2)
      have hb_in_right : b.1.succ ∈ d.2 ++ word cs₂ := by
        rw [← hsp.2]
        simp
      have hsub_ord : ∀ c ∈ d :: cs₂, ∀ x ∈ c.2, c.1 < x := by
        intro c hc
        exact h.2.1 c (by rw [hcs]; exact List.mem_append_right _ hc)
      have hsub_pw : (d :: cs₂).Pairwise (fun a b => a.1 < b.1) := by
        have hpw := h.2.2
        rw [hcs, List.pairwise_append] at hpw
        exact hpw.2.1
      have hd_lt_b : d.1 < b.1.succ := canonical_head_lt_rest hsub_ord hsub_pw b.1.succ hb_in_right
      have hb_lt_y : b.1 < y := hcan_b.2.1 b hb y hyb
      have hb_lt_d : b.1.succ < d.1 := by
        rw [← hyd]
        exact Fin.succ_lt_succ_iff.mpr hb_lt_y
      exact lt_asymm hd_lt_b hb_lt_d
    · exact ⟨b, hb, hyd⟩

noncomputable def splitBlocks {m : ℕ} (p : Permutations (m + 1)) : ColouredBlocks m :=
  ⟨(toBlocks (tailWord p.val)).map (fun b => (b, decide (b.1.succ ∈ p.val.map Prod.fst))),
    by
      have hmap : ((toBlocks (tailWord p.val)).map
          (fun b => (b, decide (b.1.succ ∈ p.val.map Prod.fst)))).map Prod.fst =
          toBlocks (tailWord p.val) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact canonical_toBlocks_tailWord p.2⟩

def joinBlocks {m : ℕ} (q : ColouredBlocks m) : Permutations (m + 1) :=
  ⟨buildCycles (0, []) q.val, canonical_buildCycles q.2⟩

lemma splitBlocks_joinBlocks {m : ℕ} (q : ColouredBlocks m) :
    splitBlocks (joinBlocks q) = q := by
  apply Subtype.ext
  change (toBlocks (tailWord (buildCycles (0, []) q.val))).map
      (fun b => (b, decide (b.1.succ ∈ (buildCycles (0, []) q.val).map Prod.fst))) = q.val
  have htw : tailWord (buildCycles (0, []) q.val) = revWord (q.val.map Prod.fst) := by
    rw [tailWord, word_buildCycles, List.nil_append, List.tail_cons]
    exact unmapList_map (Fin.succOrderEmb m) (revWord (q.val.map Prod.fst))
  have htb : toBlocks (tailWord (buildCycles (0, []) q.val)) = q.val.map Prod.fst := by
    rw [htw]
    exact toBlocks_revWord (q.val.map Prod.fst) (canonical_revWord_nodup q.2) q.2.2.1 q.2.2.2
  rw [htb, List.map_map]
  have hnd_heads : (q.val.map (fun b => b.1.1)).Nodup := by
    have hpw : (q.val.map Prod.fst).Pairwise (fun c d => c.1 < d.1) := q.2.2.2
    rw [List.pairwise_map] at hpw
    have hpw' : (q.val.map (fun b => b.1.1)).Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      exact hpw.imp (fun h => ne_of_lt h)
    exact hpw'
  conv_rhs => rw [← List.map_id q.val]
  rw [List.map_eq_map_iff]
  intro b hb
  rcases b with ⟨c, bit⟩
  simp only [Function.comp_apply, id_eq, Prod.mk.injEq, true_and]
  have hmem_iff : c.1.succ ∈ (buildCycles (0, []) q.val).map Prod.fst ↔ bit = true := by
    rw [heads_buildCycles, List.mem_cons, List.mem_map]
    constructor
    · rintro (h0 | ⟨x, hx, hxeq⟩)
      · exact (Fin.succ_ne_zero c.1 h0).elim
      · rw [List.mem_filter] at hx
        have hxc : x.1.1 = c.1 := Fin.succ_injective _ hxeq
        have hxeq' : x = (c, bit) := by
          by_contra hne
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hb
          rw [hl] at hnd_heads
          have hx' : x ∈ l₁ ++ (c, bit) :: l₂ := hl ▸ hx.1
          simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
            List.mem_map] at hnd_heads
          rcases List.mem_append.mp hx' with hx1 | hx2
          · exact hnd_heads.2.2 x.1.1 ⟨x, hx1, rfl⟩ c.1 List.mem_cons_self hxc
          · rcases List.mem_cons.mp hx2 with rfl | hx3
            · exact hne rfl
            · exact hnd_heads.2.1.1 ⟨x, hx3, hxc⟩
        have hsnd : x.2 = bit := congrArg Prod.snd hxeq'
        rw [← hsnd]
        exact hx.2
    · intro hbit
      refine Or.inr ⟨(c, bit), ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨hb, hbit⟩
  cases bit
  · simp [hmem_iff]
  · simp [hmem_iff]

lemma joinBlocks_splitBlocks {m : ℕ} (p : Permutations (m + 1)) :
    joinBlocks (splitBlocks p) = p := by
  apply Subtype.ext
  change buildCycles (0, []) ((toBlocks (tailWord p.val)).map
    (fun b => (b, decide (b.1.succ ∈ p.val.map Prod.fst)))) = p.val
  set bs := (toBlocks (tailWord p.val)).map
    (fun b => (b, decide (b.1.succ ∈ p.val.map Prod.fst)))
  have hbs_fst : bs.map Prod.fst = toBlocks (tailWord p.val) := by
    simp [bs, List.map_map, Function.comp_def]
  have hword : word (buildCycles (0, []) bs) = word p.val := by
    rw [word_buildCycles, List.nil_append, hbs_fst, revWord_toBlocks]
    exact (word_eq_zero_cons_tailWord p.2).1.symm
  have hcan_build : canonical (buildCycles (0, []) bs) :=
    canonical_buildCycles (by rw [hbs_fst]; exact canonical_toBlocks_tailWord p.2)
  have hheads_eq : (buildCycles (0, []) bs).map Prod.fst = p.val.map Prod.fst := by
    apply list_eq_of_pairwise_lt_of_mem_iff
    · rw [List.pairwise_map]; exact hcan_build.2.2
    · rw [List.pairwise_map]; exact p.2.2.2
    · intro x
      rw [heads_buildCycles, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨b, hb, rfl⟩)
        · obtain ⟨pref, rest, hp⟩ := canonical_cons_zero p.2
          rw [hp]; simp
        · rw [List.mem_filter] at hb
          simp only [bs, List.mem_map] at hb
          rcases hb.1 with ⟨c, _, rfl⟩
          simpa using hb.2
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · rw [List.mem_map] at hx
          rcases hx with ⟨d, hd, rfl⟩
          obtain ⟨b, hb, hbd⟩ := canonical_tail_head_mem_toBlocks p.2 hd hx0
          refine Or.inr ⟨(b, decide (b.1.succ ∈ p.val.map Prod.fst)), ?_, hbd⟩
          rw [List.mem_filter]
          refine ⟨List.mem_map_of_mem hb, ?_⟩
          simp [hbd, List.mem_map_of_mem hd]
  exact eq_of_word_eq_of_heads_eq hword (by rw [hword]; exact canonical_nodup p.2) hheads_eq

noncomputable def permSuccEquivCB (m : ℕ) : Permutations (m + 1) ≃ ColouredBlocks m where
  toFun := splitBlocks
  invFun := joinBlocks
  left_inv := joinBlocks_splitBlocks
  right_inv := splitBlocks_joinBlocks

lemma oddAscents_eq_cbWeight {m : ℕ} (p : Permutations (m + 1)) :
    oddAscents 0 (word p.val) = cbWeight (permSuccEquivCB m p).val := by
  have htw := word_eq_zero_cons_tailWord p.2
  rw [htw.1]
  rw [oddAscents_cons_lt 0 0 ((tailWord p.val).map Fin.succ) (by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨z, _, rfl⟩
    exact Fin.succ_pos z)]
  rw [oddAscents_map_strictMono Fin.strictMono_succ]
  have hcan_b : canonical (toBlocks (tailWord p.val)) := canonical_toBlocks_tailWord p.2
  rw [← revWord_toBlocks (tailWord p.val), oddAscents_revWord _ hcan_b.2.1 hcan_b.2.2]
  simp [permSuccEquivCB, splitBlocks, cbWeight, List.map_map, Function.comp_def]

/-! ### Section 4: `Finite` instances -/

instance instFinitePermFinRange (n : ℕ) :
    Finite {w : List (Fin n) // w.Perm (List.finRange n)} := by
  refine Finite.of_injective
    (fun (w : {w : List (Fin n) // w.Perm (List.finRange n)}) (i : Fin n) =>
      w.val[i.val]'(by rw [w.2.length_eq, List.length_finRange]; exact i.isLt)) ?_
  intro w₁ w₂ h
  apply Subtype.ext
  apply List.ext_getElem
  · rw [w₁.2.length_eq, w₂.2.length_eq]
  · intro i hi₁ _
    have hi : i < n := by rw [w₁.2.length_eq, List.length_finRange] at hi₁; exact hi₁
    exact congrFun h ⟨i, hi⟩

instance instFinitePermutations (n : ℕ) : Finite (Permutations n) := by
  refine Finite.of_injective
    (fun (p : Permutations n) =>
      ((⟨word p.val, p.2.1⟩ : {w : List (Fin n) // w.Perm (List.finRange n)}),
        (fun x : Fin n => decide (x ∈ p.val.map Prod.fst)))) ?_
  intro p₁ p₂ h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  apply Subtype.ext
  apply eq_of_word_eq_of_heads_eq h.1 (canonical_nodup p₁.2)
  apply list_eq_of_pairwise_lt_of_mem_iff
  · rw [List.pairwise_map]; exact p₁.2.2.2
  · rw [List.pairwise_map]; exact p₂.2.2.2
  · intro x
    have hx := congrFun h.2 x
    simpa using hx

instance instFiniteColouredBlocks (m : ℕ) : Finite (ColouredBlocks m) :=
  Finite.of_equiv (Permutations (m + 1)) (permSuccEquivCB m)

instance instFiniteOddColoured (n : ℕ) : Finite (OddColoured n) := by
  refine Finite.of_injective
    (fun (q : OddColoured n) =>
      ((⟨q.val.map Prod.fst, q.2.1⟩ : Permutations n),
        (fun x : Fin n => decide (∃ c ∈ q.val, c.1.1 = x ∧ c.2 = true)))) ?_
  intro q₁ q₂ h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  apply Subtype.ext
  have hlen : q₁.val.length = q₂.val.length := by
    have := congrArg List.length h.1
    simpa using this
  have hnd : ∀ (q : OddColoured n), (q.val.map (fun c => c.1.1)).Nodup := by
    intro q
    have hpw := q.2.1.2.2
    rw [List.pairwise_map] at hpw
    have hpw' : (q.val.map (fun c => c.1.1)).Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      exact hpw.imp (fun hlt => ne_of_lt hlt)
    exact hpw'
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hfst : q₁.val[i].1 = q₂.val[i].1 := by
    have := congrArg (fun l => l[i]?) h.1
    simpa [hi₁, hi₂] using this
  have hsnd : q₁.val[i].2 = q₂.val[i].2 := by
    have hx := congrFun h.2 q₁.val[i].1.1
    have h1 : (∃ c ∈ q₁.val, c.1.1 = q₁.val[i].1.1 ∧ c.2 = true) ↔ q₁.val[i].2 = true := by
      constructor
      · rintro ⟨c, hc, hce, hct⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hij : j = i := by
          have hget : (q₁.val.map (fun c => c.1.1))[j]'(by simp [hj]) =
              (q₁.val.map (fun c => c.1.1))[i]'(by simp [hi₁]) := by
            simpa using hce
          exact (List.Nodup.getElem_inj_iff (hnd q₁)).mp hget
        subst hij
        exact hct
      · intro ht
        exact ⟨q₁.val[i], List.getElem_mem hi₁, rfl, ht⟩
    have h2 : (∃ c ∈ q₂.val, c.1.1 = q₁.val[i].1.1 ∧ c.2 = true) ↔ q₂.val[i].2 = true := by
      rw [hfst]
      constructor
      · rintro ⟨c, hc, hce, hct⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hij : j = i := by
          have hget : (q₂.val.map (fun c => c.1.1))[j]'(by simp [hj]) =
              (q₂.val.map (fun c => c.1.1))[i]'(by simp [hi₂]) := by
            simpa using hce
          exact (List.Nodup.getElem_inj_iff (hnd q₂)).mp hget
        subst hij
        exact hct
      · intro ht
        exact ⟨q₂.val[i], List.getElem_mem hi₂, rfl, ht⟩
    have hiff : q₁.val[i].2 = true ↔ q₂.val[i].2 = true := by
      rw [← h1, ← h2]
      simpa using hx
    cases hb1 : q₁.val[i].2 <;> cases hb2 : q₂.val[i].2 <;> simp_all
  exact Prod.ext hfst hsnd

/-! ### Section 5: Fiber cardinalities, base cases, and recurrences -/

lemma card_of_isEmpty {α : Type*} [IsEmpty α] : Nat.card α = 0 := by
  simp [Nat.card]

lemma card_of_unit : Nat.card Unit = 1 := by
  simp [Nat.card]

noncomputable def L (n k : ℕ) : ℕ :=
  Nat.card {p : Permutations n // oddAscents 0 (word p.val) = k}

noncomputable def C (m k : ℕ) : ℕ :=
  Nat.card {q : ColouredBlocks m // cbWeight q.val = k}

noncomputable def R (n k : ℕ) : ℕ :=
  Nat.card {q : OddColoured n // q.val.length = k}

lemma L_succ_eq_C (m k : ℕ) : L (m + 1) k = C m k := by
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨permSuccEquivCB m p.1, by rw [← oddAscents_eq_cbWeight, p.2]⟩
      invFun := fun q => ⟨(permSuccEquivCB m).symm q.1, by
        rw [oddAscents_eq_cbWeight, Equiv.apply_symm_apply, q.2]⟩
      left_inv := fun p => by apply Subtype.ext; simp
      right_inv := fun q => by apply Subtype.ext; simp }

lemma card_fiber_add_one {α : Type*} [Finite α] (f : α → ℕ) (k : ℕ) :
    Nat.card {x : α // f x + 1 = k} =
      if k = 0 then 0 else Nat.card {x : α // f x = k - 1} := by
  cases k with
  | zero =>
    simp only [↓reduceIte]
    have : IsEmpty {x : α // f x + 1 = 0} := ⟨fun ⟨_, h⟩ => by omega⟩
    exact card_of_isEmpty
  | succ k' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1, by omega⟩
        invFun := fun x => ⟨x.1, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

lemma card_prod_fiber {α β : Type*} [Finite α] [Finite β] (f : β → ℕ) (k : ℕ) :
    Nat.card {x : α × β // f x.2 = k} = Nat.card α * Nat.card {y : β // f y = k} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact
    { toFun := fun x => (x.1.1, ⟨x.1.2, x.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! #### Base cases `n = 0, 1, 2` -/

lemma L_zero (k : ℕ) : L 0 k = if k = 0 then 1 else 0 := by
  unfold L
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    have e : {p : Permutations 0 // oddAscents 0 (word p.val) = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨[], by simp [canonical, word]⟩, by simp [word, oddAscents]⟩
        left_inv := fun p => by
          apply Subtype.ext; apply Subtype.ext
          exact (list_cycle_zero_eq_nil p.1.1).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_of_unit]
  · simp only [hk, ↓reduceIte]
    have : IsEmpty {p : Permutations 0 // oddAscents 0 (word p.val) = k} :=
      ⟨fun ⟨p, hp⟩ => by
        have hnil := list_cycle_zero_eq_nil p.1
        rw [hnil] at hp
        simp [word, oddAscents] at hp
        exact hk hp.symm⟩
    exact card_of_isEmpty

lemma C_zero (k : ℕ) : C 0 k = if k = 1 then 1 else 0 := by
  unfold C
  by_cases hk : k = 1
  · subst hk
    simp only [↓reduceIte]
    have e : {q : ColouredBlocks 0 // cbWeight q.val = 1} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨[], by simp [canonical, word]⟩, by simp [cbWeight]⟩
        left_inv := fun q => by
          apply Subtype.ext; apply Subtype.ext
          exact (list_colCycle_zero_eq_nil q.1.1).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_of_unit]
  · simp only [hk, ↓reduceIte]
    have : IsEmpty {q : ColouredBlocks 0 // cbWeight q.val = k} :=
      ⟨fun ⟨q, hq⟩ => by
        have hnil := list_colCycle_zero_eq_nil q.1
        rw [hnil] at hq
        simp [cbWeight] at hq
        exact hk hq.symm⟩
    exact card_of_isEmpty

lemma C_one (k : ℕ) : C 1 k = if k = 2 then 2 else 0 := by
  unfold C
  have hchar : ∀ q : ColouredBlocks 1, ∃ b : Bool, q.val = [((0, []), b)] := by
    intro q
    obtain ⟨p, rest, hfst⟩ := canonical_cons_zero q.2
    cases hq : q.val with
    | nil => simp [hq] at hfst
    | cons x xs =>
      simp only [hq, List.map_cons, List.cons.injEq] at hfst
      rcases hfst with ⟨hx1, hxs⟩
      have hp : p = [] := by
        cases p with
        | nil => rfl
        | cons a tail =>
          have hlt := q.2.2.1 (0, a :: tail) (by rw [hq, List.map_cons, hx1]; simp) a List.mem_cons_self
          omega
      have hrest : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y _ =>
          have hpw := q.2.2.2
          rw [hq, List.map_cons, List.map_cons, hx1, List.pairwise_cons] at hpw
          have hlt := hpw.1 y.1 List.mem_cons_self
          omega
      subst hp hrest
      refine ⟨x.2, ?_⟩
      cases x; simp_all
  by_cases hk : k = 2
  · subst hk
    simp only [↓reduceIte]
    have e : {q : ColouredBlocks 1 // cbWeight q.val = 2} ≃ Bool :=
      { toFun := fun q => (q.1.1.head?.map Prod.snd).getD false
        invFun := fun b =>
          ⟨⟨[((0, []), b)], by
              refine ⟨?_, by simp, by simp⟩
              change ([0] : List (Fin 1)).Perm (List.finRange 1)
              decide⟩, by simp [cbWeight]⟩
        left_inv := fun q => by
          obtain ⟨b, hb⟩ := hchar q.1
          apply Subtype.ext; apply Subtype.ext
          simp [hb]
        right_inv := fun b => by simp }
    rw [Nat.card_congr e]
    simp
  · simp only [hk, ↓reduceIte]
    have : IsEmpty {q : ColouredBlocks 1 // cbWeight q.val = k} :=
      ⟨fun ⟨q, hq⟩ => by
        obtain ⟨b, hb⟩ := hchar q
        rw [hb] at hq
        simp [cbWeight] at hq
        exact hk hq.symm⟩
    exact card_of_isEmpty

lemma R_zero (k : ℕ) : R 0 k = if k = 0 then 1 else 0 := by
  unfold R
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    have e : {q : OddColoured 0 // q.val.length = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨[], by simp [canonical, word]⟩, rfl⟩
        left_inv := fun q => by
          apply Subtype.ext; apply Subtype.ext
          exact (list_colCycle_zero_eq_nil q.1.1).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_of_unit]
  · simp only [hk, ↓reduceIte]
    have : IsEmpty {q : OddColoured 0 // q.val.length = k} :=
      ⟨fun ⟨q, hq⟩ => by
        have hnil := list_colCycle_zero_eq_nil q.1
        rw [hnil] at hq
        exact hk hq.symm⟩
    exact card_of_isEmpty

lemma R_one (k : ℕ) : R 1 k = if k = 1 then 1 else 0 := by
  unfold R
  have hchar : ∀ q : OddColoured 1, q.val = [((0, []), false)] := by
    intro q
    obtain ⟨p, rest, hfst⟩ := canonical_cons_zero q.2.1
    cases hq : q.val with
    | nil => simp [hq] at hfst
    | cons x xs =>
      simp only [hq, List.map_cons, List.cons.injEq] at hfst
      rcases hfst with ⟨hx1, hxs⟩
      have hx2 : x.2 = false := by simpa [hq] using q.2.2.2
      have hp : p = [] := by
        cases p with
        | nil => rfl
        | cons a tail =>
          have hlt := q.2.1.2.1 (0, a :: tail) (by rw [hq, List.map_cons, hx1]; simp) a List.mem_cons_self
          omega
      have hrest : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y _ =>
          have hpw := q.2.1.2.2
          rw [hq, List.map_cons, List.map_cons, hx1, List.pairwise_cons] at hpw
          have hlt := hpw.1 y.1 List.mem_cons_self
          omega
      subst hp hrest
      cases x; simp_all
  by_cases hk : k = 1
  · subst hk
    simp only [↓reduceIte]
    have e : {q : OddColoured 1 // q.val.length = 1} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ =>
          ⟨⟨[((0, []), false)], by
              refine ⟨⟨?_, by simp, by simp⟩, by simp, by simp⟩
              change ([0] : List (Fin 1)).Perm (List.finRange 1)
              decide⟩, rfl⟩
        left_inv := fun q => by
          apply Subtype.ext; apply Subtype.ext
          exact (hchar q.1).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_of_unit]
  · simp only [hk, ↓reduceIte]
    have : IsEmpty {q : OddColoured 1 // q.val.length = k} :=
      ⟨fun ⟨q, hq⟩ => by
        rw [hchar q] at hq
        exact hk hq.symm⟩
    exact card_of_isEmpty

lemma R_two (k : ℕ) : R 2 k = if k = 2 then 2 else 0 := by
  unfold R
  have hchar : ∀ q : OddColoured 2, ∃ b : Bool, q.val = [((0, []), false), ((1, []), b)] := by
    intro q
    obtain ⟨p, rest, hfst⟩ := canonical_cons_zero q.2.1
    cases hq : q.val with
    | nil => simp [hq] at hfst
    | cons x xs =>
      simp only [hq, List.map_cons, List.cons.injEq] at hfst
      rcases hfst with ⟨hx1, hxs⟩
      have hx2 : x.2 = false := by simpa [hq] using q.2.2.2
      have hodd : Odd (1 + p.length) := by
        have := q.2.2.1 x (by rw [hq]; simp)
        simpa [hx1] using this
      have hp_len : p.length ≤ 1 := by
        have h1 := q.2.1.1.length_eq
        rw [hq, List.map_cons, hx1, word_cons] at h1
        simp at h1
        omega
      have hp : p = [] := by
        cases p with
        | nil => rfl
        | cons a p' =>
          rcases hodd with ⟨t, ht⟩
          simp only [List.length_cons] at hp_len ht
          omega
      subst hp
      cases xs with
      | nil =>
        have h1 := canonical_mem_word q.2.1 1
        simp [hq, hx1, word] at h1
      | cons y ys =>
        have hy1_gt : (0 : Fin 2) < y.1.1 := by
          have hpw := q.2.1.2.2
          rw [hq, List.map_cons, List.map_cons, hx1, List.pairwise_cons] at hpw
          exact hpw.1 y.1 List.mem_cons_self
        have hy1_eq : y.1.1 = 1 := by omega
        have hy2 : y.1.2 = [] := by
          cases hy2' : y.1.2 with
          | nil => rfl
          | cons a _ =>
            have hlt := q.2.1.2.1 y.1 (by rw [hq]; simp) a (by rw [hy2']; simp)
            omega
        have hys : ys = [] := by
          cases ys with
          | nil => rfl
          | cons z _ =>
            have hpw := q.2.1.2.2
            rw [hq, List.map_cons, List.map_cons, List.map_cons, List.pairwise_cons,
              List.pairwise_cons] at hpw
            have hlt := hpw.2.1 z.1 List.mem_cons_self
            omega
        subst hys
        refine ⟨y.2, ?_⟩
        rcases x with ⟨⟨x1, x2⟩, xb⟩
        rcases y with ⟨⟨y1, y2⟩, yb⟩
        simp only [Prod.mk.injEq] at hx1 hx2 hy1_eq hy2
        simp [hx1, hx2, hy1_eq, hy2]
  by_cases hk : k = 2
  · subst hk
    simp only [↓reduceIte]
    have e : {q : OddColoured 2 // q.val.length = 2} ≃ Bool :=
      { toFun := fun q => (q.1.1.tail.head?.map Prod.snd).getD false
        invFun := fun b =>
          ⟨⟨[((0, []), false), ((1, []), b)], by
            refine ⟨?_, ?_, by simp⟩
            · refine ⟨?_, by simp, by simp⟩
              change ([0, 1] : List (Fin 2)).Perm (List.finRange 2)
              decide
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · exact ⟨0, by simp⟩
              · rcases List.mem_singleton.mp hc with rfl
                exact ⟨0, by simp⟩⟩, rfl⟩
        left_inv := fun q => by
          obtain ⟨b, hb⟩ := hchar q.1
          apply Subtype.ext; apply Subtype.ext
          simp [hb]
        right_inv := fun b => by simp }
    rw [Nat.card_congr e]
    simp
  · simp only [hk, ↓reduceIte]
    have : IsEmpty {q : OddColoured 2 // q.val.length = k} :=
      ⟨fun ⟨q, hq⟩ => by
        obtain ⟨b, hb⟩ := hchar q
        rw [hb] at hq
        exact hk hq.symm⟩
    exact card_of_isEmpty

/-! #### Modular equivalences for `C (m + 2) k` -/

lemma cbWeight_cons {m : ℕ} (c : Cycle m × Bool) (rest : List (Cycle m × Bool)) :
    cbWeight (c :: rest) = (c.1.2.length + 1) % 2 + cbWeight rest := by
  simp only [cbWeight, List.map_cons, List.sum_cons]
  omega

def cbHeadPref {n : ℕ} (cs : List (Cycle n × Bool)) : List (Fin n) :=
  (cs.head?.map (fun c => c.1.2)).getD []

def cbHeadCol {n : ℕ} (cs : List (Cycle n × Bool)) : Bool :=
  (cs.head?.map Prod.snd).getD false

lemma cb_cons_zero {n : ℕ} (q : ColouredBlocks (n + 1)) :
    ∃ p b rest, q.val = ((0, p), b) :: rest := by
  obtain ⟨_, _, hfst⟩ := canonical_cons_zero q.2
  cases hq : q.val with
  | nil => simp [hq] at hfst
  | cons c rest =>
    simp only [hq, List.map_cons, List.cons.injEq] at hfst
    rcases c with ⟨⟨a, p'⟩, b⟩
    simp only [Prod.mk.injEq] at hfst
    exact ⟨p', b, rest, by rw [hfst.1.1]⟩

lemma cb_eq_cons_proj {n : ℕ} (q : ColouredBlocks (n + 1)) :
    q.val = ((0, cbHeadPref q.val), cbHeadCol q.val) :: q.val.tail := by
  obtain ⟨p, b, rest, hq⟩ := cb_cons_zero q
  simp [hq, cbHeadPref, cbHeadCol]

abbrev CB_A (m k : ℕ) :=
  {q : ColouredBlocks (m + 2) // cbWeight q.val = k ∧ cbHeadPref q.val = []}

abbrev CB_B (m k : ℕ) :=
  {q : ColouredBlocks (m + 2) // cbWeight q.val = k ∧ ∃ x, cbHeadPref q.val = [x]}

abbrev CB_C (m k : ℕ) :=
  {q : ColouredBlocks (m + 2) // cbWeight q.val = k ∧ ∃ x y p', cbHeadPref q.val = x :: y :: p'}

noncomputable def equivCB_A (m k : ℕ) :
    CB_A m k ≃ {x : Bool × ColouredBlocks (m + 1) // cbWeight x.2.val + 1 = k} where
  toFun := fun ⟨q, hwk, hA⟩ =>
    have hq : q.val = ((0, []), cbHeadCol q.val) :: q.val.tail := by
      have h := cb_eq_cons_proj q
      rwa [hA] at h
    have hperm_rest : (word (q.val.tail.map Prod.fst)).Perm
        ((List.finRange (m + 1)).map (Fin.succOrderEmb (m + 1))) := by
      have h1 := q.2.1
      rw [hq, List.map_cons, word_cons, List.nil_append, List.finRange_succ] at h1
      exact (List.perm_cons 0).mp h1
    have hpw_rest : (q.val.tail.map Prod.fst).Pairwise (fun c d => c.1 < d.1) := by
      have hpw := q.2.2.2
      rw [hq, List.map_cons, List.pairwise_cons] at hpw
      exact hpw.2
    have hcan := canonical_unmapCycles (Fin.succOrderEmb (m + 1)) (q.val.tail.map Prod.fst) hperm_rest
      (fun c hc => q.2.2.1 c (by rw [hq]; exact List.mem_cons_of_mem _ hc)) hpw_rest
    have hmap : mapColCycles (Fin.succOrderEmb (m + 1))
        (unmapColCycles (Fin.succOrderEmb (m + 1)) q.val.tail) = q.val.tail := by
      apply mapColCycles_unmapColCycles
      intro x hx
      have hx' := hperm_rest.mem_iff.mp hx
      rw [List.mem_map] at hx'
      rcases hx' with ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
    ⟨(cbHeadCol q.val, ⟨unmapColCycles (Fin.succOrderEmb (m + 1)) q.val.tail, by
        rw [map_fst_unmapColCycles]; exact hcan.1⟩), by
      dsimp only
      have hw : cbWeight q.val = cbWeight (unmapColCycles (Fin.succOrderEmb (m + 1)) q.val.tail) + 1 := by
        rw [← cbWeight_mapColCycles (Fin.succOrderEmb (m + 1)), hmap]
        conv_lhs => rw [hq]
        rw [cbWeight_cons]
        simp only [List.length_nil, Nat.zero_add, Nat.one_mod]
        omega
      omega⟩
  invFun := fun ⟨⟨b, q'⟩, hwk⟩ =>
    ⟨⟨((0, []), b) :: mapColCycles (Fin.succOrderEmb (m + 1)) q'.val, by
      have hiff := (canonical_iff_mapCycles (Fin.succOrderEmb (m + 1)) (q'.val.map Prod.fst)).mp q'.2
      simp only [List.map_cons, map_fst_mapColCycles]
      refine ⟨?_, ?_, ?_⟩
      · rw [word_cons, List.nil_append, List.finRange_succ]
        exact List.Perm.cons 0 hiff.1
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp
        · exact hiff.2.1 c hc
      · rw [List.pairwise_cons]
        refine ⟨?_, hiff.2.2⟩
        intro d hd
        rw [mapCycles, List.mem_map] at hd
        rcases hd with ⟨c, _, rfl⟩
        exact Fin.succ_pos c.1⟩,
      by
        dsimp only at hwk
        rw [cbWeight_cons, cbWeight_mapColCycles]
        simp only [List.length_nil, Nat.zero_add, Nat.one_mod]
        omega,
      by simp [cbHeadPref]⟩
  left_inv := fun ⟨q, hwk, hA⟩ => by
    apply Subtype.ext; apply Subtype.ext
    have hq : q.val = ((0, []), cbHeadCol q.val) :: q.val.tail := by
      have h := cb_eq_cons_proj q
      rwa [hA] at h
    dsimp only
    conv_rhs => rw [hq]
    congr 1
    apply mapColCycles_unmapColCycles
    intro x hx
    have h1 := q.2.1
    rw [hq, List.map_cons, word_cons, List.nil_append, List.finRange_succ] at h1
    have hx' := ((List.perm_cons 0).mp h1).mem_iff.mp hx
    rw [List.mem_map] at hx'
    rcases hx' with ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  right_inv := fun ⟨⟨b, q'⟩, hwk⟩ => by
    apply Subtype.ext
    dsimp only [cbHeadCol]
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact unmapColCycles_mapColCycles (Fin.succOrderEmb (m + 1)) q'.val

noncomputable def equivCB_B (m k : ℕ) :
    CB_B m k ≃ Fin (m + 1) × Bool × {q' : ColouredBlocks m // cbWeight q'.val = k} where
  toFun := fun ⟨q, hwk, hB⟩ =>
    let x : Fin (m + 2) := (cbHeadPref q.val).headD 0
    have hpref : cbHeadPref q.val = [x] := by
      rcases hB with ⟨x₀, hx₀⟩
      simp [x, hx₀]
    have hq : q.val = ((0, [x]), cbHeadCol q.val) :: q.val.tail := by
      have h := cb_eq_cons_proj q
      rwa [hpref] at h
    have hx0 : x ≠ 0 := ne_of_gt (q.2.2.1 (0, [x]) (by rw [hq]; simp) x List.mem_cons_self)
    let a : Fin (m + 1) := x.pred hx0
    have ha_succ : a.succ = x := Fin.succ_pred x hx0
    have hperm_rest : (word (q.val.tail.map Prod.fst)).Perm ((List.finRange m).map (emb1 a)) := by
      have h1 := q.2.1
      rw [hq, List.map_cons, word_cons, List.singleton_append] at h1
      have h2 := h1.trans (finRange_perm_emb1 a)
      rw [ha_succ] at h2
      exact (List.perm_cons x).mp ((List.perm_cons 0).mp h2)
    have hpw_rest : (q.val.tail.map Prod.fst).Pairwise (fun c d => c.1 < d.1) := by
      have hpw := q.2.2.2
      rw [hq, List.map_cons, List.pairwise_cons] at hpw
      exact hpw.2
    have hcan := canonical_unmapCycles (emb1 a) (q.val.tail.map Prod.fst) hperm_rest
      (fun c hc => q.2.2.1 c (by rw [hq]; exact List.mem_cons_of_mem _ hc)) hpw_rest
    have hmap : mapColCycles (emb1 a) (unmapColCycles (emb1 a) q.val.tail) = q.val.tail := by
      apply mapColCycles_unmapColCycles
      intro z hz
      have hz' := hperm_rest.mem_iff.mp hz
      rw [List.mem_map] at hz'
      rcases hz' with ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
    (a, cbHeadCol q.val, ⟨⟨unmapColCycles (emb1 a) q.val.tail, by
        rw [map_fst_unmapColCycles]; exact hcan.1⟩, by
      have hw : cbWeight q.val = cbWeight (unmapColCycles (emb1 a) q.val.tail) := by
        rw [← cbWeight_mapColCycles (emb1 a), hmap, hq, cbWeight_cons]
        simp
      rw [← hw, hwk]⟩)
  invFun := fun ⟨a, b, q'⟩ =>
    ⟨⟨((0, [a.succ]), b) :: mapColCycles (emb1 a) q'.1.val, by
      have hiff := (canonical_iff_mapCycles (emb1 a) (q'.1.val.map Prod.fst)).mp q'.1.2
      simp only [List.map_cons, map_fst_mapColCycles]
      refine ⟨?_, ?_, ?_⟩
      · rw [word_cons, List.singleton_append]
        exact (List.Perm.cons 0 (List.Perm.cons a.succ hiff.1)).trans (finRange_perm_emb1 a).symm
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · intro z hz
          simp only [List.mem_singleton] at hz
          rw [hz]; exact Fin.succ_pos a
        · exact hiff.2.1 c hc
      · rw [List.pairwise_cons]
        refine ⟨?_, hiff.2.2⟩
        intro d hd
        rw [mapCycles, List.mem_map] at hd
        rcases hd with ⟨c, _, rfl⟩
        exact Fin.succ_pos _⟩,
      by
        rw [cbWeight_cons, cbWeight_mapColCycles]
        simpa using q'.2,
      ⟨a.succ, by simp [cbHeadPref]⟩⟩
  left_inv := fun ⟨q, hwk, hB⟩ => by
    apply Subtype.ext; apply Subtype.ext
    rcases hB with ⟨x, hx⟩
    have hq : q.val = ((0, [x]), cbHeadCol q.val) :: q.val.tail := by
      have h := cb_eq_cons_proj q
      rwa [hx] at h
    have hx_eq : (cbHeadPref q.val).headD 0 = x := by simp [hx]
    have hx0 : x ≠ 0 := ne_of_gt (q.2.2.1 (0, [x]) (by rw [hq]; simp) x List.mem_cons_self)
    dsimp only
    simp only [hx_eq, Fin.succ_pred]
    conv_rhs => rw [hq]
    congr 1
    apply mapColCycles_unmapColCycles
    intro z hz
    have h1 := q.2.1
    rw [hq, List.map_cons, word_cons, List.singleton_append] at h1
    have h2 := h1.trans (finRange_perm_emb1 (x.pred hx0))
    rw [Fin.succ_pred] at h2
    have hz' := ((List.perm_cons x).mp ((List.perm_cons 0).mp h2)).mem_iff.mp hz
    rw [List.mem_map] at hz'
    rcases hz' with ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  right_inv := fun ⟨a, b, q'⟩ => by
    dsimp only [cbHeadPref, cbHeadCol]
    simp only [List.head?_cons, Option.map_some, Option.getD_some, List.headD_cons, Fin.pred_succ,
      List.tail_cons]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Subtype.ext; apply Subtype.ext
    exact unmapColCycles_mapColCycles (emb1 a) q'.1.val

lemma perm_shrunk_of_cons_two {r : ℕ} {x y : Fin (r + 3)} {p' : List (Fin (r + 3))}
    {rest : List (Cycle (r + 3))} {a : Fin (r + 2)} {c : Fin (r + 1)}
    (hpair : pairEmb a c = (x, y))
    (h1 : (word ((0, x :: y :: p') :: rest)).Perm (List.finRange (r + 3))) :
    (word ((0, p') :: rest)).Perm ((List.finRange (r + 1)).map (emb2 a c)) := by
  rw [word_cons, List.cons_append, List.cons_append] at h1
  have h2 := h1.trans (finRange_perm_emb2 a c)
  rw [hpair] at h2
  have hswap : (0 :: x :: y :: (p' ++ word rest)).Perm (x :: y :: 0 :: (p' ++ word rest)) :=
    (List.Perm.swap x 0 _).trans (List.Perm.cons x (List.Perm.swap y 0 _))
  have h3 := (List.perm_cons y).mp ((List.perm_cons x).mp (hswap.symm.trans h2))
  simpa [word_cons] using h3

lemma perm_grown_of_cons_two {r : ℕ} {p'' : List (Fin (r + 1))} {rest' : List (Cycle (r + 1))}
    (a : Fin (r + 2)) (c : Fin (r + 1))
    (h1 : (word (mapCycles (emb2 a c) ((0, p'') :: rest'))).Perm
      ((List.finRange (r + 1)).map (emb2 a c))) :
    (word ((0, (pairEmb a c).1 :: (pairEmb a c).2 :: p''.map (emb2 a c)) ::
      mapCycles (emb2 a c) rest')).Perm (List.finRange (r + 3)) := by
  simp only [mapCycles, List.map_cons, mapCycle, emb2_zero, word_cons] at h1 ⊢
  have h2 := (List.Perm.cons (pairEmb a c).1 (List.Perm.cons (pairEmb a c).2 h1)).trans
    (finRange_perm_emb2 a c).symm
  have hswap : (0 :: (pairEmb a c).1 :: (pairEmb a c).2 ::
      (p''.map (emb2 a c) ++ word (mapCycles (emb2 a c) rest'))).Perm
      ((pairEmb a c).1 :: (pairEmb a c).2 :: 0 ::
      (p''.map (emb2 a c) ++ word (mapCycles (emb2 a c) rest'))) :=
    (List.Perm.swap (pairEmb a c).1 0 _).trans
      (List.Perm.cons (pairEmb a c).1 (List.Perm.swap (pairEmb a c).2 0 _))
  exact hswap.trans h2

noncomputable def equivCB_C (r k : ℕ) :
    CB_C (r + 1) k ≃
      Fin (r + 2) × Fin (r + 1) × {q' : ColouredBlocks (r + 1) // cbWeight q'.val = k} where
  toFun := fun ⟨q, hwk, hC⟩ =>
    let x : Fin (r + 3) := (cbHeadPref q.val).headD 0
    let y : Fin (r + 3) := (cbHeadPref q.val).tail.headD 0
    let p' : List (Fin (r + 3)) := (cbHeadPref q.val).tail.tail
    have hpref : cbHeadPref q.val = x :: y :: p' := by
      rcases hC with ⟨x₀, y₀, p₀, h0⟩
      simp [x, y, p', h0]
    have hq : q.val = ((0, x :: y :: p'), cbHeadCol q.val) :: q.val.tail := by
      have h := cb_eq_cons_proj q
      rwa [hpref] at h
    have hx0 : x ≠ 0 := ne_of_gt
      (q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) x List.mem_cons_self)
    have hy0 : y ≠ 0 := ne_of_gt
      (q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) y (List.mem_cons_of_mem _ List.mem_cons_self))
    have hxy : x ≠ y := by
      have hnd := canonical_nodup q.2
      rw [hq, List.map_cons, word_cons, List.cons_append, List.cons_append,
        List.nodup_cons, List.nodup_cons] at hnd
      intro hEq; exact hnd.2.1 (by simp [hEq])
    let a : Fin (r + 2) := x.pred hx0
    let y' : Fin (r + 2) := y.pred hy0
    have hy'ne : y' ≠ a := by
      intro h; apply hxy; have := congrArg Fin.succ h; simpa [a, y'] using this.symm
    let c : Fin (r + 1) := Classical.choose (Fin.exists_succAbove_eq hy'ne)
    have hc : a.succAbove c = y' := Classical.choose_spec (Fin.exists_succAbove_eq hy'ne)
    have hpair : pairEmb a c = (x, y) :=
      Prod.ext (Fin.succ_pred x hx0) (by dsimp only [pairEmb]; rw [hc]; exact Fin.succ_pred y hy0)
    let shrunk : List (Cycle (r + 3) × Bool) := ((0, p'), cbHeadCol q.val) :: q.val.tail
    have hperm_shrunk : (word (shrunk.map Prod.fst)).Perm
        ((List.finRange (r + 1)).map (emb2 a c)) :=
      perm_shrunk_of_cons_two hpair (by have h := q.2.1; rw [hq, List.map_cons] at h; exact h)
    have hcan := canonical_unmapCycles (emb2 a c) (shrunk.map Prod.fst) hperm_shrunk
      (by
        intro d hd z hz
        simp only [shrunk, List.map_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) z
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        · exact q.2.2.1 d (by rw [hq]; exact List.mem_cons_of_mem _ hd) z hz)
      (by
        have hpw := q.2.2.2
        rw [hq, List.map_cons, List.pairwise_cons] at hpw
        simpa [shrunk, List.pairwise_cons] using hpw)
    have hmap : mapColCycles (emb2 a c) (unmapColCycles (emb2 a c) shrunk) = shrunk := by
      apply mapColCycles_unmapColCycles
      intro z hz
      have hz' := hperm_shrunk.mem_iff.mp hz
      rw [List.mem_map] at hz'
      rcases hz' with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    (a, c, ⟨⟨unmapColCycles (emb2 a c) shrunk, by
        rw [map_fst_unmapColCycles]; exact hcan.1⟩, by
      have hw : cbWeight q.val = cbWeight (unmapColCycles (emb2 a c) shrunk) := by
        rw [← cbWeight_mapColCycles (emb2 a c), hmap, hq, cbWeight_cons, cbWeight_cons]
        simp only [List.length_cons]
        omega
      rw [← hw, hwk]⟩)
  invFun := fun ⟨a, c, q'⟩ =>
    let p'' := cbHeadPref q'.1.val
    let b := cbHeadCol q'.1.val
    let rest' := q'.1.val.tail
    have hq' : q'.1.val = ((0, p''), b) :: rest' := cb_eq_cons_proj q'.1
    let grown : List (Cycle (r + 3) × Bool) :=
      ((0, (pairEmb a c).1 :: (pairEmb a c).2 :: p''.map (emb2 a c)), b) ::
        mapColCycles (emb2 a c) rest'
    have hiff := (canonical_iff_mapCycles (emb2 a c) (q'.1.val.map Prod.fst)).mp q'.1.2
    have hcan_grown : canonical (grown.map Prod.fst) := by
      simp only [grown, List.map_cons, map_fst_mapColCycles]
      refine ⟨?_, ?_, ?_⟩
      · exact perm_grown_of_cons_two a c (by simpa [hq'] using hiff.1)
      · intro d hd z hz
        rcases List.mem_cons.mp hd with rfl | hd
        · simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact Fin.succ_pos _
          · exact Fin.succ_pos _
          · exact hiff.2.1 (0, p''.map (emb2 a c))
              (by rw [hq']; simp [mapCycles, mapCycle, emb2_zero]) z hz
        · exact hiff.2.1 d (by rw [hq']; exact List.mem_cons_of_mem _ hd) z hz
      · have h3 := hiff.2.2
        rw [hq', List.map_cons, mapCycles, List.map_cons, mapCycle, emb2_zero] at h3
        simpa [mapCycles] using h3
    ⟨⟨grown, hcan_grown⟩, by
      have hw : cbWeight grown = cbWeight (mapColCycles (emb2 a c) q'.1.val) := by
        rw [hq']
        simp only [grown, mapColCycles, List.map_cons, mapCycle, cbWeight_cons, List.length_cons]
        omega
      rw [hw, cbWeight_mapColCycles, q'.2],
      ⟨(pairEmb a c).1, (pairEmb a c).2, p''.map (emb2 a c), by simp [grown, cbHeadPref]⟩⟩
  left_inv := fun ⟨q, hwk, hC⟩ => by
    apply Subtype.ext; apply Subtype.ext
    rcases hC with ⟨x, y, p', hpref⟩
    have hq : q.val = ((0, x :: y :: p'), cbHeadCol q.val) :: q.val.tail := by
      have h := cb_eq_cons_proj q
      rwa [hpref] at h
    have hx_eq : (cbHeadPref q.val).headD 0 = x := by simp [hpref]
    have hy_eq : (cbHeadPref q.val).tail.headD 0 = y := by simp [hpref]
    have hp_eq : (cbHeadPref q.val).tail.tail = p' := by simp [hpref]
    have hx0 : x ≠ 0 := ne_of_gt
      (q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) x List.mem_cons_self)
    have hy0 : y ≠ 0 := ne_of_gt
      (q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) y (List.mem_cons_of_mem _ List.mem_cons_self))
    have hxy : x ≠ y := by
      have hnd := canonical_nodup q.2
      rw [hq, List.map_cons, word_cons, List.cons_append, List.cons_append,
        List.nodup_cons, List.nodup_cons] at hnd
      intro hEq; exact hnd.2.1 (by simp [hEq])
    set a : Fin (r + 2) := x.pred hx0
    set y' : Fin (r + 2) := y.pred hy0
    have hy'ne : y' ≠ a := by
      intro h; apply hxy; have := congrArg Fin.succ h; simpa [a, y'] using this.symm
    set c : Fin (r + 1) := Classical.choose (Fin.exists_succAbove_eq hy'ne)
    have hc : a.succAbove c = y' := Classical.choose_spec (Fin.exists_succAbove_eq hy'ne)
    have hpair : pairEmb a c = (x, y) :=
      Prod.ext (Fin.succ_pred x hx0) (by dsimp only [pairEmb]; rw [hc]; exact Fin.succ_pred y hy0)
    set shrunk : List (Cycle (r + 3) × Bool) := ((0, p'), cbHeadCol q.val) :: q.val.tail
    have hperm_shrunk : (word (shrunk.map Prod.fst)).Perm
        ((List.finRange (r + 1)).map (emb2 a c)) :=
      perm_shrunk_of_cons_two hpair (by have h := q.2.1; rw [hq, List.map_cons] at h; exact h)
    have hmap : mapColCycles (emb2 a c) (unmapColCycles (emb2 a c) shrunk) = shrunk := by
      apply mapColCycles_unmapColCycles
      intro z hz
      have hz' := hperm_shrunk.mem_iff.mp hz
      rw [List.mem_map] at hz'
      rcases hz' with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    have hcan : canonical ((unmapColCycles (emb2 a c) shrunk).map Prod.fst) := by
      rw [map_fst_unmapColCycles]
      refine (canonical_unmapCycles (emb2 a c) (shrunk.map Prod.fst) hperm_shrunk ?_ ?_).1
      · intro d hd z hz
        simp only [shrunk, List.map_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) z
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        · exact q.2.2.1 d (by rw [hq]; exact List.mem_cons_of_mem _ hd) z hz
      · have hpw := q.2.2.2
        rw [hq, List.map_cons, List.pairwise_cons] at hpw
        simpa [shrunk, List.pairwise_cons] using hpw
    have hun_proj : unmapColCycles (emb2 a c) shrunk =
        ((0, cbHeadPref (unmapColCycles (emb2 a c) shrunk)),
          cbHeadCol (unmapColCycles (emb2 a c) shrunk)) :: (unmapColCycles (emb2 a c) shrunk).tail :=
      cb_eq_cons_proj ⟨unmapColCycles (emb2 a c) shrunk, hcan⟩
    have hmap' : ((0, (cbHeadPref (unmapColCycles (emb2 a c) shrunk)).map (emb2 a c)),
        cbHeadCol (unmapColCycles (emb2 a c) shrunk)) ::
        mapColCycles (emb2 a c) (unmapColCycles (emb2 a c) shrunk).tail = shrunk := by
      conv_rhs => rw [← hmap]
      conv_rhs => rw [hun_proj]
      simp [mapColCycles, mapCycle, emb2_zero]
    simp only [shrunk, List.cons.injEq, Prod.mk.injEq, true_and] at hmap'
    dsimp only
    simp only [hx_eq, hy_eq, hp_eq]
    change ((0, (pairEmb a c).1 :: (pairEmb a c).2 ::
        (cbHeadPref (unmapColCycles (emb2 a c) shrunk)).map (emb2 a c)),
        cbHeadCol (unmapColCycles (emb2 a c) shrunk)) ::
        mapColCycles (emb2 a c) (unmapColCycles (emb2 a c) shrunk).tail = q.val
    rw [hpair, hmap'.1.1, hmap'.1.2, hmap'.2, ← hq]
  right_inv := fun ⟨a, c, q'⟩ => by
    have hq' := cb_eq_cons_proj q'.1
    dsimp only [cbHeadPref, cbHeadCol]
    simp only [List.head?_cons, Option.map_some, Option.getD_some, List.headD_cons, List.tail_cons,
      pairEmb, Fin.pred_succ]
    have ha_c : Classical.choose (Fin.exists_succAbove_eq
        (show a.succAbove c ≠ a from Fin.succAbove_ne a c)) = c :=
      Fin.succAbove_right_injective
        (Classical.choose_spec (Fin.exists_succAbove_eq
          (show a.succAbove c ≠ a from Fin.succAbove_ne a c)))
    refine Prod.ext rfl (Prod.ext ha_c ?_)
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    rw [ha_c]
    have h1 : (((0, (cbHeadPref q'.1.val).map (emb2 a c)), cbHeadCol q'.1.val) ::
        mapColCycles (emb2 a c) q'.1.val.tail) = mapColCycles (emb2 a c) q'.1.val := by
      conv_rhs => rw [hq']
      simp [mapColCycles, mapCycle, emb2_zero]
    change unmapColCycles (emb2 a c) (((0, (cbHeadPref q'.1.val).map (emb2 a c)), cbHeadCol q'.1.val) ::
        mapColCycles (emb2 a c) q'.1.val.tail) = q'.1.val
    rw [h1]
    exact unmapColCycles_mapColCycles (emb2 a c) q'.1.val

lemma C_recurrence (m k : ℕ) :
    C (m + 2) k =
      (if k = 0 then 0 else 2 * C (m + 1) (k - 1)) + (m + 2) * (m + 1) * C m k := by
  have hsplit : {q : ColouredBlocks (m + 2) // cbWeight q.val = k} ≃
      (CB_A m k ⊕ CB_B m k) ⊕ CB_C m k :=
    { toFun := fun q =>
        match hp : cbHeadPref q.1.val with
        | [] => Sum.inl (Sum.inl ⟨q.1, q.2, hp⟩)
        | [x] => Sum.inl (Sum.inr ⟨q.1, q.2, x, hp⟩)
        | x :: y :: p' => Sum.inr ⟨q.1, q.2, x, y, p', hp⟩
      invFun := Sum.elim (Sum.elim (fun a => ⟨a.1, a.2.1⟩) (fun b => ⟨b.1, b.2.1⟩))
        (fun c => ⟨c.1, c.2.1⟩)
      left_inv := fun q => by
        dsimp only
        split <;> rfl
      right_inv := by
        rintro ((⟨q, hq, hp⟩ | ⟨q, hq, x, hp⟩) | ⟨q, hq, x, y, p', hp⟩)
        · dsimp only [Sum.elim]; split
          · rfl
          · rename_i heq; rw [hp] at heq; cases heq
          · rename_i heq; rw [hp] at heq; cases heq
        · dsimp only [Sum.elim]; split
          · rename_i heq; rw [hp] at heq; cases heq
          · rfl
          · rename_i heq; rw [hp] at heq; cases heq
        · dsimp only [Sum.elim]; split
          · rename_i heq; rw [hp] at heq; cases heq
          · rename_i heq; rw [hp] at heq; cases heq
          · rfl }
  have hcard_split : C (m + 2) k = Nat.card (CB_A m k) + Nat.card (CB_B m k) + Nat.card (CB_C m k) := by
    unfold C
    rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_sum]
  have hcardA : Nat.card (CB_A m k) = if k = 0 then 0 else 2 * C (m + 1) (k - 1) := by
    rw [Nat.card_congr (equivCB_A m k), card_fiber_add_one]
    split_ifs with hk
    · rfl
    · rw [card_prod_fiber (fun y : ColouredBlocks (m + 1) => cbWeight y.val)]; simp [C]
  have hcardB : Nat.card (CB_B m k) = (m + 1) * 2 * C m k := by
    rw [Nat.card_congr (equivCB_B m k), Nat.card_prod, Nat.card_prod]
    simp [C, mul_assoc]
  have hcardC : Nat.card (CB_C m k) = (m + 1) * m * C m k := by
    cases m with
    | zero =>
      simp only [Nat.zero_add, mul_zero, zero_mul]
      have : IsEmpty (CB_C 0 k) := ⟨fun ⟨q, _, x, y, p', hp⟩ => by
        have hq : q.val = ((0, x :: y :: p'), cbHeadCol q.val) :: q.val.tail := by
          have h := cb_eq_cons_proj q
          rwa [hp] at h
        have hlt_x : (0 : Fin 2) < x :=
          q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) x List.mem_cons_self
        have hlt_y : (0 : Fin 2) < y :=
          q.2.2.1 (0, x :: y :: p') (by rw [hq]; simp) y (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnd := canonical_nodup q.2
        rw [hq, List.map_cons, word_cons, List.cons_append, List.cons_append,
          List.nodup_cons, List.nodup_cons] at hnd
        have hxy : x ≠ y := fun hEq => hnd.2.1 (by simp [hEq])
        omega⟩
      exact card_of_isEmpty
    | succ r =>
      rw [Nat.card_congr (equivCB_C r k), Nat.card_prod, Nat.card_prod]
      simp [C, mul_assoc]
  rw [hcard_split, hcardA, hcardB, hcardC]
  ring

/-! #### Modular equivalences for `R (m + 3) k` -/

lemma oddCol_cons_zero {n : ℕ} (q : OddColoured (n + 1)) :
    ∃ p rest, q.val = ((0, p), false) :: rest := by
  obtain ⟨_, _, hfst⟩ := canonical_cons_zero q.2.1
  cases hq : q.val with
  | nil => simp [hq] at hfst
  | cons c rest =>
    simp only [hq, List.map_cons, List.cons.injEq] at hfst
    have hc2 : c.2 = false := by simpa [hq] using q.2.2.2
    rcases c with ⟨⟨a, p'⟩, b⟩
    simp only [Prod.mk.injEq] at hfst hc2
    exact ⟨p', rest, by rw [hfst.1.1, hc2]⟩

lemma oddCol_eq_cons_proj {n : ℕ} (q : OddColoured (n + 1)) :
    q.val = ((0, cbHeadPref q.val), false) :: q.val.tail := by
  obtain ⟨p, rest, hq⟩ := oddCol_cons_zero q
  simp [hq, cbHeadPref]

abbrev OC_1 (m k : ℕ) :=
  {q : OddColoured (m + 3) // q.val.length = k ∧ cbHeadPref q.val = []}

abbrev OC_2 (m k : ℕ) :=
  {q : OddColoured (m + 3) // q.val.length = k ∧ ∃ x y p', cbHeadPref q.val = x :: y :: p'}

def setHeadColor {n : ℕ} (b : Bool) : List (Cycle n × Bool) → List (Cycle n × Bool)
  | [] => []
  | (c, _) :: rest => (c, b) :: rest

lemma map_fst_setHeadColor {n : ℕ} (b : Bool) (cs : List (Cycle n × Bool)) :
    (setHeadColor b cs).map Prod.fst = cs.map Prod.fst := by
  cases cs <;> simp [setHeadColor]

lemma length_setHeadColor {n : ℕ} (b : Bool) (cs : List (Cycle n × Bool)) :
    (setHeadColor b cs).length = cs.length := by
  cases cs <;> simp [setHeadColor]

noncomputable def equivOC_1 (m k : ℕ) :
    OC_1 m k ≃ {x : Bool × OddColoured (m + 2) // x.2.val.length + 1 = k} where
  toFun := fun ⟨q, hlen, hS1⟩ =>
    have hq : q.val = ((0, []), false) :: q.val.tail := by
      have h := oddCol_eq_cons_proj q
      rwa [hS1] at h
    let rest := q.val.tail
    have hperm_rest : (word (rest.map Prod.fst)).Perm
        ((List.finRange (m + 2)).map (Fin.succOrderEmb (m + 2))) := by
      have h1 := q.2.1.1
      rw [hq, List.map_cons, word_cons, List.nil_append, List.finRange_succ] at h1
      exact (List.perm_cons 0).mp h1
    have hpw_rest : (rest.map Prod.fst).Pairwise (fun c d => c.1 < d.1) := by
      have hpw := q.2.1.2.2
      rw [hq, List.map_cons, List.pairwise_cons] at hpw
      exact hpw.2
    have hcan := canonical_unmapCycles (Fin.succOrderEmb (m + 2)) (rest.map Prod.fst) hperm_rest
      (fun d hd => q.2.1.2.1 d (by rw [hq]; exact List.mem_cons_of_mem _ hd)) hpw_rest
    let unmapped := unmapColCycles (Fin.succOrderEmb (m + 2)) rest
    have hunmap_map : mapColCycles (Fin.succOrderEmb (m + 2)) unmapped = rest := by
      apply mapColCycles_unmapColCycles
      intro z hz
      have hz' := hperm_rest.mem_iff.mp hz
      rw [List.mem_map] at hz'
      rcases hz' with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    have hodd_shf : ∀ d ∈ setHeadColor false unmapped, Odd (1 + d.1.2.length) := by
      have hodd_un : ∀ d ∈ unmapped, Odd (1 + d.1.2.length) := by
        intro d hd
        have hmem : (mapCycle (Fin.succOrderEmb (m + 2)) d.1, d.2) ∈ rest := by
          rw [← hunmap_map]; exact List.mem_map_of_mem hd
        have hodd_q := q.2.2.1 _ (by rw [hq]; exact List.mem_cons_of_mem _ hmem)
        simpa [mapCycle] using hodd_q
      cases hun : unmapped with
      | nil => simp [setHeadColor]
      | cons d ds =>
        intro x hx
        simp only [setHeadColor, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hodd_un d (by rw [hun]; simp)
        · exact hodd_un x (by rw [hun]; exact List.mem_cons_of_mem _ hx)
    have hhead_shf : ((setHeadColor false unmapped).head?.map Prod.snd).getD false = false := by
      cases unmapped <;> simp [setHeadColor]
    have hlen_shf : (setHeadColor false unmapped).length + 1 = k := by
      rw [length_setHeadColor]
      have hl2 : unmapped.length = rest.length := by
        have := congrArg List.length hunmap_map
        simpa [mapColCycles] using this
      rw [hl2]
      rw [hq] at hlen
      simpa [rest] using hlen
    ⟨(cbHeadCol rest, ⟨setHeadColor false unmapped, by
        refine ⟨?_, hodd_shf, hhead_shf⟩
        rw [map_fst_setHeadColor, map_fst_unmapColCycles]
        exact hcan.1⟩), hlen_shf⟩
  invFun := fun ⟨⟨b, q'⟩, hlen⟩ =>
    let mapped := setHeadColor b (mapColCycles (Fin.succOrderEmb (m + 2)) q'.val)
    have hfst_m : mapped.map Prod.fst = mapCycles (Fin.succOrderEmb (m + 2)) (q'.val.map Prod.fst) := by
      rw [map_fst_setHeadColor, map_fst_mapColCycles]
    have hiff := (canonical_iff_mapCycles (Fin.succOrderEmb (m + 2)) (q'.val.map Prod.fst)).mp q'.2.1
    have hcan : canonical ((((0, []), false) :: mapped).map Prod.fst) := by
      simp only [List.map_cons, hfst_m]
      refine ⟨?_, ?_, ?_⟩
      · rw [word_cons, List.nil_append, List.finRange_succ]
        exact List.Perm.cons 0 hiff.1
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · simp
        · exact hiff.2.1 d hd
      · rw [List.pairwise_cons]
        refine ⟨?_, hiff.2.2⟩
        intro d hd
        rw [mapCycles, List.mem_map] at hd
        rcases hd with ⟨c, _, rfl⟩
        exact Fin.succ_pos c.1
    have hodd : ∀ d ∈ ((0, []), false) :: mapped, Odd (1 + d.1.2.length) := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨0, by simp⟩
      · obtain ⟨p', rest', hq'⟩ := oddCol_cons_zero q'
        simp only [mapped, hq', mapColCycles, List.map_cons, setHeadColor, List.mem_cons] at hd
        rcases hd with rfl | hd
        · have h := q'.2.2.1 ((0, p'), false) (by rw [hq']; simp)
          simpa [mapCycle] using h
        · rw [List.mem_map] at hd
          rcases hd with ⟨c, hc, rfl⟩
          have h := q'.2.2.1 c (by rw [hq']; exact List.mem_cons_of_mem _ hc)
          simpa [mapCycle] using h
    ⟨⟨((0, []), false) :: mapped, hcan, hodd, by simp⟩, by
      simp only [List.length_cons, mapped, length_setHeadColor, mapColCycles, List.length_map, hlen],
      by simp [cbHeadPref]⟩
  left_inv := fun ⟨q, hlen, hS1⟩ => by
    apply Subtype.ext; apply Subtype.ext
    have hq : q.val = ((0, []), false) :: q.val.tail := by
      have h := oddCol_eq_cons_proj q
      rwa [hS1] at h
    dsimp only
    conv_rhs => rw [hq]
    congr 1
    have hperm_rest : (word (q.val.tail.map Prod.fst)).Perm
        ((List.finRange (m + 2)).map (Fin.succOrderEmb (m + 2))) := by
      have h1 := q.2.1.1
      rw [hq, List.map_cons, word_cons, List.nil_append, List.finRange_succ] at h1
      exact (List.perm_cons 0).mp h1
    have hmap : mapColCycles (Fin.succOrderEmb (m + 2))
        (unmapColCycles (Fin.succOrderEmb (m + 2)) q.val.tail) = q.val.tail := by
      apply mapColCycles_unmapColCycles
      intro z hz
      have hz' := hperm_rest.mem_iff.mp hz
      rw [List.mem_map] at hz'
      rcases hz' with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    cases hun : unmapColCycles (Fin.succOrderEmb (m + 2)) q.val.tail with
    | nil =>
      rw [hun] at hmap
      simp only [mapColCycles, List.map_nil] at hmap
      have h1 := canonical_mem_word q.2.1 1
      rw [hq, ← hmap] at h1
      simp [word] at h1
    | cons d ds =>
      rw [hun] at hmap
      simp only [mapColCycles, List.map_cons] at hmap
      rw [← hmap]
      simp [setHeadColor, mapColCycles, cbHeadCol]
  right_inv := fun ⟨⟨b, q'⟩, hlen⟩ => by
    obtain ⟨p', rest', hq'⟩ := oddCol_cons_zero q'
    apply Subtype.ext
    dsimp only [cbHeadCol]
    simp only [List.tail_cons, hq', mapColCycles, List.map_cons, setHeadColor,
      List.head?_cons, Option.map_some, Option.getD_some]
    refine Prod.ext rfl ?_
    apply Subtype.ext
    dsimp only
    change setHeadColor false (unmapColCycles (Fin.succOrderEmb (m + 2))
      (mapColCycles (Fin.succOrderEmb (m + 2)) (((0, p'), b) :: rest'))) = q'.val
    rw [unmapColCycles_mapColCycles]
    simp [setHeadColor, hq']

noncomputable def equivOC_2 (m k : ℕ) :
    OC_2 m k ≃
      Fin (m + 2) × Fin (m + 1) × {q' : OddColoured (m + 1) // q'.val.length = k} where
  toFun := fun ⟨q, hlen, hS2⟩ =>
    let x : Fin (m + 3) := (cbHeadPref q.val).headD 0
    let y : Fin (m + 3) := (cbHeadPref q.val).tail.headD 0
    let p' : List (Fin (m + 3)) := (cbHeadPref q.val).tail.tail
    have hpref : cbHeadPref q.val = x :: y :: p' := by
      rcases hS2 with ⟨x₀, y₀, p₀, h0⟩
      simp [x, y, p', h0]
    have hq : q.val = ((0, x :: y :: p'), false) :: q.val.tail := by
      have h := oddCol_eq_cons_proj q
      rwa [hpref] at h
    have hx0 : x ≠ 0 := ne_of_gt
      (q.2.1.2.1 (0, x :: y :: p') (by rw [hq]; simp) x List.mem_cons_self)
    have hy0 : y ≠ 0 := ne_of_gt
      (q.2.1.2.1 (0, x :: y :: p') (by rw [hq]; simp) y (List.mem_cons_of_mem _ List.mem_cons_self))
    have hxy : x ≠ y := by
      have hnd := canonical_nodup q.2.1
      rw [hq, List.map_cons, word_cons, List.cons_append, List.cons_append,
        List.nodup_cons, List.nodup_cons] at hnd
      intro hEq; exact hnd.2.1 (by simp [hEq])
    let a : Fin (m + 2) := x.pred hx0
    let y' : Fin (m + 2) := y.pred hy0
    have hy'ne : y' ≠ a := by
      intro h; apply hxy; have := congrArg Fin.succ h; simpa [a, y'] using this.symm
    let c : Fin (m + 1) := Classical.choose (Fin.exists_succAbove_eq hy'ne)
    have hc : a.succAbove c = y' := Classical.choose_spec (Fin.exists_succAbove_eq hy'ne)
    have hpair : pairEmb a c = (x, y) :=
      Prod.ext (Fin.succ_pred x hx0) (by dsimp only [pairEmb]; rw [hc]; exact Fin.succ_pred y hy0)
    let shrunk : List (Cycle (m + 3) × Bool) := ((0, p'), false) :: q.val.tail
    have hperm_shrunk : (word (shrunk.map Prod.fst)).Perm
        ((List.finRange (m + 1)).map (emb2 a c)) :=
      perm_shrunk_of_cons_two hpair (by have h := q.2.1.1; rw [hq, List.map_cons] at h; exact h)
    have hcan := canonical_unmapCycles (emb2 a c) (shrunk.map Prod.fst) hperm_shrunk
      (by
        intro d hd z hz
        simp only [shrunk, List.map_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact q.2.1.2.1 (0, x :: y :: p') (by rw [hq]; simp) z
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        · exact q.2.1.2.1 d (by rw [hq]; exact List.mem_cons_of_mem _ hd) z hz)
      (by
        have hpw := q.2.1.2.2
        rw [hq, List.map_cons, List.pairwise_cons] at hpw
        simpa [shrunk, List.pairwise_cons] using hpw)
    let unmapped := unmapColCycles (emb2 a c) shrunk
    have hmap : mapColCycles (emb2 a c) unmapped = shrunk := by
      apply mapColCycles_unmapColCycles
      intro z hz
      have hz' := hperm_shrunk.mem_iff.mp hz
      rw [List.mem_map] at hz'
      rcases hz' with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    have hodd_un : ∀ d ∈ unmapped, Odd (1 + d.1.2.length) := by
      intro d hd
      have hmem : (mapCycle (emb2 a c) d.1, d.2) ∈ shrunk := by
        rw [← hmap]; exact List.mem_map_of_mem hd
      simp only [shrunk, List.mem_cons] at hmem
      rcases hmem with hhead | hrest
      · have hlen_d : d.1.2.length = p'.length := by
          have := congrArg (fun u => u.1.2.length) hhead
          simpa [mapCycle] using this
        have hodd0 := q.2.2.1 ((0, x :: y :: p'), false) (by rw [hq]; simp)
        rw [hlen_d]
        rcases hodd0 with ⟨t, ht⟩
        simp only [List.length_cons] at ht
        exact ⟨t - 1, by omega⟩
      · have hodd_r := q.2.2.1 _ (by rw [hq]; exact List.mem_cons_of_mem _ hrest)
        simpa [mapCycle] using hodd_r
    have hhead_un : (unmapped.head?.map Prod.snd).getD false = false := by
      cases hun : unmapped with
      | nil => rfl
      | cons d ds =>
        have := congrArg List.head? hmap
        simp only [hun, shrunk, mapColCycles, List.map_cons, List.head?_cons,
          Option.some.injEq, Prod.mk.injEq] at this
        simpa using this.2
    have hlen_un : unmapped.length = k := by
      have hl := congrArg List.length hmap
      simp only [mapColCycles, List.length_map, shrunk, List.length_cons] at hl
      rw [hq] at hlen
      simpa using hl.trans hlen
    (a, c, ⟨⟨unmapped, by rw [map_fst_unmapColCycles]; exact hcan.1, hodd_un, hhead_un⟩, hlen_un⟩)
  invFun := fun ⟨a, c, q'⟩ =>
    let p'' := cbHeadPref q'.1.val
    let rest' := q'.1.val.tail
    have hq' : q'.1.val = ((0, p''), false) :: rest' := oddCol_eq_cons_proj q'.1
    let grown : List (Cycle (m + 3) × Bool) :=
      ((0, (pairEmb a c).1 :: (pairEmb a c).2 :: p''.map (emb2 a c)), false) ::
        mapColCycles (emb2 a c) rest'
    have hiff := (canonical_iff_mapCycles (emb2 a c) (q'.1.val.map Prod.fst)).mp q'.1.2.1
    have hcan_grown : canonical (grown.map Prod.fst) := by
      simp only [grown, List.map_cons, map_fst_mapColCycles]
      refine ⟨?_, ?_, ?_⟩
      · exact perm_grown_of_cons_two a c (by simpa [hq'] using hiff.1)
      · intro d hd z hz
        rcases List.mem_cons.mp hd with rfl | hd
        · simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact Fin.succ_pos _
          · exact Fin.succ_pos _
          · exact hiff.2.1 (0, p''.map (emb2 a c))
              (by rw [hq']; simp [mapCycles, mapCycle, emb2_zero]) z hz
        · exact hiff.2.1 d (by rw [hq']; exact List.mem_cons_of_mem _ hd) z hz
      · have h3 := hiff.2.2
        rw [hq', List.map_cons, mapCycles, List.map_cons, mapCycle, emb2_zero] at h3
        simpa [mapCycles] using h3
    have hodd_grown : ∀ d ∈ grown, Odd (1 + d.1.2.length) := by
      intro d hd
      simp only [grown, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have hodd0 := q'.1.2.2.1 ((0, p''), false) (by rw [hq']; simp)
        rcases hodd0 with ⟨t, ht⟩
        exact ⟨t + 1, by simp only [List.length_cons, List.length_map] at ht ⊢; omega⟩
      · rw [mapColCycles, List.mem_map] at hd
        rcases hd with ⟨u, hu, rfl⟩
        have hodd_u := q'.1.2.2.1 u (by rw [hq']; exact List.mem_cons_of_mem _ hu)
        simpa [mapCycle] using hodd_u
    ⟨⟨grown, hcan_grown, hodd_grown, by simp [grown]⟩, by
      have hl : grown.length = q'.1.val.length := by
        conv_rhs => rw [hq']
        simp [grown, mapColCycles]
      rw [hl, q'.2],
      ⟨(pairEmb a c).1, (pairEmb a c).2, p''.map (emb2 a c), by simp [grown, cbHeadPref]⟩⟩
  left_inv := fun ⟨q, hlen, hS2⟩ => by
    apply Subtype.ext; apply Subtype.ext
    rcases hS2 with ⟨x, y, p', hpref⟩
    have hq : q.val = ((0, x :: y :: p'), false) :: q.val.tail := by
      have h := oddCol_eq_cons_proj q
      rwa [hpref] at h
    have hx_eq : (cbHeadPref q.val).headD 0 = x := by simp [hpref]
    have hy_eq : (cbHeadPref q.val).tail.headD 0 = y := by simp [hpref]
    have hp_eq : (cbHeadPref q.val).tail.tail = p' := by simp [hpref]
    have hx0 : x ≠ 0 := ne_of_gt
      (q.2.1.2.1 (0, x :: y :: p') (by rw [hq]; simp) x List.mem_cons_self)
    have hy0 : y ≠ 0 := ne_of_gt
      (q.2.1.2.1 (0, x :: y :: p') (by rw [hq]; simp) y (List.mem_cons_of_mem _ List.mem_cons_self))
    have hxy : x ≠ y := by
      have hnd := canonical_nodup q.2.1
      rw [hq, List.map_cons, word_cons, List.cons_append, List.cons_append,
        List.nodup_cons, List.nodup_cons] at hnd
      intro hEq; exact hnd.2.1 (by simp [hEq])
    set a : Fin (m + 2) := x.pred hx0
    set y' : Fin (m + 2) := y.pred hy0
    have hy'ne : y' ≠ a := by
      intro h; apply hxy; have := congrArg Fin.succ h; simpa [a, y'] using this.symm
    set c : Fin (m + 1) := Classical.choose (Fin.exists_succAbove_eq hy'ne)
    have hc : a.succAbove c = y' := Classical.choose_spec (Fin.exists_succAbove_eq hy'ne)
    have hpair : pairEmb a c = (x, y) :=
      Prod.ext (Fin.succ_pred x hx0) (by dsimp only [pairEmb]; rw [hc]; exact Fin.succ_pred y hy0)
    set shrunk : List (Cycle (m + 3) × Bool) := ((0, p'), false) :: q.val.tail
    have hperm_shrunk : (word (shrunk.map Prod.fst)).Perm
        ((List.finRange (m + 1)).map (emb2 a c)) :=
      perm_shrunk_of_cons_two hpair (by have h := q.2.1.1; rw [hq, List.map_cons] at h; exact h)
    have hmap : mapColCycles (emb2 a c) (unmapColCycles (emb2 a c) shrunk) = shrunk := by
      apply mapColCycles_unmapColCycles
      intro z hz
      have hz' := hperm_shrunk.mem_iff.mp hz
      rw [List.mem_map] at hz'
      rcases hz' with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    have hcan : canonical ((unmapColCycles (emb2 a c) shrunk).map Prod.fst) := by
      rw [map_fst_unmapColCycles]
      refine (canonical_unmapCycles (emb2 a c) (shrunk.map Prod.fst) hperm_shrunk ?_ ?_).1
      · intro d hd z hz
        simp only [shrunk, List.map_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact q.2.1.2.1 (0, x :: y :: p') (by rw [hq]; simp) z
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        · exact q.2.1.2.1 d (by rw [hq]; exact List.mem_cons_of_mem _ hd) z hz
      · have hpw := q.2.1.2.2
        rw [hq, List.map_cons, List.pairwise_cons] at hpw
        simpa [shrunk, List.pairwise_cons] using hpw
    have hun_proj : unmapColCycles (emb2 a c) shrunk =
        ((0, cbHeadPref (unmapColCycles (emb2 a c) shrunk)),
          cbHeadCol (unmapColCycles (emb2 a c) shrunk)) :: (unmapColCycles (emb2 a c) shrunk).tail :=
      cb_eq_cons_proj ⟨unmapColCycles (emb2 a c) shrunk, hcan⟩
    have hmap' : ((0, (cbHeadPref (unmapColCycles (emb2 a c) shrunk)).map (emb2 a c)),
        cbHeadCol (unmapColCycles (emb2 a c) shrunk)) ::
        mapColCycles (emb2 a c) (unmapColCycles (emb2 a c) shrunk).tail = shrunk := by
      conv_rhs => rw [← hmap]
      conv_rhs => rw [hun_proj]
      simp [mapColCycles, mapCycle, emb2_zero]
    simp only [shrunk, List.cons.injEq, Prod.mk.injEq, true_and] at hmap'
    dsimp only
    simp only [hx_eq, hy_eq, hp_eq]
    change ((0, (pairEmb a c).1 :: (pairEmb a c).2 ::
        (cbHeadPref (unmapColCycles (emb2 a c) shrunk)).map (emb2 a c)), false) ::
        mapColCycles (emb2 a c) (unmapColCycles (emb2 a c) shrunk).tail = q.val
    rw [hpair, hmap'.1.1, hmap'.2, ← hq]
  right_inv := fun ⟨a, c, q'⟩ => by
    have hq' := oddCol_eq_cons_proj q'.1
    dsimp only [cbHeadPref]
    simp only [List.head?_cons, Option.map_some, Option.getD_some, List.headD_cons, List.tail_cons,
      pairEmb, Fin.pred_succ]
    have ha_c : Classical.choose (Fin.exists_succAbove_eq
        (show a.succAbove c ≠ a from Fin.succAbove_ne a c)) = c :=
      Fin.succAbove_right_injective
        (Classical.choose_spec (Fin.exists_succAbove_eq
          (show a.succAbove c ≠ a from Fin.succAbove_ne a c)))
    refine Prod.ext rfl (Prod.ext ha_c ?_)
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    rw [ha_c]
    have h1 : (((0, (cbHeadPref q'.1.val).map (emb2 a c)), false) ::
        mapColCycles (emb2 a c) q'.1.val.tail) = mapColCycles (emb2 a c) q'.1.val := by
      conv_rhs => rw [hq']
      simp [mapColCycles, mapCycle, emb2_zero]
    change unmapColCycles (emb2 a c) (((0, (cbHeadPref q'.1.val).map (emb2 a c)), false) ::
        mapColCycles (emb2 a c) q'.1.val.tail) = q'.1.val
    rw [h1]
    exact unmapColCycles_mapColCycles (emb2 a c) q'.1.val

lemma R_recurrence (m k : ℕ) :
    R (m + 3) k =
      (if k = 0 then 0 else 2 * R (m + 2) (k - 1)) + (m + 2) * (m + 1) * R (m + 1) k := by
  have hno_sing : ∀ (q : OddColoured (m + 3)) (x : Fin (m + 3)), cbHeadPref q.val ≠ [x] := by
    intro q x hp
    have hq : q.val = ((0, [x]), false) :: q.val.tail := by
      have h := oddCol_eq_cons_proj q
      rwa [hp] at h
    have hodd := q.2.2.1 ((0, [x]), false) (by rw [hq]; simp)
    rcases hodd with ⟨t, ht⟩
    simp only [List.length_singleton] at ht
    omega
  have hsplit : {q : OddColoured (m + 3) // q.val.length = k} ≃ OC_1 m k ⊕ OC_2 m k :=
    { toFun := fun q =>
        match hp : cbHeadPref q.1.val with
        | [] => Sum.inl ⟨q.1, q.2, hp⟩
        | x :: y :: p' => Sum.inr ⟨q.1, q.2, x, y, p', hp⟩
        | [x] => False.elim (hno_sing q.1 x hp)
      invFun := Sum.elim (fun a => ⟨a.1, a.2.1⟩) (fun b => ⟨b.1, b.2.1⟩)
      left_inv := fun q => by
        dsimp only
        split
        · rfl
        · rfl
        · rename_i x hp; exact False.elim (hno_sing q.1 x hp)
      right_inv := by
        rintro (⟨q, hq, hp⟩ | ⟨q, hq, x, y, p', hp⟩)
        · dsimp only [Sum.elim]; split
          · rfl
          · rename_i heq; rw [hp] at heq; cases heq
          · rename_i heq; rw [hp] at heq; cases heq
        · dsimp only [Sum.elim]; split
          · rename_i heq; rw [hp] at heq; cases heq
          · rfl
          · rename_i heq; rw [hp] at heq; cases heq }
  have hcard_split : R (m + 3) k = Nat.card (OC_1 m k) + Nat.card (OC_2 m k) := by
    unfold R
    rw [Nat.card_congr hsplit, Nat.card_sum]
  have hcard1 : Nat.card (OC_1 m k) = if k = 0 then 0 else 2 * R (m + 2) (k - 1) := by
    rw [Nat.card_congr (equivOC_1 m k), card_fiber_add_one]
    split_ifs with hk
    · rfl
    · rw [card_prod_fiber (fun y : OddColoured (m + 2) => y.val.length)]; simp [R]
  have hcard2 : Nat.card (OC_2 m k) = (m + 2) * (m + 1) * R (m + 1) k := by
    rw [Nat.card_congr (equivOC_2 m k), Nat.card_prod, Nat.card_prod]
    simp [R, mul_assoc]
  rw [hcard_split, hcard1, hcard2]

/-! ### Section 6: Equality of fiber cardinalities and final bijection -/

lemma L_eq_R : ∀ n k : ℕ, L n k = R n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n with
    | 0 => rw [L_zero, R_zero]
    | 1 => rw [L_succ_eq_C, C_zero, R_one]
    | 2 => rw [L_succ_eq_C, C_one, R_two]
    | m + 3 =>
      rw [L_succ_eq_C, C_recurrence, R_recurrence]
      rw [← L_succ_eq_C (m + 1), ← L_succ_eq_C m]
      rw [ih (m + 1) (by omega) k]
      split_ifs with hk
      · rfl
      · rw [ih (m + 2) (by omega) (k - 1)]

theorem main_proof (n : ℕ) :
    ∃ e : Permutations n ≃ OddColoured n,
      ∀ p, oddAscents 0 (word p.val) = (e p).val.length := by
  have hfib : ∀ k : ℕ,
      Nonempty ({p : Permutations n // oddAscents 0 (word p.val) = k} ≃
        {q : OddColoured n // q.val.length = k}) := by
    intro k
    let _ := Fintype.ofFinite {p : Permutations n // oddAscents 0 (word p.val) = k}
    let _ := Fintype.ofFinite {q : OddColoured n // q.val.length = k}
    have hcard := L_eq_R n k
    unfold L R at hcard
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let f : ∀ k : ℕ,
      {p : Permutations n // oddAscents 0 (word p.val) = k} ≃
        {q : OddColoured n // q.val.length = k} :=
    fun k => Classical.choice (hfib k)
  let e : Permutations n ≃ OddColoured n :=
    (Equiv.sigmaFiberEquiv (fun p : Permutations n => oddAscents 0 (word p.val))).symm.trans
      ((Equiv.sigmaCongrRight f).trans
        (Equiv.sigmaFiberEquiv (fun q : OddColoured n => q.val.length)))
  refine ⟨e, ?_⟩
  intro p
  exact ((f (oddAscents 0 (word p.val)) ⟨p, rfl⟩).2).symm

end OMA.P_mo_412727

theorem OMA.solution : type_of% @OMA.S_mo_412727.main :=
  OMA.P_mo_412727.main_proof
