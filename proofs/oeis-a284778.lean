import OMAStatements.S_oeis_a284778
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Find

/-! The vertical step and the special root both distinguish one Motzkin excursion. The two remaining sides use Riordan excursions. -/

namespace A284778
namespace Word

variable {α : Type}

def balance (δ : α → ℤ) (w : List α) : ℤ := (w.map δ).sum

@[simp] theorem balance_nil (δ : α → ℤ) : balance δ [] = 0 := rfl

@[simp] theorem balance_cons (δ : α → ℤ) (a : α) (w : List α) :
    balance δ (a :: w) = δ a + balance δ w := rfl

@[simp] theorem balance_append (δ : α → ℤ) (u v : List α) :
    balance δ (u ++ v) = balance δ u + balance δ v := by
  simp [balance]

def Nonnegative (δ : α → ℤ) (h : ℤ) (w : List α) : Prop :=
  ∀ j ≤ w.length, 0 ≤ h + balance δ (w.take j)

def Path (δ : α → ℤ) (h k : ℤ) (w : List α) : Prop :=
  h + balance δ w = k ∧ Nonnegative δ h w

def FirstHit (δ : α → ℤ) (h k : ℤ) (w : List α) : Prop :=
  h + balance δ w = k ∧ ∀ j < w.length, k < h + balance δ (w.take j)

theorem balance_take_succ (δ : α → ℤ) (w : List α) (j : ℕ) (hj : j < w.length) :
    balance δ (w.take (j+1)) = balance δ (w.take j) + δ w[j] := by
  rw [← List.take_concat_get' w j hj, balance_append]
  simp only [balance_cons, balance_nil, add_zero]

theorem balance_take_add (δ : α → ℤ) (u v : List α) (j : ℕ) :
    balance δ ((u ++ v).take (u.length + j)) = balance δ u + balance δ (v.take j) := by
  simp [List.take_append, List.take_of_length_le (show u.length ≤ u.length + j by omega)]

theorem take_balance_eq_of_length_le (δ : α → ℤ) (u v : List α) {j : ℕ}
    (hj : j ≤ u.length) : balance δ ((u ++ v).take j) = balance δ (u.take j) := by
  rw [List.take_append_of_le_length hj]

theorem firstHit_split {δ : α → ℤ} (hδ : ∀ x, -1 ≤ δ x)
    {w : List α} {h k : ℤ} (hh : k < h) (hw : h + balance δ w ≤ k) :
    ∃ u v : List α, w = u ++ v ∧ FirstHit δ h k u := by
  let P (j : ℕ) := j ≤ w.length ∧ h + balance δ (w.take j) ≤ k
  classical
  have hex : ∃ j, P j := ⟨w.length, by simpa [P]⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    rintro he
    have := hj.2
    simp [he] at this
    omega
  obtain ⟨i, hji⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  have hj' : P (i+1) := hji ▸ hj
  clear hj
  have hi : i < w.length := by have := hj'.1; omega
  have hbefore : k < h + balance δ (w.take i) := by
    have hn := Nat.find_min hex (m := i) (by omega)
    by_contra! hk
    exact hn ⟨by omega, by omega⟩
  have hlast : h + balance δ (w.take (i+1)) = k := by
    have hu := hj'.2
    rw [balance_take_succ δ w i hi] at hu ⊢
    have := hδ w[i]
    omega
  refine ⟨w.take (i+1), w.drop (i+1), (List.take_append_drop _ _).symm, hlast, ?_⟩
  intro j' hj'
  have hj'₀ : j' < i + 1 := by
    rwa [List.length_take_of_le (by omega)] at hj'
  rw [List.take_take, Nat.min_eq_left hj'₀.le]
  have hn := Nat.find_min hex (show j' < Nat.find hex from by change j' < j; omega)
  by_contra! hk
  exact hn ⟨by omega, by omega⟩

theorem firstHit_unique {δ : α → ℤ} {h k : ℤ} {u v u' v' : List α}
    (he : u ++ v = u' ++ v') (hu : FirstHit δ h k u) (hu' : FirstHit δ h k u') :
    u = u' ∧ v = v' := by
  have hi : u.length = u'.length := by
    rcases lt_trichotomy u.length u'.length with hh | hh | hh
    · exfalso
      have ht := hu'.2 u.length hh
      have htake : (u' ++ v').take u.length = u := by
        rw [← he, List.take_append_of_le_length le_rfl, List.take_length]
      rw [← List.take_append_of_le_length (l₂ := v') hh.le, htake, hu.1] at ht
      omega
    · exact hh
    · exfalso
      have ht := hu.2 u'.length hh
      have htake : (u ++ v).take u'.length = u' := by
        rw [he, List.take_append_of_le_length le_rfl, List.take_length]
      rw [← List.take_append_of_le_length (l₂ := v) hh.le, htake, hu'.1] at ht
      omega
  have hleft := congrArg (List.take u.length) he
  rw [List.take_append_of_le_length le_rfl, List.take_length, hi,
    List.take_append_of_le_length le_rfl, List.take_length] at hleft
  exact ⟨hleft, List.append_cancel_left (hleft ▸ he)⟩

theorem nonnegative_append {δ : α → ℤ} {h : ℤ} {u v : List α} :
    Nonnegative δ h (u ++ v) ↔
      Nonnegative δ h u ∧ Nonnegative δ (h + balance δ u) v := by
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · intro j hj
      have hn := hw j (by simp; omega)
      rwa [take_balance_eq_of_length_le δ u v hj] at hn
    · intro j hj
      have hn := hw (u.length + j) (by simp; omega)
      rw [balance_take_add, ← add_assoc] at hn
      exact hn
  · rintro ⟨hu, hv⟩ j hj
    by_cases hl : j ≤ u.length
    · rw [take_balance_eq_of_length_le δ u v hl]
      exact hu j hl
    · have he : j = u.length + (j - u.length) := by omega
      rw [he, balance_take_add, ← add_assoc]
      simp at hj
      exact hv _ (by omega)

theorem path_append {δ : α → ℤ} {h m k : ℤ} {u v : List α}
    (hu : h + balance δ u = m) :
    Path δ h k (u ++ v) ↔ Path δ h m u ∧ Path δ m k v := by
  unfold Path
  rw [balance_append, ← add_assoc, hu, nonnegative_append, hu]
  tauto

theorem path_nil {δ : α → ℤ} {h k : ℤ} :
    Path δ h k [] ↔ h = k ∧ 0 ≤ h := by
  simp [Path, Nonnegative]

theorem path_singleton {δ : α → ℤ} {x : α} {h k : ℤ} :
    Path δ h k [x] ↔ h + δ x = k ∧ 0 ≤ h ∧ 0 ≤ k := by
  constructor
  · rintro ⟨he, hn⟩
    have h0 := hn 0 (by simp)
    have h1 := hn 1 (by simp)
    simp only [List.take_zero, balance_nil, add_zero] at h0
    simpa using And.intro he (And.intro h0 (he ▸ h1))
  · rintro ⟨he, h0, hk⟩
    refine ⟨by simpa, ?_⟩
    intro j hj
    have he' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases he' with rfl | rfl
    · simpa using h0
    · simpa [he] using hk

theorem path_cons {δ : α → ℤ} {x : α} {h k : ℤ} {v : List α} :
    Path δ h k (x :: v) ↔ 0 ≤ h ∧ Path δ (h + δ x) k v := by
  change Path δ h k ([x] ++ v) ↔ _
  rw [path_append (m := h + δ x) (by simp), path_singleton]
  constructor
  · rintro ⟨⟨_, hh, _⟩, hp⟩
    exact ⟨hh, hp⟩
  · rintro ⟨hh, hp⟩
    exact ⟨⟨rfl, hh, by simpa using hp.2 0 (by omega)⟩, hp⟩

theorem firstHit_append {δ : α → ℤ} {h m k : ℤ} {u v : List α}
    (hu : FirstHit δ h m u) (hm : k < m) :
    FirstHit δ h k (u ++ v) ↔ FirstHit δ m k v := by
  unfold FirstHit
  rw [balance_append, ← add_assoc, hu.1]
  constructor
  · rintro ⟨he, hw⟩
    refine ⟨he, ?_⟩
    intro j hj
    have hh := hw (u.length + j) (by simp; omega)
    rwa [balance_take_add, ← add_assoc, hu.1] at hh
  · rintro ⟨he, hv⟩
    refine ⟨he, ?_⟩
    intro j hj
    by_cases hl : j < u.length
    · rw [take_balance_eq_of_length_le δ u v hl.le]
      have := hu.2 j hl
      omega
    · have he' : j = u.length + (j - u.length) := by omega
      rw [he', balance_take_add, ← add_assoc, hu.1]
      simp at hj
      exact hv _ (by omega)

theorem firstHit_cons {δ : α → ℤ} {x : α} {h k : ℤ} {v : List α} :
    FirstHit δ h k (x :: v) ↔ k < h ∧ FirstHit δ (h + δ x) k v := by
  simp only [FirstHit, balance_cons, List.length_cons, ← add_assoc]
  constructor
  · rintro ⟨he, hw⟩
    refine ⟨by simpa using hw 0 (by omega), he, ?_⟩
    intro j hj
    have hh := hw (j+1) (by omega)
    simpa [← add_assoc] using hh
  · rintro ⟨hh, he, hv⟩
    refine ⟨he, ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hh
    | succ j => simpa [← add_assoc] using hv j (by omega)

theorem firstHit_nil {δ : α → ℤ} {h k : ℤ} :
    FirstHit δ h k [] ↔ h = k := by
  simp [FirstHit]

end Word
end A284778

namespace A284778

inductive Step
  | up | flat | down
  deriving DecidableEq

def Step.delta : Step → ℤ
  | .up => 1
  | .flat => 0
  | .down => -1

theorem Step.delta_bound (x : Step) : -1 ≤ x.delta := by
  cases x <;> decide

abbrev Excursion (w : List Step) := Word.Path Step.delta 0 0 w

def Normalized (n : ℕ) :=
  {w : ℕ × ℕ × List Step // w.1 + w.2.1 + 1 + w.2.2.length = n ∧
    Word.Path Step.delta (w.1 + w.2.1 : ℕ) 0 w.2.2}

mutual

inductive Riordan : Type
  | empty : Riordan
  | wrap (inside : Motzkin) (tail : Riordan) : Riordan

inductive Motzkin : Type
  | single (front : Riordan) : Motzkin
  | join (front : Riordan) (tail : Motzkin) : Motzkin

end

mutual

def Riordan.word : Riordan → List Step
  | .empty => []
  | .wrap inside tail => .up :: inside.word ++ .down :: tail.word

def Motzkin.word : Motzkin → List Step
  | .single front => front.word
  | .join front tail => front.word ++ .flat :: tail.word

end

def Motzkin.arity : Motzkin → ℕ
  | .single _ => 1
  | .join _ tail => tail.arity + 1

theorem Motzkin.arity_pos (m : Motzkin) : 0 < m.arity := by
  cases m <;> simp [arity]

mutual

def Riordan.preorder : Riordan → List ℕ
  | .empty => [0]
  | .wrap inside tail => (inside.arity + 1) :: inside.preorder ++ tail.preorder

def Motzkin.preorder : Motzkin → List ℕ
  | .single front => front.preorder
  | .join front tail => front.preorder ++ tail.preorder

end

mutual

theorem Riordan.preorder_length (r : Riordan) :
    r.preorder.length = r.word.length + 1 := by
  cases r with
  | empty => rfl
  | wrap inside tail =>
    simp only [Riordan.preorder, Riordan.word, List.length_append, List.length_cons,
      Motzkin.preorder_length inside, Riordan.preorder_length tail]
    omega

theorem Motzkin.preorder_length (m : Motzkin) :
    m.preorder.length = m.word.length + 1 := by
  cases m with
  | single front => exact Riordan.preorder_length front
  | join front tail =>
    simp only [Motzkin.preorder, Motzkin.word, List.length_append, List.length_cons,
      Riordan.preorder_length front, Motzkin.preorder_length tail]
    omega

end

abbrev Code := Riordan × Motzkin × Riordan

def Code.size (c : Code) : ℕ := c.1.word.length + c.2.1.word.length + c.2.2.word.length

def Code.preorder (c : Code) : List ℕ :=
  (c.2.1.arity + 2) :: c.1.preorder ++ c.2.1.preorder ++ c.2.2.preorder

theorem Code.preorder_length (c : Code) : c.preorder.length = c.size + 4 := by
  simp only [preorder, size, List.length_cons, List.length_append, Riordan.preorder_length,
    Motzkin.preorder_length]
  omega

end A284778

namespace A284778

def degreeDelta (d : ℕ) : ℤ := (d : ℤ) - 1

theorem degreeDelta_bound (d : ℕ) : -1 ≤ degreeDelta d := by
  unfold degreeDelta
  omega

abbrev Forest (k : ℕ) (w : List ℕ) := Word.FirstHit degreeDelta (k : ℤ) 0 w

theorem shift_firstHit {α : Type} {δ : α → ℤ} {h k : ℤ} {w : List α} (c : ℤ) :
    Word.FirstHit δ (h+c) (k+c) w ↔ Word.FirstHit δ h k w := by
  constructor <;> rintro ⟨he,hp⟩
  · exact ⟨by omega, fun j hj => by have := hp j hj; omega⟩
  · exact ⟨by omega, fun j hj => by have := hp j hj; omega⟩

theorem forest_empty {w : List ℕ} (h : Forest 0 w) : w = [] := by
  cases w with
  | nil => rfl
  | cons d w =>
    have := (Word.firstHit_cons.mp h).1
    omega

mutual

theorem Riordan.firstHit (r : Riordan) : Forest 1 r.preorder := by
  cases r with
  | empty =>
    simp [Riordan.preorder, Forest, Word.firstHit_cons, Word.firstHit_nil, degreeDelta]
  | wrap m r =>
    rw [Riordan.preorder]
    apply Word.firstHit_cons.mpr
    refine ⟨by decide, ?_⟩
    have hm := (shift_firstHit (w := m.preorder) 1).mpr m.firstHit
    have he : (1 : ℤ) + degreeDelta (m.arity+1) = (m.arity : ℤ) + 1 := by
      simp [degreeDelta, Int.add_comm]
    change Word.FirstHit degreeDelta ((1 : ℤ) + degreeDelta (m.arity+1)) 0 _
    rw [he]
    exact (Word.firstHit_append hm (by decide : (0 : ℤ) < 0 + 1)).mpr r.firstHit

theorem Motzkin.firstHit (m : Motzkin) : Forest m.arity m.preorder := by
  cases m with
  | single r => exact r.firstHit
  | join r m =>
    rw [Motzkin.preorder]
    have hr := (shift_firstHit (w := r.preorder) (m.arity : ℤ)).mpr r.firstHit
    have hm : Word.FirstHit degreeDelta (0 + (m.arity : ℤ)) 0 m.preorder := by simpa using m.firstHit
    have h := (Word.firstHit_append hr (by have := m.arity_pos; omega : (0 : ℤ) < 0 + (m.arity : ℤ))).mpr hm
    simpa only [Forest, Motzkin.arity, Int.natCast_add, Int.natCast_one, add_comm] using h

end

mutual

theorem Riordan.noUnary (r : Riordan) : 1 ∉ r.preorder := by
  cases r with
  | empty => decide
  | wrap m r =>
    simp only [Riordan.preorder, List.mem_cons, List.mem_append]
    have hm := m.noUnary
    have hr := r.noUnary
    have hp : 1 ≠ m.arity + 1 := by have := m.arity_pos; omega
    tauto

theorem Motzkin.noUnary (m : Motzkin) : 1 ∉ m.preorder := by
  cases m with
  | single r => exact r.noUnary
  | join r m =>
    simpa only [Motzkin.preorder, List.mem_append, not_or] using
      And.intro r.noUnary m.noUnary

end

def Motzkin.ofForest (r : Riordan) : List Riordan → Motzkin
  | [] => .single r
  | x :: t => .join r (ofForest x t)

theorem Motzkin.ofForest_arity (r : Riordan) (t : List Riordan) :
    (ofForest r t).arity = t.length + 1 := by
  induction t generalizing r with
  | nil => rfl
  | cons x t ih => simp [ofForest, arity, ih]

theorem Motzkin.ofForest_preorder (r : Riordan) (t : List Riordan) :
    (ofForest r t).preorder = r.preorder ++ t.flatMap Riordan.preorder := by
  induction t generalizing r with
  | nil => simp [ofForest, preorder]
  | cons x t ih => simp [ofForest, preorder, ih]

theorem last_and_middle {L : List Riordan} (hL : 2 ≤ L.length) :
    ∃ (r b : Riordan) (t : List Riordan), L = r :: (t ++ [b]) := by
  cases L with
  | nil => simp at hL
  | cons r L =>
    have hn : L ≠ [] := by intro he; simp [he] at hL
    exact ⟨r, L.getLast hn, L.dropLast, by rw [List.dropLast_append_getLast hn]⟩

theorem parse_forest (w : List ℕ) (k : ℕ) (hw : Forest k w) (hnu : 1 ∉ w) :
    ∃ L : List Riordan, L.length = k ∧ L.flatMap Riordan.preorder = w := by
  classical
  induction w using (measure (fun w : List ℕ => w.length)).wf.induction generalizing k with
  | _ w ih =>
    by_cases hk0 : k = 0
    · subst k
      rw [forest_empty hw]
      exact ⟨[], rfl, rfl⟩
    by_cases hk1 : k = 1
    · subst k
      cases w with
      | nil => simp [Forest, Word.firstHit_nil] at hw
      | cons d t =>
        have ht0 := (Word.firstHit_cons.mp hw).2
        have ht : Forest d t := by
          have h : (1 : ℤ) + degreeDelta d = d := by unfold degreeDelta; omega
          change Word.FirstHit degreeDelta ((1 : ℤ) + degreeDelta d) 0 t at ht0
          rwa [h] at ht0
        by_cases hd0 : d = 0
        · subst d
          rw [forest_empty ht]
          exact ⟨[.empty], rfl, rfl⟩
        have hd2 : 2 ≤ d := by
          have : d ≠ 1 := by rintro rfl; exact hnu (by simp)
          omega
        obtain ⟨L,hLa,hLb⟩ := ih t (by change t.length < (d::t).length; simp) d ht
          (fun hh => hnu (List.mem_cons_of_mem _ hh))
        obtain ⟨r,b,s,he⟩ := last_and_middle (L := L) (by omega)
        have hlen : s.length + 2 = d := by simpa [he] using hLa
        refine ⟨[Riordan.wrap (Motzkin.ofForest r s) b], rfl, ?_⟩
        rw [he, List.flatMap_cons, List.flatMap_append] at hLb
        simp [Riordan.preorder, Motzkin.ofForest_arity, Motzkin.ofForest_preorder,
          hlen, List.append_assoc] at hLb ⊢
        exact hLb
    have hk : 2 ≤ k := by omega
    have hwz : (k : ℤ) + Word.balance degreeDelta w = 0 := hw.1
    obtain ⟨u,v,he,hu⟩ := Word.firstHit_split degreeDelta_bound
      (w := w) (h := (k : ℤ)) (k := (k : ℤ)-1) (by omega) (by omega)
    have huv : u ≠ [] := by
      intro he
      rw [he, Word.firstHit_nil] at hu
      omega
    have hvv : v ≠ [] := by
      intro hev
      have hh := (Word.firstHit_append (v := v) hu (by omega : (0 : ℤ) < (k : ℤ)-1)).mp
        (he ▸ hw)
      rw [hev, Word.firstHit_nil] at hh
      omega
    have hsum : w.length = u.length + v.length := by simp [he]
    have hul : u.length < w.length := by
      have : 0 < v.length := List.length_pos_iff.mpr hvv
      omega
    have hvl : v.length < w.length := by
      have : 0 < u.length := List.length_pos_iff.mpr huv
      omega
    have hu1 : Forest 1 u := by
      apply (shift_firstHit ((k : ℤ)-1)).mp
      have h : (1 : ℤ) + ((k : ℤ)-1) = k := by omega
      simpa [h] using hu
    have hv : Forest (k-1) v := by
      have hh := (Word.firstHit_append (v := v) hu (by omega : (0 : ℤ) < (k : ℤ)-1)).mp
        (he ▸ hw)
      simpa [Forest, Int.natCast_sub (by omega : 1 ≤ k)] using hh
    obtain ⟨Lu,hLua,hLub⟩ := ih u hul 1 hu1 (by rw [he] at hnu; exact fun hh => hnu (by simp [hh]))
    obtain ⟨Lv,hLva,hLvb⟩ := ih v hvl (k-1) hv (by rw [he] at hnu; exact fun hh => hnu (by simp [hh]))
    exact ⟨Lu ++ Lv, by simp [hLua,hLva]; omega, by simpa [hLub,hLvb] using he.symm⟩

theorem Motzkin.preorder_eq_of_short (K : ℕ)
    (hinj : ∀ (r r' : Riordan), r.preorder.length < K → r.preorder = r'.preorder → r = r')
    (m m' : Motzkin) (hm : m.preorder.length < K) (ha : m.arity = m'.arity)
    (he : m.preorder = m'.preorder) : m = m' := by
  induction m using (measure (fun m : Motzkin => m.arity)).wf.induction generalizing m' with
  | _ m ih =>
    cases m with
    | single r =>
      cases m' with
      | single r' => exact congrArg Motzkin.single (hinj r r' hm he)
      | join r' t => have := t.arity_pos; simp [arity] at ha; omega
    | join r t =>
      cases m' with
      | single r' => have := t.arity_pos; simp [arity] at ha; omega
      | join r' t' =>
        rw [Motzkin.preorder, Motzkin.preorder] at he
        obtain ⟨hr, ht⟩ := Word.firstHit_unique he r.firstHit r'.firstHit
        have hlen : r.preorder.length + t.preorder.length < K := by
          simpa [Motzkin.preorder] using hm
        have hj : r = r' := hinj r r' (by omega) hr
        have hk : t = t' := ih t (show t.arity < (Motzkin.join r t).arity from by
          simp [arity]) t' (by omega) (by simpa [arity] using ha) ht
        cases hj
        cases hk
        rfl

theorem Riordan.preorder_inj (r r' : Riordan) (he : r.preorder = r'.preorder) : r = r' := by
  induction r using (measure (fun r : Riordan => r.preorder.length)).wf.induction
    generalizing r' with
  | _ r ih =>
    cases r with
    | empty =>
      cases r' with
      | empty => rfl
      | wrap m t => simp [Riordan.preorder] at he
    | wrap m t =>
      cases r' with
      | empty => simp [Riordan.preorder] at he
      | wrap m' t' =>
        simp only [Riordan.preorder] at he
        have hj := List.cons.inj he
        have hhead := hj.1
        have ha : m.arity = m'.arity := by omega
        have hfirst := (shift_firstHit (w := m.preorder) 1).mpr m.firstHit
        have hfirst' := (shift_firstHit (w := m'.preorder) 1).mpr m'.firstHit
        rw [← ha] at hfirst'
        obtain ⟨hm,ht⟩ := Word.firstHit_unique hj.2 hfirst hfirst'
        have hsize : (Riordan.wrap m t).preorder.length =
            m.preorder.length + t.preorder.length + 1 := by simp [Riordan.preorder]
        have hmt : m = m' := m.preorder_eq_of_short ((Riordan.wrap m t).preorder.length)
          (fun a b hl hh => ih a hl b hh) m' (by omega) ha hm
        have htt : t = t' := ih t (show t.preorder.length < (Riordan.wrap m t).preorder.length by omega) t' ht
        cases hmt
        cases htt
        rfl

theorem Code.preorder_inj {c c' : Code} (he : c.preorder = c'.preorder) : c = c' := by
  rcases c with ⟨a,m,b⟩
  rcases c' with ⟨a',m',b'⟩
  simp only [Code.preorder] at he
  rw [List.append_assoc, List.append_assoc] at he
  have hh := List.cons.inj he
  have hhead := hh.1
  have ha : m.arity = m'.arity := by omega
  obtain ⟨hfirst, htail⟩ := Word.firstHit_unique hh.2 a.firstHit a'.firstHit
  have hmid' : Forest m.arity m'.preorder := by simpa [ha] using m'.firstHit
  obtain ⟨hm,hb⟩ := Word.firstHit_unique htail m.firstHit hmid'
  have hj := a.preorder_inj a' hfirst
  have hk := m.preorder_eq_of_short (m.preorder.length+1) (fun r r' _ => r.preorder_inj r')
    m' (by omega) ha hm
  have hl := b.preorder_inj b' hb
  cases hj
  cases hk
  cases hl
  rfl

theorem balance_degree (w : List ℕ) :
    Word.balance degreeDelta w = (w.sum : ℤ) - w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [Word.balance_cons, degreeDelta, ih, List.sum_cons, Int.natCast_add,
      List.length_cons, Int.natCast_succ]
    omega

theorem forest_iff (k : ℕ) (w : List ℕ) :
    Forest k w ↔ w.sum + k = w.length ∧
      ∀ j < w.length, j < (w.take j).sum + k := by
  constructor
  · rintro ⟨he,hp⟩
    rw [balance_degree] at he
    refine ⟨by omega, fun j hj => ?_⟩
    have hh := hp j hj
    rw [balance_degree, List.length_take_of_le hj.le] at hh
    omega
  · rintro ⟨he,hp⟩
    constructor
    · rw [balance_degree]
      omega
    · intro j hj
      rw [balance_degree, List.length_take_of_le hj.le]
      have := hp j hj
      omega

def Preorder (n : ℕ) :=
  {w : List ℕ // w.length = n+3 ∧ 3 ≤ w.headD 0 ∧ 1 ∉ w.tail ∧
    w.sum = n+2 ∧ ∀ j < n+3, j ≤ (w.take j).sum}

def SizedCode (n : ℕ) := {c : Code // c.size+1 = n}

theorem Code.isPreorder (c : Code) {n : ℕ} (hs : c.size+1 = n) :
    c.preorder.length = n+3 ∧ 3 ≤ c.preorder.headD 0 ∧ 1 ∉ c.preorder.tail ∧
      c.preorder.sum = n+2 ∧ ∀ j < n+3, j ≤ (c.preorder.take j).sum := by
  have hlen := c.preorder_length
  have hsize : c.preorder.length = n+3 := by omega
  obtain ⟨r,m,t⟩ := c
  have hm := (shift_firstHit (w := m.preorder) 1).mpr m.firstHit
  have hpos : (0 : ℤ) < 0+1 := by decide
  have hmrt := (Word.firstHit_append hm hpos).mpr t.firstHit
  have hr := (shift_firstHit (w := r.preorder) (m.arity+1 : ℤ)).mpr r.firstHit
  have hpos' : (0 : ℤ) < 0+(m.arity+1 : ℤ) := by omega
  have hmrt' : Word.FirstHit degreeDelta (0+(m.arity+1 : ℤ)) 0 (m.preorder ++ t.preorder) := by
    simpa [Int.add_comm] using hmrt
  have htail := (Word.firstHit_append hr hpos').mpr hmrt'
  have hist : Forest 1 (Code.preorder (r,m,t)) := by
    change Word.FirstHit degreeDelta (1:ℤ) 0 ((m.arity+2) :: (r.preorder ++ m.preorder ++ t.preorder))
    rw [Word.firstHit_cons]
    refine ⟨by decide, ?_⟩
    have he : (1:ℤ)+degreeDelta (m.arity+2) = 1+(m.arity+1:ℤ) := by
      unfold degreeDelta
      omega
    rw [he,List.append_assoc]
    exact htail
  obtain ⟨he,hp⟩ := (forest_iff _ _).mp hist
  refine ⟨hsize, ?_, ?_, by omega, ?_⟩
  · have := m.arity_pos
    simp [Code.preorder]
    omega
  · simpa [Code.preorder, List.mem_append, not_or] using And.intro r.noUnary (And.intro m.noUnary t.noUnary)
  · intro j hj
    have := hp j (by omega)
    omega

theorem preorder_read {n : ℕ} (w : Preorder n) :
    ∃ c : SizedCode n, c.val.preorder = w.val := by
  obtain ⟨w, hlen, hhead, hno, hsum, hp⟩ := w
  cases w with
  | nil => simp at hlen
  | cons d rest =>
    have hd : 3 ≤ d := hhead
    have hf : Forest 1 (d::rest) := (forest_iff _ _).mpr
      ⟨by omega, fun j hj => by have := hp j (by omega); omega⟩
    have hrest := (Word.firstHit_cons.mp hf).2
    change Word.FirstHit degreeDelta ((1:ℤ)+degreeDelta d) 0 rest at hrest
    have he : (1:ℤ)+degreeDelta d = d := by unfold degreeDelta; omega
    rw [he] at hrest
    obtain ⟨L,hL,hpre⟩ := parse_forest rest d hrest hno
    obtain ⟨r,t,s,hrts⟩ := last_and_middle (L := L) (by omega)
    have hmid : 0 < s.length := by simp [hrts] at hL; omega
    cases s with
    | nil => simp at hmid
    | cons m s =>
      let c : Code := (r, Motzkin.ofForest m s, t)
      have hseq : c.preorder = d :: rest := by
        have ha : (Motzkin.ofForest m s).arity + 2 = d := by
          simp [hrts] at hL
          simp [Motzkin.ofForest_arity]
          omega
        rw [hrts, List.flatMap_cons, List.flatMap_append, List.flatMap_cons] at hpre
        simp [c, Code.preorder, ha, Motzkin.ofForest_preorder, ← hpre, List.append_assoc]
      have hc : c.size+1 = n := by
        have := c.preorder_length
        rw [hseq] at this
        omega
      exact ⟨⟨c,hc⟩,hseq⟩

noncomputable def codeEquivPreorder (n : ℕ) : SizedCode n ≃ Preorder n :=
  Equiv.ofBijective (fun c => ⟨c.val.preorder,c.val.isPreorder c.property⟩)
    ⟨fun _ _ h => Subtype.ext (Code.preorder_inj (congrArg Subtype.val h)),
      fun w => by obtain ⟨c,hc⟩ := preorder_read w; exact ⟨c,Subtype.ext hc⟩⟩

end A284778

namespace A284778

open Word

theorem excursion_at {w : List Step} (h : Excursion w) {c : ℤ} (hc : 0 ≤ c) :
    Path Step.delta c c w := by
  refine ⟨by have := h.1; omega, ?_⟩
  intro j hj
  have := h.2 j hj
  omega

theorem firstHit_isPath {α : Type} {δ : α → ℤ} {w : List α} {h k : ℤ}
    (hf : FirstHit δ h k w) (hk : 0 ≤ k) : Path δ h k w := by
  refine ⟨hf.1, fun j hj => ?_⟩
  rcases Nat.lt_or_eq_of_le hj with hl | rfl
  · have := hf.2 j hl
    omega
  · rw [List.take_length, hf.1]
    exact hk

theorem firstHit_close {w : List Step} (h : Excursion w) :
    FirstHit Step.delta 1 0 (w ++ [.down]) := by
  refine ⟨?_, ?_⟩
  · have he := h.1
    simp only [Word.balance_append, Word.balance_cons, Word.balance_nil, Step.delta, add_zero]
    omega
  · intro j hj
    have hl : j ≤ w.length := by simp at hj; omega
    rw [Word.take_balance_eq_of_length_le Step.delta _ _ hl]
    have := h.2 j hl
    omega

theorem firstHit_unclose {w : List Step} (h : FirstHit Step.delta 1 0 w) :
    ∃ p, w = p ++ [.down] ∧ Excursion p := by
  have hw : w ≠ [] := by
    intro he
    rw [he, Word.firstHit_nil] at h
    omega
  let p := w.dropLast
  let s := w.getLast hw
  have hs : p ++ [s] = w := List.dropLast_append_getLast hw
  have hlen : p.length < w.length := by
    rw [← hs, List.length_append]
    simp
  have hp : ∀ j ≤ p.length, 0 ≤ Word.balance Step.delta (p.take j) := by
    intro j hj
    have hpos := h.2 j (by omega)
    rw [← hs, Word.take_balance_eq_of_length_le Step.delta p _ hj] at hpos
    omega
  have hlast := h.1
  have hp0 := hp p.length le_rfl
  rw [List.take_length] at hp0
  rw [← hs] at hlast
  simp only [Word.balance_append, Word.balance_cons, Word.balance_nil, add_zero] at hlast
  have hsd : s = .down := by
    have hneg : s.delta < 0 := by omega
    cases he : s <;> rw [he,Step.delta] at hneg <;> first | exact he | omega
  refine ⟨p, by simpa only [hsd] using hs.symm, ?_⟩
  rw [hsd, Step.delta] at hlast
  exact ⟨by omega, fun j hj => by simpa using hp j hj⟩

theorem wrap_excursion {p q : List Step} (hp : Excursion p) (hq : Excursion q) :
    Excursion (.up :: p ++ .down :: q) := by
  change Word.Path Step.delta 0 0 (.up :: (p ++ .down :: q))
  rw [Word.path_cons]
  refine ⟨by decide, ?_⟩
  change Word.Path Step.delta 1 0 (p ++ .down :: q)
  have hc : p ++ .down :: q = (p ++ [.down]) ++ q := by simp [List.append_assoc]
  rw [hc]
  exact (Word.path_append (u := p ++ [Step.down]) (v := q) (firstHit_close hp).1).mpr
    ⟨firstHit_isPath (firstHit_close hp) (by decide),hq⟩

mutual

theorem Riordan.isExcursion (r : Riordan) : Excursion r.word := by
  cases r with
  | empty => exact Word.path_nil.mpr ⟨rfl,by decide⟩
  | wrap m t => exact wrap_excursion m.isExcursion t.isExcursion

theorem Motzkin.isExcursion (m : Motzkin) : Excursion m.word := by
  cases m with
  | single r => exact r.isExcursion
  | join r t =>
    rw [Excursion, Motzkin.word, Word.path_append r.isExcursion.1, Word.path_cons]
    exact ⟨r.isExcursion,by decide,t.isExcursion⟩

end

def Motzkin.prependWrap (inside : Motzkin) : Motzkin → Motzkin
  | .single r => .single (.wrap inside r)
  | .join r t => .join (.wrap inside r) t

theorem Motzkin.prependWrap_word (inside suffix : Motzkin) :
    (inside.prependWrap suffix).word = .up :: inside.word ++ .down :: suffix.word := by
  cases suffix <;> simp [prependWrap, Motzkin.word, Riordan.word, List.append_assoc]

inductive MotzkinView
  | nil
  | flat (rest : Motzkin)
  | wrap (inside rest : Motzkin)

def MotzkinView.encode : MotzkinView → Motzkin
  | .nil => .single .empty
  | .flat rest => .join .empty rest
  | .wrap inside rest => inside.prependWrap rest

def Motzkin.view : Motzkin → MotzkinView
  | .single .empty => .nil
  | .single (.wrap m r) => .wrap m (.single r)
  | .join .empty t => .flat t
  | .join (.wrap m r) t => .wrap m (.join r t)

theorem Motzkin.encode_view (m : Motzkin) : m.view.encode = m := by
  cases m with
  | single r => cases r <;> rfl
  | join r t => cases r <;> rfl

theorem read_excursion (w : List Step) (hw : Excursion w) :
    ∃ m : Motzkin, m.word = w := by
  induction w using (measure (fun w : List Step => w.length)).wf.induction with
  | _ w ih =>
    cases w with
    | nil => exact ⟨.single .empty,rfl⟩
    | cons s t =>
      have ht := (Word.path_cons.mp hw).2
      cases s with
      | flat =>
        obtain ⟨m,hm⟩ := ih t (show t.length < t.length+1 by omega) ht
        exact ⟨.join .empty m, by simp [Motzkin.word,Riordan.word,hm]⟩
      | down =>
        have h := ht.2 0 (by omega)
        simp [Step.delta] at h
      | up =>
        change Word.Path Step.delta 1 0 t at ht
        have ht0 := ht.1
        obtain ⟨u,z,he,hu⟩ := Word.firstHit_split Step.delta_bound
          (w := t) (h := 1) (k := 0) (by decide) (by omega)
        have hz : Excursion z := ((Word.path_append hu.1).mp (he ▸ ht)).2
        obtain ⟨p,hp,hexc⟩ := firstHit_unclose hu
        have hlen : t.length = p.length + 1 + z.length := by simp [he,hp]; omega
        obtain ⟨m,hm⟩ := ih p (show p.length < t.length+1 by omega) hexc
        obtain ⟨v,hv⟩ := ih z (show z.length < t.length+1 by omega) hz
        refine ⟨m.prependWrap v,?_⟩
        rw [Motzkin.prependWrap_word,hm,hv,he,hp,List.append_assoc]
        rfl

theorem Motzkin.word_inj (m m' : Motzkin) (he : m.word = m'.word) : m = m' := by
  induction m using (measure (fun m : Motzkin => m.word.length)).wf.induction
    generalizing m' with
  | _ m ih =>
    have hm := m.encode_view
    have hm' := m'.encode_view
    cases hview : m.view <;> cases hview' : m'.view <;>
      rw [hview] at hm <;> rw [hview'] at hm' <;>
      rw [← hm,← hm'] at he ⊢ <;>
      simp only [MotzkinView.encode, Motzkin.prependWrap_word, Motzkin.word,
        Riordan.word, List.nil_append] at he ⊢
    all_goals try contradiction
    all_goals try (exfalso; exact Step.noConfusion (List.cons.inj he).1)
    · rename_i r r'
      have h := List.cons.inj he
      have hlen : m.word.length = r.word.length+1 := by
        rw [← hm]; simp [MotzkinView.encode, Motzkin.word, Riordan.word]
      exact congrArg (Motzkin.join .empty) (ih r (show r.word.length < m.word.length by omega) r' h.2)
    · rename_i p r p' r'
      have h : p.word ++ [.down] ++ r.word = p'.word ++ [.down] ++ r'.word := by
        simpa [List.append_assoc] using (List.cons.inj he).2
      obtain ⟨hp,hr⟩ := Word.firstHit_unique h (firstHit_close p.isExcursion)
        (firstHit_close p'.isExcursion)
      have hp' := List.append_cancel_right hp
      have hlen : m.word.length = p.word.length + r.word.length + 2 := by
        rw [← hm]; simp [MotzkinView.encode, Motzkin.prependWrap_word]; omega
      have hu := ih p (show p.word.length < m.word.length by omega) p' hp'
      have hv := ih r (show r.word.length < m.word.length by omega) r' hr
      rw [hu,hv]

end A284778

namespace A284778

open Word

def segmentWord (p : Motzkin) : List Motzkin → List Step
  | [] => p.word
  | q :: t => (p.word ++ [.down]) ++ segmentWord q t

def piecesWord : List Motzkin → List Step
  | [] => []
  | p::t => segmentWord p t

def pieceLength (t : List Motzkin) : ℕ := (t.map fun p => p.word.length).sum

theorem pieceLength_append (s t : List Motzkin) :
    pieceLength (s++t) = pieceLength s + pieceLength t := by simp [pieceLength]

theorem pieceLength_cons (p : Motzkin) (t : List Motzkin) :
    pieceLength (p::t) = p.word.length + pieceLength t := rfl

theorem segmentWord_length (p : Motzkin) (t : List Motzkin) :
    (segmentWord p t).length = pieceLength (p::t) + t.length := by
  induction t generalizing p with
  | nil => simp [segmentWord,pieceLength,List.sum_cons]
  | cons q t ih =>
    rw [segmentWord,List.length_append,List.length_append,ih]
    simp only [pieceLength_cons,List.length_cons,List.length_nil]
    omega

theorem firstHit_close_at (p : Motzkin) (k : ℕ) :
    FirstHit Step.delta ((k:ℤ)+1) (k:ℤ) (p.word ++ [.down]) := by
  have h := (shift_firstHit (k:ℤ)).mpr (firstHit_close p.isExcursion)
  simpa [Int.add_comm] using h

theorem segmentWord_path (p : Motzkin) (t : List Motzkin) :
    Path Step.delta (t.length : ℤ) 0 (segmentWord p t) := by
  induction t generalizing p with
  | nil => exact p.isExcursion
  | cons q t ih =>
    rw [segmentWord,List.length_cons,Int.natCast_succ]
    rw [Word.path_append (firstHit_close_at p t.length).1]
    exact ⟨firstHit_isPath (firstHit_close_at p t.length) (by omega),ih q⟩

theorem read_segments (k : ℕ) (w : List Step) (h : Path Step.delta (k:ℤ) 0 w) :
    ∃ p t, t.length = k ∧ segmentWord p t = w := by
  induction k generalizing w with
  | zero => obtain ⟨p,hp⟩ := read_excursion w h; exact ⟨p,[],rfl,hp⟩
  | succ k ih =>
    have he := h.1
    have hk : ((k:ℤ)+1) + Word.balance Step.delta w = 0 := by
      simpa only [Int.natCast_succ] using he
    obtain ⟨u,v,hw,hu⟩ := Word.firstHit_split Step.delta_bound
      (w := w) (h := (k:ℤ)+1) (k := (k:ℤ)) (by omega) (by omega)
    have hpath : Path Step.delta ((k:ℤ)+1) 0 (u++v) := by
      simpa [Int.natCast_succ,hw] using h
    have hv := ((Word.path_append hu.1).mp hpath).2
    have hu' : FirstHit Step.delta 1 0 u := (shift_firstHit (k:ℤ)).mp
      (by simpa [Int.add_comm] using hu)
    obtain ⟨q,hq,hqe⟩ := firstHit_unclose hu'
    obtain ⟨p,hp⟩ := read_excursion q hqe
    obtain ⟨m,t,ht,hm⟩ := ih v hv
    refine ⟨p,m::t,by simp [ht],?_⟩
    rw [segmentWord,hp,hm,hw,hq]

theorem segmentWord_inj {p q : Motzkin} {s t : List Motzkin}
    (ht : s.length = t.length) (he : segmentWord p s = segmentWord q t) :
    p=q ∧ s=t := by
  induction s generalizing p q t with
  | nil =>
    cases t with
    | nil => exact ⟨p.word_inj q he,rfl⟩
    | cons z t => simp at ht
  | cons x s ih =>
    cases t with
    | nil => simp at ht
    | cons y t =>
      have hh : s.length = t.length := by simpa using ht
      rw [segmentWord,segmentWord] at he
      have hq := firstHit_close_at q t.length
      rw [← hh] at hq
      obtain ⟨hp,hv⟩ := Word.firstHit_unique he (firstHit_close_at p s.length) hq
      obtain ⟨hxy,hst⟩ := ih hh hv
      exact ⟨p.word_inj q (List.append_cancel_right hp),by rw [hxy,hst]⟩

theorem piecesWord_inj {s t : List Motzkin} (h : s.length = t.length)
    (he : piecesWord s = piecesWord t) : s = t := by
  cases s with
  | nil => cases t; rfl; simp at h
  | cons p s =>
    cases t with
    | nil => simp at h
    | cons q t =>
      obtain ⟨hp,hs⟩ := segmentWord_inj (by simpa using h) he
      rw [hp,hs]

def Riordan.blocks : Riordan → List Motzkin
  | .empty => []
  | .wrap m r => m :: r.blocks

def Riordan.fromBlocks : List Motzkin → Riordan
  | [] => .empty
  | m::t => .wrap m (fromBlocks t)

@[simp] theorem Riordan.blocks_fromBlocks (t : List Motzkin) :
    (Riordan.fromBlocks t).blocks = t := by
  induction t with
  | nil => rfl
  | cons m t ih => simp [fromBlocks,blocks,ih]

@[simp] theorem Riordan.fromBlocks_blocks (r : Riordan) : Riordan.fromBlocks r.blocks = r := by
  cases r with
  | empty => rfl
  | wrap m t => simp [blocks,fromBlocks,fromBlocks_blocks t]

theorem Riordan.word_length_blocks (r : Riordan) :
    r.word.length = pieceLength r.blocks + 2 * r.blocks.length := by
  cases r with
  | empty => rfl
  | wrap m t =>
    simp only [Riordan.word,Riordan.blocks,pieceLength_cons,List.length_cons,
      List.length_append,Riordan.word_length_blocks t]
    omega

def Code.parts (c : Code) : List Motzkin := c.1.blocks ++ c.2.1 :: c.2.2.blocks

theorem Code.parts_length (c : Code) : c.parts.length = c.1.blocks.length + c.2.2.blocks.length + 1 := by
  simp [parts]
  omega

theorem Code.parts_ne_nil (c : Code) : c.parts ≠ [] := by
  have := c.parts_length
  intro h
  simp [h] at this

theorem Code.path (c : Code) :
    Word.Path Step.delta ((c.1.blocks.length + c.2.2.blocks.length : ℕ) : ℤ) 0 (piecesWord c.parts) := by
  obtain ⟨p,t,ht⟩ := List.exists_cons_of_ne_nil c.parts_ne_nil
  have hlen : t.length = c.1.blocks.length + c.2.2.blocks.length := by
    have := c.parts_length
    rw [ht,List.length_cons] at this
    omega
  simpa [ht,piecesWord,hlen] using segmentWord_path p t

theorem Code.norm_length (c : Code) :
    c.1.blocks.length + c.2.2.blocks.length + 1 + (piecesWord c.parts).length = c.size + 1 := by
  obtain ⟨p,t,ht⟩ := List.exists_cons_of_ne_nil c.parts_ne_nil
  have hlen : t.length = c.1.blocks.length + c.2.2.blocks.length := by
    have := c.parts_length
    rw [ht,List.length_cons] at this
    omega
  have hh : (piecesWord c.parts).length = pieceLength c.parts + t.length := by
    rw [ht,piecesWord,segmentWord_length]
  rw [hh,hlen]
  unfold Code.size
  simp only [Riordan.word_length_blocks,Code.parts,pieceLength_append,pieceLength_cons]
  omega

def Code.normTuple (c : Code) : ℕ × ℕ × List Step :=
  (c.1.blocks.length, c.2.2.blocks.length, piecesWord c.parts)

theorem Code.normTuple_inj {c c' : Code} (h : c.normTuple = c'.normTuple) : c=c' := by
  obtain ⟨r,m,t⟩ := c
  obtain ⟨r',m',t'⟩ := c'
  change (r.blocks.length,t.blocks.length,piecesWord (Code.parts (r,m,t))) =
    (r'.blocks.length,t'.blocks.length,piecesWord (Code.parts (r',m',t'))) at h
  obtain ⟨hl,hstep⟩ := Prod.mk.inj h
  obtain ⟨hr,hp⟩ := Prod.mk.inj hstep
  have hc : (Code.parts (r,m,t)) = (Code.parts (r',m',t')) :=
    piecesWord_inj (by simp only [Code.parts_length]; omega) hp
  change r.blocks ++ m :: t.blocks = r'.blocks ++ m' :: t'.blocks at hc
  have hpref := congrArg (List.take r.blocks.length) hc
  rw [List.take_append_of_le_length le_rfl,List.take_length,hl,
    List.take_append_of_le_length le_rfl,List.take_length] at hpref
  have hsuf := List.append_cancel_left (hpref ▸ hc)
  obtain ⟨hm,ht⟩ := List.cons.inj hsuf
  have hh : r=r' := by simpa using congrArg Riordan.fromBlocks hpref
  have hh' : t=t' := by simpa using congrArg Riordan.fromBlocks ht
  cases hh
  cases hm
  cases hh'
  rfl

theorem read_normalized {n : ℕ} (w : Normalized n) :
    ∃ c : SizedCode n, c.val.normTuple = w.val := by
  rcases w with ⟨⟨b,a,w⟩, hlen, hp⟩
  change b+a+1+w.length=n at hlen
  change Word.Path Step.delta ((b+a : ℕ) : ℤ) 0 w at hp
  obtain ⟨p,t,ht,he⟩ := read_segments (b+a) w hp
  let all := p :: t
  have hall : all.length = b+a+1 := by simp [all,ht]
  let left := all.take b
  have hleft : left.length = b := List.length_take_of_le (by omega)
  have hrest : (all.drop b).length = a+1 := by rw [List.length_drop,hall]; omega
  obtain ⟨m,right,hright⟩ := List.exists_cons_of_ne_nil (l := all.drop b) (by intro he; simp [he] at hrest)
  have har : right.length = a := by rw [hright,List.length_cons] at hrest; omega
  have hsplit : all = left ++ m::right := by rw [← hright,List.take_append_drop]
  let c : Code := (.fromBlocks left,m,.fromBlocks right)
  have hc : c.parts = all := by
    simpa [c,Code.parts] using hsplit.symm
  have hce : c.normTuple = (b,a,w) := by
    change (c.1.blocks.length,c.2.2.blocks.length,piecesWord c.parts) = _
    rw [hc]
    simp [c,hleft,har,all,piecesWord,he]
  have hs := c.norm_length
  change c.normTuple.1 + c.normTuple.2.1 + 1 + c.normTuple.2.2.length = _ at hs
  rw [hce] at hs
  change b+a+1+w.length = c.size+1 at hs
  exact ⟨⟨c,hs.symm.trans hlen⟩,hce⟩

noncomputable def codeEquivNormalized (n : ℕ) : SizedCode n ≃ Normalized n :=
  Equiv.ofBijective (fun c => ⟨c.val.normTuple,c.val.norm_length.trans c.property,c.val.path⟩)
    ⟨fun _ _ h => Subtype.ext (Code.normTuple_inj (congrArg Subtype.val h)),
      fun w => by obtain ⟨c,hc⟩ := read_normalized w; exact ⟨c,Subtype.ext hc⟩⟩

end A284778

namespace A284778
namespace RawWalk

abbrev Point := ℤ × ℤ
abbrev Raw := Fin 5

def move (v : Raw) : Point := ![(0,1),(1,0),(1,1),(-1,1),(1,-1)] v

def mark : Step → Raw
  | .up => 2
  | .flat => 1
  | .down => 4

theorem move_mark (s : Step) : move (mark s) = (1, s.delta) := by
  cases s <;> decide

theorem mark_not_v (s : Step) : mark s ≠ 0 := by cases s <;> decide

theorem mark_not_nw (s : Step) : mark s ≠ 3 := by cases s <;> decide

theorem move_v : move 0 = (0,1) := by decide

theorem move_E : move 1 = (1,0) := by decide

theorem move_vert_iff (s : Raw) : move s = (0,1) ↔ s=0 := by decide +revert

theorem move_flat_iff (s : Raw) : move s = (1,0) ↔ s=1 := by decide +revert

abbrev Nonneg (p : Point) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

def Allowed (p : Point) (s : Raw) : Prop :=
  (s = 0 → p.1 ≤ p.2) ∧ (s = 1 → p.2 ≤ p.1)

def Valid (p : Point) : List Raw → Prop
  | [] => Nonneg p
  | a::t => Nonneg p ∧ Allowed p a ∧ Valid (p+move a) t

def finish (p : Point) (w : List Raw) : Point :=
  w.foldl (fun q s => q+move s) p

def points (p : Point) (w : List Raw) : List Point :=
  (w.map move).scanl (·+·) p

def xbalance := Word.balance (fun v : Raw => (move v).1)
def ybalance := Word.balance (fun v : Raw => (move v).2)

theorem finish_cons (p : Point) (s : Raw) (w : List Raw) :
    finish p (s::w) = finish (p+move s) w := rfl

theorem finish_append (p : Point) (u w : List Raw) :
    finish p (u++w) = finish (finish p u) w := by
  simp [finish,List.foldl_append]

theorem points_cons (p : Point) (s : Raw) (w : List Raw) :
    points p (s::w) = p :: points (p+move s) w := by
  simp [points,List.scanl_cons]

theorem finish_x (p : Point) (w : List Raw) : (finish p w).1 = p.1 + xbalance w := by
  induction w generalizing p with
  | nil => exact (Int.add_zero p.1).symm
  | cons s t ih =>
    rw [finish_cons, ih]
    simp only [xbalance,Word.balance_cons,Prod.fst_add]
    omega

theorem finish_y (p : Point) (w : List Raw) : (finish p w).2 = p.2 + ybalance w := by
  induction w generalizing p with
  | nil => exact (Int.add_zero p.2).symm
  | cons s t ih =>
    rw [finish_cons, ih]
    simp only [ybalance,Word.balance_cons,Prod.snd_add]
    omega

theorem valid_start {p : Point} {w : List Raw} (h : Valid p w) : Nonneg p := by
  cases w with
  | nil => exact h
  | cons s t => exact h.1

theorem valid_append (p : Point) (u w : List Raw) :
    Valid p (u++w) ↔ Valid p u ∧ Valid (finish p u) w := by
  induction u using List.rec generalizing p with
  | nil =>
    exact ⟨fun h => ⟨valid_start h,h⟩,And.right⟩
  | cons t u ih =>
    change (Nonneg p ∧ Allowed p t ∧ Valid (p+move t) (u++w)) ↔
      (Nonneg p ∧ Allowed p t ∧ Valid (p+move t) u) ∧ Valid (finish (p+move t) u) w
    rw [ih]
    tauto

theorem points_ne_nil (p : Point) (w : List Raw) : points p w ≠ [] := by
  cases w with
  | nil => simp [points]
  | cons t u => simp [points_cons]

theorem points_last (p : Point) (w : List Raw) :
    (points p w).getLast? = some (finish p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons t u ih =>
    rw [points_cons, finish_cons]
    cases hpt : points (p+move t) u with
    | nil => exact (points_ne_nil _ _ hpt).elim
    | cons r rs =>
      have h := ih (p+move t)
      simpa [hpt] using h

theorem valid_points (p : Point) (w : List Raw) :
    Valid p w ↔ (∀ q ∈ points p w, Nonneg q) ∧
    ∀ q ∈ (points p w).zip (w.map move),
      (q.2 = (0,1) → q.1.1 ≤ q.1.2) ∧ (q.2=(1,0) → q.1.2 ≤ q.1.1) := by
  induction w generalizing p with
  | nil => simp [Valid,points]
  | cons s t ih =>
    rw [points_cons]
    simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, move_vert_iff, move_flat_iff]
    rw [Valid, ih (p+move s)]
    unfold Allowed
    tauto

theorem move_no_nw (s : Raw) :
    s ≠ 3 → 0 ≤ (move s).1 ∧ ((move s).1=0 → 0 < (move s).2) := by decide +revert

theorem all_points_from (p : Point) (w : List Raw) (hw : 3 ∉ w) :
    ∀ q ∈ points p w, p.1 ≤ q.1 ∧ (p.1=q.1 → p.2 ≤ q.2) := by
  induction w generalizing p with
  | nil => simp [points]
  | cons s t ih =>
    rw [points_cons]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Int.le_refl _,fun _ => Int.le_refl _⟩
    have hs : s ≠ 3 := by intro he; exact hw (by simp [he])
    have ht : 3 ∉ t := fun h => hw (List.mem_cons_of_mem _ h)
    obtain ⟨hxd, hyd⟩ := move_no_nw s hs
    obtain ⟨hl,hly⟩ := ih (p+move s) ht q hq
    simp only [Prod.fst_add,Prod.snd_add] at hl hly
    refine ⟨by omega,?_⟩
    intro hh
    have h0 : (move s).1 = 0 := by omega
    have hy := hly (by omega)
    have hpos := hyd h0
    omega

theorem nodup_points (p : Point) (w : List Raw) (hw : 3 ∉ w) :
    (points p w).Nodup := by
  induction w generalizing p with
  | nil => simp [points]
  | cons s t ih =>
    rw [points_cons,List.nodup_cons]
    have hs : s ≠ 3 := by intro he; exact hw (by simp [he])
    have ht : 3 ∉ t := fun h => hw (List.mem_cons_of_mem _ h)
    refine ⟨?_,ih (p+move s) ht⟩
    intro hp
    obtain ⟨hxd,hyd⟩ := move_no_nw s hs
    obtain ⟨hl,hly⟩ := all_points_from (p+move s) t ht p hp
    simp only [Prod.fst_add,Prod.snd_add] at hl hly
    have h0 : (move s).1 = 0 := by omega
    have := hyd h0
    have := hly (by omega)
    omega

end RawWalk
end A284778

namespace A284778
namespace RawWalk

open Word

def stepDeficit (s : Raw) : ℤ := 1 - (move s).1
def deficit := Word.balance stepDeficit

theorem deficit_eq (w : List Raw) : deficit w = (w.length:ℤ) - xbalance w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [deficit,xbalance] at ih ⊢
    simp only [Word.balance_cons,List.length_cons,Int.natCast_succ,stepDeficit]
    omega

theorem stepDeficit_nonneg (s : Raw) : 0 ≤ stepDeficit s := by decide +revert

theorem deficit_nonneg (w : List Raw) : 0 ≤ deficit w := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have := stepDeficit_nonneg a
    change 0 ≤ stepDeficit a + deficit w
    omega

def unmark (s : Raw) : Step := if s=2 then .up else if s=1 then .flat else .down

theorem stepDeficit_zero (s : Raw) : stepDeficit s = 0 → mark (unmark s) = s := by decide +revert

theorem stepDeficit_one (s : Raw) : stepDeficit s = 1 → s = 0 := by decide +revert

theorem deficit_zero (w : List Raw) (h : deficit w = 0) :
    ∃ t : List Step, w = t.map mark := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    change stepDeficit a + deficit w = 0 at h
    have ha := stepDeficit_nonneg a
    have hw := deficit_nonneg w
    obtain ⟨t,ht⟩ := ih (by omega)
    exact ⟨unmark a :: t, by simp [stepDeficit_zero a (by omega),← ht]⟩

theorem deficit_one (w : List Raw) (h : deficit w = 1) :
    ∃ p t : List Step, w = p.map mark ++ 0 :: t.map mark := by
  induction w with
  | nil => simp [deficit] at h
  | cons a w ih =>
    change stepDeficit a + deficit w = 1 at h
    have ha := stepDeficit_nonneg a
    have hw := deficit_nonneg w
    by_cases ha0 : stepDeficit a = 0
    · obtain ⟨p,t,ht⟩ := ih (by omega)
      exact ⟨unmark a :: p,t,by simp [stepDeficit_zero a ha0,← ht]⟩
    · obtain ⟨t,ht⟩ := deficit_zero w (by omega)
      exact ⟨[],t,by simp [stepDeficit_one a (by omega),← ht]⟩

theorem stepDelta_le_one (s : Step) : s.delta ≤ 1 := by cases s <;> decide

theorem xbalance_mark (t : List Step) : xbalance (t.map mark) = t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [xbalance,List.map_cons,Word.balance_cons,move_mark,List.length_cons, Int.natCast_succ]
    have h : Word.balance (fun v : Raw => (move v).1) (t.map mark) = t.length := ih
    omega

theorem ybalance_mark (t : List Step) : ybalance (t.map mark) = Word.balance Step.delta t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change (move (mark a)).2 + ybalance (t.map mark) = a.delta + Word.balance Step.delta t
    rw [move_mark,ih]

theorem finish_mark (x y : ℤ) (t : List Step) :
    finish (x,y) (t.map mark) = (x+(t.length:ℤ),y+Word.balance Step.delta t) := by
  exact Prod.ext (by rw [finish_x,xbalance_mark]) (by rw [finish_y,ybalance_mark])

def ups (k : ℕ) : List Raw := (List.replicate k Step.up).map mark

theorem finish_ups (x y : ℤ) (k : ℕ) :
    finish (x,y) (ups k) = (x+k,y+k) := by
  induction k generalizing x y with
  | zero => simp [ups,finish]
  | succ k ih =>
    change finish ((x,y)+move (mark .up)) (ups k) = _
    rw [move_mark]
    change finish (x+1,y+1) (ups k) = _
    rw [ih]
    exact Prod.ext (by simp; omega) (by simp; omega)

theorem stepBound (w : List Step) : Word.balance Step.delta w ≤ w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have := stepDelta_le_one a
    rw [Word.balance_cons,List.length_cons,Int.natCast_succ]
    omega

theorem allUp (w : List Step) (hw : (w.length:ℤ) ≤ Word.balance Step.delta w) :
    w = List.replicate w.length .up := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hbound := stepBound w
    have hd := stepDelta_le_one a
    rw [List.length_cons,Int.natCast_succ,Word.balance_cons] at hw
    have hu : a = .up := by cases a <;> simp only [Step.delta] at hw <;> first | rfl | omega
    conv_lhs => rw [hu,ih (by omega)]
    rfl

theorem noDown_balance (w : List Step) (hw : .down ∉ w) :
    0 ≤ Word.balance Step.delta w := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha : a ≠ .down := by intro e; exact hw (by simp [e])
    have ht := ih (fun ht => hw (List.mem_cons_of_mem _ ht))
    have hd : 0 ≤ a.delta := by cases a <;> first | decide | contradiction
    rw [Word.balance_cons]
    omega

theorem split_first_down (w : List Step) (hw : .down ∈ w) :
    ∃ l r : List Step, w = l++ .down :: r ∧ .down ∉ l := by
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    by_cases ha : a = .down
    · subst a
      exact ⟨[],w,rfl,by simp⟩
    · have hw : .down ∈ w := (List.mem_cons.mp hw).resolve_left (Ne.symm ha)
      obtain ⟨l,r,h,hl⟩ := ih hw
      exact ⟨a::l,r,by simp [h],by simp [Ne.symm ha,hl]⟩

theorem noFlatUntilDown (x : ℤ) (w : List Step) (h : .down ∉ w)
    (hv : Valid (x,x+1) (w.map mark)) : w = List.replicate w.length .up := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have ha : a ≠ .down := by intro e; exact h (by simp [e])
    have ht : .down ∉ w := fun ht => h (List.mem_cons_of_mem _ ht)
    cases a with
    | down => contradiction
    | flat =>
      have hz := hv.2.1.2 (by decide)
      change x + 1 ≤ x at hz
      omega
    | up =>
      have hr : Valid (x+1,(x+1)+1) (w.map mark) := by
        have := hv.2.2
        rwa [move_mark] at this
      conv_lhs => rw [ih (x+1) ht hr]
      rfl

theorem valid_ups (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    Valid (x,y) (ups k) := by
  induction k generalizing x y with
  | zero => exact ⟨hx,hy⟩
  | succ k ih =>
    change Nonneg (x,y) ∧ Allowed (x,y) (mark .up) ∧ Valid ((x,y)+move (mark .up)) (ups k)
    refine ⟨⟨hx,hy⟩,⟨fun h => ((by decide : mark .up ≠ 0) h).elim,
        fun h => ((by decide : mark .up ≠ 1) h).elim⟩,?_⟩
    rw [move_mark]
    exact ih (x+1) (y+1) (by omega) (by omega)

theorem allowed_mark (x y : ℤ) (h : y ≤ x) (a : Step) :
    Allowed (x,y) (mark a) := ⟨fun he => (mark_not_v a he).elim, fun _ => h⟩

theorem valid_mark_iff (w : List Step) (x y k : ℤ) (hx : 0 ≤ x) (hxy : y ≤ x) :
    (Valid (x,y) (w.map mark) ∧ y + Word.balance Step.delta w = k) ↔
      Word.Path Step.delta y k w := by
  induction w generalizing x y with
  | nil =>
    rw [Word.path_nil]
    change ((0 ≤ x ∧ 0 ≤ y) ∧ y+0=k) ↔ y=k ∧ 0≤y
    rw [Int.add_zero]
    tauto
  | cons a t ih =>
    have hstep := stepDelta_le_one a
    have hh := ih (x+1) (y+a.delta) (by omega) (by omega)
    rw [Word.path_cons]
    change ((Nonneg (x,y) ∧ Allowed (x,y) (mark a) ∧
      Valid ((x,y)+move (mark a)) (t.map mark)) ∧
      y + (a.delta + Word.balance Step.delta t) = k) ↔ _
    rw [move_mark,← add_assoc,← hh]
    have ha := allowed_mark x y hxy a
    change (((0 ≤ x ∧ 0 ≤ y) ∧ _ ∧ _) ∧ _) ↔ _
    tauto

def encode (b a : ℕ) (t : List Step) : List Raw :=
  ups b ++ 0 :: (ups a ++ 4 :: t.map mark)

def Good (n : ℕ) :=
  {w : List Raw // w.length = n+1 ∧ finish 0 w = ((n:ℤ),0) ∧ Valid 0 w}

theorem encode_ne_nw (b a : ℕ) (t : List Step) : 3 ∉ encode b a t := by
  have hmark (w : List Step) : (3:Raw) ∉ w.map mark := by
    intro h
    obtain ⟨s,_,he⟩ := List.mem_map.mp h
    exact mark_not_nw s he
  simp only [encode,ups,List.mem_append,List.mem_cons,not_or]
  exact ⟨hmark _,by decide,hmark _,by decide,hmark _⟩

theorem encode_inj {b a b' a' : ℕ} {t t' : List Step}
    (he : encode b a t = encode b' a' t') : b=b' ∧ a=a' ∧ t=t' := by
  have hpref := congrArg (List.idxOf (0:Raw)) he
  have hlen (k : ℕ) : (ups k).length = k := by simp [ups]
  have hnot (k : ℕ) : (0:Raw) ∉ ups k := by simp [ups, List.map_replicate, mark]
  have hindex (b a : ℕ) (t : List Step) : (encode b a t).idxOf 0 = b := by
    simp [encode,List.idxOf_append_of_notMem (hnot b),hlen]
  rw [hindex,hindex] at hpref
  subst b'
  unfold encode at he
  have ht := (List.cons.inj (List.append_cancel_left he)).2
  have hnot' (k : ℕ) : (4:Raw) ∉ ups k := by simp [ups,List.map_replicate,mark]
  have hindex' (a : ℕ) (t : List Step) : (ups a ++ 4 :: t.map mark).idxOf 4 = a := by
    simp [List.idxOf_append_of_notMem (hnot' a),hlen]
  have ham := congrArg (List.idxOf (4:Raw)) ht
  rw [hindex',hindex'] at ham
  subst a'
  have hl := (List.cons.inj (List.append_cancel_left ht)).2
  have hm : Function.Injective mark := by
    intro x y
    cases x <;> cases y <;> decide
  exact ⟨rfl,rfl,List.map_injective_iff.mpr hm hl⟩

theorem move_d : move 4 = (1,-1) := by decide

theorem start_move_val (b : ℕ) : finish (0:Point) (ups b) = ((b:ℤ),(b:ℤ)) := by
  change finish (0,0) _ = _
  simpa using finish_ups 0 0 b

theorem after_v (b : ℕ) : ((b:ℤ),(b:ℤ)) + move 0 =
    ((b:ℤ),(b:ℤ)+1) := by
  rw [move_v]
  exact Prod.ext (by simp) rfl

theorem before_d (b a : ℕ) : finish ((b:ℤ),(b:ℤ)+1) (ups a) =
    (↑(b+a:ℕ),(↑(b+a:ℕ):ℤ)+1) := by
  rw [finish_ups]
  exact Prod.ext (by simp [Int.natCast_add]) (by simp [Int.natCast_add]; omega)

theorem after_d (b a : ℕ) : ((↑(b+a:ℕ):ℤ),(↑(b+a:ℕ):ℤ)+1) + move 4 =
    ((↑(b+a:ℕ):ℤ)+1,(↑(b+a:ℕ):ℤ)) := by
  rw [move_d]
  exact Prod.ext rfl (by simp)

theorem encode_length (b a : ℕ) (t : List Step) :
    (encode b a t).length = b+a+1+t.length+1 := by
  simp [encode,ups]
  omega

theorem encode_finish (b a : ℕ) (t : List Step) :
    finish 0 (encode b a t) =
      (↑(b+a+1+t.length:ℕ), (↑(b+a:ℕ):ℤ) + Word.balance Step.delta t) := by
  rw [encode,finish_append,start_move_val,finish_cons,after_v,finish_append,before_d,
    finish_cons,after_d,finish_mark]
  exact Prod.ext (by simp [Int.natCast_add]) rfl

theorem valid_encode (b a : ℕ) (t : List Step) :
    Valid 0 (encode b a t) ↔
      Valid ((↑(b+a:ℕ):ℤ)+1,(↑(b+a:ℕ):ℤ)) (t.map mark) := by
  rw [encode,valid_append,start_move_val,Valid,after_v,valid_append,before_d,Valid,after_d]
  have hb : Valid (0:Point) (ups b) := valid_ups 0 0 (by decide) (by decide) b
  have ha : Valid ((b:ℤ),(b:ℤ)+1) (ups a) := valid_ups _ _ (by omega) (by omega) a
  have hb0 : Nonneg ((b:ℤ),(b:ℤ)) := ⟨by omega,by omega⟩
  have hallow0 : Allowed ((b:ℤ),(b:ℤ)) 0 := ⟨fun _ => Int.le_refl _,fun _ => Int.le_refl _⟩
  have ha0 : Nonneg ((↑(b+a:ℕ):ℤ),(↑(b+a:ℕ):ℤ)+1) := ⟨by omega,by omega⟩
  have hallow4 : Allowed ((↑(b+a:ℕ):ℤ),(↑(b+a:ℕ):ℤ)+1) 4 :=
    ⟨fun h => ((by decide : (4:Raw) ≠ 0) h).elim,
      fun h => ((by decide : (4:Raw) ≠ 1) h).elim⟩
  tauto

theorem encode_good (n b a : ℕ) (t : List Step) :
    (encode b a t).length = n+1 ∧ finish 0 (encode b a t) = ((n:ℤ),0) ∧
      Valid 0 (encode b a t) ↔
        b+a+1+t.length=n ∧ Word.Path Step.delta (↑(b+a:ℕ):ℤ) 0 t := by
  rw [encode_length,encode_finish,valid_encode]
  have ht := valid_mark_iff t ((↑(b+a:ℕ):ℤ)+1) (↑(b+a:ℕ):ℤ) 0 (by omega) (by omega)
  constructor
  · rintro ⟨hlen,he,hv⟩
    exact ⟨by omega,ht.mp ⟨hv,congrArg Prod.snd he⟩⟩
  · rintro ⟨hlen,hpath⟩
    obtain ⟨hv,he⟩ := ht.mpr hpath
    exact ⟨by omega,Prod.ext (by rw [hlen]) he,hv⟩

theorem decode_good (n : ℕ) (w : Good n) :
    ∃ b a t, w.val = encode b a t := by
  rcases w with ⟨w,hlen,hfinish,hv⟩
  have hx : xbalance w = (n:ℤ) := by
    have hh := congrArg Prod.fst hfinish
    simpa [finish_x] using hh
  have hdef : deficit w = 1 := by rw [deficit_eq,hlen,hx]; omega
  obtain ⟨p,t,hpt⟩ := deficit_one w hdef
  have hv' := hv
  rw [hpt,valid_append] at hv'
  have hstart : finish (0:Point) (p.map mark) = (↑p.length,balance Step.delta p) := by
    change finish (0,0) _ = _
    simp [finish_mark]
  rw [hstart] at hv'
  have hpy : (p.length:ℤ) ≤ balance Step.delta p := hv'.2.2.1.1 rfl
  have hp := allUp p hpy
  let b := p.length
  have hstart' : p.map mark = ups b := congrArg (List.map mark) hp
  have hraw : w = ups b ++ 0 :: t.map mark := by rw [hpt,hstart']
  have hf' := hfinish
  rw [hraw,finish_append,start_move_val,finish_cons,after_v,finish_mark] at hf'
  have htDown : .down ∈ t := by
    by_contra hn
    have h := noDown_balance t hn
    have he := congrArg Prod.snd hf'
    change (b:ℤ)+1+balance Step.delta t=0 at he
    omega
  obtain ⟨q,r,htr,hqn⟩ := split_first_down t htDown
  have hraw' : w = ups b ++ 0 :: (q.map mark ++ 4 :: r.map mark) := by
    rw [hraw,htr,List.map_append,List.map_cons]
    rfl
  have hv'' := hv
  rw [hraw',valid_append,start_move_val,Valid,after_v,valid_append] at hv''
  have hqa := noFlatUntilDown b q hqn hv''.2.2.2.1
  let a := q.length
  have haq : q.map mark = ups a := congrArg (List.map mark) hqa
  refine ⟨b,a,r,?_⟩
  change w = encode b a r
  unfold encode
  rw [hraw',haq]

noncomputable def normalizedEquivGood (n : ℕ) : Normalized n ≃ Good n :=
  Equiv.ofBijective
    (fun w => ⟨encode w.val.1 w.val.2.1 w.val.2.2,
      (encode_good n w.val.1 w.val.2.1 w.val.2.2).mpr w.property⟩)
    ⟨by
        rintro ⟨⟨b,a,t⟩,h⟩ ⟨⟨b',a',t'⟩,h'⟩ hh
        obtain ⟨rfl,rfl,rfl⟩ := encode_inj (congrArg Subtype.val hh)
        rfl,
      fun w => by
        obtain ⟨b,a,t,he⟩ := decode_good n w
        have hw := w.property
        rw [he] at hw
        exact ⟨⟨(b,a,t),(encode_good n b a t).mp hw⟩,Subtype.ext he.symm⟩⟩

end RawWalk
end A284778

namespace A284778

open RawWalk

private theorem ofFn_fromList {α : Type} (w : List α) (n : ℕ) (h : w.length=n) :
    (List.ofFn fun i : Fin n => w[i.val]'(by omega)) = w := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using h.symm
  · intro j hj hj'
    simp

def WalkPred (n : ℕ) (f : Fin (n+1) → Fin 5) : Prop :=
  let steps := List.ofFn fun i => OMA.S_oeis_a284778.move (f i)
  let pts := steps.scanl (· + ·) (0 : Point)
  pts.Nodup ∧ pts.getLast? = some ((n:ℤ),0) ∧
  (∀ p ∈ pts, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
  ∀ q ∈ pts.zip steps,
    (q.2 = (0,1) → q.1.1 ≤ q.1.2) ∧ (q.2 = (1,0) → q.1.2 ≤ q.1.1)

theorem walkPred_iff (n : ℕ) (f : Fin (n+1) → Fin 5) :
    WalkPred n f ↔
      RawWalk.finish 0 (List.ofFn f) = ((n:ℤ),0) ∧ RawWalk.Valid 0 (List.ofFn f) := by
  unfold WalkPred
  have hmap : (List.ofFn f).map RawWalk.move =
      List.ofFn (fun i => OMA.S_oeis_a284778.move (f i)) := by
    rw [List.map_ofFn]
    rfl
  rw [← hmap]
  change (RawWalk.points 0 (List.ofFn f)).Nodup ∧
      (RawWalk.points 0 (List.ofFn f)).getLast? = some ((n:ℤ),0) ∧ _ ↔ _
  rw [RawWalk.points_last, Option.some.injEq]
  have hspec := RawWalk.valid_points (0:Point) (List.ofFn f)
  constructor
  · rintro ⟨_, hfinish, hnn, hsteps⟩
    exact ⟨hfinish,hspec.mpr ⟨hnn,hsteps⟩⟩
  · rintro ⟨hfinish,hvalid⟩
    let w : RawWalk.Good n := ⟨List.ofFn f,by simp,hfinish,hvalid⟩
    obtain ⟨b,a,t,he⟩ := RawWalk.decode_good n w
    change List.ofFn f = RawWalk.encode b a t at he
    have hp := RawWalk.nodup_points 0 (RawWalk.encode b a t) (RawWalk.encode_ne_nw b a t)
    exact ⟨he.symm ▸ hp,hfinish,hspec.mp hvalid⟩

noncomputable def functionWalkEquivGood (n : ℕ) :
    {f : Fin (n+1) → Fin 5 // WalkPred n f} ≃ RawWalk.Good n :=
  Equiv.ofBijective
    (fun f => ⟨List.ofFn f.val,by simp,(walkPred_iff n f.val).mp f.property⟩)
    ⟨fun _ _ h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h)),
      fun w => by
        let f (i : Fin (n+1)) : Fin 5 := w.val[i.val]'(by have := w.property.1; omega)
        have he := ofFn_fromList w.val (n+1) w.property.1
        change List.ofFn f = w.val at he
        have hf := (walkPred_iff n f).mpr (he.symm ▸ w.property.2)
        exact ⟨⟨f,hf⟩,Subtype.ext he⟩⟩

def TreePred (n : ℕ) (f : Fin (n+3) → Fin (n+3)) : Prop :=
  let degrees := List.ofFn fun i => (f i).val
  3 ≤ (f 0).val ∧ (∀ i, i ≠ 0 → (f i).val ≠ 1) ∧ degrees.sum = n+2 ∧
    ∀ j < n+3, j ≤ (degrees.take j).sum

theorem preorder_head (n : ℕ) (f : Fin (n+3) → Fin (n+3)) :
    (List.ofFn (fun i => (f i).val)).headD 0 = (f 0).val := by
  rw [List.ofFn_succ]
  rfl

theorem preorder_tail (n : ℕ) (f : Fin (n+3) → Fin (n+3)) :
    1 ∉ (List.ofFn (fun i => (f i).val)).tail ↔
      ∀ i, i ≠ 0 → (f i).val ≠ 1 := by
  rw [List.ofFn_succ,List.tail_cons,List.mem_ofFn,not_exists]
  constructor
  · intro h i hi
    induction i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j => exact fun he => h j he
  · intro h i he
    exact h i.succ (Fin.succ_ne_zero _) he

theorem treePred_iff (n : ℕ) (f : Fin (n+3) → Fin (n+3)) :
    TreePred n f ↔
      3 ≤ (List.ofFn (fun i => (f i).val)).headD 0 ∧
      1 ∉ (List.ofFn (fun i => (f i).val)).tail ∧
      (List.ofFn (fun i => (f i).val)).sum = n+2 ∧
      ∀ j < n+3, j ≤ ((List.ofFn (fun i => (f i).val)).take j).sum := by
  rw [TreePred,preorder_head,preorder_tail]

private theorem le_sum_of_mem (d : ℕ) (w : List ℕ) (hw : d ∈ w) : d ≤ w.sum := by
  induction w with
  | nil => cases hw
  | cons a t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hm
    · omega
    · have := ih hm
      omega

noncomputable def functionTreeEquivPreorder (n : ℕ) :
    {f : Fin (n+3) → Fin (n+3) // TreePred n f} ≃ Preorder n :=
  Equiv.ofBijective
    (fun f => ⟨List.ofFn (fun i => (f.val i).val),by simp,(treePred_iff n f.val).mp f.property⟩)
    ⟨by
        intro f g h
        apply Subtype.ext
        funext i
        exact Fin.ext (congrFun (List.ofFn_injective (congrArg Subtype.val h)) i),
      fun w => by
        let f (i : Fin (n+3)) : Fin (n+3) :=
          let hj : i.val < w.val.length := by have := w.property.1; omega
          ⟨w.val[i.val],by
            have hb := le_sum_of_mem _ _ (List.getElem_mem (l := w.val) (n := i.val) hj)
            have hsum := w.property.2.2.2.1
            omega⟩
        have he := ofFn_fromList w.val (n+3) w.property.1
        change (List.ofFn (fun i => (f i).val)) = w.val at he
        have hf := (treePred_iff n f).mpr (he.symm ▸ w.property.2)
        exact ⟨⟨f,hf⟩,Subtype.ext he⟩⟩

open OMA.S_oeis_a284778

theorem count_walks (n : ℕ) : walks n = Nat.card (RawWalk.Good n) := by
  classical
  rw [← Nat.card_congr (functionWalkEquivGood n),Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold walks
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

theorem count_trees (n : ℕ) : trees n = Nat.card (Preorder n) := by
  classical
  rw [← Nat.card_congr (functionTreeEquivPreorder n),Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold trees
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

end A284778

theorem OMA.solution : type_of% @OMA.S_oeis_a284778.main := by
  intro n
  rw [A284778.count_walks,A284778.count_trees]
  exact Nat.card_congr
    ((A284778.RawWalk.normalizedEquivGood n).symm.trans
      ((A284778.codeEquivNormalized n).symm.trans (A284778.codeEquivPreorder n)))
