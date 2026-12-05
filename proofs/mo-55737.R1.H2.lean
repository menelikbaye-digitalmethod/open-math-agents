import OMAReductions.R_mo_55737_R1
import Mathlib

/-!
A bounded product of conjugates gives a noncrossing cancellation matching. Gluing the two
copies of each conjugator leaves a matching on the relators and the boundary with only
quadratically many breaks in adjacency. In a shortest product, a matched pair cannot come
from the same position of the same defining word.

Charge each matched pair to a position of the less frequent defining word, using a fixed
order for ties. A frequency threshold then gives a set of relators with enough forced
letters that the expected cost of deleting all such sets is small compared to the sample.
-/

namespace OMA.Mo55737H2

open FreeGroup Filter
open scoped Classical Topology
noncomputable section


private def flip {α : Type*} (a : α × Bool) : α × Bool := (a.1, !a.2)

@[simp] private lemma flip_flip {α : Type*} (a : α × Bool) : flip (flip a) = a := by
  cases a; simp [flip]

private lemma mk_flip {α : Type*} (a : α × Bool) :
    mk [flip a] = (mk [a])⁻¹ := by cases a; rfl

private lemma red_singleton_split {α : Type*} {w : List (α × Bool)} {a : α × Bool}
    (h : Red w [a]) : ∃ u v, w = u ++ a :: v ∧ Red u [] ∧ Red v [] := by
  generalize he : [a] = t at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], [], he.symm, Red.refl, Red.refl⟩
  | @head w t' hstep _ ih =>
    obtain ⟨l, r, eq, hl, hr⟩ := ih
    obtain @⟨u, v, b, d⟩ := hstep
    rcases List.append_eq_append_iff.mp eq with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
    · exact ⟨u ++ (b,d) :: (b,!d) :: s, r, by simp [hs, List.append_assoc],
        Red.Step.not.to_red.trans hl, hr⟩
    · cases s with
      | nil =>
        have ev : v = a :: r := by simpa using hs.symm
        exact ⟨l ++ [(b,d), (b,!d)], r, by simp [List.append_assoc, ev],
          Red.Step.not.to_red.trans (by simpa using hl), hr⟩
      | cons c s =>
        have e : c = a ∧ s ++ v = r := by simpa using hs.symm
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨l, s ++ (b,d) :: (b,!d) :: v, by simp [List.append_assoc],
          hl, Red.Step.not.to_red.trans hr⟩

/-- Cancelled letters form nested pairs, and the same pairs justify any compatible relabelling. -/
private structure Cancellation {X α : Type*} [LinearOrder X]
    (xs : List X) (lab : X → α × Bool) where
  mate : X → X
  involutive : Function.Involutive mate
  mem : ∀ x ∈ xs, mate x ∈ xs
  letters : ∀ x ∈ xs, lab (mate x) = flip (lab x)
  nested : ∀ {x y}, x ∈ xs → y ∈ xs → x < y → y < mate x → x < mate y ∧ mate y < mate x
  relabel : ∀ {M : Type} [Group M] (f : X → M),
    (∀ x ∈ xs, f (mate x) = (f x)⁻¹) → (xs.map f).prod = 1

private lemma cancellation_exists {X α : Type} [LinearOrder X] (lab : X → α × Bool)
    (xs : List X) (hs : xs.Pairwise (· < ·)) (h : mk (xs.map lab) = 1) :
    Nonempty (Cancellation xs lab) := by
  classical
  induction xs using (measure (List.length (α := X))).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => exact ⟨⟨id, fun _ => rfl, by simp, by simp, by simp, by intros; rfl⟩⟩
    | cons a xs =>
      have hn : Red ((a :: xs).map lab) [] := by
        have e : reduce ((a :: xs).map lab) = [] := reduce.sound h
        exact e ▸ reduce.red
      have ht : Red (xs.map lab) [flip (lab a)] := by
        rcases ha : lab a with ⟨x,b⟩
        simpa [ha, flip] using (Red.cons_nil_iff_singleton.mp (by simpa [ha] using hn :
          Red ((x,b) :: xs.map lab) []))
      obtain ⟨u, v, he, hu, hv⟩ := red_singleton_split ht
      obtain ⟨l, r, rfl, rfl, her⟩ := List.map_eq_append_iff.mp he
      obtain ⟨b, r, rfl, hb, rfl⟩ := List.map_eq_cons_iff.mp her
      simp only [List.pairwise_cons, List.pairwise_append] at hs
      obtain ⟨ha, hl, ⟨hbr, hr⟩, hlbr⟩ := hs
      have hal : ∀ x ∈ l, a < x := by grind
      have hab : a < b := by grind
      have har : ∀ x ∈ r, a < x := by grind
      have hlb : ∀ x ∈ l, x < b := by grind
      have hlr : ∀ x ∈ l, ∀ y ∈ r, x < y := by grind
      obtain ⟨cl⟩ := ih l (by change l.length < (a :: (l ++ b :: r)).length; simp) hl (Red.exact.mpr ⟨[], hu, Red.refl⟩)
      obtain ⟨cr⟩ := ih r (by change r.length < (a :: (l ++ b :: r)).length; simp; omega) hr (Red.exact.mpr ⟨[], hv, Red.refl⟩)
      let m := fun x => if x = a then b else if x = b then a else
        if x ∈ l then cl.mate x else if x ∈ r then cr.mate x else x
      have ma : m a = b := by simp [m]
      have mb : m b = a := by simp [m, ne_of_gt hab]
      have ml : ∀ x ∈ l, m x = cl.mate x := fun x hx =>
        by simp [m, hx, ne_of_gt (hal x hx), ne_of_lt (hlb x hx)]
      have mr : ∀ x ∈ r, m x = cr.mate x := fun x hx => by
        have hn : x ∉ l := fun h => (ne_of_lt (hlr x h x hx)) rfl
        simp [m, hx, hn, ne_of_gt (har x hx), ne_of_gt (hbr x hx)]
      have mem : ∀ {x}, x ∈ a :: (l ++ b :: r) ↔ x = a ∨ x ∈ l ∨ x = b ∨ x ∈ r := by simp
      have ml' : ∀ x ∈ l, m x ∈ l := fun x hx => ml x hx ▸ cl.mem x hx
      have mr' : ∀ x ∈ r, m x ∈ r := fun x hx => mr x hx ▸ cr.mem x hx
      refine ⟨⟨m, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x
        by_cases hx : x ∈ a :: (l ++ b :: r)
        · rcases mem.mp hx with rfl | hx | rfl | hx
          · simp [ma, mb]
          · rw [ml _ (ml' x hx), ml x hx, cl.involutive]
          · simp [ma, mb]
          · rw [mr _ (mr' x hx), mr x hx, cr.involutive]
        · simp only [mem, not_or] at hx
          have e : m x = x := by simp [m, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
          rw [e, e]
      · intro x hx
        rw [mem] at hx ⊢
        rcases hx with rfl | hx | rfl | hx <;> grind
      · intro x hx
        rcases mem.mp hx with rfl | hx | rfl | hx
        · simpa [ma] using hb
        · rw [ml _ hx]; exact cl.letters _ hx
        · rw [mb, hb, flip_flip]
        · rw [mr _ hx]; exact cr.letters _ hx
      · intro x y hx hy hxy hym
        rcases mem.mp hx with rfl | hx | rfl | hx <;>
          rcases mem.mp hy with rfl | hy | rfl | hy
        all_goals try grind
        · rw [ml _ hx, ml _ hy] at *
          exact cl.nested hx hy hxy hym
        · rw [mr _ hx, mr _ hy] at *
          exact cr.nested hx hy hxy hym
      · intro M _ f hf
        have el := cl.relabel f (fun x hx => ml x hx ▸ hf x (mem.mpr (Or.inr (Or.inl hx))))
        have er := cr.relabel f (fun x hx => mr x hx ▸ hf x (mem.mpr (Or.inr (Or.inr (Or.inr hx)))))
        have eb := hf a (mem.mpr (Or.inl rfl))
        rw [ma] at eb
        simp [List.prod_append, el, er, eb]


private abbrev Pos {B : ℕ} (len : Fin B → ℕ) :=
  {p : Lex (Fin B × Fin ((∑ i, len i) + 1)) // (ofLex p).2.val < len (ofLex p).1}

namespace Pos

variable {B : ℕ} {len : Fin B → ℕ}

private def row (x : Pos len) : Fin B := (ofLex x.val).1
private def col (x : Pos len) : ℕ := (ofLex x.val).2.val

private lemma bound (x : Pos len) : x.col < len x.row := x.property

private def point (i : Fin B) (j : ℕ) (h : j < len i) : Pos len :=
  ⟨toLex (i, ⟨j, by
    have hl : len i ≤ ∑ i, len i := Finset.single_le_sum (f := len) (by simp) (Finset.mem_univ _)
    omega⟩), h⟩

@[simp] private lemma row_at (i : Fin B) (j : ℕ) (h : j < len i) : (point i j h).row = i := rfl
@[simp] private lemma col_at (i : Fin B) (j : ℕ) (h : j < len i) : (point i j h).col = j := rfl

private lemma ext {x y : Pos len} (h : x.row = y.row) (h' : x.col = y.col) : x = y :=
  Subtype.ext (ofLex.injective (Prod.ext h (Fin.ext h')))

private lemma lt_iff {x y : Pos len} : x < y ↔ x.row < y.row ∨ x.row = y.row ∧ x.col < y.col :=
  Prod.Lex.toLex_lt_toLex

private lemma row_le {x y : Pos len} (h : x < y) : x.row ≤ y.row := by
  rcases lt_iff.mp h with h | ⟨h, _⟩ <;> omega

private def Adj (x y : Pos len) : Prop := x.row = y.row ∧ x.col + 1 = y.col

private lemma Adj.lt {x y : Pos len} (h : Adj x y) : x < y :=
  lt_iff.mpr (Or.inr ⟨h.1, by have := h.2; omega⟩)

private lemma Adj.no_between {x y z : Pos len} (h : Adj x y) (hx : x < z) (hy : z < y) : False := by
  have hr : z.row = x.row := le_antisymm (h.1.symm ▸ row_le hy) (row_le hx)
  rcases lt_iff.mp hx with hx | ⟨_, hx⟩ <;> rcases lt_iff.mp hy with hy | ⟨_, hy⟩ <;>
    have := h.2 <;> have := h.1 <;> omega

private lemma adj_or_between {x y : Pos len} (h : x < y) (hr : x.row = y.row) :
    Adj x y ∨ ∃ z, x < z ∧ z < y := by
  have hc : x.col < y.col := by rcases lt_iff.mp h with h | h <;> omega
  by_cases e : x.col + 1 = y.col
  · exact Or.inl ⟨hr, e⟩
  have hb : x.col + 1 < len x.row := by have := y.bound; grind
  refine Or.inr ⟨point x.row (x.col + 1) hb, lt_iff.mpr (Or.inr ⟨rfl, by simp⟩), ?_⟩
  exact lt_iff.mpr (Or.inr ⟨hr, by simp; omega⟩)

private def block (i : Fin B) : List (Pos len) :=
  List.ofFn fun j : Fin (len i) => point i j j.isLt

private def all (len : Fin B → ℕ) : List (Pos len) :=
  (List.finRange B).flatMap (block (len := len))

private lemma mem_all (x : Pos len) : x ∈ all len := by
  refine List.mem_flatMap.mpr ⟨x.row, by simp, ?_⟩
  refine List.mem_ofFn.mpr ⟨⟨x.col, x.bound⟩, ?_⟩
  exact ext rfl rfl

private lemma all_sorted : (all len).Pairwise (· < ·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk h
    apply lt_iff.mpr
    right
    simp [block, h]
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij x hx y hy
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hy
    exact lt_iff.mpr (Or.inl (by simpa using hij))

private lemma reversed_nested {m : Pos len → Pos len} (inv : Function.Involutive m)
    (hn : ∀ {x y}, x < y → y < m x → x < m y ∧ m y < m x) {x y : Pos len}
    (hxy : y < x) (hym : m x < y) : m x < m y ∧ m y < x := by
  simpa only [inv x] using hn hym (show y < m (m x) by simpa only [inv x])

private lemma no_internal {m : Pos len → Pos len} (inv : Function.Involutive m)
    (hn : ∀ {x y}, x < y → y < m x → x < m y ∧ m y < m x)
    (hne : ∀ x, m x ≠ x) (ha : ∀ x, ¬ Adj x (m x)) : ∀ x, (m x).row ≠ x.row := by
  have aux : ∀ x, x < m x → (m x).row ≠ x.row := by
    intro x
    induction x using (measure (fun x : Pos len => (m x).col - x.col)).wf.induction with
    | h x ih =>
      intro hlt he
      rcases adj_or_between hlt he.symm with h | ⟨y, hxy, hym⟩
      · exact ha x h
      have hy := hn hxy hym
      have hr : y.row = x.row := le_antisymm (he ▸ row_le hym) (row_le hxy)
      have hr' : (m y).row = x.row := le_antisymm (he ▸ row_le hy.2) (row_le hy.1)
      have hcy : x.col < y.col := by rcases lt_iff.mp hxy with h | h <;> omega
      have hcm : (m y).col < (m x).col := by rcases lt_iff.mp hy.2 with h | h <;> omega
      have hn' := hne y
      rcases lt_or_gt_of_ne hn' with h | h
      · have d : (m (m y)).col - (m y).col < (m x).col - x.col := by
          rw [inv]
          have hcx : x.col < (m y).col := by rcases lt_iff.mp hy.1 with h | h <;> omega
          have hcy' : y.col < (m x).col := by rcases lt_iff.mp hym with h | h <;> omega
          omega
        exact ih (m y) d (by rwa [inv]) (by rw [inv, hr, hr'])
      · have hb : (m x).col > x.col := by rcases lt_iff.mp hlt with h | h <;> omega
        exact ih y (by change (m y).col - y.col < (m x).col - x.col; omega) h (hr'.trans hr.symm)
  intro x he
  rcases lt_or_gt_of_ne (hne x) with h | h
  · exact aux (m x) (by rwa [inv]) (by simpa only [inv x] using he.symm)
  · exact aux x h he

private lemma span {m : Pos len → Pos len} (inv : Function.Involutive m)
    (hn : ∀ {x y}, x < y → y < m x → x < m y ∧ m y < m x)
    (hd : ∀ x, (m x).row ≠ x.row) {x y : Pos len} (hxy : x < y)
    (hr : x.row = y.row) (hm : (m x).row = (m y).row) :
    m y < m x ∧ ∀ z, x < z → z < y → m y < m z ∧ m z < m x := by
  rcases lt_or_gt_of_ne (hd x) with h | h
  · have hmxy : m x < y := lt_iff.mpr (Or.inl (hr ▸ h))
    have hmy := reversed_nested inv hn hxy (show m y < x from lt_iff.mpr (Or.inl (hm ▸ h)))
    refine ⟨hmy.1, ?_⟩
    intro z hxz hzy
    have hz : z.row = x.row := le_antisymm (hr.symm ▸ row_le hzy) (row_le hxz)
    have e := reversed_nested inv hn hzy (show m y < z from
      lt_iff.mpr (Or.inl (hz.symm ▸ (hm ▸ h))))
    have hz' : (m z).row < x.row := by
      have hh := row_le e.2
      exact lt_of_le_of_ne (hh.trans (hr.symm.le)) (hz ▸ hd z)
    exact ⟨e.1, (reversed_nested inv hn hxz (lt_iff.mpr (Or.inl hz'))).1⟩
  · have hmy := hn hxy (show y < m x from lt_iff.mpr (Or.inl (hr ▸ h)))
    refine ⟨hmy.2, ?_⟩
    intro z hxz hzy
    have hz : z.row = x.row := le_antisymm (hr.symm ▸ row_le hzy) (row_le hxz)
    have e := hn hxz (show z < m x from lt_iff.mpr (Or.inl (hz.symm ▸ h)))
    have hz' : y.row < (m z).row := by
      exact lt_of_le_of_ne (hr ▸ row_le e.1) (by simpa only [← hr, hz] using (hd z).symm)
    exact ⟨(hn hzy (lt_iff.mpr (Or.inl hz'))).2, e.2⟩

private lemma mate_adj {m : Pos len → Pos len} (inv : Function.Involutive m)
    (hn : ∀ {x y}, x < y → y < m x → x < m y ∧ m y < m x)
    (hd : ∀ x, (m x).row ≠ x.row) {x y : Pos len} (h : Adj x y)
    (hm : (m x).row = (m y).row) : Adj (m y) (m x) := by
  rcases adj_or_between (span inv hn hd h.lt h.1 hm).1 hm.symm with ha | ⟨z, hz, hz'⟩
  · exact ha
  have h' := (span inv hn hd (hz.trans hz') hm.symm (by rw [inv x, inv y]; exact h.1.symm)).2 z hz hz'
  exact (h.no_between (by simpa only [inv x] using h'.1) (by simpa only [inv y] using h'.2)).elim

private noncomputable def breaks (m : Pos len → Pos len) : Finset (Pos len) := by
  classical
  exact Finset.univ.filter fun x => ∃ y, Adj x y ∧ ¬ Adj (m y) (m x)

private lemma mem_breaks {m : Pos len → Pos len} {x : Pos len} :
    x ∈ breaks m ↔ ∃ y, Adj x y ∧ ¬ Adj (m y) (m x) := by classical simp [breaks]

private lemma card_breaks {m : Pos len → Pos len} (inv : Function.Involutive m)
    (hn : ∀ {x y}, x < y → y < m x → x < m y ∧ m y < m x)
    (hd : ∀ x, (m x).row ≠ x.row) : (breaks m).card ≤ B * B := by
  classical
  let f (x : Pos len) := (x.row, (m x).row)
  have hsmall : ∀ {x z}, x ∈ breaks m → x < z → f x ≠ f z := by
    intro x z hx hxz he
    obtain ⟨y, ha, hbad⟩ := mem_breaks.mp hx
    have hr : x.row = z.row := congrArg (fun p : Fin B × Fin B => p.1) he
    have hm : (m x).row = (m z).row := congrArg (fun p : Fin B × Fin B => p.2) he
    apply hbad
    apply mate_adj inv hn hd ha
    rcases lt_trichotomy y z with hyz | rfl | hyz
    · have h := (span inv hn hd hxz hr hm).2 y ha.lt hyz
      have h₁ : (m z).row ≤ (m y).row := row_le h.1
      have h₂ : (m y).row ≤ (m x).row := row_le h.2
      exact le_antisymm (hm.le.trans h₁) h₂
    · exact hm
    · exact (ha.no_between hxz hyz).elim
  have h := Finset.card_le_card_of_injOn f (t := Finset.univ) (s := breaks m) (by simp) (by
    intro x hx z hz he
    rcases lt_trichotomy x z with h | h | h
    · exact (hsmall hx h he).elim
    · exact h
    · exact (hsmall hz h he.symm).elim)
  simpa using h

end Pos

section Gluing

variable {X : Type} [Finite X]

private def involPerm (f : X → X) (h : Function.Involutive f) : Equiv.Perm X :=
  ⟨f, f, h, h⟩

private structure Gluing (X : Type) where
  cancel : Equiv.Perm X
  glue : Equiv.Perm X
  cancel_inv : cancel⁻¹ = cancel
  glue_inv : glue⁻¹ = glue

namespace Gluing

variable (G : Gluing X)

private def terminal (x : X) : Prop := G.glue x = x
private def step : Equiv.Perm X := G.cancel * G.glue
private def walk (x : X) (t : ℕ) : X := (G.step ^ t) x

@[simp] private lemma walk_zero (x : X) : G.walk x 0 = x := rfl

private lemma walk_add (x : X) (t s : ℕ) : G.walk x (t+s) = G.walk (G.walk x s) t := by
  simp [walk, pow_add, Equiv.Perm.mul_apply]

private lemma walk_succ (x : X) (t : ℕ) : G.walk x (t+1) = G.cancel (G.glue (G.walk x t)) := by
  rw [Nat.add_comm, walk_add]; rfl

private lemma commute_reverse (x : X) (t : ℕ) :
    G.glue (G.walk x t) = ((G.step ^ t)⁻¹) (G.glue x) := by
  have h : G.glue * G.step = G.step⁻¹ * G.glue := by
    rw [step, mul_inv_rev, G.cancel_inv, G.glue_inv, mul_assoc]
  have e : G.glue * G.step ^ t = (G.step⁻¹) ^ t * G.glue := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc, ← pow_succ']
  rw [inv_pow] at e
  exact DFunLike.congr_fun e x

private lemma return_exists {x : X} (hx : G.terminal x) :
    ∃ t : ℕ, 0 < t ∧ G.terminal (G.walk x t) := by
  refine ⟨orderOf G.step, orderOf_pos _, ?_⟩
  simpa only [walk, pow_orderOf_eq_one, Equiv.Perm.one_apply] using hx

private noncomputable def returnTime {x : X} (hx : G.terminal x) : ℕ :=
  Nat.find (G.return_exists hx)

private lemma return_pos {x : X} (hx : G.terminal x) : 0 < G.returnTime hx :=
  (Nat.find_spec (G.return_exists hx)).1

private lemma return_fixed {x : X} (hx : G.terminal x) : G.terminal (G.walk x (G.returnTime hx)) :=
  (Nat.find_spec (G.return_exists hx)).2

private lemma before_return {x : X} (hx : G.terminal x) {t : ℕ} (ht : 0 < t)
    (hr : t < G.returnTime hx) : ¬ G.terminal (G.walk x t) := by
  intro h; exact (Nat.not_le_of_lt hr) (Nat.find_min' (G.return_exists hx) ⟨ht, h⟩)

private noncomputable def mate (x : {x // G.terminal x}) : {x // G.terminal x} :=
  ⟨G.walk x.val (G.returnTime x.property), G.return_fixed x.property⟩

private lemma reflected (x : {x // G.terminal x}) {t : ℕ} (ht : t ≤ G.returnTime x.property) :
    G.walk (G.mate x).val t = G.glue (G.walk x.val (G.returnTime x.property - t)) := by
  have e : G.walk x.val (G.returnTime x.property - t) = ((G.step ^ t)⁻¹) (G.mate x).val := by
    apply (G.step ^ t).injective
    change G.walk (G.walk x.val (G.returnTime x.property - t)) t = _
    rw [← G.walk_add, Nat.add_sub_of_le ht]
    exact ((G.step ^ t).apply_symm_apply _).symm
  have hfix : G.glue (G.mate x).val = (G.mate x).val := (G.mate x).property
  have he := G.commute_reverse (G.mate x).val t
  rw [hfix] at he
  rw [e, ← he]
  have hg (z : X) : G.glue (G.glue z) = z := by
    nth_rw 1 [← G.glue_inv]; exact G.glue.symm_apply_apply z
  exact (hg _).symm

private lemma mate_time (x : {x // G.terminal x}) :
    G.returnTime (G.mate x).property = G.returnTime x.property := by
  have hp := G.return_pos x.property
  have ht : G.terminal (G.walk (G.mate x).val (G.returnTime x.property)) := by
    rw [G.reflected x le_rfl, Nat.sub_self, G.walk_zero, x.property]
    exact x.property
  have hle : G.returnTime (G.mate x).property ≤ G.returnTime x.property :=
    Nat.find_min' (G.return_exists (G.mate x).property) ⟨hp, ht⟩
  apply le_antisymm hle
  by_contra! h
  have e := G.reflected x h.le (t := G.returnTime (G.mate x).property)
  have he := G.return_fixed (G.mate x).property
  rw [e, terminal] at he
  have hf : G.terminal (G.walk x.val (G.returnTime x.property - G.returnTime (G.mate x).property)) :=
    G.glue.injective he
  have hpos := G.return_pos (G.mate x).property
  exact G.before_return x.property (by omega) (by omega) hf

private lemma mate_involutive : Function.Involutive G.mate := by
  intro x
  apply Subtype.ext
  change G.walk (G.mate x).val (G.returnTime (G.mate x).property) = x.val
  rw [G.mate_time, G.reflected x le_rfl, Nat.sub_self, G.walk_zero, x.property]

private lemma mate_label {α : Type*} (lab : X → α × Bool)
    (hc : ∀ x, lab (G.cancel x) = flip (lab x))
    (hg : ∀ x, ¬ G.terminal x → lab (G.glue x) = flip (lab x))
    (x : {x // G.terminal x}) : lab (G.mate x).val = flip (lab x.val) := by
  have aux (t : ℕ) (ht : 0 < t) (hle : t ≤ G.returnTime x.property) :
      lab (G.walk x.val t) = flip (lab x.val) := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [G.walk_succ, hc]
      by_cases h : t = 0
      · subst t; rw [G.walk_zero, x.property]
      · rw [hg _ (G.before_return x.property (by omega) (by omega)), flip_flip,
          ih (by omega) (by omega)]
  exact aux _ (G.return_pos _) le_rfl

private lemma terminal_on_cycle (x : {x // G.terminal x}) {y : X}
    (hy : G.terminal y) (h : G.step.SameCycle x.val y) :
    y = x.val ∨ y = (G.mate x).val := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  change G.terminal (G.walk x.val i) at hy
  change G.walk x.val i = _ ∨ G.walk x.val i = _
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases hz : i = 0
    · subst i; exact Or.inl rfl
    have hl : G.returnTime x.property ≤ i := Nat.find_min' (G.return_exists x.property) ⟨by omega, hy⟩
    have he : G.walk x.val i = G.walk (G.mate x).val (i - G.returnTime x.property) := by
      change G.walk x.val i = G.walk (G.walk x.val (G.returnTime x.property)) _
      rw [← G.walk_add, Nat.sub_add_cancel hl]
    rw [he] at hy ⊢
    have hpos := G.return_pos x.property
    rcases ih (i - G.returnTime x.property) (by omega) (G.mate x) hy with h | h
    · exact Or.inr h
    · exact Or.inl (h.trans (congrArg Subtype.val (G.mate_involutive x)))

private lemma cycle_glue (x : {x // G.terminal x}) (y : X) :
    G.step.SameCycle x.val (G.glue y) ↔ G.step.SameCycle x.val y := by
  have hg (z : X) : G.glue (G.glue z) = z := by
    nth_rw 1 [← G.glue_inv]; exact G.glue.symm_apply_apply z
  have hc : G.glue * G.step * G.glue⁻¹ = G.step⁻¹ := by
    rw [step, mul_inv_rev, G.cancel_inv, ← mul_assoc, mul_assoc (G.glue * G.cancel),
      mul_inv_cancel, mul_one, G.glue_inv]
  have h := @Equiv.Perm.sameCycle_conj X G.step G.glue x.val (G.glue y)
  have hx : G.glue x.val = x.val := x.property
  rw [hc, Equiv.Perm.sameCycle_inv, G.glue_inv, hx, hg] at h
  exact h

private lemma cycle_cancel (x : {x // G.terminal x}) (y : X) :
    G.step.SameCycle x.val (G.cancel y) ↔ G.step.SameCycle x.val y := by
  have hg : G.glue (G.glue y) = y := by
    nth_rw 1 [← G.glue_inv]; exact G.glue.symm_apply_apply y
  have e : G.cancel y = G.step (G.glue y) := by simp [step, Equiv.Perm.mul_apply, hg]
  rw [e, Equiv.Perm.sameCycle_apply_right, G.cycle_glue]

private lemma walk_inj_before_return (x y : {x // G.terminal x}) {t s : ℕ}
    (ht : t < G.returnTime x.property) (hs : s < G.returnTime y.property)
    (he : G.walk x.val t = G.walk y.val s) : x = y := by
  wlog h : t ≤ s generalizing x y t s
  · exact (this y x hs ht he.symm (by omega)).symm
  have e : x.val = G.walk y.val (s-t) := by
    apply (G.step ^ t).injective
    change G.walk x.val t = G.walk (G.walk y.val (s-t)) t
    rwa [← G.walk_add, Nat.add_sub_of_le h]
  by_cases hts : t = s
  · apply Subtype.ext; simpa [hts] using e
  · exact (G.before_return y.property (by omega) (by omega) (e ▸ x.property)).elim

end Gluing

/-- A break after gluing traces back to a break in the original cancellation matching. -/
private lemma glue_breaks {B : ℕ} {len : Fin B → ℕ} (G : Gluing (Pos len))
    (hg : ∀ {x y}, Pos.Adj x y → (G.terminal x ↔ G.terminal y) ∧
      (¬ G.terminal x → Pos.Adj (G.glue y) (G.glue x))) :
    let bad := Finset.univ.filter fun x : {x // G.terminal x} =>
      ∃ y : {x // G.terminal x}, Pos.Adj x.val y.val ∧ ¬ Pos.Adj (G.mate y).val (G.mate x).val
    bad.card ≤ (Pos.breaks G.cancel).card := by
  classical
  dsimp only
  let bad (x : {x // G.terminal x}) :=
    ∃ y : {x // G.terminal x}, Pos.Adj x.val y.val ∧ ¬ Pos.Adj (G.mate y).val (G.mate x).val
  have fail : ∀ x, bad x → ∃ t < G.returnTime x.property,
      G.glue (G.walk x.val t) ∈ Pos.breaks G.cancel := by
    intro x hx
    obtain ⟨y, ha, hn⟩ := hx
    let m := min (G.returnTime x.property) (G.returnTime y.property)
    have hm : 0 < m := lt_min (G.return_pos _) (G.return_pos _)
    have hmx : m ≤ G.returnTime x.property := min_le_left _ _
    have hmy : m ≤ G.returnTime y.property := min_le_right _ _
    by_contra! hf
    have adv (t : ℕ) (ht : t < m)
        (hadj : Pos.Adj (G.glue (G.walk x.val t)) (G.glue (G.walk y.val t))) :
        Pos.Adj (G.walk y.val (t+1)) (G.walk x.val (t+1)) := by
      rw [G.walk_succ, G.walk_succ]
      by_contra! h
      exact hf t (ht.trans_le hmx) (Pos.mem_breaks.mpr ⟨_, hadj, h⟩)
    have good (t : ℕ) (ht : t < m) :
        Pos.Adj (G.glue (G.walk x.val t)) (G.glue (G.walk y.val t)) := by
      induction t with
      | zero =>
        have ex : G.glue x.val = x.val := x.property
        have ey : G.glue y.val = y.val := y.property
        simpa only [G.walk_zero, ex, ey] using ha
      | succ t ih =>
        have e := adv t (by omega) (ih (by omega))
        exact (hg e).2 (G.before_return y.property (by omega) (by omega))
    have e := adv (m-1) (by omega) (good _ (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at e
    have hxy := (hg e).1
    have hx : m = G.returnTime x.property := by
      rcases le_total (G.returnTime x.property) (G.returnTime y.property) with h | h
      · exact min_eq_left h
      · have hy' : G.terminal (G.walk y.val m) := by dsimp [m]; rw [min_eq_right h]; exact G.return_fixed _
        exact (hmx.eq_or_lt.resolve_right fun h' => G.before_return x.property hm h' (hxy.mp hy'))
    have hy : m = G.returnTime y.property :=
      hmy.eq_or_lt.resolve_right fun h' => G.before_return y.property hm h'
        (hxy.mpr (hx.symm ▸ G.return_fixed x.property))
    exact hn (show Pos.Adj (G.walk y.val (G.returnTime y.property))
      (G.walk x.val (G.returnTime x.property)) from by rwa [← hx, ← hy])
  let t (x : {x // G.terminal x}) := if h : bad x then (fail x h).choose else 0
  let f (x : {x // G.terminal x}) := G.glue (G.walk x.val (t x))
  have hspec (x : {x // G.terminal x}) (hx : bad x) :
      t x < G.returnTime x.property ∧ f x ∈ Pos.breaks G.cancel := by
    simpa only [f, t, dif_pos hx] using (fail x hx).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro x hx; exact (hspec x (by simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hx)).2
  · intro x hx y hy he
    apply G.walk_inj_before_return x y (hspec x (by simpa [bad] using hx)).1
      (hspec y (by simpa [bad] using hy)).1
    exact G.glue.injective he

end Gluing

open OMA.S_mo_55737 (F)

private abbrev Letter := Fin 2 × Bool

private def letterVal (a : Letter) : F := mk [a]

@[simp] private lemma letterVal_flip (a : Letter) : letterVal (flip a) = (letterVal a)⁻¹ := mk_flip a

private lemma prod_letters (l : List Letter) : (l.map letterVal).prod = mk l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [letterVal, ih]

private lemma word_get_rev (l : List Letter) (j : Fin l.length) :
    (invRev l)[(j.rev).val]'(by simpa using j.rev.isLt) = flip (l[j.val]'j.isLt) := by
  have e : l.length - 1 - (l.length - (j.val+1)) = j.val := by omega
  simp [invRev, flip, List.getElem_reverse, Fin.rev, e]

private def rowId {k : ℕ} (i : Fin k) (s : Fin 3) : Fin (k*3+1) :=
  ⟨1+i.val*3+s.val, by omega⟩

private def table {k : ℕ} {α : Type*} (w : α) (a : Fin k → Fin 3 → α) : Fin (k*3+1) → α :=
  Fin.cases w (fun z => a ⟨z.val/3, by omega⟩ ⟨z.val%3, by omega⟩)

@[simp] private lemma table_zero {k : ℕ} {α : Type*} (w : α) (a : Fin k → Fin 3 → α) :
    table w a 0 = w := rfl

@[simp] private lemma table_row {k : ℕ} {α : Type*} (w : α) (a : Fin k → Fin 3 → α)
    (i : Fin k) (s : Fin 3) : table w a (rowId i s) = a i s := by
  have e : rowId i s = Fin.succ ⟨i.val*3+s.val, by omega⟩ := Fin.ext (by simp [rowId]; omega)
  rw [e]
  simp only [table, Fin.cases_succ]
  congr 2 <;> omega

private lemma row_cases {k : ℕ} (i : Fin (k*3+1)) : i = 0 ∨ ∃ j s, i = rowId j s := by
  by_cases h : i = 0
  · exact Or.inl h
  have hn : i.val ≠ 0 := fun h' => h (Fin.ext h')
  refine Or.inr ⟨⟨(i.val-1)/3, by omega⟩, ⟨(i.val-1)%3, by omega⟩, Fin.ext ?_⟩
  simp [rowId]; omega

private lemma row_eq {k : ℕ} (i j : Fin k) (s t : Fin 3) :
    rowId i s = rowId j t ↔ i = j ∧ s = t := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    simp only [rowId] at e
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma row_ne_zero {k : ℕ} (i : Fin k) (s : Fin 3) : rowId i s ≠ 0 := by
  intro h; have e := congrArg Fin.val h; simp [rowId] at e

private lemma table_eval {k : ℕ} {M : Type*} [Monoid M] (a : Fin (k*3+1) → M) :
    (List.ofFn a).prod = a 0 * (List.ofFn (fun i : Fin k =>
      a (rowId i 0) * a (rowId i 1) * a (rowId i 2))).prod := by
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 2
  congr 1
  funext i
  simp only [Function.comp_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_assoc]
  congr 2 <;> try congr 1 <;> apply Fin.ext <;> simp [rowId, Fin.val_succ] <;> omega

private def words {k : ℕ} (w : F) (g r : Fin k → F) : Fin (k*3+1) → List Letter :=
  table w⁻¹.toWord (fun i => ![(g i).toWord, (r i).toWord, (g i)⁻¹.toWord])

private abbrev WPos {k : ℕ} (w : F) (g r : Fin k → F) := Pos (fun i => (words w g r i).length)

private def lab {k : ℕ} {w : F} {g r : Fin k → F} (x : WPos w g r) : Letter :=
  (words w g r x.row)[x.col]'x.bound

private def Pos.eval {B : ℕ} {len : Fin B → ℕ} {M : Type*} [Monoid M] (f : Pos len → M) (i : Fin B) : M :=
  (List.ofFn (fun j : Fin (len i) => f (Pos.point i j j.isLt))).prod

private lemma Pos.prod_all {B : ℕ} {len : Fin B → ℕ} {M : Type*} [Monoid M] (f : Pos len → M) :
    ((Pos.all len).map f).prod = (List.ofFn (Pos.eval f)).prod := by
  simp only [Pos.all, List.flatMap, List.map_flatten, List.map_map, List.prod_flatten,
    List.ofFn_eq_map, Pos.block, Function.comp_def]
  unfold Pos.eval
  simp only [List.ofFn_eq_map]

private lemma eval_lab {k : ℕ} {w : F} {g r : Fin k → F} (i : Fin (k*3+1)) :
    Pos.eval (fun x : WPos w g r => letterVal (lab x)) i = mk (words w g r i) := by
  unfold Pos.eval
  simp only [lab, Pos.row_at, Pos.col_at]
  rw [show (List.ofFn fun j : Fin (words w g r i).length => letterVal ((words w g r i)[j.val])) =
    (words w g r i).map letterVal by
      rw [List.ofFn_eq_map]
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map letterVal) (List.map_getElem_finRange (words w g r i)), prod_letters]

private lemma mk_all {k : ℕ} {w : F} {g r : Fin k → F}
    (h : (List.ofFn (fun i => g i * r i * (g i)⁻¹)).prod = w) :
    mk ((Pos.all _).map (lab (w := w) (g := g) (r := r))) = 1 := by
  rw [← prod_letters, List.map_map, Pos.prod_all]
  change (List.ofFn (Pos.eval (fun x : WPos w g r => letterVal (lab x)))).prod = 1
  have ev : Pos.eval (fun x : WPos w g r => letterVal (lab x)) =
      fun i => mk (words w g r i) := funext (eval_lab (w := w) (g := g) (r := r))
  rw [ev, table_eval]
  simp [words, ← inv_mk, mk_toWord, h]


private def swapSlot (s : Fin 3) : Fin 3 := s.rev

@[simp] private lemma swapSlot_involutive (s : Fin 3) : swapSlot (swapSlot s) = s := Fin.rev_rev s

private lemma length_swap {k : ℕ} (w : F) (g r : Fin k → F) (i : Fin k) (s : Fin 3) :
    (words w g r (rowId i (swapSlot s))).length = (words w g r (rowId i s)).length := by
  fin_cases s <;> simp [words, swapSlot, toWord_inv]

private def swapRow {k : ℕ} (i : Fin (k*3+1)) : Fin (k*3+1) :=
  table 0 (fun j s => rowId j (swapSlot s)) i

@[simp] private lemma swapRow_zero {k : ℕ} : swapRow (0 : Fin (k*3+1)) = 0 := rfl

@[simp] private lemma swapRow_row {k : ℕ} (i : Fin k) (s : Fin 3) :
    swapRow (rowId i s) = rowId i (swapSlot s) := by simp [swapRow]

private lemma swapRow_inv {k : ℕ} (i : Fin (k*3+1)) : swapRow (swapRow i) = i := by
  rcases row_cases i with rfl | ⟨j,s,rfl⟩ <;> simp [swapSlot_involutive]

private lemma swapRow_length {k : ℕ} (w : F) (g r : Fin k → F) (i : Fin (k*3+1)) :
    (words w g r (swapRow i)).length = (words w g r i).length := by
  rcases row_cases i with rfl | ⟨j,s,rfl⟩
  · rfl
  · simpa only [swapRow_row] using length_swap w g r j s

private def gluePos {k : ℕ} {w : F} {g r : Fin k → F} (x : WPos w g r) : WPos w g r :=
  if h : swapRow x.row = x.row then x else
    Pos.point (swapRow x.row) ((words w g r x.row).length - (x.col+1))
      (by rw [swapRow_length]; have := x.bound; omega)

private lemma gluePos_fixed {k : ℕ} {w : F} {g r : Fin k → F} (x : WPos w g r) :
    gluePos x = x ↔ swapRow x.row = x.row := by
  by_cases h : swapRow x.row = x.row <;> simp [gluePos, h]
  intro e; exact h (congrArg Pos.row e)

private lemma gluePos_inv {k : ℕ} {w : F} {g r : Fin k → F} :
    Function.Involutive (gluePos (w := w) (g := g) (r := r)) := by
  intro x
  by_cases h : swapRow x.row = x.row
  · have e := (gluePos_fixed x).mpr h; rw [e, e]
  · have h' : swapRow (swapRow x.row) ≠ swapRow x.row := by rw [swapRow_inv]; exact ne_comm.mp h
    have hn : x.row ≠ swapRow x.row := Ne.symm h
    apply Pos.ext
    · simp [gluePos, h, hn, swapRow_inv]
    · have := x.bound
      simp [gluePos, h, hn, swapRow_length, swapRow_inv]; omega

private lemma gluePos_adj {k : ℕ} {w : F} {g r : Fin k → F} {x y : WPos w g r} (h : x.Adj y) :
    (gluePos x = x ↔ gluePos y = y) ∧ (gluePos x ≠ x → (gluePos y).Adj (gluePos x)) := by
  rw [gluePos_fixed, gluePos_fixed, h.1]
  refine ⟨Iff.rfl, ?_⟩
  intro e
  have hy : swapRow y.row ≠ y.row := fun a => e ((gluePos_fixed x).mpr (h.1.symm ▸ a))
  have hx : swapRow x.row ≠ x.row := h.1 ▸ hy
  constructor
  · simp [gluePos, hy, h.1]
  · have hb := y.bound
    simp [gluePos, hy, h.1]; have := h.2; omega

private lemma lab_gluePos {k : ℕ} {w : F} {g r : Fin k → F} (x : WPos w g r)
    (h : gluePos x ≠ x) : lab (gluePos x) = flip (lab x) := by
  have hf : swapRow x.row ≠ x.row := fun e => h ((gluePos_fixed x).mpr e)
  rcases row_cases x.row with hz | ⟨i,s,hs⟩
  · exact (hf (by simp [hz])).elim
  fin_cases s
  · have e : words w g r (swapRow x.row) = invRev (words w g r x.row) := by
      rw [hs]; simp [words, swapSlot, toWord_inv]
    unfold gluePos
    rw [dif_neg hf]
    unfold lab
    simpa only [Pos.row_at, Pos.col_at, e, Fin.rev] using
      word_get_rev (words w g r x.row) ⟨x.col, x.bound⟩
  · exact (hf (by rw [hs]; simp [swapSlot])).elim
  · have e : words w g r (swapRow x.row) = invRev (words w g r x.row) := by
      rw [hs]; simp [words, swapSlot, toWord_inv]
    unfold gluePos
    rw [dif_neg hf]
    unfold lab
    simpa only [Pos.row_at, Pos.col_at, e, Fin.rev] using
      word_get_rev (words w g r x.row) ⟨x.col, x.bound⟩

private lemma no_lab_adj {k : ℕ} {w : F} {g r : Fin k → F} {x y : WPos w g r}
    (h : x.Adj y) : lab y ≠ flip (lab x) := by
  obtain ⟨hrow,hcol⟩ := h
  have e := (List.isChain_iff_getElem.mp (isReduced_toWord (x :=
    table w⁻¹ (fun i => ![g i,r i,(g i)⁻¹]) x.row))) x.col
  have he (i : Fin (k*3+1)) : (table w⁻¹ (fun i => ![g i,r i,(g i)⁻¹]) i).toWord = words w g r i := by
    rcases row_cases i with rfl | ⟨i,s,rfl⟩
    · rfl
    · fin_cases s <;> simp [words]
  rw [he] at e
  have hb : x.col+1 < (words w g r x.row).length := by simpa [hrow, hcol] using y.bound
  specialize e hb
  intro heq
  unfold lab at heq
  cases hx : (words w g r x.row)[x.col]'x.bound with
  | mk a c =>
  have ee : (words w g r x.row)[x.col+1]'hb = (a,!c) := by simpa [← hrow, ← hcol, hx, flip] using heq
  rw [hx, ee] at e
  have ee := e rfl
  cases c <;> simp_all

private abbrev Cell (k L : ℕ) := Fin k × Fin L

private def follows {k L : ℕ} (a b : Option (Cell k L)) : Prop :=
  match a, b with
  | none, none => True
  | some (r, p), some (s, q) => r = s ∧ q.val + 1 = p.val
  | _, _ => False

private lemma follows_unique {k L : ℕ} {a b c : Option (Cell k L)}
    (hb : follows a b) (hc : follows a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp only [follows, Option.some.injEq] at hb hc ⊢ <;> try contradiction <;> try rfl
  exact Prod.ext (hb.1.symm.trans hc.1) (Fin.ext (by have := hb.2; have := hc.2; omega))

private def prev {k L : ℕ} (x : Cell k L) : Cell k L := (x.1, ⟨x.2.val-1, by have := x.2.isLt; omega⟩)

/-- Save the mate at the start of each row and after each break in reverse adjacency. -/
private def anchors {k L : ℕ} (m : Cell k L → Option (Cell k L)) : Finset (Cell k L) :=
  Finset.univ.filter fun x => x.2.val = 0 ∨ ¬ follows (m (prev x)) (m x)

private def budget (k : ℕ) : ℕ := (k*3+1)^2 + k

private def shape (k L : ℕ) := {m : Cell k L → Option (Cell k L) // (anchors m).card ≤ budget k}

private def Diagram (k L : ℕ) := (Fin k → Fin k) × (Fin k → Bool) × shape k L

private abbrev names {k L : ℕ} (d : Diagram k L) := d.1
private abbrev signs {k L : ℕ} (d : Diagram k L) := d.2.1
private abbrev mates {k L : ℕ} (d : Diagram k L) := d.2.2.val

private instance finite_shape (k L : ℕ) : Finite (shape k L) := inferInstanceAs (Finite {_m // _})

private noncomputable instance (k L : ℕ) : Fintype (shape k L) := Fintype.ofFinite _
private noncomputable instance (k L : ℕ) : Fintype (Diagram k L) := inferInstanceAs (Fintype (_ × _ × shape k L))

private noncomputable def encodeSmall {α : Type*} [DecidableEq α] {c : ℕ}
    (s : Finset α) (_h : s.card ≤ c) (i : Fin c) : Option α :=
  if h : i.val < s.card then some ((s.equivFin.symm ⟨i.val, h⟩).val) else none

private lemma mem_encodeSmall {α : Type*} [DecidableEq α] {c : ℕ}
    (s : Finset α) (h : s.card ≤ c) (a : α) :
    a ∈ s ↔ ∃ i, encodeSmall s h i = some a := by
  constructor
  · intro ha
    let j := s.equivFin ⟨a, ha⟩
    refine ⟨⟨j.val, j.isLt.trans_le h⟩, ?_⟩
    simp [encodeSmall, j.isLt, j]
  · rintro ⟨i, hi⟩
    unfold encodeSmall at hi
    split at hi
    · injection hi with e; rw [← e]; exact Subtype.property _
    · contradiction

private lemma anchors_determine {k L : ℕ} {m m' : Cell k L → Option (Cell k L)}
    (h : (anchors m).image (fun x => (x,m x)) = (anchors m').image (fun x => (x,m' x))) : m = m' := by
  funext x
  induction x using (measure (fun x : Cell k L => x.2.val)).wf.induction with
  | h x ih =>
    have he (x : Cell k L) : x ∈ anchors m → x ∈ anchors m' ∧ m x = m' x := by
      intro hx
      have hm : (x,m x) ∈ (anchors m').image (fun x => (x,m' x)) := by
        rw [← h]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hm
      have e : y = x := congrArg Prod.fst eq
      subst y
      exact ⟨hy, (congrArg Prod.snd eq).symm⟩
    have he' : x ∈ anchors m' → x ∈ anchors m := by
      intro hx
      have hm : (x,m' x) ∈ (anchors m).image (fun x => (x,m x)) := by
        rw [h]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hm
      have e : y = x := congrArg Prod.fst eq
      exact e ▸ hy
    by_cases hx : x ∈ anchors m
    · exact (he x hx).2
    have hx' : x ∉ anchors m' := fun hh => hx (he' hh)
    simp only [anchors, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hx hx'
    have hp := ih (prev x) (show (prev x).2.val < x.2.val from by simp [prev]; omega)
    exact follows_unique hx.2 (hp.symm ▸ hx'.2)

private lemma count_shape (k L : ℕ) : Fintype.card (shape k L) ≤
    (k*L*(k*L+1)+1) ^ budget k := by
  let edges (m : shape k L) := (anchors m.val).image (fun x => (x,m.val x))
  have he (m : shape k L) : (edges m).card ≤ budget k := Finset.card_image_le.trans m.property
  have h := Fintype.card_le_of_injective (fun m : shape k L => encodeSmall (edges m) (he m)) (by
    intro m m' eq
    apply Subtype.ext
    apply anchors_determine
    ext x
    change encodeSmall (edges m) (he m) = encodeSmall (edges m') (he m') at eq
    rw [mem_encodeSmall _ (he m), mem_encodeSmall _ (he m'), eq])
  simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_prod] using h

private lemma count_diagram (k L : ℕ) : Fintype.card (Diagram k L) ≤
    k^k * 2^k * (k*L*(k*L+1)+1)^budget k := by
  change Fintype.card ((Fin k → Fin k) × (Fin k → Bool) × shape k L) ≤ _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count_shape k L)) |>.trans_eq (by ring)

private def orient {k L : ℕ} (d : Diagram k L) (x : Cell k L) : Cell k L :=
  (names d x.1, if signs d x.1 then x.2 else x.2.rev)

private def freq {k L : ℕ} (d : Diagram k L) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j => names d j = i).card

private def active {k L : ℕ} (d : Diagram k L) (t : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => t ≤ freq d i

private def key {k L : ℕ} (d : Diagram k L) (v : Cell k L) : Lex (ℕ × Lex (Fin k × Fin L)) :=
  toLex (k - freq d v.1, toLex v)

private lemma freq_le {k L : ℕ} (d : Diagram k L) (i : Fin k) : freq d i ≤ k := by
  simpa [freq] using Finset.card_filter_le (s := Finset.univ) (p := fun j => names d j = i)

private lemma key_inj {k L : ℕ} (d : Diagram k L) : Function.Injective (key d) := by
  intro x y he; exact congrArg (fun z => ofLex (ofLex z).2) he

private lemma key_order {k L : ℕ} {d : Diagram k L} {x y : Cell k L} (h : key d x < key d y) :
    freq d y.1 ≤ freq d x.1 := by
  have hx := freq_le d x.1; have hy := freq_le d y.1
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h,_⟩ <;> omega

private def charged {k L : ℕ} (d : Diagram k L) (x : Cell k L) : Prop :=
  ∃ y, mates d x = some y ∧ key d (orient d y) < key d (orient d x)

private def forced {k L : ℕ} (d : Diagram k L) : Finset (Cell k L) :=
  (Finset.univ.filter (charged d)).image (orient d)

private def forcedAt {k L : ℕ} (d : Diagram k L) (t : ℕ) : Finset (Cell k L) :=
  (forced d).filter fun v => t ≤ freq d v.1

private lemma charge_count {k L : ℕ} (d : Diagram k L)
    (hinv : ∀ {x y}, mates d x = some y → mates d y = some x)
    (hn : ∀ {x y}, mates d x = some y → orient d x ≠ orient d y) :
    k*L = 2*(Finset.univ.filter (charged d)).card + (Finset.univ.filter (fun x => mates d x = none)).card := by
  let hi := Finset.univ.filter (charged d)
  let lo := Finset.univ.filter fun x => ∃ y, mates d x = some y ∧ key d (orient d x) < key d (orient d y)
  let none := Finset.univ.filter fun x => mates d x = Option.none
  have he : hi.card = lo.card := by
    apply Finset.card_bij (fun x hx => (Finset.mem_filter.mp hx).2.choose)
    · intro x hx
      obtain ⟨h,hh⟩ := (Finset.mem_filter.mp hx).2.choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hinv h, hh⟩
    · intro x hx y hy e
      have h := hinv ((Finset.mem_filter.mp hx).2.choose_spec.1)
      rw [e, hinv ((Finset.mem_filter.mp hy).2.choose_spec.1)] at h
      exact (Option.some.inj h).symm
    · intro y hy
      obtain ⟨x,h,hh⟩ := (Finset.mem_filter.mp hy).2
      let hx : x ∈ hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hinv h, hh⟩
      exact ⟨x, hx, Option.some.inj (((Finset.mem_filter.mp hx).2.choose_spec.1).symm.trans (hinv h))⟩
  have hu : hi ∪ lo = Finset.univ \ none := by
    ext x
    simp only [hi, lo, none, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, charged]
    cases h : mates d x with
    | none => simp
    | some y =>
      have h' := lt_or_gt_of_ne (fun he => hn h (key_inj d he))
      simp only [Option.some.injEq, exists_eq_left, reduceCtorEq, not_false_eq_true, iff_true]
      simpa only [exists_eq_left'] using h'.symm
  have hd : Disjoint hi lo := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,h,hh⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨z,e,ee⟩ := (Finset.mem_filter.mp hy).2
    have he' := Option.some.inj (h.symm.trans e)
    subst z
    exact (not_lt_of_ge ee.le) hh
  have h := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  have hb : none.card ≤ k*L := by simpa [Fintype.card_prod] using Finset.card_le_univ none
  change k*L = 2*hi.card + none.card
  omega

private lemma layer_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) {k : ℕ}
    (h : ∀ x ∈ s, f x ≤ k) :
    (∑ t ∈ Finset.range k, (s.filter fun x => t < f x).card) = ∑ x ∈ s, f x := by
  calc
    _ = ∑ t ∈ Finset.range k, ∑ x ∈ s, if t < f x then 1 else 0 := by simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ x ∈ s, ∑ t ∈ Finset.range k, if t < f x then 1 else 0 := Finset.sum_comm
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_boole, Nat.cast_id, ← Finset.card_range (f x)]
  congr 1
  ext t
  simp [Finset.mem_range]
  have := h x hx
  omega

private lemma weight_bound {k L : ℕ} (d : Diagram k L) :
    (Finset.univ.filter (charged d)).card ≤ ∑ t ∈ Finset.range k, (forcedAt d (t+1)).card := by
  have hsum : ∑ v ∈ forced d, {x ∈ Finset.univ.filter (charged d) | orient d x = v}.card =
      (Finset.univ.filter (charged d)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    exact Finset.filter_eq_self.mpr fun x hx => Finset.mem_image_of_mem _ hx
  rw [← hsum]
  simp only [forcedAt, Nat.succ_le_iff]
  rw [layer_sum _ _ (fun v _ => freq_le d v.1)]
  apply Finset.sum_le_sum
  intro v hv
  apply Finset.card_le_card_of_injOn Prod.fst (t := Finset.univ.filter fun j => names d j = v.1)
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst h⟩
  · intro x hx y hy he
    have e := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    apply Prod.ext he
    simp only [orient, Prod.mk.injEq, he, true_and] at e
    split at e <;> simpa using e

/-- Counting charged positions in layers of multiplicity gives a sufficiently constrained layer. -/
private lemma many_forced {k L : ℕ} (d : Diagram k L) (hk : 2 ≤ k)
    (hinv : ∀ {x y}, mates d x = some y → mates d y = some x)
    (hn : ∀ {x y}, mates d x = some y → orient d x ≠ orient d y)
    (hb : (Finset.univ.filter (fun x => mates d x = none)).card < L) :
    ∃ t ∈ Finset.Icc 1 k, let j := (active d t).card; let f := (forcedAt d t).card
      (j = 1 ∧ L ≤ 4*f) ∨ (2 ≤ j ∧ (j-1)*L ≤ 2*f) := by
  classical
  have hc := charge_count d hinv hn
  have hw := weight_bound d
  have hsum : ∑ t ∈ Finset.range k, (active d (t+1)).card = k := by
    simpa only [active, Nat.succ_le_iff] using
      (layer_sum Finset.univ (freq d) (fun i _ => freq_le d i)).trans
        (by simpa [freq] using (Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ) (f := names d) (by simp)).symm)
  by_contra! h
  have hno : ∀ t < k, let j := (active d (t+1)).card; let f := (forcedAt d (t+1)).card
      (j = 1 → 4*f < L) ∧ (2 ≤ j → 2*f < (j-1)*L) := by
    intro t ht
    have hh := h (t+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    dsimp only at hh ⊢
    push Not at hh
    exact hh
  by_cases hm : ∃ i, 2 ≤ freq d i
  · let J := fun t => (active d (t+1)).card
    let C := fun t => (forcedAt d (t+1)).card
    have hzero (t : ℕ) (hz : J t = 0) : C t = 0 := by
      have hz' := Finset.card_eq_zero.mp hz
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h' : x.1 ∈ active d (t+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      rw [hz'] at h'; simp at h'
    have hterm (t : ℕ) (ht : t ∈ Finset.range k) :
        4*C t + (if 0 < J t then L else 0) ≤ 2*J t*L := by
      have hb : (J t = 1 → 4*C t < L) ∧ (2 ≤ J t → 2*C t < (J t-1)*L) := hno t (Finset.mem_range.mp ht)
      rcases lt_trichotomy (J t) 1 with hlt | he | hgt
      · have hz : J t = 0 := by omega
        simp [hz, hzero t hz]
      · simpa [he] using (show 4*C t + L ≤ 2*1*L by have := hb.1 he; omega)
      · have he' : (J t - 1)*L + L = J t*L := by
          calc
            _ = ((J t - 1)+1)*L := by ring
            _ = _ := by rw [Nat.sub_add_cancel (by omega)]
        have := hb.2 (by omega : 2 ≤ J t)
        simp only [if_pos (by omega : 0 < J t), Nat.mul_assoc]
        omega
    have hsum' := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, J, C, hsum] at hsum'
    obtain ⟨i, hi⟩ := hm
    have hj0 : 0 < (active d 1).card := Finset.card_pos.mpr ⟨i, by simp [active]; omega⟩
    have hj1 : 0 < (active d 2).card := Finset.card_pos.mpr ⟨i, by simpa [active]⟩
    have hl : 2*L ≤ ∑ t ∈ Finset.range k, if 0 < (active d (t+1)).card then L else 0 := by
      have hsub : ({0,1} : Finset ℕ) ⊆ Finset.range k := by intro x hx; simp at hx; simp; omega
      have hl' := Finset.sum_le_sum_of_subset hsub
        (f := fun t => if 0 < (active d (t+1)).card then L else 0)
      simpa [Finset.card_pos.mp hj0, Finset.card_pos.mp hj1, two_mul] using hl'
    rw [Nat.mul_assoc] at hsum'
    omega
  · push Not at hm
    have hflat (t : ℕ) (ht : t ≠ 0) : (active d (t+1)).card = 0 ∧ (forcedAt d (t+1)).card = 0 := by
      constructor <;> (apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr)
      · intro x hx; have := (Finset.mem_filter.mp hx).2; have := hm x; omega
      · intro x hx; have := (Finset.mem_filter.mp hx).2; have := hm x.1; omega
    have jj : (active d 1).card = k := by
      rw [Finset.sum_eq_single 0 (fun b _ hb' => (hflat b hb').1) (by simp; omega)] at hsum
      exact hsum
    rw [Finset.sum_eq_single 0 (fun b _ hb' => (hflat b hb').2) (by simp; omega)] at hw
    have h' := (hno 0 (by omega)).2 (show 2 ≤ (active d 1).card by omega)
    simp only [Nat.zero_add, jj] at h' hw
    have hh : (k-1)*L + L = k*L := by
      calc
        _ = ((k-1)+1)*L := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega)]
    omega

private def signed {M : Type*} [Inv M] (b : Bool) (x : M) : M := if b then x else x⁻¹

private def signedLetter (b : Bool) (a : Letter) : Letter := if b then a else flip a

private def getLetter {L : ℕ} (u : F) (i : Fin L) : Letter := u.toWord[i.val]?.getD (0,false)

private lemma getLetter_eq {L : ℕ} (u : F) (i : Fin L) (h : i.val < u.toWord.length) :
    getLetter u i = u.toWord[i.val]'h := by simp [getLetter, List.getElem?_eq_getElem h]

private def matchedLetters {k L : ℕ} (d : Diagram k L) (u : Fin k → F) (x y : Cell k L) : Prop :=
  signedLetter (signs d y.1) (getLetter (u (orient d y).1) (orient d y).2) =
    flip (signedLetter (signs d x.1) (getLetter (u (orient d x).1) (orient d x).2))

private def Model {k L : ℕ} (d : Diagram k L) (t : ℕ) (u : ↥(active d t) → F) : Prop :=
  ∀ x y, mates d x = some y → ∀ hx : (orient d x).1 ∈ active d t,
    ∀ hy : (orient d y).1 ∈ active d t,
    signedLetter (signs d y.1) (getLetter (u ⟨_,hy⟩) (orient d y).2) =
      flip (signedLetter (signs d x.1) (getLetter (u ⟨_,hx⟩) (orient d x).2))

private def fits (T : Finset F) (l : List F) : Prop :=
  ∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹

private def minimal (T : Finset F) (w : F) (k : ℕ) : Prop :=
  ∀ l : List F, l.prod = w → fits T l → k ≤ l.length

private lemma norm_pow_of_double (r : F) (h : FreeGroup.norm (r*r) = 2*FreeGroup.norm r) (m : ℕ) :
    FreeGroup.norm (r^m) = m * FreeGroup.norm r := by
  have hz : (reduceCyclically.conjugator r.toWord).length = 0 := by
    have h' := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically r.toWord)
    have he := reduceCyclically.reduce_flatten_replicate_succ (isReduced_toWord (x := r)) 1
    have he' := congrArg List.length he
    rw [← toWord_pow (x := r)] at he'
    simp only [List.length_append, invRev_length] at h'
    simp only [List.length_append, invRev_length, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at he'
    change (r*r).toWord.length = 2*r.toWord.length at h
    rw [pow_two] at he'
    omega
  have he := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically r.toWord)
  simp only [List.length_append, invRev_length, hz, zero_add, add_zero] at he
  cases m with
  | zero => simp
  | succ m =>
    unfold FreeGroup.norm
    rw [toWord_pow, reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord]
    simp [hz, he, List.length_flatten, List.sum_replicate]

private lemma conjugate_bound (r g : F) (h : FreeGroup.norm (r*r) = 2*FreeGroup.norm r) :
    FreeGroup.norm r ≤ FreeGroup.norm (g*r*g⁻¹) := by
  let w := g*r*g⁻¹
  have pow_norm : ∀ i : ℕ, FreeGroup.norm (w^i) ≤ i * FreeGroup.norm w := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Nat.succ_mul]; exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right ih _)
  let i := 2*FreeGroup.norm g+1
  have he : r^i = g⁻¹*w^i*g := by rw [show w = g*r*g⁻¹ from rfl, conj_pow]; group
  have hc := (FreeGroup.norm_mul_le (g⁻¹*w^i) g).trans (Nat.add_le_add_right (FreeGroup.norm_mul_le g⁻¹ (w^i)) _)
  rw [← he, norm_inv_eq, norm_pow_of_double r h] at hc
  have hd := pow_norm i
  change FreeGroup.norm r ≤ FreeGroup.norm w
  by_contra! hbad
  have hh := Nat.mul_le_mul_left i (show FreeGroup.norm w+1 ≤ FreeGroup.norm r by omega)
  rw [Nat.mul_add, Nat.mul_one] at hh
  dsimp only [i] at hc hh hd
  omega

private lemma signed_norm (b : Bool) (u : F) : FreeGroup.norm (signed b u) = FreeGroup.norm u := by
  cases b <;> simp [signed]

private lemma signed_square (b : Bool) (u : F) (h : FreeGroup.norm (u*u) = 2*FreeGroup.norm u) :
    FreeGroup.norm (signed b u * signed b u) = 2*FreeGroup.norm (signed b u) := by
  cases b <;> simp [signed, ← mul_inv_rev, h]

private lemma word_signed {L : ℕ} (s : Bool) (u : F) (j : Fin L) (h : FreeGroup.norm u = L) :
    (signed s u).toWord[j.val]'(by change j.val < FreeGroup.norm (signed s u); rw [signed_norm, h]; exact j.isLt) =
      signedLetter s (getLetter u (if s then j else j.rev)) := by
  cases s
  · have hj : j.val < u.toWord.length := by change j.val < FreeGroup.norm u; simpa [h] using j.isLt
    have e : (j.rev).val = u.toWord.length-1-j.val := by simp [Fin.rev, FreeGroup.norm] at h ⊢; omega
    simp only [signed, Bool.false_eq_true, if_false, signedLetter, toWord_inv]
    rw [getLetter_eq _ _ (by rw [e]; omega)]
    have hlen : u.toWord.length = L := h
    have ee : u.toWord.length - 1 - j.val = L - (j.val+1) := by omega
    simp [invRev, List.getElem_reverse, flip, ee]
  · simp only [signed, if_true, signedLetter]
    rw [getLetter_eq _ _ (by change j.val < FreeGroup.norm u; simpa [h] using j.isLt)]

private lemma terminal_iff {k : ℕ} {w : F} {g r : Fin k → F} (x : WPos w g r) :
    gluePos x = x ↔ x.row = 0 ∨ ∃ i, x.row = rowId i 1 := by
  rw [gluePos_fixed]
  rcases row_cases x.row with hz | ⟨i,s,hs⟩
  · rw [hz]; simp
  · rw [hs, swapRow_row, row_eq]
    simp only [row_ne_zero, false_or, true_and]
    constructor
    · intro e
      have hs' : s = 1 := by fin_cases s <;> first | rfl | contradiction
      exact ⟨i, by rw [hs']⟩
    · rintro ⟨j,h⟩
      rw [(row_eq _ _ _ _).mp h |>.2]
      rfl

private lemma relator_position {k L : ℕ} {w : F} {g r : Fin k → F}
    (h : ∀ i, FreeGroup.norm (r i) = L) (x : Cell k L) :
    x.2.val < (words w g r (rowId x.1 1)).length := by
  simp only [words, table_row, Matrix.cons_val_succ, Matrix.cons_val_zero]
  change x.2.val < FreeGroup.norm (r x.1)
  rw [h]; exact x.2.isLt

private def cellPos {k L : ℕ} {w : F} {g r : Fin k → F}
    (h : ∀ i, FreeGroup.norm (r i) = L) (x : Cell k L) : WPos w g r :=
  Pos.point (rowId x.1 1) x.2.val (relator_position h x)

private lemma cellPos_inj {k L : ℕ} {w : F} {g r : Fin k → F}
    (h : ∀ i, FreeGroup.norm (r i) = L) : Function.Injective (cellPos (w := w) (g := g) h) := by
  intro x y he
  exact Prod.ext ((row_eq _ _ _ _).mp (congrArg Pos.row he)).1 (Fin.ext (congrArg Pos.col he))

private lemma terminal_cases {k L : ℕ} {w : F} {g r : Fin k → F}
    (h : ∀ i, FreeGroup.norm (r i) = L) {x : WPos w g r} (ht : gluePos x = x) :
    x.row = 0 ∨ ∃ p : Cell k L, x = cellPos h p := by
  rcases (terminal_iff _).mp ht with h | ⟨i,hi⟩
  · exact Or.inl h
  have hb : x.col < L := by
    have e := x.bound
    rw [hi] at e
    simp [words] at e
    change x.col < FreeGroup.norm (r i) at e
    rwa [h] at e
  exact Or.inr ⟨(i,⟨x.col,hb⟩), Pos.ext hi rfl⟩

private lemma erase_identities {T : Finset F} {w : F} {k : ℕ} (hm : minimal T w k)
    (v : Fin k → F) (hw : (List.ofFn v).prod = w)
    (hfit : ∀ i, v i ≠ 1 → fits T [v i]) (i : Fin k) : v i ≠ 1 := by
  intro he
  let l := List.ofFn v
  let l' := l.filter (· != 1)
  have hp : l'.prod = w := (List.prod_filter_bne_one l).trans hw
  have hsub : l'.length < k := by
    have e : l'.length < l.length := by
      have hsub : l'.Sublist l := List.filter_sublist
      by_contra! h
      have eq := hsub.eq_of_length_le h
      have hmem : v i ∈ l := List.mem_ofFn.mpr ⟨i,rfl⟩
      rw [← eq, List.mem_filter] at hmem
      simpa [he] using hmem.2
    simpa [l] using e
  have hfits : fits T l' := by
    intro x hx
    have ⟨hx', hh⟩ := List.mem_filter.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx'
    exact hfit j (by simpa using hh) _ (by simp)
  exact (not_lt_of_ge (hm l' hp hfits)) hsub

private lemma neutralize {L : ℕ} (v : Fin L → F) (p : Fin L) (q : F) :
    ∃ z, (List.ofFn (fun j => if j = p then z else v j)).prod = q := by
  induction L generalizing q with
  | zero => exact Fin.elim0 p
  | succ L ih =>
    refine Fin.cases ?_ (fun p => ?_) p
    · refine ⟨q*(List.ofFn (v ∘ Fin.succ)).prod⁻¹, ?_⟩
      simp [List.ofFn_succ, Function.comp_def, mul_assoc]
    · obtain ⟨z,hz⟩ := ih (v ∘ Fin.succ) p ((v 0)⁻¹*q)
      refine ⟨z, ?_⟩
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.succ_ne_zero, Ne.symm, if_false, Fin.succ_inj]
      change v 0 * (List.ofFn (fun j => if j = p then z else (v ∘ Fin.succ) j)).prod = q
      rw [hz]; group

private lemma ofFn_rev {L : ℕ} {M : Type*} (v : Fin L → M) :
    List.ofFn (v ∘ Fin.rev) = (List.ofFn v).reverse := by
  apply List.ext_getElem
  · simp
  · intro j h h'
    simp [List.getElem_reverse, Function.comp_def, Fin.rev]
    congr 1; apply Fin.ext; simp; omega

private lemma product_signed {L : ℕ} (v : Fin L → F) (b : Bool) :
    (List.ofFn (fun j => signed b (v (if b then j else j.rev)))).prod = signed b (List.ofFn v).prod := by
  cases b
  · simp only [signed, Bool.false_eq_true, if_false, List.prod_inv_reverse, ← List.map_reverse,
      ← ofFn_rev, List.map_ofFn, Function.comp_def]
  · simp [signed]

private lemma prod_getLetter {L : ℕ} (u : F) (h : FreeGroup.norm u = L) :
    (List.ofFn fun j : Fin L => letterVal (getLetter u j)).prod = u := by
  subst L
  change (List.ofFn fun j : Fin u.toWord.length => letterVal (getLetter u j)).prod = u
  have he : (List.ofFn fun j : Fin u.toWord.length => letterVal (getLetter u j)) = u.toWord.map letterVal := by
    rw [List.ofFn_eq_map]
    have hget (j : Fin u.toWord.length) := getLetter_eq u j j.isLt
    simp_rw [hget]
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map letterVal) (List.map_getElem_finRange u.toWord)
  rw [he, prod_letters, mk_toWord]

private lemma Pos.eval_reindex {B L : ℕ} {len : Fin B → ℕ} (f : Pos len → F) (i : Fin B)
    (h : len i = L) (v : Fin L → F) (hv : ∀ j : Fin L, f (Pos.point i j (h.symm ▸ j.isLt)) = v j) :
    Pos.eval f i = (List.ofFn v).prod := by
  subst L
  unfold Pos.eval
  simp_rw [hv]

/- Replacing the letters along a matched strand can make both copies of its relator trivial. -/
set_option maxHeartbeats 600000 in
private lemma trivial_pair_impossible {T : Finset F} {w : F} {k L : ℕ}
    (g u : Fin k → F) (sgn : Fin k → Bool) (hu : ∀ i, u i ∈ T)
    (hL : ∀ i, FreeGroup.norm (u i) = L) (hmin : minimal T w k)
    (r : Fin k → F) (hr : r = fun i => signed (sgn i) (u i))
    (G : Gluing (WPos w g r)) (hg : ∀ x, G.glue x = gluePos x)
    (hcan : ∀ f : WPos w g r → F, (∀ x, f (G.cancel x) = (f x)⁻¹) →
      ((Pos.all _).map f).prod = 1)
    (hc : ∀ x, lab (G.cancel x) = flip (lab x))
    (x y : {x // G.terminal x}) (hmate : G.mate x = y) (a b : Cell k L)
    (hR : ∀ i, FreeGroup.norm (r i) = L)
    (hx : x.val = cellPos hR a)
    (hy : y.val = cellPos hR b)
    (hu' : u a.1 = u b.1)
    (hp : (if sgn a.1 then a.2 else a.2.rev) = (if sgn b.1 then b.2 else b.2.rev)) : False := by
  classical
  let off (p : Cell k L) := if sgn p.1 then p.2 else p.2.rev
  have hLab (p : Cell k L) : lab (cellPos (w := w) (g := g) hR p) =
      signedLetter (sgn p.1) (getLetter (u p.1) (off p)) := by
    change (words w g r (rowId p.1 1))[p.2.val]'(relator_position hR p) = _
    have he : words w g r (rowId p.1 1) = (signed (sgn p.1) (u p.1)).toWord := by simp [words, hr]
    simpa only [he, off] using word_signed (sgn p.1) (u p.1) p.2 (hL p.1)

  let C (z : WPos w g r) := G.step.SameCycle x.val z
  have hcell (p : Cell k L) : C (cellPos hR p) ↔ p = a ∨ p = b := by
    constructor
    · intro h
      have ht : G.terminal (cellPos hR p) := by
        unfold Gluing.terminal; rw [hg]
        exact (terminal_iff _).mpr (Or.inr ⟨p.1,rfl⟩)
      rcases G.terminal_on_cycle x ht h with e | e
      · exact Or.inl (cellPos_inj hR (e.trans hx))
      · rw [hmate, hy] at e
        exact Or.inr (cellPos_inj hR e)
    · rintro (rfl | rfl)
      · rw [← hx]
      · rw [← hy, ← hmate]
        exact ⟨G.returnTime x.property, by rw [zpow_natCast]; rfl⟩
  have heq (p : Cell k L) : p = a ∨ p = b ↔ (p.1 = a.1 ∨ p.1 = b.1) ∧ off p = off a := by
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl,rfl⟩
      · exact ⟨Or.inr rfl,hp.symm⟩
    · rintro ⟨hh,he⟩
      rcases hh with hh | hh
      · left; apply Prod.ext hh; dsimp [off] at he; rw [hh] at he
        split at he <;> simpa using he
      · right; apply Prod.ext hh
        have e : off p = off b := he.trans hp
        dsimp [off] at e; rw [hh] at e
        split at e <;> simpa using e
  let v (i : Fin k) (j : Fin L) := letterVal (getLetter (u i) j)
  obtain ⟨z,hz⟩ := neutralize (v a.1) (off a) 1
  let bit := (getLetter (u a.1) (off a)).2
  let fresh := signed bit z
  let repl (l : Letter) := signed l.2 fresh
  have rf (l : Letter) : repl (flip l) = (repl l)⁻¹ := by cases l with | mk i b => cases b <;> simp [repl, flip, signed]
  let f (z : WPos w g r) : F := if C z then repl (lab z) else letterVal (lab z)
  have hcancel (z : WPos w g r) : f (G.cancel z) = (f z)⁻¹ := by
    have e : C (G.cancel z) ↔ C z := G.cycle_cancel x z
    by_cases hz : C z <;> simp [f,e,hc,rf,hz]
  have hglue (z : WPos w g r) (ht : ¬ G.terminal z) : f (G.glue z) = (f z)⁻¹ := by
    have e : C (G.glue z) ↔ C z := G.cycle_glue x z
    have h : gluePos z ≠ z := by intro he; exact ht ((hg z).trans he)
    have hl' : lab (G.glue z) = flip (lab z) := by rw [hg]; exact lab_gluePos z h
    by_cases hz : C z <;> simp [f,e,hl',rf,hz]
  have hor (s : Bool) (l : Letter) : letterVal (signedLetter s l) = signed s (letterVal l) := by
    cases s <;> simp [signedLetter,signed]
  have hreplace (p : Cell k L) : f (cellPos hR p) = signed (sgn p.1)
      (if (p.1 = a.1 ∨ p.1 = b.1) ∧ off p = off a then z else v p.1 (off p)) := by
    by_cases h : p = a ∨ p = b
    · have htag : u p.1 = u a.1 := by
        rcases h with rfl | rfl
        · rfl
        · exact hu'.symm
      have he := (heq p).mp h
      have hbase (s : Bool) : repl (signedLetter s (getLetter (u a.1) (off a))) = signed s z := by
        have hb : (getLetter (u a.1) (off a)).2 = bit := rfl
        cases s <;> cases ht : bit <;> simp [repl, signedLetter, flip, fresh, signed, hb, ht]
      simp only [f, if_pos ((hcell p).mpr h), hLab, he.1, he.2, true_and, if_true, htag, hbase]
    · have h₁ : ¬ C (cellPos hR p) := fun e => h ((hcell p).mp e)
      have h₂ : ¬ ((p.1 = a.1 ∨ p.1 = b.1) ∧ off p = off a) := fun e => h ((heq p).mpr e)
      simpa only [f, h₁, h₂, if_false, hLab] using hor (sgn p.1) (getLetter (u p.1) (off p))
  let v' (i : Fin k) (j : Fin L) := if (i = a.1 ∨ i = b.1) ∧ j = off a then z else v i j
  have ev (i : Fin k) : Pos.eval f (rowId i 1) = signed (sgn i) (List.ofFn (v' i)).prod := by
    rw [← product_signed]
    apply Pos.eval_reindex f _ (by simpa [words, FreeGroup.norm] using hR i)
    intro j
    exact hreplace (i,j)
  have ev_id (i : Fin k) (hi : i = a.1 ∨ i = b.1) : Pos.eval f (rowId i 1) = 1 := by
    rw [ev]
    have he : v i = v a.1 := by
      rcases hi with rfl | rfl
      · rfl
      · simp [v, hu']
    have h : (List.ofFn (v' i)).prod = 1 := by simpa [v',hi,he] using hz
    rw [h]; simp [signed]
  have ev_orig (i : Fin k) (hi : ¬ (i = a.1 ∨ i = b.1)) : Pos.eval f (rowId i 1) = r i := by
    rw [ev, hr]
    simp only [v', hi, false_and, if_false]
    rw [prod_getLetter _ (hL i)]
  have ev0 : Pos.eval f 0 = w⁻¹ := by
    have hfun (j : Fin ((words w g r 0).length)) :
        f (Pos.point 0 j j.isLt) = letterVal (lab (Pos.point 0 j j.isLt)) := by
      have ht : G.terminal (Pos.point 0 j j.isLt : WPos w g r) := by
        unfold Gluing.terminal; rw [hg]; exact (terminal_iff _).mpr (Or.inl rfl)
      have hn : ¬ C (Pos.point 0 j j.isLt) := by
        intro h
        rcases G.terminal_on_cycle x ht h with e | e
        · rw [hx] at e
          exact row_ne_zero a.1 1 (congrArg Pos.row e).symm
        · rw [hmate,hy] at e
          exact row_ne_zero b.1 1 (congrArg Pos.row e).symm
      simp [f,hn]
    calc
      _ = Pos.eval (fun p : WPos w g r => letterVal (lab p)) 0 := by unfold Pos.eval; simp_rw [hfun]
      _ = _ := by rw [eval_lab (w := w) (g := g) (r := r)]; simp [words, ← inv_mk, mk_toWord]
  have ev2 (i : Fin k) : Pos.eval f (rowId i 2) = (Pos.eval f (rowId i 0))⁻¹ := by
    let len (s : Fin 3) := (words w g r (rowId i s)).length
    let v (j : Fin (len 0)) := f (Pos.point (rowId i 0) j j.isLt)
    change Pos.eval f (rowId i 2) = signed false (List.ofFn v).prod
    have hi : len 2 = len 0 := length_swap w g r i 0
    rw [← product_signed v false]; simp only [signed, Bool.false_eq_true, if_false]
    apply Pos.eval_reindex f _ hi
    intro j
    let p : WPos w g r := Pos.point (rowId i 0) j.rev j.rev.isLt
    have hn : ¬ G.terminal p := by
      unfold Gluing.terminal; rw [hg, gluePos_fixed]
      intro e
      change swapRow (rowId i 0) = rowId i 0 at e
      rw [swapRow_row] at e
      exact (by decide : swapSlot 0 ≠ 0) ((row_eq _ _ _ _).mp e).2
    have hj : j.val < (words w g r (rowId i 2)).length := by
      change j.val < len 2
      rw [hi]; exact j.isLt
    have e : G.glue p = Pos.point (rowId i 2) j hj := by
      rw [hg]
      have hn' : swapRow p.row ≠ p.row := fun h => hn ((hg p).trans ((gluePos_fixed p).mpr h))
      simp only [gluePos, dif_neg hn']
      apply Pos.ext
      · change swapRow (rowId i 0) = rowId i 2
        rw [swapRow_row, show swapSlot 0 = 2 by decide]
      · simp only [Pos.col_at,p,Fin.rev]
        change len 0 - (len 0 - (j.val+1)+1) = j.val
        have := j.isLt; omega
    have he := hglue p hn
    rwa [e] at he
  let v'' (i : Fin k) := Pos.eval f (rowId i 0) * Pos.eval f (rowId i 1) * (Pos.eval f (rowId i 0))⁻¹
  have hprod := hcan f hcancel
  rw [Pos.prod_all, table_eval, ev0] at hprod
  simp_rw [ev2] at hprod
  have hv : (List.ofFn v'').prod = w := by
    apply mul_left_cancel (a := w⁻¹)
    simpa only [inv_mul_cancel] using hprod
  have hid (i : Fin k) (hi : i = a.1 ∨ i = b.1) : v'' i = 1 := by simp [v'', ev_id _ hi]
  apply erase_identities hmin v'' hv ?_ a.1 (hid _ (Or.inl rfl))
  intro i hi y hy'
  have hh : ¬ (i = a.1 ∨ i = b.1) := fun h => hi (hid _ h)
  have e : y = v'' i := by simpa using hy'
  subst y
  refine ⟨u i, hu i, Pos.eval f (rowId i 0), ?_⟩
  unfold v''
  rw [ev_orig _ hh, congrFun hr i]
  cases sgn i <;> simp [signed]

set_option maxHeartbeats 600000 in
private lemma pattern_from_witness {k L : ℕ} {T : Finset F} {w : F}
    (g u : Fin k → F) (sgn : Fin k → Bool) (hu : ∀ i, u i ∈ T)
    (hL : ∀ i, FreeGroup.norm (u i) = L) (hmin : minimal T w k)
    (hs : FreeGroup.norm w < L)
    (hw : (List.ofFn (fun i => g i * signed (sgn i) (u i) * (g i)⁻¹)).prod = w) :
    ∃ d : Diagram k L, (∀ i, u (names d i) = u i) ∧
      (∀ i j, 0 < freq d i → 0 < freq d j → u i = u j → i = j) ∧
      (∀ {x y}, mates d x = some y → mates d y = some x) ∧
      (∀ {x y}, mates d x = some y → orient d x ≠ orient d y) ∧
      (Finset.univ.filter (fun x => mates d x = none)).card < L ∧
      ∀ x y, mates d x = some y → matchedLetters d u x y := by
  classical
  let r i := signed (sgn i) (u i)
  have hR : ∀ i, FreeGroup.norm (r i) = L := fun i => (signed_norm _ _).trans (hL i)
  obtain ⟨C⟩ := cancellation_exists (lab (w := w) (g := g) (r := r)) _ Pos.all_sorted (mk_all hw)
  let G : Gluing (WPos w g r) := ⟨involPerm C.mate C.involutive,
    involPerm gluePos gluePos_inv, rfl, rfl⟩
  let pos (p : Cell k L) : {x // G.terminal x} :=
    ⟨cellPos hR p, (terminal_iff _).mpr (Or.inr ⟨p.1,rfl⟩)⟩
  have pos_inj : Function.Injective pos := fun _ _ h => cellPos_inj hR (congrArg Subtype.val h)
  let m (p : Cell k L) : Option (Cell k L) :=
    if h : ∃ q, G.mate (pos p) = pos q then some h.choose else none
  have hm (p q : Cell k L) : m p = some q ↔ G.mate (pos p) = pos q := by
    constructor
    · intro h
      unfold m at h
      split at h
      · exact (‹∃ q, G.mate (pos p) = pos q›).choose_spec.trans (congrArg pos (Option.some.inj h))
      · contradiction
    · intro h
      have e : ∃ q, G.mate (pos p) = pos q := ⟨q,h⟩
      unfold m; rw [dif_pos e]
      exact congrArg some (pos_inj (e.choose_spec.symm.trans h))
  have hn (p : Cell k L) : m p = none ↔ (G.mate (pos p)).val.row = 0 := by
    have ht : gluePos (G.mate (pos p)).val = (G.mate (pos p)).val := (G.mate (pos p)).property
    rcases terminal_cases hR ht with hh | ⟨q,hq⟩
    · have he : ¬∃ q, G.mate (pos p) = pos q := by
        rintro ⟨q,he⟩
        exact row_ne_zero q.1 1 ((congrArg (fun z => z.val.row) he).symm.trans hh)
      simp only [m, dif_neg he, hh]
    · have he : m p = some q := (hm _ _).mpr (Subtype.ext hq)
      rw [he, hq]
      simp [cellPos, row_ne_zero]
  have hnone : (Finset.univ.filter (fun x => m x = none)).card < L := by
    apply lt_of_le_of_lt (Finset.card_le_card_of_injOn
      (fun p : Cell k L => (G.mate (pos p)).val.col) (t := Finset.range (FreeGroup.norm w)) ?_ ?_)
    · simpa only [Finset.card_range] using hs
    · intro p hp
      have h := (hn p).mp (Finset.mem_filter.mp hp).2
      have hb := (G.mate (pos p)).val.bound
      rw [h] at hb
      simpa [words, FreeGroup.norm, toWord_inv] using hb
    · intro p hp q hq e
      have he := Pos.ext (((hn p).mp (Finset.mem_filter.mp hp).2).trans
        ((hn q).mp (Finset.mem_filter.mp hq).2).symm) e
      exact pos_inj (G.mate_involutive.injective (Subtype.ext he))
  let bad := Finset.univ.filter fun p : {x // G.terminal x} =>
    ∃ q : {x // G.terminal x}, p.val.Adj q.val ∧ ¬ (G.mate q).val.Adj (G.mate p).val
  have hbad : bad.card ≤ (3*k+1)^2 := by
    have hinv : Function.Involutive G.cancel := C.involutive
    have hnested : ∀ {x y}, x < y → y < G.cancel x → x < G.cancel y ∧ G.cancel y < G.cancel x :=
      fun {x y} => C.nested (Pos.mem_all x) (Pos.mem_all y)
    have hletters : ∀ x, lab (G.cancel x) = flip (lab x) := fun x => C.letters x (Pos.mem_all x)
    have hne : ∀ x, G.cancel x ≠ x := by
      intro x hx; have h := congrArg Prod.snd (hletters x); rw [hx] at h; change (lab x).2 = !(lab x).2 at h; exact (by decide : ∀ b : Bool, b ≠ !b) _ h
    have hblock := Pos.no_internal hinv hnested hne (fun x hx => no_lab_adj hx (hletters x))
    have hbreak := (glue_breaks G (by intros; apply gluePos_adj; assumption)).trans
      (Pos.card_breaks hinv hnested hblock)
    simpa [bad, pow_two, Nat.mul_comm 3 k] using hbreak
  have hA : (anchors m).card ≤ budget k := by
    let b (p : Cell k L) : Fin k ⊕ ↥bad :=
      if p.2.val = 0 then Sum.inl p.1 else
        if h : ∃ q : ↥bad, q.val = pos (prev p) then Sum.inr h.choose else Sum.inl p.1
    have he (p : Cell k L) (hp : p ∈ anchors m) (hz : p.2.val ≠ 0) : ∃ q : ↥bad, q.val = pos (prev p) := by
      refine ⟨⟨pos (prev p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos p, ?_⟩⟩, rfl⟩
      constructor
      · exact ⟨rfl, by simp [pos, cellPos, prev]; omega⟩
      · intro ee
        have hbad' : ¬ follows (m (prev p)) (m p) := (Finset.mem_filter.mp hp).2.resolve_left hz
        apply hbad'
        cases hp' : m (prev p) with
        | none =>
          have hrow := (hn _).mp hp'
          rw [(hn _).mpr (ee.1.trans hrow)]
          trivial
        | some a =>
          have ha := (hm _ _).mp hp'
          rw [ha] at ee
          cases hp'' : m p with
          | none =>
            have hz := (hn _).mp hp''
            exact (row_ne_zero a.1 1 (ee.1.symm.trans hz)).elim
          | some c =>
            rw [(hm _ _).mp hp''] at ee
            exact ⟨((row_eq c.1 a.1 1 1).mp ee.1).1.symm, ee.2⟩
    have hcard := Finset.card_le_card_of_injOn b (s := anchors m) (t := Finset.univ) (by simp) (by
      intro p hp q hq eq
      by_cases hz : p.2.val = 0 <;> by_cases hw : q.2.val = 0
      · simp [b, hz, hw] at eq
        exact Prod.ext eq (Fin.ext (hz.trans hw.symm))
      · simp only [b, if_pos hz, if_neg hw, dif_pos (he q hq hw), reduceCtorEq] at eq
      · simp only [b, if_neg hz, if_pos hw, dif_pos (he p hp hz), reduceCtorEq] at eq
      · have ep := (he p hp hz).choose_spec
        have eq' := (he q hq hw).choose_spec
        have ee := Sum.inr.inj (show Sum.inr (he p hp hz).choose = Sum.inr (he q hq hw).choose by
          simpa only [b, if_neg hz, if_neg hw, dif_pos (he p hp hz), dif_pos (he q hq hw)] using eq)
        have e := pos_inj (ep.symm.trans ((congrArg Subtype.val ee).trans eq'))
        have hrow := congrArg (fun z : Cell k L => z.1) e
        have hcol := congrArg (fun z : Cell k L => z.2.val) e
        change p.2.val-1 = q.2.val-1 at hcol
        exact Prod.ext hrow (Fin.ext (by omega)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hcard
    unfold budget
    rw [Nat.mul_comm k 3, add_comm]
    exact hcard.trans (Nat.add_le_add_left hbad k)
  let nm (i : Fin k) := (Finset.univ.filter fun j => u j = u i).min' ⟨i, by simp⟩
  have hnm (i) : u (nm i) = u i := by
    have h : nm i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => u j = u i) :=
      Finset.min'_mem _ _
    exact (Finset.mem_filter.mp h).2
  have nm_eq (i j) (h : u i = u j) : nm i = nm j := by unfold nm; simp [h]
  let d : Diagram k L := (nm,sgn,⟨m,hA⟩)
  refine ⟨d, hnm, ?_, ?_, ?_, hnone, ?_⟩
  · intro i j hi hj he
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hi
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hj
    have ha' : nm a = i := (Finset.mem_filter.mp ha).2
    have hb' : nm b = j := (Finset.mem_filter.mp hb).2
    exact ha'.symm.trans ((nm_eq a b ((hnm a).symm.trans (ha' ▸ he) |>.trans
      (hb'.symm ▸ hnm b))).trans hb')
  · intro x y h
    apply (hm _ _).mpr
    rw [← (hm _ _).mp h, G.mate_involutive]
  · intro x y h he
    have hh := (hm _ _).mp h
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact trivial_pair_impossible g u sgn hu hL hmin r rfl G (fun _ => rfl)
      (fun f hf => C.relabel f (fun x _ => hf x)) (fun x => C.letters x (Pos.mem_all x))
      (pos x) (pos y) hh x y hR rfl rfl ((hnm x.1).symm.trans ((congrArg u h1).trans (hnm y.1))) h2
  · intro x y h
    have e := G.mate_label lab (fun x => C.letters x (Pos.mem_all x)) (fun x => lab_gluePos x) (pos x)
    rw [(hm _ _).mp h] at e
    have el (x : Cell k L) : lab (pos x).val =
        signedLetter (sgn x.1) (getLetter (u x.1) (if sgn x.1 then x.2 else x.2.rev)) := by
      change (words w g r (rowId x.1 1))[x.2.val]'(relator_position hR x) = _
      have he : words w g r (rowId x.1 1) = (signed (sgn x.1) (u x.1)).toWord := by simp [words, r]
      simpa only [he] using word_signed (sgn x.1) (u x.1) x.2 (hL x.1)
    simpa only [matchedLetters, orient, d, hnm, ← el] using e

private def pool (n : ℕ) : Finset F :=
  ((List.finite_length_eq Letter (n+1)).preimage toWord_injective.injOn).toFinset.filter
    (fun w => FreeGroup.norm (w*w) = 2*(n+1))

private lemma mem_pool {n : ℕ} {u : F} : u ∈ pool n ↔ FreeGroup.norm u = n+1 ∧
    FreeGroup.norm (u*u) = 2*(n+1) := by
  simp only [pool, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
  rfl

private lemma min_witness (T : Finset F) {A n : ℕ}
    (h : ∃ l : List F, l.length ≤ A ∧ l.prod ≠ 1 ∧ FreeGroup.norm l.prod ≤ n ∧ fits T l) :
    ∃ k ≤ A, ∃ w : F, w ≠ 1 ∧ FreeGroup.norm w ≤ n ∧ minimal T w k ∧
      ∃ (g u : Fin k → F) (s : Fin k → Bool), (∀ i, u i ∈ T) ∧
        (List.ofFn (fun i => g i * signed (s i) (u i) * (g i)⁻¹)).prod = w := by
  obtain ⟨l,hA,hne,hn,ht⟩ := h
  let w := l.prod
  have p : ∃ k, ∃ l' : List F, l'.length = k ∧ l'.prod = w ∧ fits T l' :=
    ⟨l.length,l,rfl,rfl,ht⟩
  obtain ⟨l',hl',hp,hf⟩ := Nat.find_spec p
  have hmin : minimal T w (Nat.find p) := fun t h₁ h₂ => Nat.find_min' p ⟨t,rfl,h₁,h₂⟩
  have hs (i : Fin l'.length) : ∃ r ∈ T, ∃ g : F, ∃ s : Bool,
      l'[i.val] = g * signed s r * g⁻¹ := by
    obtain ⟨r,hr,g,hg|hg⟩ := hf _ (List.getElem_mem i.isLt)
    · exact ⟨r,hr,g,true,hg⟩
    · exact ⟨r,hr,g,false,hg⟩
  choose u hu g s he using hs
  refine ⟨l'.length, hl'.trans_le ((hmin l rfl ht).trans hA), w, hne, hn, hl'.symm ▸ hmin, g,u,s,hu,?_⟩
  simp_rw [← he]
  change (List.ofFn l'.get).prod = w
  rwa [List.ofFn_get]

private lemma good_witness_size {n k : ℕ} {T : Finset F} (hT : T ⊆ pool n)
    (w : F) (hne : w ≠ 1) (hn : FreeGroup.norm w ≤ n)
    (g u : Fin k → F) (s : Fin k → Bool) (hu : ∀ i, u i ∈ T)
    (hw : (List.ofFn (fun i => g i * signed (s i) (u i) * (g i)⁻¹)).prod = w) : 2 ≤ k := by
  match k with
  | 0 => simp at hw; exact (hne hw.symm).elim
  | 1 =>
    have he := (mem_pool.mp (hT (hu 0)))
    have hs := signed_square (s 0) (u 0) (he.2.trans (by rw [he.1]))
    have hl := conjugate_bound _ (g 0) hs
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hw
    rw [hw, signed_norm, he.1] at hl
    omega
  | k+2 => omega

private lemma letter_avoid_card (a : Letter) : Fintype.card {b : Letter // b ≠ flip a} = 3 := by
  simp [Fintype.card_subtype_compl, Fintype.card_prod]

private def choiceLetter (a : Letter) : Fin 3 ≃ {b : Letter // b ≠ flip a} :=
  (Fintype.equivFinOfCardEq (letter_avoid_card a)).symm

private lemma reduced_form {l : List Letter} : IsReduced l ↔ l.IsChain (fun a b => b ≠ flip a) := by
  apply List.IsChain.iff
  intro a b
  rcases a with ⟨a,p⟩; rcases b with ⟨b,q⟩
  cases p <;> cases q <;> simp [flip, eq_comm]

private lemma letters_no_backtracking {n : ℕ} (u : ↥(pool n)) (j : Fin (n+1)) (h : j.val ≠ 0) :
    getLetter u.val j ≠ flip (getLetter u.val (⟨j.val-1, by have := j.isLt; omega⟩ : Fin (n+1))) := by
  have hl : u.val.toWord.length = n+1 := (mem_pool.mp u.property).1
  have hred := reduced_form.mp (isReduced_toWord (x := u.val))
  have hlen : j.val - 1 + 1 < u.val.toWord.length := by rw [hl]; omega
  have e := List.isChain_iff_getElem.mp hred _ hlen
  have hju : j.val < u.val.toWord.length := by omega
  have hjv : j.val-1 < u.val.toWord.length := by omega
  rw [getLetter_eq _ j hju, getLetter_eq _ (⟨j.val-1, by omega⟩ : Fin (n+1)) hjv]
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ j.val)] using e

private def freeCells {k L : ℕ} (d : Diagram k L) (t : ℕ) : Finset (Cell k L) :=
  (active d t ×ˢ Finset.univ) \ forcedAt d t

private lemma card_freeCells {k L : ℕ} (d : Diagram k L) (t : ℕ) :
    (freeCells d t).card = (active d t).card*L - (forcedAt d t).card := by
  have h : forcedAt d t ⊆ active d t ×ˢ Finset.univ := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_univ _⟩
  simp [freeCells, Finset.card_sdiff_of_subset h]

private abbrev Assignment {k : ℕ} (n : ℕ) (d : Diagram k (n+1)) (t : ℕ) :=
  {u : ↥(active d t) → ↥(pool n) // Model d t (fun i => (u i).val)}

set_option maxHeartbeats 600000 in
private lemma count_assignment {k : ℕ} (n : ℕ) (d : Diagram k (n+1)) (t : ℕ) :
    Fintype.card (Assignment n d t) ≤
      4^(active d t).card * 3^((active d t).card*(n+1) - (forcedAt d t).card) := by
  classical
  let code (u : Assignment n d t) : (↥(active d t) → Letter) × (↥(freeCells d t) → Fin 3) :=
    (fun i => getLetter (u.val i).val (0 : Fin (n+1)), fun v =>
      let i : ↥(active d t) := ⟨v.val.1, (Finset.mem_product.mp (Finset.mem_sdiff.mp v.property).1).1⟩
      if h : v.val.2.val = 0 then 0 else
        (choiceLetter (getLetter (u.val i).val (prev v.val).2)).symm
          ⟨getLetter (u.val i).val v.val.2, letters_no_backtracking (u.val i) _ h⟩)
  have inj : Function.Injective code := by
    intro u v eq
    have he (z : Cell k (n+1)) (hz : z.1 ∈ active d t) :
        getLetter (u.val ⟨_,hz⟩).val z.2 = getLetter (v.val ⟨_,hz⟩).val z.2 := by
      induction z using (InvImage.wf (key d) wellFounded_lt).induction with
      | h z ih =>
        by_cases hf : z ∈ forcedAt d t
        · obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
          obtain ⟨y,hxy,hk⟩ := (Finset.mem_filter.mp hx).2
          have hy : (orient d y).1 ∈ active d t := by
            have := key_order hk
            have hu := (Finset.mem_filter.mp hz).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.trans (hxz ▸ this)⟩
          have hix : (orient d x).1 ∈ active d t := hxz.symm ▸ hz
          have e := ih (orient d y) (show key d (orient d y) < key d z from hxz ▸ hk) hy
          have eu := u.property x y hxy hix hy
          have ev := v.property x y hxy hix hy
          have es := eu.symm.trans (congrArg (signedLetter (signs d y.1)) e) |>.trans ev
          cases hs : signs d x.1 <;> simpa [hs, signedLetter, hxz, Function.Injective.eq_iff (show Function.Injective flip from Function.Involutive.injective flip_flip)] using es
        · by_cases h0 : z.2.val = 0
          · have e := congrFun (congrArg Prod.fst eq) ⟨z.1,hz⟩
            have hz0 : z.2 = 0 := Fin.ext h0
            simpa [code, hz0] using e
          · have hpos : key d (prev z) < key d z := by
              apply Prod.Lex.toLex_lt_toLex.mpr
              right
              refine ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, ?_⟩)⟩
              change z.2.val - 1 < z.2.val; omega
            have eh := ih (prev z) hpos hz
            let a : ↥(freeCells d t) := ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩,hf⟩⟩
            have e := congrFun (congrArg Prod.snd eq) a
            change (if h : z.2.val = 0 then _ else _) = (if h : z.2.val = 0 then _ else _) at e
            simp only [dif_neg h0] at e
            have e' : ∀ a b : Letter, ∀ h₁ : a ≠ flip (getLetter (u.val ⟨z.1,hz⟩).val (prev z).2),
                ∀ h₂ : b ≠ flip (getLetter (v.val ⟨z.1,hz⟩).val (prev z).2),
                (choiceLetter _).symm ⟨a,h₁⟩ = (choiceLetter _).symm ⟨b,h₂⟩ → a = b := by
              change getLetter (u.val ⟨z.1,hz⟩).val (prev z).2 = getLetter (v.val ⟨z.1,hz⟩).val (prev z).2 at eh
              rw [eh]
              intro a b h₁ h₂ e
              exact congrArg Subtype.val ((choiceLetter _).symm.injective e)
            exact e' _ _ _ _ e
    apply Subtype.ext; funext i; apply Subtype.ext; apply toWord_injective
    apply List.ext_getElem
    · exact (mem_pool.mp (u.val i).property).1.trans (mem_pool.mp (v.val i).property).1.symm
    · intro j hju hjv
      have hj : j < n+1 := hju.trans_le (mem_pool.mp (u.val i).property).1.le
      simpa only [getLetter_eq _ (⟨j,hj⟩ : Fin (n+1)) hju, getLetter_eq _ (⟨j,hj⟩ : Fin (n+1)) hjv] using he (i.val,⟨j,hj⟩) i.property
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_freeCells] using
    Fintype.card_le_of_injective code inj

private abbrev Profile (A L : ℕ) := Σ k : Fin (A+1), Diagram k.val L × Fin (k.val+1)

private def Pass {A L : ℕ} (p : Profile A L) : Prop :=
  let j := (active p.2.1 p.2.2.val).card
  let f := (forcedAt p.2.1 p.2.2.val).card
  (j = 1 ∧ L ≤ 4*f) ∨ (2 ≤ j ∧ (j-1)*L ≤ 2*f)

private def support {n k t : ℕ} {d : Diagram k (n+1)} (u : Assignment n d t) : Finset F :=
  Finset.univ.image (fun i => (u.val i).val)

private def family {A n : ℕ} (p : Profile A (n+1)) : Finset (Finset F) :=
  if Pass p then
    (Finset.univ.filter fun u : Assignment n p.2.1 p.2.2.val =>
      Function.Injective (fun i => (u.val i).val)).image support
  else ∅

private lemma family_card {A n : ℕ} (p : Profile A (n+1)) :
    (family p).card ≤ 4^(active p.2.1 p.2.2.val).card *
      3^((active p.2.1 p.2.2.val).card*(n+1) - (forcedAt p.2.1 p.2.2.val).card) := by
  by_cases hp : Pass p
  · unfold family; rw [if_pos hp]
    exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (count_assignment n p.2.1 p.2.2.val))
  · simp [family, hp]

private lemma mem_family {A n : ℕ} (p : Profile A (n+1)) {S : Finset F} (h : S ∈ family p) :
    Pass p ∧ S ⊆ pool n ∧ S.card = (active p.2.1 p.2.2.val).card := by
  unfold family at h
  split at h
  · rename_i hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    refine ⟨hp, ?_, ?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (v.val i).property
    · rw [support, Finset.card_image_of_injective _ (Finset.mem_filter.mp hv).2, Finset.card_univ, Fintype.card_coe]
  · simp at h

private lemma covers {A n : ℕ} {T : Finset F} (hT : T ⊆ pool n)
    (h : ∃ l : List F, l.length ≤ A ∧ l.prod ≠ 1 ∧ FreeGroup.norm l.prod ≤ n ∧ fits T l) :
    ∃ (p : Profile A (n+1)) (S : Finset F), S ∈ family p ∧ S ⊆ T := by
  obtain ⟨k,hk,w,hne,hn,hmin,g,u,s,hu,hw⟩ := min_witness T h
  have hk' := good_witness_size hT w hne hn g u s hu hw
  obtain ⟨d,hlabel,hinj,hinv,hneq,hbound,hmatch⟩ := pattern_from_witness g u s hu
    (fun i => (mem_pool.mp (hT (hu i))).1) hmin (by omega : FreeGroup.norm w < n+1) hw
  obtain ⟨t,ht,ht'⟩ := many_forced d hk' hinv hneq hbound
  let p : Profile A (n+1) := ⟨⟨k,by omega⟩, d, ⟨t,Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2⟩⟩
  let v : Assignment n d t := ⟨fun i => ⟨u i.val,hT (hu i.val)⟩, fun x y e _ _ => hmatch x y e⟩
  have hvinj : Function.Injective (fun i => (v.val i).val) := by
    intro i j e
    apply Subtype.ext
    have hi := (Finset.mem_filter.mp i.property).2
    have hj := (Finset.mem_filter.mp j.property).2
    have ht0 := (Finset.mem_Icc.mp ht).1
    exact hinj i.val j.val (by omega) (by omega) e
  refine ⟨p, support v, ?_, ?_⟩
  · have hp : Pass p := ht'
    simp only [family, if_pos hp]
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvinj⟩, rfl⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hu i.val

private def deleteSet {A n : ℕ} (R : Finset F) : Finset F :=
  (Finset.univ : Finset (Profile A (n+1))).biUnion fun p =>
    ((family p).filter fun S => S ⊆ R).biUnion id

private lemma deleteSet_subset {A n : ℕ} (R : Finset F) : deleteSet (A := A) (n := n) R ⊆ R := by
  intro x hx
  obtain ⟨p,_,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨S,hS,hx⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp hS).2 hx

private lemma deleteSet_clears {A n : ℕ} {R : Finset F} (h : R ⊆ pool n) :
    ¬ ∃ l : List F, l.length ≤ A ∧ l.prod ≠ 1 ∧ FreeGroup.norm l.prod ≤ n ∧
      fits (R \ deleteSet (A := A) (n := n) R) l := by
  intro hl
  obtain ⟨p,S,hS,hsub⟩ := covers (Finset.sdiff_subset.trans h) hl
  have hj : 0 < S.card := by
    obtain ⟨hp,_,hh⟩ := mem_family p hS
    rw [hh]; rcases hp with ⟨e,_⟩ | ⟨e,_⟩ <;> omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hj
  have hmem : x ∈ deleteSet (A := A) (n := n) R := by
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨S,Finset.mem_filter.mpr ⟨hS,hsub.trans Finset.sdiff_subset⟩,hx⟩⟩
  exact (Finset.mem_sdiff.mp (hsub hx)).2 hmem

private def sampleSize (δ : ℝ) (n : ℕ) : ℕ := ⌈(3 : ℝ)^(((1:ℝ)/2-δ)*n)⌉₊

/-- Count each proposed deletion set once for every sample containing it. -/
private lemma sum_deletions {A n : ℕ} (m : ℕ) (hm : A ≤ m) :
    ∑ R ∈ (pool n).powersetCard m, (deleteSet (A := A) (n := n) R).card ≤
      ∑ p : Profile A (n+1), ∑ S ∈ family p,
        S.card * ((pool n).card-S.card).choose (m-S.card) := by
  calc
    _ ≤ ∑ R ∈ (pool n).powersetCard m, ∑ p : Profile A (n+1),
      ∑ S ∈ (family p).filter (fun S => S ⊆ R), S.card := by
      apply Finset.sum_le_sum
      intro R _
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_biUnion_le)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      have h := mem_family p hS
      have hle : S.card ≤ m := h.2.2.le.trans ((by
        have e := Finset.card_le_univ (active p.2.1 p.2.2.val)
        simpa using e : (active p.2.1 p.2.2.val).card ≤ p.1.val).trans (show p.1.val ≤ m from (Nat.le_of_lt_succ p.1.isLt).trans hm))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.card_filter_powersetCard_subset _ _ _ h.2.1 hle,
        Nat.mul_comm, Nat.cast_id]

private lemma majority_of_sum {α : Type*} [DecidableEq α] (samples : Finset α) (m : ℕ)
    (f : α → ℕ) (h : 4 * (∑ R ∈ samples, f R) < m * samples.card) :
    samples.card < 2 * (samples.filter fun R => 2 * f R ≤ m).card := by
  let good := samples.filter fun R => 2 * f R ≤ m
  let bad := samples.filter fun R => m < 2 * f R
  have hb : bad = samples \ good := by ext x; by_cases hx : x ∈ samples <;> simp [bad, good, hx, not_le]
  have hsum : m * bad.card ≤ 2 * (∑ R ∈ samples, f R) := by
    calc
      _ = ∑ R ∈ bad, m := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ ∑ R ∈ bad, 2 * f R := Finset.sum_le_sum fun R hR => (Finset.mem_filter.mp hR).2.le
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hc : good.card + bad.card = samples.card := by
    rw [hb, add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  by_contra! hbad
  change 2*good.card ≤ samples.card at hbad
  have he : samples.card ≤ 2 * bad.card := by omega
  have h' := Nat.mul_le_mul_left m he
  rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc] at h'
  omega

private def path (a : Letter) : (n : ℕ) → (Fin n → Fin 3) → List Letter
  | 0, _ => [a]
  | n+1, f => a :: path (choiceLetter a (f 0)).val n (f ∘ Fin.succ)

@[simp] private lemma path_length (a : Letter) (n : ℕ) (f : Fin n → Fin 3) :
    (path a n f).length = n+1 := by induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [path, ih]

@[simp] private lemma path_head (a : Letter) (n : ℕ) (f : Fin n → Fin 3) :
    (path a n f).head? = some a := by cases n <;> rfl

private lemma path_red (a : Letter) (n : ℕ) (f : Fin n → Fin 3) :
    (path a n f).IsChain fun a b => b ≠ flip a := by
  induction n generalizing a with
  | zero => simp [path]
  | succ n ih => simp [path, List.isChain_cons, ih, (choiceLetter a (f 0)).property]

private lemma path_inj (a : Letter) (n : ℕ) : Function.Injective (path a n) := by
  induction n generalizing a with
  | zero => intro f g _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro f g e
    have et := (List.cons.inj e).2
    have eh : (choiceLetter a (f 0)).val = (choiceLetter a (g 0)).val := by
      simpa only [path_head, Option.some.injEq] using congrArg List.head? et
    have hfg := (choiceLetter a).injective (Subtype.ext eh)
    have et' := ih _ (by simpa only [hfg] using et)
    funext j
    refine Fin.cases hfg (fun i => congrFun et' i) j

private lemma close_path (a : Letter) (n : ℕ) (f : Fin n → Fin 3) :
    ∃ b : Letter, let l := path a n f ++ [b]; IsReduced (l++l) := by
  let w := path a n f
  have hw : w ≠ [] := by intro h; have := congrArg List.length h; simp [w] at this
  let z := w.getLast hw
  have hnot : ¬ (Finset.univ : Finset Letter) ⊆ {flip a,flip z} := by
    intro h
    have hc := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
    simp [Fintype.card_prod] at hc
  obtain ⟨b,_,hb⟩ := Finset.not_subset.mp hnot
  have he : b ≠ flip a ∧ b ≠ flip z := by simpa using hb
  have hnon : a ≠ flip b := fun h => he.1 (by rw [h, flip_flip])
  have hw' : ∀ x ∈ w.getLast?, x = z := by
    simp [List.getLast?_eq_some_getLast hw, z]
  refine ⟨b, reduced_form.mpr ?_⟩
  have hred : (w ++ [b]).IsChain (fun a b => b ≠ flip a) := by
    apply List.IsChain.append (path_red a n f) (by simp)
    intro x hx y hy
    have h := hw' _ hx
    simp at hy
    subst x; subst y
    exact he.2
  apply List.IsChain.append hred hred
  intro x hx y hy
  have hx' : x = b := by simpa [eq_comm] using hx
  have hy' : y = a := by simpa [List.head?_append, w, eq_comm] using hy
  simpa [hx', hy'] using hnon

private lemma pool_lower (n : ℕ) (hn : 1 ≤ n) : 3^(n-1) ≤ (pool n).card := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  let a : Letter := (0,true)
  let word (f : Fin q → Fin 3) := path a q f ++ [(close_path a q f).choose]
  have hred (f : Fin q → Fin 3) : IsReduced (word f ++ word f) := (close_path a q f).choose_spec
  have hlen (f : Fin q → Fin 3) : (word f).length = (1+q)+1 := by simp [word]; omega
  let u (f : Fin q → Fin 3) : ↥(pool (1+q)) := ⟨mk (word f), by
    rw [mem_pool, mul_mk]
    change (reduce (word f)).length = _ ∧ (reduce (word f ++ word f)).length = _
    have hh : reduce (word f) = word f := (reduced_form.mpr (reduced_form.mp (hred f)).left_of_append).reduce_eq
    rw [(hred f).reduce_eq, hh]
    exact ⟨hlen f, by rw [List.length_append, hlen]; omega⟩⟩
  have hinj : Function.Injective u := by
    intro f g h
    have hr (f : Fin q → Fin 3) : (mk (word f)).toWord = word f :=
      (reduced_form.mpr (reduced_form.mp (hred f)).left_of_append).reduce_eq
    have he := congrArg (fun z : ↥(pool (1+q)) => z.val.toWord) h
    change (mk (word f)).toWord = (mk (word g)).toWord at he
    rw [hr, hr] at he
    apply path_inj a q
    exact (List.append_inj he (by simp)).1
  simpa [Fintype.card_fun, Fintype.card_coe] using Fintype.card_le_of_injective u hinj

private lemma choose_bound {N m j : ℕ} (hj : j ≤ m) (hm : m ≤ N) (hN : 0 < N)
    (hhalf : 2*j ≤ N) : (((N-j).choose (m-j) : ℕ) : ℝ) ≤ (N.choose m : ℝ) * (2*(m:ℝ)/(N:ℝ))^j := by
  have e := congrArg (fun u : ℕ => u*j.factorial) (Nat.choose_mul (n := N) (k := m) hj)
  have he : N.choose m * m.descFactorial j = (N-j).choose (m-j) * N.descFactorial j := by
    rw [show m.descFactorial j = m.choose j * j.factorial by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm],
      show N.descFactorial j = N.choose j * j.factorial by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]]
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using e
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : ((N:ℝ)/2)^j ≤ (N.descFactorial j : ℝ) := by
    have h : (N:ℝ)/2 ≤ ((N+1-j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have hh : (2:ℝ)*j ≤ N := by exact_mod_cast hhalf
      linarith
    exact (pow_le_pow_left₀ (by positivity) h _).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial N j)
  have hr : (m.descFactorial j : ℝ) ≤ (m:ℝ)^j := by exact_mod_cast Nat.descFactorial_le_pow m j
  have e' : (N.choose m : ℝ) * (m.descFactorial j : ℝ) =
      ((N-j).choose (m-j) : ℝ) * (N.descFactorial j : ℝ) := by exact_mod_cast he
  have h := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((N-j).choose (m-j) : ℝ))).trans
    (e'.symm.le.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
  calc
    _ ≤ ((N.choose m : ℝ) * (m:ℝ)^j) / ((N:ℝ)/2)^j :=
      (le_div_iff₀ (by positivity)).mpr h
    _ = _ := by rw [mul_div_assoc, ← div_pow]; congr 2; ring

private lemma sample_upper (δ : ℝ) (hδ : δ < 1/2) (n : ℕ) :
    (sampleSize δ n : ℝ) ≤ 2 * (3 : ℝ)^(((1:ℝ)/2-δ)*n) := by
  have h := Nat.ceil_lt_add_one (a := (3 : ℝ)^(((1:ℝ)/2-δ)*n)) (by positivity)
  have hh : 1 ≤ (3 : ℝ)^(((1:ℝ)/2-δ)*n) := Real.one_le_rpow (by norm_num) (by positivity)
  unfold sampleSize; linarith

private lemma profile_poly (A L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (Profile A L) ≤
      ((A+1)^(A+2) * 2^A * (A+1)^(2*budget A)) * L^(2*budget A) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (A+1), (A+1)^A * 2^A * ((A+1)*L)^(2*budget A) * (A+1) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Fintype.card_prod, Fintype.card_fin]
      have hk : k.val ≤ A := by have := k.isLt; omega
      have hc : k.val*L+1 ≤ (A+1)*L := by
        rw [Nat.succ_mul]; have := Nat.mul_le_mul_right L hk; omega
      have hd : k.val*L*(k.val*L+1)+1 ≤ ((A+1)*L)^2 := by
        have hh : k.val*L*(k.val*L+1)+1 ≤ (k.val*L+1)^2 := by nlinarith
        exact hh.trans (Nat.pow_le_pow_left hc _)
      have hb : budget k.val ≤ budget A := by
        unfold budget
        have h := Nat.pow_le_pow_left (show k.val*3+1 ≤ A*3+1 by omega) 2
        omega
      apply Nat.mul_le_mul ((count_diagram _ _).trans ?_) (by omega)
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : k.val ≤ A+1) _).trans
          (Nat.pow_le_pow_right (by omega) hk)) (Nat.pow_le_pow_right (by norm_num) hk)
      · exact (Nat.pow_le_pow_left hd _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by positivity) (by omega))
    _ = _ := by simp [pow_add, mul_pow]; ring

private lemma weighted_assignment {A n j f N : ℕ} (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hn : 1 ≤ n) (hN : 3^(n-1) ≤ N) (hj : j ≤ A) (hf : f ≤ j*(n+1))
    (hp : (j = 1 ∧ n+1 ≤ 4*f) ∨ (2 ≤ j ∧ (j-1)*(n+1) ≤ 2*f)) :
    let m : ℝ := sampleSize δ n
    (4:ℝ)^j * 3^(j*(n+1)-f) * (2*m/N)^j ≤
      (144:ℝ)^A * m * (3:ℝ)^(-(min δ (1/4))*n) := by
  dsimp only
  let m : ℝ := sampleSize δ n
  let d : ℝ := 1/2-δ
  let η : ℝ := min δ (1/4)
  change _ ≤ (144:ℝ)^A*m*3^(-η*n)
  have hj0 : 1 ≤ j := by rcases hp with h | h <;> omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ m := by positivity
  have hN' : (3:ℝ)^((n:ℝ)-1) ≤ N := by
    rw [show (n:ℝ)-1 = ((n-1:ℕ):ℝ) from by simp [Nat.cast_sub hn], Real.rpow_natCast]
    exact_mod_cast hN
  have hpos : (0:ℝ) < N := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hN'
  have hratio : 2*m/N ≤ 2*m*(3:ℝ)^(1-(n:ℝ)) := by
    calc
      _ ≤ 2*m/(3:ℝ)^((n:ℝ)-1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hN'
      _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]; congr 2; ring
  have h3 : (3:ℝ)^(j*(n+1)-f : ℕ) * ((3:ℝ)^(1-(n:ℝ)))^j = (9:ℝ)^j*(3:ℝ)^(-(f:ℝ)) := by
    rw [← Real.rpow_natCast (3:ℝ) (j*(n+1)-f),
      show ((3:ℝ)^(1-(n:ℝ)))^j = (3:ℝ)^((1-(n:ℝ))*(j:ℝ)) by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]]
    rw [← Real.rpow_add (by norm_num)]
    push_cast [Nat.cast_sub hf]
    rw [show (j:ℝ)*((n:ℝ)+1)-(f:ℝ)+(1-(n:ℝ))*j = 2*j-(f:ℝ) by ring]
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    norm_num
  have hE : d*n*((j-1:ℕ):ℝ)-(f:ℝ) ≤ -η*n := by
    have he := min_le_left δ (1/4)
    have he' := min_le_right δ (1/4)
    rcases hp with ⟨rfl,h⟩ | ⟨h,h'⟩
    · have h' : (n:ℝ)+1 ≤ 4*(f:ℝ) := by exact_mod_cast h
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_sub]
      have := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (n:ℝ))
      linarith
    · have h' : ((j-1:ℕ):ℝ)*((n:ℝ)+1) ≤ 2*(f:ℝ) := by exact_mod_cast h'
      have hj' : (1:ℝ) ≤ (j-1:ℕ) := by exact_mod_cast (show 1 ≤ j-1 by omega)
      have hd : δ*(n:ℝ) ≤ δ*n*((j-1:ℕ):ℝ) := le_mul_of_one_le_right (by positivity) hj'
      have hη := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ))
      dsimp [d]
      linarith
  have hm' : m^(j-1) ≤ (2*(3:ℝ)^(d*n))^(j-1) := pow_le_pow_left₀ hm (sample_upper δ hδ' n) _
  have hmE : m^(j-1)*(3:ℝ)^(-(f:ℝ)) ≤ (2:ℝ)^(j-1)*(3:ℝ)^(-η*n) := by
    refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans ?_
    rw [mul_pow, mul_assoc, show ((3:ℝ)^(d*n))^(j-1) = (3:ℝ)^(d*n*((j-1:ℕ):ℝ)) by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3) (d*n) ((j-1:ℕ):ℝ), Real.rpow_natCast], ← Real.rpow_add (by norm_num), ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE) (by positivity)
  have hmj : m^j = m*m^(j-1) := by
    conv_lhs => rw [show j = (j-1)+1 by omega, pow_succ, mul_comm]
  calc
    _ ≤ (4:ℝ)^j * 3^(j*(n+1)-f) * (2*m*(3:ℝ)^(1-(n:ℝ)))^j := by gcongr
    _ = (72:ℝ)^j*m^j*(3:ℝ)^(-(f:ℝ)) := by
      rw [mul_pow, mul_pow]
      calc
        _ = ((4:ℝ)^j*2^j*m^j) * ((3:ℝ)^(j*(n+1)-f : ℕ) * ((3:ℝ)^(1-(n:ℝ)))^j) := by ring
        _ = _ := by
          rw [h3]
          calc
            _ = (((4:ℝ)^j*2^j)*9^j)*m^j*3^(-(f:ℝ)) := by ring
            _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
    _ ≤ ((72:ℝ)^j * (2:ℝ)^(j-1))*m*(3:ℝ)^(-η*n) := by
      rw [hmj]
      calc
        _ = (72:ℝ)^j*m*(m^(j-1)*3^(-(f:ℝ))) := by ring
        _ ≤ (72:ℝ)^j*m*(2^(j-1)*3^(-η*n)) := mul_le_mul_of_nonneg_left hmE (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      have he : (72:ℝ)^j * (2:ℝ)^(j-1) ≤ (144:ℝ)^A := by
        calc
          _ ≤ (72:ℝ)^A*(2:ℝ)^A := mul_le_mul
            (pow_le_pow_right₀ (by norm_num) hj) (pow_le_pow_right₀ (by norm_num) (by omega))
            (by positivity) (by positivity)
          _ = _ := by norm_num [← mul_pow]
      gcongr

private lemma tendsto_polynomial_decay (c : ℝ) (a : ℕ) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => c * ((n:ℝ)+1)^a * (3:ℝ)^(-η*n)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a:ℝ) (η*Real.log 3)
    (mul_pos hη (Real.log_pos (by norm_num)))).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have ht' := ht.const_mul (c * Real.exp (η*Real.log 3))
  rw [mul_zero] at ht'
  convert ht' using 1
  ext n
  change c * ((n:ℝ)+1)^a*3^(-η*n) =
    c*Real.exp (η*Real.log 3)*(((n:ℝ)+1)^(a:ℝ)*Real.exp (-(η*Real.log 3)*((n:ℝ)+1)))
  rw [Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  calc
    _ = c*((n:ℝ)+1)^a*Real.exp ((η*Real.log 3)+ (-(η*Real.log 3)*((n:ℝ)+1))) := by congr 2; ring
    _ = _ := by rw [Real.exp_add]; ring

private lemma eventually_sizes (A : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ A ≤ sampleSize δ n ∧ 0 < sampleSize δ n ∧
      sampleSize δ n ≤ (pool n).card ∧ 2*A ≤ (pool n).card := by
  let d : ℝ := 1/2-δ
  have hd : 0 < d := sub_pos.mpr hδ'
  have he := (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
    (Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop)
  have he' : ∀ᶠ n : ℕ in atTop, (max A 1 : ℝ) ≤ (3:ℝ)^(d*n) := he.eventually_ge_atTop _
  filter_upwards [he', eventually_ge_atTop (4:ℕ)] with n hn hn'
  have h1 : 1 ≤ n := by omega
  have hs : max A 1 ≤ sampleSize δ n := by exact_mod_cast hn.trans (Nat.le_ceil _)
  have hpool := pool_lower n h1
  have hp : (3:ℝ)^((n:ℝ)-1) ≤ ((pool n).card:ℝ) := by
    rw [show (n:ℝ)-1 = ((n-1:ℕ):ℝ) from by simp [Nat.cast_sub h1], Real.rpow_natCast]
    exact_mod_cast hpool
  have hlarge : (n:ℝ) ≥ 4 := by exact_mod_cast hn'
  have hsmall : d*n+1 ≤ (n:ℝ)-1 := by
    have he : d*n ≤ (1/2)*(n:ℝ) := mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) (by positivity)
    linarith
  have hN : 3*(3:ℝ)^(d*n) ≤ (pool n).card := by
    rw [show (3:ℝ)*3^(d*n) = 3^(1+d*n) by rw [Real.rpow_add (by norm_num), Real.rpow_one]]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans hp
  have hu := sample_upper δ hδ' n
  have hA : (A:ℝ) ≤ (3:ℝ)^(d*n) := (le_max_left _ _).trans hn
  refine ⟨h1, by omega, by omega, ?_, ?_⟩
  · exact_mod_cast (show (sampleSize δ n : ℝ) ≤ (pool n).card by linarith)
  · exact_mod_cast (show (2:ℝ)*A ≤ (pool n).card by linarith)

set_option maxHeartbeats 600000 in
private lemma eventual_deletion_sum (A : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∀ᶠ n : ℕ in atTop,
      let m := sampleSize δ n
      let samples := (pool n).powersetCard m
      4 * (∑ R ∈ samples, (deleteSet (A := A) (n := n) R).card) < m * samples.card := by
  let C : ℕ := (A+1)^(A+2) * 2^A * (A+1)^(2*budget A)
  let η := min δ (1/4)
  have ht := tendsto_polynomial_decay (4*(C:ℝ)*A*144^A) (2*budget A) η (lt_min hδ (by norm_num))
  filter_upwards [eventually_sizes A δ hδ hδ', ht.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with n hn hsmall
  dsimp only
  obtain ⟨hn,hm,hm0,hmN,hN⟩ := hn
  let N := (pool n).card
  let m := sampleSize δ n
  let base : ℝ := (m:ℝ)*(N.choose m : ℝ)
  have hbase : 0 < base := mul_pos (by exact_mod_cast hm0) (by exact_mod_cast Nat.choose_pos hmN)
  have hterm (p : Profile A (n+1)) :
      (∑ S ∈ family p, (S.card:ℝ) * ((N-S.card).choose (m-S.card) : ℝ)) ≤
        A*(144:ℝ)^A*(3:ℝ)^(-η*n)*base := by
    let j := (active p.2.1 p.2.2.val).card
    let f := (forcedAt p.2.1 p.2.2.val).card
    have hj : j ≤ A := (by simpa using Finset.card_le_univ (active p.2.1 p.2.2.val) : j ≤ p.1.val).trans (by have := p.1.isLt; omega)
    have hf : f ≤ j*(n+1) := by
      have hh := Finset.card_le_card (show forcedAt p.2.1 p.2.2.val ⊆ active p.2.1 p.2.2.val ×ˢ Finset.univ by
        intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩)
      simpa [f,j] using hh
    by_cases hp : Pass p
    · have hw := weighted_assignment δ hδ hδ' hn (pool_lower n hn) hj hf hp
      have hchoose := choose_bound (hj.trans hm) hmN (by omega : 0 < N)
        ((Nat.mul_le_mul_left 2 hj).trans hN)
      calc
        _ ≤ ∑ _ ∈ family p, (A:ℝ)*(N.choose m : ℝ)*(2*(m:ℝ)/N)^j := by
          apply Finset.sum_le_sum
          intro S hS
          rw [(mem_family p hS).2.2]
          change (j:ℝ) * ((N-j).choose (m-j) : ℝ) ≤ _
          have hj' : (j:ℝ) ≤ (A:ℝ) := by exact_mod_cast hj
          rw [mul_assoc]
          exact mul_le_mul hj' hchoose (by positivity) (by positivity)
        _ ≤ ((4:ℝ)^j*3^(j*(n+1)-f)) * (A*(N.choose m : ℝ)*(2*(m:ℝ)/N)^j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast family_card p
        _ ≤ _ := by
          dsimp only [base]
          calc
            _ = (A:ℝ)*(N.choose m : ℝ)*((4:ℝ)^j*3^(j*(n+1)-f)*(2*(m:ℝ)/N)^j) := by ring
            _ ≤ (A:ℝ)*(N.choose m : ℝ)*((144:ℝ)^A*m*(3:ℝ)^(-η*n)) := mul_le_mul_of_nonneg_left hw (by positivity)
            _ = _ := by ring
    · simpa [family,hp] using (show 0 ≤ (A:ℝ)*144^A*3^(-η*n)*base by positivity)
  have hall := Finset.sum_le_sum (s := (Finset.univ : Finset (Profile A (n+1)))) (fun p _ => hterm p)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hall
  have hpoly : (Fintype.card (Profile A (n+1)) : ℝ) ≤ (C:ℝ)*((n:ℝ)+1)^(2*budget A) := by
    exact_mod_cast profile_poly A (n+1) (by omega)
  have hsum : ((∑ R ∈ (pool n).powersetCard m, (deleteSet (A := A) (n := n) R).card : ℕ) : ℝ) ≤
      (C:ℝ)*((n:ℝ)+1)^(2*budget A)*(A*144^A*(3:ℝ)^(-η*n)*base) := by
    calc
      _ ≤ ∑ p : Profile A (n+1), ∑ S ∈ family p, (S.card:ℝ) * ((N-S.card).choose (m-S.card) : ℝ) := by
        exact_mod_cast sum_deletions (n := n) m hm
      _ ≤ _ := hall.trans (mul_le_mul_of_nonneg_right hpoly (by positivity))
  rw [Finset.card_powersetCard]
  have h' := mul_lt_mul_of_pos_right hsmall hbase
  have e : (4:ℝ)*((∑ R ∈ (pool n).powersetCard m, (deleteSet (A := A) (n := n) R).card : ℕ) : ℝ) < base := by
    calc
      _ ≤ 4*((C:ℝ)*((n:ℝ)+1)^(2*budget A)*(A*144^A*(3:ℝ)^(-η*n)*base)) := by gcongr
      _ = ((4*(C:ℝ)*A*144^A)*((n:ℝ)+1)^(2*budget A)*(3:ℝ)^(-η*n))*base := by ring
      _ < base := by simpa only [one_mul] using h'
  dsimp only [base] at e
  exact_mod_cast e

end
end OMA.Mo55737H2

open OMA.Mo55737H2 Filter in
theorem OMA.solution : OMA.R_mo_55737_R1.H2 := by
  classical
  intro δ hδ hδ' A
  filter_upwards [eventual_deletion_sum A δ hδ hδ'] with n hn
  let samples := (pool n).powersetCard (sampleSize δ n)
  have h := majority_of_sum samples (sampleSize δ n) (fun R => (deleteSet (A := A) (n := n) R).card) hn
  let good := samples.filter fun R => 2 * (deleteSet (A := A) (n := n) R).card ≤ sampleSize δ n
  have hsub : good ⊆ samples.filter (fun R => ∃ D ⊆ R,
      2*D.card ≤ R.card ∧ ¬ ∃ l : List OMA.S_mo_55737.F,
        l.length ≤ A ∧ l.prod ≠ 1 ∧ FreeGroup.norm l.prod ≤ n ∧ fits (R \ D) l) := by
    intro R hR
    obtain ⟨hR,hD⟩ := Finset.mem_filter.mp hR
    have hh := Finset.mem_powersetCard.mp hR
    exact Finset.mem_filter.mpr ⟨hR, _, deleteSet_subset _, hh.2.symm ▸ hD, deleteSet_clears hh.1⟩
  exact h.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
