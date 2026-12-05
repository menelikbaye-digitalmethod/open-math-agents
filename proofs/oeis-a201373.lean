import OMAStatements.S_oeis_a201373
import Mathlib

/-!
Proof of Hardin's empirical formula and Barker's conjectures for OEIS A201373 (n X 6 0..1 arrays with
rows and columns lexicographically nondecreasing read forwards, and nonincreasing read backwards).

Outline. The array is read row by row. A pair of adjacent columns carries a status (no difference
yet / the last difference had the left column smaller / it had the left column larger, the first
one having it smaller); the row conditions only involve consecutive rows (`PT_cons`, `Cont_cons`).
`F m τ r` counts the continuations of the row `r` by m rows after the statuses τ (`F_succ`,
`F_zero`), and `cnt` is the same count in a form the kernel evaluates (`cnt_eq`). On the states
reachable from a first row (a bit mask checked to contain the first states and to be closed
under the transitions, `reach_init`, `reach_next`), the kernel checks the relation
Sum_i (-1)^i C(11, i) cnt (m + 11 - i) = 0 at m = 0 (`R_base`); it propagates to every m
(`R_all`), hence the recurrence for a(n) from n = 12 on (`a_rel`). With a(1), ..., a(11) this
gives Hardin's polynomial for n >= 1, then the stated recurrence and the generating function.

Credits: this is the accepted site proof proofs/oeis-a201372.lean (the same table, n X 5),
adapted to width 6 (six columns, five column pairs, the reachable states of width 6, the order 11
relation) with the closing steps for the polynomial and the generating function written as in
the accepted site proof proofs/oeis-a224134.lean; the automaton is the one of our note
oeis/tmat/A201373.md.
-/

namespace OMA.S_oeis_a201373

open PowerSeries Finset

/-! ## Lexicographic orders on `Fin.cons` -/

/-- Strict lexicographic order. -/
def lexLT {m q : ℕ} (u v : Fin m → Fin q) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → u j = v j) ∧ u i < v i

/-- Strict lexicographic order comparing from the last entry. -/
def revLT {m q : ℕ} (u v : Fin m → Fin q) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, i < j → u j = v j) ∧ u i < v i

instance {m q : ℕ} : DecidableRel (@revLT m q) := fun u v => by unfold revLT; infer_instance

lemma lexLT_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    lexLT (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ a < b ∨ (a = b ∧ lexLT u v) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    induction i using Fin.cases with
    | zero => left; simpa using hlt
    | succ i =>
      right
      have h0 := hi 0 (Fin.succ_pos i)
      simp only [Fin.cons_zero] at h0
      refine ⟨h0, i, fun j hj => ?_, by simpa using hlt⟩
      have := hi j.succ (Fin.succ_lt_succ_iff.2 hj)
      simpa using this
  · rintro (h | ⟨rfl, i, hi, hlt⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using h⟩
    · refine ⟨i.succ, fun j hj => ?_, by simpa using hlt⟩
      induction j using Fin.cases with
      | zero => rfl
      | succ j => simpa using hi j (Fin.succ_lt_succ_iff.1 hj)

lemma lexLE_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    lexLE (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ a < b ∨ (a = b ∧ lexLE u v) := by
  have e : lexLE (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔
      (Fin.cons a u : Fin (m + 1) → Fin q) = Fin.cons b v ∨
        lexLT (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) := Iff.rfl
  rw [e, lexLT_cons, Fin.cons_inj]
  unfold lexLE
  change _ ↔ a < b ∨ (a = b ∧ (u = v ∨ lexLT u v))
  tauto

lemma revLT_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    revLT (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ revLT u v ∨ (u = v ∧ a < b) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    induction i using Fin.cases with
    | zero =>
      right
      refine ⟨funext fun j => ?_, by simpa using hlt⟩
      simpa using hi j.succ (Fin.succ_pos j)
    | succ i =>
      left
      refine ⟨i, fun j hj => ?_, by simpa using hlt⟩
      simpa using hi j.succ (Fin.succ_lt_succ_iff.2 hj)
  · rintro (⟨i, hi, hlt⟩ | ⟨rfl, h⟩)
    · refine ⟨i.succ, fun j hj => ?_, by simpa using hlt⟩
      induction j using Fin.cases with
      | zero => exact absurd hj (Fin.not_lt_zero _)
      | succ j => simpa using hi j (Fin.succ_lt_succ_iff.1 hj)
    · refine ⟨0, fun j hj => ?_, by simpa using h⟩
      induction j using Fin.cases with
      | zero => exact absurd hj (lt_irrefl _)
      | succ j => rfl

lemma bwd_inj {m q : ℕ} (u v : Fin m → Fin q) : bwd u = bwd v ↔ u = v := by
  constructor
  · intro h
    funext i
    have := congrFun h (Fin.rev i)
    simpa [bwd] using this
  · rintro rfl
    rfl

lemma lexLT_bwd {m q : ℕ} (u v : Fin m → Fin q) : lexLT (bwd u) (bwd v) ↔ revLT u v := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine ⟨Fin.rev i, fun j hj => ?_, by simpa [bwd] using hlt⟩
    have hj' : Fin.rev j < i := by
      have := (Fin.rev_lt_rev (i := j) (j := Fin.rev i)).2 hj
      simpa using this
    have := hi (Fin.rev j) hj'
    simpa [bwd] using this
  · rintro ⟨i, hi, hlt⟩
    refine ⟨Fin.rev i, fun j hj => ?_, by simpa [bwd] using hlt⟩
    have hj' : i < Fin.rev j := by
      have := (Fin.rev_lt_rev (i := Fin.rev i) (j := j)).2 hj
      simpa using this
    have := hi (Fin.rev j) hj'
    simpa [bwd] using this

lemma lexLE_bwd {m q : ℕ} (u v : Fin m → Fin q) : lexLE (bwd u) (bwd v) ↔ u = v ∨ revLT u v := by
  unfold lexLE
  rw [bwd_inj]
  exact or_congr Iff.rfl (lexLT_bwd u v)

/-! ## The status of a pair of columns -/

/-- z: no difference yet; l: the last difference had the left column smaller; g: the last
difference had the left column larger (the first one had it smaller). -/
inductive T3
  | z
  | l
  | g
  deriving DecidableEq

instance : Fintype T3 := ⟨{.z, .l, .g}, fun t => by cases t <;> simp⟩

/-- The condition that the rest (u, v) of a pair of columns must satisfy after the status t. -/
def PT {m q : ℕ} : T3 → (Fin m → Fin q) → (Fin m → Fin q) → Prop
  | .z, u, v => lexLE u v ∧ lexLE (bwd v) (bwd u)
  | .l, u, v => revLT v u
  | .g, u, v => v = u ∨ revLT v u

instance {m q : ℕ} (t : T3) (u v : Fin m → Fin q) : Decidable (PT t u v) := by
  cases t <;> unfold PT <;> infer_instance

/-- The entries (x, y) of the next row in the two columns are allowed after the status t. -/
def okT {q : ℕ} (t : T3) (x y : Fin q) : Prop := t = .z → x ≤ y

/-- The status after the entries (x, y). -/
def stpT {q : ℕ} (t : T3) (x y : Fin q) : T3 := if x = y then t else if x < y then .l else .g

/-- The status t is acceptable at the end of the array. -/
def accT (t : T3) : Prop := t ≠ .l

lemma stpT_lt {q : ℕ} (t : T3) {x y : Fin q} (h : x < y) : stpT t x y = .l := by
  simp [stpT, ne_of_lt h, h]

lemma stpT_self {q : ℕ} (t : T3) (x : Fin q) : stpT t x x = t := by
  simp [stpT]

lemma stpT_gt {q : ℕ} (t : T3) {x y : Fin q} (h : y < x) : stpT t x y = .g := by
  simp [stpT, ne_of_gt h, lt_asymm h]

lemma PT_cons {m q : ℕ} (t : T3) (x y : Fin q) (u v : Fin m → Fin q) :
    PT t (Fin.cons x u : Fin (m + 1) → Fin q) (Fin.cons y v) ↔ okT t x y ∧ PT (stpT t x y) u v := by
  rcases lt_trichotomy x y with h | rfl | h
  · have h1 : x ≠ y := ne_of_lt h
    have h2 : ¬ y < x := lt_asymm h
    have h3 : y ≠ x := fun e => h1 e.symm
    have h4 : x ≤ y := le_of_lt h
    rw [stpT_lt t h]
    cases t <;>
      simp only [PT, okT, lexLE_cons, lexLE_bwd, revLT_cons, Fin.cons_inj, h, h1, h2, h3, h4] <;>
      tauto
  · rw [stpT_self]
    cases t <;>
      simp only [PT, okT, lexLE_cons, lexLE_bwd, revLT_cons, Fin.cons_inj, lt_irrefl, le_refl] <;>
      tauto
  · have h1 : x ≠ y := ne_of_gt h
    have h2 : ¬ x < y := lt_asymm h
    have h3 : ¬ x ≤ y := not_le.2 h
    have h4 : y ≠ x := fun e => h1 e.symm
    rw [stpT_gt t h]
    cases t <;>
      simp only [PT, okT, lexLE_cons, lexLE_bwd, revLT_cons, Fin.cons_inj, h, h1, h2, h3, h4] <;>
      tauto

instance {q : ℕ} (t : T3) (x y : Fin q) : Decidable (okT t x y) := by
  unfold okT; infer_instance

instance (t : T3) : Decidable (accT t) := by
  unfold accT; infer_instance

lemma PT_nil {q : ℕ} (t : T3) (u v : Fin 0 → Fin q) : PT t u v ↔ accT t := by
  have huv : ∀ w w' : Fin 0 → Fin q, w = w' := fun w w' => funext fun i => i.elim0
  have hr : ∀ w w' : Fin 0 → Fin q, ¬ revLT w w' := fun w w' ⟨i, _⟩ => i.elim0
  cases t
  · exact ⟨fun _ => by decide, fun _ => ⟨Or.inl (huv u v), Or.inl (huv _ _)⟩⟩
  · exact ⟨fun h => absurd h (hr v u), fun h => absurd rfl h⟩
  · exact ⟨fun _ => by decide, fun _ => Or.inl (huv v u)⟩

/-! ## Arrays read row by row -/

/-- The row conditions between consecutive rows. -/
def chain {m : ℕ} (f : Fin m → Fin 6 → Fin 2) : Prop :=
  ∀ i i' : Fin m, i.val + 1 = i'.val → PT .z (f i) (f i')

instance {m : ℕ} : DecidablePred (@chain m) := fun f => by unfold chain; infer_instance

lemma chain_cons2 {m : ℕ} (r s : Fin 6 → Fin 2) (g : Fin m → Fin 6 → Fin 2) :
    chain (Fin.cons r (Fin.cons s g) : Fin (m + 2) → Fin 6 → Fin 2) ↔
      PT .z r s ∧ chain (Fin.cons s g : Fin (m + 1) → Fin 6 → Fin 2) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 1 (by simp), fun i j hij => ?_⟩
    have := h i.succ j.succ (by simp [hij])
    simpa using this
  · rintro ⟨h0, h⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have hj : j = 0 := by ext; simp at hij; omega
        subst hj
        simpa using h0
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact h i j (by simp at hij; omega)

lemma chain_one (f : Fin 1 → Fin 6 → Fin 2) : chain f := by
  intro i j hij
  have := j.isLt
  have := i.isLt
  omega

/-- Column j of the array f. -/
def col {m : ℕ} (f : Fin m → Fin 6 → Fin 2) (j : Fin 6) : Fin m → Fin 2 := fun i => f i j

/-- The rows f continue the row r validly, when the column pairs have statuses τ after r. -/
def Cont {m : ℕ} (τ : Fin 5 → T3) (r : Fin 6 → Fin 2) (f : Fin m → Fin 6 → Fin 2) : Prop :=
  chain (Fin.cons r f : Fin (m + 1) → Fin 6 → Fin 2) ∧
    ∀ j : Fin 5, PT (τ j) (col f j.castSucc) (col f j.succ)

instance {m : ℕ} (τ : Fin 5 → T3) (r : Fin 6 → Fin 2) : DecidablePred (@Cont m τ r) :=
  fun f => by unfold Cont; infer_instance

/-- The next row s is allowed by the statuses τ. -/
def okR (τ : Fin 5 → T3) (s : Fin 6 → Fin 2) : Prop :=
  ∀ j : Fin 5, okT (τ j) (s j.castSucc) (s j.succ)

instance (τ : Fin 5 → T3) : DecidablePred (okR τ) := fun s => by unfold okR; infer_instance

/-- The statuses after the row s. -/
def stpR (τ : Fin 5 → T3) (s : Fin 6 → Fin 2) : Fin 5 → T3 :=
  fun j => stpT (τ j) (s j.castSucc) (s j.succ)

lemma col_cons {m : ℕ} (s : Fin 6 → Fin 2) (g : Fin m → Fin 6 → Fin 2) (j : Fin 6) :
    col (Fin.cons s g : Fin (m + 1) → Fin 6 → Fin 2) j = Fin.cons (s j) (col g j) := by
  funext i
  induction i using Fin.cases <;> rfl

lemma Cont_cons {m : ℕ} (τ : Fin 5 → T3) (r s : Fin 6 → Fin 2) (g : Fin m → Fin 6 → Fin 2) :
    Cont τ r (Fin.cons s g) ↔ PT .z r s ∧ okR τ s ∧ Cont (stpR τ s) s g := by
  unfold Cont okR stpR
  simp only [chain_cons2, col_cons, PT_cons]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun j => (h3 j).1, h2, fun j => (h3 j).2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h3⟩, fun j => ⟨h2 j, h4 j⟩⟩

lemma Cont_nil (τ : Fin 5 → T3) (r : Fin 6 → Fin 2) (f : Fin 0 → Fin 6 → Fin 2) :
    Cont τ r f ↔ ∀ j, accT (τ j) := by
  unfold Cont
  simp only [PT_nil]
  exact ⟨fun h => h.2, fun h => ⟨chain_one _, h⟩⟩

lemma good_iff {n : ℕ} (x : Fin n → Fin 6 → Fin 2) :
    good x ↔ chain x ∧ ∀ j : Fin 5, PT .z (col x j.castSucc) (col x j.succ) := by
  unfold good chain
  refine and_congr Iff.rfl ⟨fun h j => h j.castSucc j.succ (by simp), fun h j j' hj => ?_⟩
  have hj3 : j.val < 5 := by have := j'.isLt; omega
  have e1 : j = (⟨j.val, hj3⟩ : Fin 5).castSucc := Fin.ext rfl
  have e2 : j' = (⟨j.val, hj3⟩ : Fin 5).succ := Fin.ext (by simp; omega)
  rw [e1, e2]
  exact h _

lemma good_cons {m : ℕ} (s : Fin 6 → Fin 2) (g : Fin m → Fin 6 → Fin 2) :
    good (Fin.cons s g : Fin (m + 1) → Fin 6 → Fin 2) ↔
      okR (fun _ => .z) s ∧ Cont (stpR (fun _ => .z) s) s g := by
  rw [good_iff]
  unfold Cont okR stpR
  simp only [col_cons, PT_cons]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => (h2 j).1, h1, fun j => (h2 j).2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, fun j => ⟨h1 j, h3 j⟩⟩

/-! ## Counting by the first row -/

lemma card_by_head {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (Q : (Fin (m + 1) → α) → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ v : α, (univ.filter (fun h : Fin m → α => Q (Fin.cons v h))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (m + 1) → α => g 0) (t := univ)
    (by intro x _; simp)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  symm
  apply Finset.card_bij (fun h _ => (Fin.cons v h : Fin (m + 1) → α))
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact ⟨hh, by simp⟩
  · intro h₁ _ h₂ _ e
    simpa using congrArg Fin.tail e
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨hq, h0⟩ := hg
    refine ⟨Fin.tail g, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h0, Fin.cons_self_tail]
      exact hq
    · show Fin.cons v (Fin.tail g) = g
      rw [← h0, Fin.cons_self_tail]

/-- F(m, τ, r): the number of ways to continue the row r by m more rows, statuses τ after r. -/
def F (m : ℕ) (τ : Fin 5 → T3) (r : Fin 6 → Fin 2) : ℕ :=
  (univ.filter (fun f : Fin m → Fin 6 → Fin 2 => Cont τ r f)).card

lemma F_succ (m : ℕ) (τ : Fin 5 → T3) (r : Fin 6 → Fin 2) :
    F (m + 1) τ r = ∑ s : Fin 6 → Fin 2,
      if PT .z r s ∧ okR τ s then F m (stpR τ s) s else 0 := by
  unfold F
  rw [card_by_head]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Cont_cons]
  split_ifs with h
  · congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hg => hg.2.2, fun hg => ⟨h.1, h.2, hg⟩⟩
  · rw [Finset.card_eq_zero]
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hg => h ⟨hg.1, hg.2.1⟩

lemma F_zero (τ : Fin 5 → T3) (r : Fin 6 → Fin 2) :
    F 0 τ r = if ∀ j, accT (τ j) then 1 else 0 := by
  unfold F
  have hu : (univ : Finset (Fin 0 → Fin 6 → Fin 2)) = {Fin.elim0} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact i.elim0
  rw [hu, Finset.filter_singleton]
  simp only [Cont_nil]
  split_ifs <;> simp

lemma a_succ (m : ℕ) : a (m + 1) = ∑ s : Fin 6 → Fin 2,
    if okR (fun _ => .z) s then F m (stpR (fun _ => .z) s) s else 0 := by
  unfold a
  rw [card_by_head]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [good_cons]
  split_ifs with h
  · unfold F
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hg => hg.2, fun hg => ⟨h, hg⟩⟩
  · rw [Finset.card_eq_zero]
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hg => h hg.1

/-! ## The count the kernel evaluates -/

/-- Pass the status through a match, so that the kernel sees a constructor. -/
def mk3 (t : T3) (f : T3 → ℕ) : ℕ :=
  match t with
  | .z => f .z
  | .l => f .l
  | .g => f .g

lemma mk3_eq (t : T3) (f : T3 → ℕ) : mk3 t f = f t := by cases t <;> rfl

/-- Digit j of the code c of a row: the entry in column j. -/
def dg (c j : ℕ) : ℕ := c / 2 ^ j % 2

def okB (t : T3) (x y : ℕ) : Bool :=
  match t with
  | .z => decide (x ≤ y)
  | .l => true
  | .g => true

def stpB (t : T3) (x y : ℕ) : T3 := if x = y then t else if x < y then .l else .g

def accB (t : T3) : Bool :=
  match t with
  | .z => true
  | .l => false
  | .g => true

/-- The status machine run along two rows given by digit lists. -/
def ptB : T3 → List ℕ → List ℕ → Bool
  | t, x :: xs, y :: ys => okB t x y && ptB (stpB t x y) xs ys
  | t, [], _ => accB t
  | t, _ :: _, [] => accB t

/-- PT .z between the rows with codes r and s. -/
def rowB (r s : ℕ) : Bool :=
  ptB .z (List.ofFn (fun i : Fin 6 => dg r i)) (List.ofFn (fun i : Fin 6 => dg s i))

/-- W(m, t, r) through the status machine; the kernel evaluates each state once. -/
def cnt : ℕ → T3 → T3 → T3 → T3 → T3 → Fin (2 ^ 6) → ℕ
  | 0, t0, t1, t2, t3, t4, _ => if accB t0 && accB t1 && accB t2 && accB t3 && accB t4 then 1 else 0
  | m + 1, t0, t1, t2, t3, t4, r =>
      ∑ s ∈ univ.filter (fun s : Fin (2 ^ 6) => rowB r s = true),
        if okB t0 (dg s 0) (dg s 1) && okB t1 (dg s 1) (dg s 2) && okB t2 (dg s 2) (dg s 3) && okB t3 (dg s 3) (dg s 4) && okB t4 (dg s 4) (dg s 5) then
          mk3 (stpB t0 (dg s 0) (dg s 1)) (fun u0 => mk3 (stpB t1 (dg s 1) (dg s 2)) (fun u1 => mk3 (stpB t2 (dg s 2) (dg s 3)) (fun u2 => mk3 (stpB t3 (dg s 3) (dg s 4)) (fun u3 => mk3 (stpB t4 (dg s 4) (dg s 5)) (fun u4 => cnt m u0 u1 u2 u3 u4 s)))))
        else 0

lemma ite_band (b c : Bool) (x : ℕ) :
    (if b = true then (if c = true then x else 0) else 0) = if (b && c) = true then x else 0 := by
  cases b <;> cases c <;> rfl

/-- The row with code c. -/
def dec : Fin (2 ^ 6) ≃ (Fin 6 → Fin 2) := finFunctionFinEquiv.symm

lemma dec_val (c : Fin (2 ^ 6)) (j : Fin 6) : (dec c j : ℕ) = dg c j :=
  finFunctionFinEquiv_symm_apply_val c j

lemma okB_iff {q : ℕ} (t : T3) (x y : Fin q) : okB t x y = true ↔ okT t x y := by
  cases t
  · show decide ((x : ℕ) ≤ y) = true ↔ (T3.z = T3.z → x ≤ y)
    rw [decide_eq_true_eq]
    exact ⟨fun h _ => h, fun h => h rfl⟩
  · exact ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩
  · exact ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩

lemma stpB_eq {q : ℕ} (t : T3) (x y : Fin q) : stpB t x y = stpT t x y := by
  unfold stpB stpT
  simp only [Fin.ext_iff, Fin.lt_def]

lemma accB_iff (t : T3) : accB t = true ↔ accT t := by
  cases t <;> simp [accB, accT]

lemma ptB_iff {q : ℕ} : ∀ (m : ℕ) (t : T3) (u v : Fin m → Fin q),
    ptB t (List.ofFn (fun i => (u i : ℕ))) (List.ofFn (fun i => (v i : ℕ))) = true ↔ PT t u v
  | 0, t, u, v => by
    simp only [List.ofFn_zero, ptB, accB_iff]
    exact (PT_nil t u v).symm
  | m + 1, t, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [ptB, Bool.and_eq_true, okB_iff, stpB_eq]
    rw [ptB_iff m (stpT t (u 0) (v 0)) (fun i => u i.succ) (fun i => v i.succ)]
    conv_rhs => rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v]
    rw [PT_cons]
    rfl

lemma rowB_iff (r s : Fin (2 ^ 6)) : rowB r s = true ↔ PT .z (dec r) (dec s) := by
  have e : ∀ c : Fin (2 ^ 6), List.ofFn (fun i : Fin 6 => dg c i) =
      List.ofFn (fun i => (dec c i : ℕ)) := fun c =>
    congrArg List.ofFn (funext fun i => (dec_val c i).symm)
  rw [rowB, e, e, ptB_iff]

lemma okR_iff (τ : Fin 5 → T3) (s : Fin 6 → Fin 2) :
    okR τ s ↔ okT (τ 0) (s 0) (s 1) ∧ okT (τ 1) (s 1) (s 2) ∧ okT (τ 2) (s 2) (s 3) ∧ okT (τ 3) (s 3) (s 4) ∧ okT (τ 4) (s 4) (s 5) := by
  unfold okR
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

lemma cnt_eq : ∀ (m : ℕ) (t0 t1 t2 t3 t4 : T3) (r : Fin (2 ^ 6)),
    cnt m t0 t1 t2 t3 t4 r = F m ![t0, t1, t2, t3, t4] (dec r)
  | 0, t0, t1, t2, t3, t4, r => by
    rw [cnt, F_zero]
    have e : (accB t0 && accB t1 && accB t2 && accB t3 && accB t4) = true ↔ ∀ j, accT (![t0, t1, t2, t3, t4] j) := by
      simp only [Bool.and_eq_true, accB_iff]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ j
        fin_cases j
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
      · intro h
        exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩
    by_cases h : (accB t0 && accB t1 && accB t2 && accB t3 && accB t4) = true
    · rw [if_pos h, if_pos (e.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]
  | m + 1, t0, t1, t2, t3, t4, r => by
    rw [cnt, F_succ, ← Equiv.sum_comp dec, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [ite_band]
    simp only [mk3_eq, cnt_eq m]
    have d0 : dg s 0 = (dec s 0 : ℕ) := (dec_val s 0).symm
    have d1 : dg s 1 = (dec s 1 : ℕ) := (dec_val s 1).symm
    have d2 : dg s 2 = (dec s 2 : ℕ) := (dec_val s 2).symm
    have d3 : dg s 3 = (dec s 3 : ℕ) := (dec_val s 3).symm
    have d4 : dg s 4 = (dec s 4 : ℕ) := (dec_val s 4).symm
    have d5 : dg s 5 = (dec s 5 : ℕ) := (dec_val s 5).symm
    rw [d0, d1, d2, d3, d4, d5]
    simp only [stpB_eq]
    have hst : stpR ![t0, t1, t2, t3, t4] (dec s) =
        ![stpT t0 (dec s 0) (dec s 1), stpT t1 (dec s 1) (dec s 2), stpT t2 (dec s 2) (dec s 3), stpT t3 (dec s 3) (dec s 4), stpT t4 (dec s 4) (dec s 5)] := by
      funext j
      fin_cases j <;> rfl
    have hc : (rowB r s && (okB t0 (dec s 0) (dec s 1) && okB t1 (dec s 1) (dec s 2) && okB t2 (dec s 2) (dec s 3) && okB t3 (dec s 3) (dec s 4) && okB t4 (dec s 4) (dec s 5))) = true ↔
          PT .z (dec r) (dec s) ∧ okR ![t0, t1, t2, t3, t4] (dec s) := by
      rw [okR_iff]
      simp only [Bool.and_eq_true, rowB_iff, okB_iff, and_assoc]
      try exact Iff.rfl
    rw [hst]
    by_cases h : (rowB r s && (okB t0 (dec s 0) (dec s 1) && okB t1 (dec s 1) (dec s 2) && okB t2 (dec s 2) (dec s 3) && okB t3 (dec s 3) (dec s 4) && okB t4 (dec s 4) (dec s 5))) = true
    · rw [if_pos h, if_pos (hc.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]

lemma cnt_succ (m : ℕ) (t0 t1 t2 t3 t4 : T3) (r : Fin (2 ^ 6)) :
    cnt (m + 1) t0 t1 t2 t3 t4 r = ∑ s ∈ univ.filter (fun s : Fin (2 ^ 6) => rowB r s = true),
      if okB t0 (dg s 0) (dg s 1) && okB t1 (dg s 1) (dg s 2) && okB t2 (dg s 2) (dg s 3) && okB t3 (dg s 3) (dg s 4) && okB t4 (dg s 4) (dg s 5) then
        cnt m (stpB t0 (dg s 0) (dg s 1)) (stpB t1 (dg s 1) (dg s 2)) (stpB t2 (dg s 2) (dg s 3)) (stpB t3 (dg s 3) (dg s 4)) (stpB t4 (dg s 4) (dg s 5)) s
      else 0 := by
  rw [cnt]
  simp only [mk3_eq]

/-- The first row s: allowed, and its statuses. -/
lemma a_succ' (m : ℕ) : a (m + 1) = ∑ s : Fin (2 ^ 6),
    if okB .z (dg s 0) (dg s 1) && okB .z (dg s 1) (dg s 2) && okB .z (dg s 2) (dg s 3) && okB .z (dg s 3) (dg s 4) && okB .z (dg s 4) (dg s 5) then
      cnt m (stpB .z (dg s 0) (dg s 1)) (stpB .z (dg s 1) (dg s 2)) (stpB .z (dg s 2) (dg s 3)) (stpB .z (dg s 3) (dg s 4)) (stpB .z (dg s 4) (dg s 5)) s
    else 0 := by
  rw [a_succ, ← Equiv.sum_comp dec]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [cnt_eq]
  have d0 : dg s 0 = (dec s 0 : ℕ) := (dec_val s 0).symm
  have d1 : dg s 1 = (dec s 1 : ℕ) := (dec_val s 1).symm
  have d2 : dg s 2 = (dec s 2 : ℕ) := (dec_val s 2).symm
  have d3 : dg s 3 = (dec s 3 : ℕ) := (dec_val s 3).symm
  have d4 : dg s 4 = (dec s 4 : ℕ) := (dec_val s 4).symm
  have d5 : dg s 5 = (dec s 5 : ℕ) := (dec_val s 5).symm
  rw [d0, d1, d2, d3, d4, d5]
  simp only [stpB_eq]
  have hst : stpR (fun _ => .z) (dec s) =
      ![stpT .z (dec s 0) (dec s 1), stpT .z (dec s 1) (dec s 2), stpT .z (dec s 2) (dec s 3), stpT .z (dec s 3) (dec s 4), stpT .z (dec s 4) (dec s 5)] := by
    funext j
    fin_cases j <;> rfl
  have hc : (okB .z (dec s 0) (dec s 1) && okB .z (dec s 1) (dec s 2) && okB .z (dec s 2) (dec s 3) && okB .z (dec s 3) (dec s 4) && okB .z (dec s 4) (dec s 5)) = true ↔ okR (fun _ => .z) (dec s) := by
    rw [okR_iff]
    simp only [Bool.and_eq_true, okB_iff, and_assoc]
    try exact Iff.rfl
  rw [hst]
  by_cases h : (okB .z (dec s 0) (dec s 1) && okB .z (dec s 1) (dec s 2) && okB .z (dec s 2) (dec s 3) && okB .z (dec s 3) (dec s 4) && okB .z (dec s 4) (dec s 5)) = true
  · rw [if_pos h, if_pos (hc.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]

/-! ## The relation for every reachable state -/

/-- The status as a digit. -/
def t3v : T3 → ℕ
  | .z => 0
  | .l => 1
  | .g => 2


/-- The states reachable from the first row, as a bit mask indexed by
(Sum_j t3v t_j 3^j) * 64 + r (computed by a search outside Lean; `reach_init` and `reach_next`
check that it contains the starting states and is closed under the transitions). -/
def reachB (t0 t1 t2 t3 t4 : T3) (r : ℕ) : Bool :=
  Nat.testBit 4836256918280907536221074544530569060642876958835207078808765031882751792114599081962014947401806916225878895672557796685340813729275811831786741129298086636316121274580866992400937729894769615281685576785742606159902161670971129112488784291383842495795417349026490122865513913096050720459059406631554566911710438939118091290145116457204229941079824750306030475175824059330429511687506920169602059001327033277221666812672298578908227599958317571663673581108899060855194373104868637873307255414787215468991038213046840063977193415631899435206568714124850598345099184360264694286111694750425793361928849387248703730216884093783597002489001143761548233254438569180300809593354404012752332514207348913157078218707492537075375913769481460973832901713426995029330510935070357566765231472095568566282983822157662614209910245662828163529538123893255539869521291852783449977850286421226927517531017837959039483134366054907828329267312872359951420802746113773650552474215738227110537821999840718060259194691888482782173992287767508699320849483841466326173165764667456336469998525143166458373608145701295153404575653538965709031158014949707971385688737501045755966914527535243742030447929996687241698387470998361451799887487629336029846768176453849073128349331446540240360989985753107187719396609723604568339594874026199803530374569104168290818139831086793228464161877369210106496996943394734262781081213543358139289382634166594474069664819554972746019401816324633349078039305776081504155721945029783354323088009372878352489929411276827343153741235728639618166037250429584529039693166407876404518548104036033384477126608173211479242689560633619755350668373963886657823067406165215412920698988158115080531822869522057466187460854161334649417754989740939211748338175050072920784772418686128970856091097579140736234248122200211492607729435127588082166326311472253509600534077259490056809107835005207062285010759738418844332031005857788648298285632775532937905818969445135243981975774393375490368094121066035287690610514663031287563444905426194044616193980812475872931881070882262109573357533827784628637003012005606434315693027125215090158228759234669094201402984885785436552623348512147708790640137555589055767881273410367931838926779019332411132023868536692213966548295556888348780395966025790770742605599261372837440573853613273673953376965424502211432784845943382257400463177850096142039179068614183427078551479298861616197377535253619544637648064243821649674789805331721746196879782616469226055987275396505656061302753261548521246162916493031769303422955735258286548015010899568404796524297519592763949337383561132424809251090455872778813510412001660698843220243311012027039855262679717216759433573536368786205906502982246355976938903908008957282497551860393326934316009952025076118907835277288703706616702448999617699068843403136415520583741535064289343897963842515048952216450656815140147933861628427102199279118582735012891021602463807233539925104090100181027682908180074960777668381477133994819512209742336385773587743291248120495775586830082739988727202159121147373488445611153163072986363317145460455335047291487688626600994383762154204985081323662752550702274619561624571698428859739375081824248652074372969346763095629987957254807324767524306177181873371073167297529206533821487280072542975325492979570193236817947724391324122255518237979764787503760287176823401062667980554703475541820600186420162274110153628511021531301027552044497958604820686881036137181489582970972428318827057181770286210870174600435177094096996687390006463461799090532520457127305323403523657128995811957946875245472288382158053423479710747205530200166755963307487847287384519439964294072244088525881561218151433184582701288049406610719481901790489596656786337087375234236928978425772520502338362843579085338000066998246025409802501526650256338137053243710136986690165275182658505340594651032491100485843892611049033321549658434137749382621337947679131095937450745205960447054345999330638938107942150053564327174655676644630865203127746377028265889269450539781620787860023382111212765571880399696145019647150266307066884696015348707983444266683459645570858704038766151240660595775997577198586497352765047786356906811188281812546907282901467106243981352868905839804084662640085848485962898518204002557524734967233840923408037564943387411642620962292685492914664968723258474001843838033936624960851090354425296119222339803864034349555645295290133408156780017451512254907722582907130333608010641202813053133718222064297839932839801342238160850350880025614044420296670557185552062156441313798335709123006495567745477711871248360045383715747800355223887137722488648837482255595477453905297363969203240961 ((t3v t0 + 3 * (t3v t1 + 3 * (t3v t2 + 3 * (t3v t3 + 3 * (t3v t4))))) * 64 + r)

lemma reach_init : ∀ s : Fin (2 ^ 6), (okB .z (dg s 0) (dg s 1) && okB .z (dg s 1) (dg s 2) && okB .z (dg s 2) (dg s 3) && okB .z (dg s 3) (dg s 4) && okB .z (dg s 4) (dg s 5)) = true →
    reachB (stpB .z (dg s 0) (dg s 1)) (stpB .z (dg s 1) (dg s 2)) (stpB .z (dg s 2) (dg s 3)) (stpB .z (dg s 3) (dg s 4)) (stpB .z (dg s 4) (dg s 5)) s = true := by
  decide +kernel

lemma reach_next : ∀ (t0 t1 t2 t3 t4 : T3) (r : Fin (2 ^ 6)), reachB t0 t1 t2 t3 t4 r = true →
    ∀ s ∈ univ.filter (fun s : Fin (2 ^ 6) => rowB r s = true), (okB t0 (dg s 0) (dg s 1) && okB t1 (dg s 1) (dg s 2) && okB t2 (dg s 2) (dg s 3) && okB t3 (dg s 3) (dg s 4) && okB t4 (dg s 4) (dg s 5)) = true →
      reachB (stpB t0 (dg s 0) (dg s 1)) (stpB t1 (dg s 1) (dg s 2)) (stpB t2 (dg s 2) (dg s 3)) (stpB t3 (dg s 3) (dg s 4)) (stpB t4 (dg s 4) (dg s 5)) s = true := by
  decide +kernel

/-- The relation Sum_i (-1)^i C(11, i) W(m + 11 - i) = 0, negative terms on the right. -/
def RL (m : ℕ) (t0 t1 t2 t3 t4 : T3) (r : Fin (2 ^ 6)) : ℕ :=
  cnt (m + 11) t0 t1 t2 t3 t4 r + 55 * cnt (m + 9) t0 t1 t2 t3 t4 r + 330 * cnt (m + 7) t0 t1 t2 t3 t4 r + 462 * cnt (m + 5) t0 t1 t2 t3 t4 r + 165 * cnt (m + 3) t0 t1 t2 t3 t4 r + 11 * cnt (m + 1) t0 t1 t2 t3 t4 r

def RR (m : ℕ) (t0 t1 t2 t3 t4 : T3) (r : Fin (2 ^ 6)) : ℕ :=
  11 * cnt (m + 10) t0 t1 t2 t3 t4 r + 165 * cnt (m + 8) t0 t1 t2 t3 t4 r + 462 * cnt (m + 6) t0 t1 t2 t3 t4 r + 330 * cnt (m + 4) t0 t1 t2 t3 t4 r + 55 * cnt (m + 2) t0 t1 t2 t3 t4 r + cnt m t0 t1 t2 t3 t4 r

lemma R_base : ∀ (t0 t1 t2 t3 t4 : T3) (r : Fin (2 ^ 6)), reachB t0 t1 t2 t3 t4 r = true →
    RL 0 t0 t1 t2 t3 t4 r = RR 0 t0 t1 t2 t3 t4 r := by
  decide +kernel

lemma R_all : ∀ (m : ℕ) (t0 t1 t2 t3 t4 : T3) (r : Fin (2 ^ 6)), reachB t0 t1 t2 t3 t4 r = true →
    RL m t0 t1 t2 t3 t4 r = RR m t0 t1 t2 t3 t4 r
  | 0, t0, t1, t2, t3, t4, r, h => R_base t0 t1 t2 t3 t4 r h
  | m + 1, t0, t1, t2, t3, t4, r, h => by
    unfold RL RR
    rw [show m + 1 + 11 = (m + 11) + 1 from rfl, show m + 1 + 10 = (m + 10) + 1 from rfl, show m + 1 + 9 = (m + 9) + 1 from rfl, show m + 1 + 8 = (m + 8) + 1 from rfl, show m + 1 + 7 = (m + 7) + 1 from rfl, show m + 1 + 6 = (m + 6) + 1 from rfl, show m + 1 + 5 = (m + 5) + 1 from rfl, show m + 1 + 4 = (m + 4) + 1 from rfl, show m + 1 + 3 = (m + 3) + 1 from rfl, show m + 1 + 2 = (m + 2) + 1 from rfl, show m + 1 + 1 = (m + 1) + 1 from rfl,
      cnt_succ (m + 11), cnt_succ (m + 10), cnt_succ (m + 9), cnt_succ (m + 8), cnt_succ (m + 7), cnt_succ (m + 6), cnt_succ (m + 5), cnt_succ (m + 4), cnt_succ (m + 3), cnt_succ (m + 2), cnt_succ (m + 1), cnt_succ m]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    split_ifs with hc
    · have := R_all m _ _ _ _ _ s (reach_next t0 t1 t2 t3 t4 r h s hs hc)
      unfold RL RR at this
      linarith
    · simp

/-! ## The recurrence, the polynomial and the g.f. -/

lemma a_rel (n : ℕ) : a (n + 12) + 55 * a (n + 10) + 330 * a (n + 8) + 462 * a (n + 6) + 165 * a (n + 4) + 11 * a (n + 2) =
    11 * a (n + 11) + 165 * a (n + 9) + 462 * a (n + 7) + 330 * a (n + 5) + 55 * a (n + 3) + a (n + 1) := by
  rw [show n + 12 = (n + 11) + 1 from rfl, show n + 11 = (n + 10) + 1 from rfl, show n + 10 = (n + 9) + 1 from rfl, show n + 9 = (n + 8) + 1 from rfl, show n + 8 = (n + 7) + 1 from rfl, show n + 7 = (n + 6) + 1 from rfl, show n + 6 = (n + 5) + 1 from rfl, show n + 5 = (n + 4) + 1 from rfl, show n + 4 = (n + 3) + 1 from rfl, show n + 3 = (n + 2) + 1 from rfl, show n + 2 = (n + 1) + 1 from rfl,
    a_succ' (n + 11), a_succ' (n + 10), a_succ' (n + 9), a_succ' (n + 8), a_succ' (n + 7), a_succ' (n + 6), a_succ' (n + 5), a_succ' (n + 4), a_succ' (n + 3), a_succ' (n + 2), a_succ' (n + 1), a_succ' n]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs with hc
  · have := R_all n _ _ _ _ _ s (reach_init s hc)
    unfold RL RR at this
    linarith
  · simp

lemma a_v1 : a 1 = 2 := by rw [a_succ']; decide +kernel
lemma a_v2 : a 2 = 7 := by rw [a_succ']; decide +kernel
lemma a_v3 : a 3 = 32 := by rw [a_succ']; decide +kernel
lemma a_v4 : a 4 = 157 := by rw [a_succ']; decide +kernel
lemma a_v5 : a 5 = 786 := by rw [a_succ']; decide +kernel
lemma a_v6 : a 6 = 3739 := by rw [a_succ']; decide +kernel
lemma a_v7 : a 7 = 15574 := by rw [a_succ']; decide +kernel
lemma a_v8 : a 8 = 55410 := by rw [a_succ']; decide +kernel
lemma a_v9 : a 9 = 170616 := by rw [a_succ']; decide +kernel
lemma a_v10 : a 10 = 465037 := by rw [a_succ']; decide +kernel
lemma a_v11 : a 11 = 1145954 := by rw [a_succ']; decide +kernel

/-! The rest is about any sequence with these properties (kept abstract for the kernel). -/

def Pq (x : ℚ) : ℚ :=
  (1 / 453600) * x ^ 10 + (1 / 2160) * x ^ 9 + (227 / 60480) * x ^ 8 - (73 / 1260) * x ^ 7 + (1319 / 10800) * x ^ 6 + (757 / 720) * x ^ 5 - (881131 / 181440) * x ^ 4 + (2207 / 540) * x ^ 3 + (396407 / 25200) * x ^ 2 - (6737 / 210) * x + 18

theorem recQ (f : ℕ → ℕ) (hr : ∀ n, f (n + 12) + 55 * f (n + 10) + 330 * f (n + 8) + 462 * f (n + 6) + 165 * f (n + 4) + 11 * f (n + 2) = 11 * f (n + 11) + 165 * f (n + 9) + 462 * f (n + 7) + 330 * f (n + 5) + 55 * f (n + 3) + f (n + 1))
    (h1 : f 1 = 2) (h2 : f 2 = 7) (h3 : f 3 = 32) (h4 : f 4 = 157) (h5 : f 5 = 786) (h6 : f 6 = 3739) (h7 : f 7 = 15574) (h8 : f 8 = 55410) (h9 : f 9 = 170616) (h10 : f 10 = 465037) (h11 : f 11 = 1145954) (k : ℕ) :
    (f (k + 12) : ℚ) = 11 * (f (k + 11) : ℚ) - 55 * (f (k + 10) : ℚ) + 165 * (f (k + 9) : ℚ) - 330 * (f (k + 8) : ℚ) + 462 * (f (k + 7) : ℚ) - 462 * (f (k + 6) : ℚ) + 330 * (f (k + 5) : ℚ) - 165 * (f (k + 4) : ℚ) + 55 * (f (k + 3) : ℚ) - 11 * (f (k + 2) : ℚ) + (f (k + 1) : ℚ) := by
  have h := hr k
  have h' : (f (k + 12) : ℚ) + 55 * (f (k + 10) : ℚ) + 330 * (f (k + 8) : ℚ) + 462 * (f (k + 6) : ℚ) + 165 * (f (k + 4) : ℚ) + 11 * (f (k + 2) : ℚ) = 11 * (f (k + 11) : ℚ) + 165 * (f (k + 9) : ℚ) + 462 * (f (k + 7) : ℚ) + 330 * (f (k + 5) : ℚ) + 55 * (f (k + 3) : ℚ) + (f (k + 1) : ℚ) := by exact_mod_cast h
  linarith

theorem closed (f : ℕ → ℕ) (hr : ∀ n, f (n + 12) + 55 * f (n + 10) + 330 * f (n + 8) + 462 * f (n + 6) + 165 * f (n + 4) + 11 * f (n + 2) = 11 * f (n + 11) + 165 * f (n + 9) + 462 * f (n + 7) + 330 * f (n + 5) + 55 * f (n + 3) + f (n + 1))
    (h1 : f 1 = 2) (h2 : f 2 = 7) (h3 : f 3 = 32) (h4 : f 4 = 157) (h5 : f 5 = 786) (h6 : f 6 = 3739) (h7 : f 7 = 15574) (h8 : f 8 = 55410) (h9 : f 9 = 170616) (h10 : f 10 = 465037) (h11 : f 11 = 1145954) (n : ℕ) (hn : 1 ≤ n) : (f n : ℚ) = Pq (n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · interval_cases n
      · rw [h1]; norm_num [Pq]
      · rw [h2]; norm_num [Pq]
      · rw [h3]; norm_num [Pq]
      · rw [h4]; norm_num [Pq]
      · rw [h5]; norm_num [Pq]
      · rw [h6]; norm_num [Pq]
      · rw [h7]; norm_num [Pq]
      · rw [h8]; norm_num [Pq]
      · rw [h9]; norm_num [Pq]
      · rw [h10]; norm_num [Pq]
      · rw [h11]; norm_num [Pq]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
      rw [recQ f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 k, ih (k + 11) (by omega) (by omega), ih (k + 10) (by omega) (by omega), ih (k + 9) (by omega) (by omega), ih (k + 8) (by omega) (by omega), ih (k + 7) (by omega) (by omega), ih (k + 6) (by omega) (by omega), ih (k + 5) (by omega) (by omega), ih (k + 4) (by omega) (by omega), ih (k + 3) (by omega) (by omega), ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
      simp only [Pq]
      push_cast
      ring

theorem recS (f : ℕ → ℕ) (hr : ∀ n, f (n + 12) + 55 * f (n + 10) + 330 * f (n + 8) + 462 * f (n + 6) + 165 * f (n + 4) + 11 * f (n + 2) = 11 * f (n + 11) + 165 * f (n + 9) + 462 * f (n + 7) + 330 * f (n + 5) + 55 * f (n + 3) + f (n + 1))
    (h1 : f 1 = 2) (h2 : f 2 = 7) (h3 : f 3 = 32) (h4 : f 4 = 157) (h5 : f 5 = 786) (h6 : f 6 = 3739) (h7 : f 7 = 15574) (h8 : f 8 = 55410) (h9 : f 9 = 170616) (h10 : f 10 = 465037) (h11 : f 11 = 1145954) (n : ℕ) (hn : 11 < n) :
    (f n : ℤ) = 11 * f (n - 1) - 55 * f (n - 2) + 165 * f (n - 3) - 330 * f (n - 4) + 462 * f (n - 5) - 462 * f (n - 6) + 330 * f (n - 7) - 165 * f (n - 8) + 55 * f (n - 9) - 11 * f (n - 10) + f (n - 11) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
  have e1 : k + 12 - 1 = k + 11 := by omega
  have e2 : k + 12 - 2 = k + 10 := by omega
  have e3 : k + 12 - 3 = k + 9 := by omega
  have e4 : k + 12 - 4 = k + 8 := by omega
  have e5 : k + 12 - 5 = k + 7 := by omega
  have e6 : k + 12 - 6 = k + 6 := by omega
  have e7 : k + 12 - 7 = k + 5 := by omega
  have e8 : k + 12 - 8 = k + 4 := by omega
  have e9 : k + 12 - 9 = k + 3 := by omega
  have e10 : k + 12 - 10 = k + 2 := by omega
  have e11 : k + 12 - 11 = k + 1 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  have key := recQ f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 k
  exact_mod_cast key

open PowerSeries in
theorem gf_mul (b : ℕ → ℚ) (m q : ℕ) (d p : ℕ → ℚ) (D N : PowerSeries ℚ)
    (hD : D = ∑ j ∈ Finset.range (m + 1), C (d j) * X ^ j)
    (hN : N = ∑ j ∈ Finset.range (q + 1), C (p j) * X ^ j) (hp : ∀ n, q < n → p n = 0)
    (hb : ∀ n, ∑ j ∈ Finset.range (m + 1), d j * (if j ≤ n then b (n - j) else 0) =
      if n ≤ q then p n else 0) :
    mk b * D = N := by
  rw [hD, hN]
  ext n
  simp only [Finset.mul_sum, map_sum]
  have : ∀ j ∈ Finset.range (m + 1), coeff n (mk b * (C (d j) * X ^ j)) =
      d j * (if j ≤ n then b (n - j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [Finset.sum_congr rfl this, hb n]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · by_cases h : n ≤ q
    · simp [h]
    · simp [h, hp n (by omega)]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; simp at h; simp [hp n (by omega)]

noncomputable def bq (f : ℕ → ℕ) (n : ℕ) : ℚ := if n = 0 then 0 else (f n : ℚ)

theorem bq_closed (f : ℕ → ℕ) (hr : ∀ n, f (n + 12) + 55 * f (n + 10) + 330 * f (n + 8) + 462 * f (n + 6) + 165 * f (n + 4) + 11 * f (n + 2) = 11 * f (n + 11) + 165 * f (n + 9) + 462 * f (n + 7) + 330 * f (n + 5) + 55 * f (n + 3) + f (n + 1))
    (h1 : f 1 = 2) (h2 : f 2 = 7) (h3 : f 3 = 32) (h4 : f 4 = 157) (h5 : f 5 = 786) (h6 : f 6 = 3739) (h7 : f 7 = 15574) (h8 : f 8 = 55410) (h9 : f 9 = 170616) (h10 : f 10 = 465037) (h11 : f 11 = 1145954) (n : ℕ) (hn : 1 ≤ n) : bq f n = Pq (n : ℚ) := by
  unfold bq
  rw [if_neg (by omega), closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 n hn]

theorem hb_all (f : ℕ → ℕ) (hr : ∀ n, f (n + 12) + 55 * f (n + 10) + 330 * f (n + 8) + 462 * f (n + 6) + 165 * f (n + 4) + 11 * f (n + 2) = 11 * f (n + 11) + 165 * f (n + 9) + 462 * f (n + 7) + 330 * f (n + 5) + 55 * f (n + 3) + f (n + 1))
    (h1 : f 1 = 2) (h2 : f 2 = 7) (h3 : f 3 = 32) (h4 : f 4 = 157) (h5 : f 5 = 786) (h6 : f 6 = 3739) (h7 : f 7 = 15574) (h8 : f 8 = 55410) (h9 : f 9 = 170616) (h10 : f 10 = 465037) (h11 : f 11 = 1145954) : ∀ n, ∑ j ∈ Finset.range 12, ([(1 : ℚ), (-11 : ℚ), (55 : ℚ), (-165 : ℚ), (330 : ℚ), (-462 : ℚ), (462 : ℚ), (-330 : ℚ), (165 : ℚ), (-55 : ℚ), (11 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 *
      (if j ≤ n then bq f (n - j) else 0) =
      if n ≤ 11 then ([(0 : ℚ), (2 : ℚ), (-15 : ℚ), (65 : ℚ), (-140 : ℚ), (324 : ℚ), (-166 : ℚ), (20 : ℚ), (-349 : ℚ), (391 : ℚ), (-142 : ℚ), (18 : ℚ)] : List ℚ).getD n 0 else 0 := by
  intro n
  by_cases hn : n ≤ 11
  · interval_cases n <;> simp [Finset.sum_range_succ, bq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
    rw [if_neg (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have t0 : bq f (k + 12 - 0) = Pq ((k : ℚ) + 12) := by
      rw [show k + 12 - 0 = k + 12 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 12) (by omega)]
      congr 1
      push_cast
      ring
    have t1 : bq f (k + 12 - 1) = Pq ((k : ℚ) + 11) := by
      rw [show k + 12 - 1 = k + 11 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 11) (by omega)]
      congr 1
      push_cast
      ring
    have t2 : bq f (k + 12 - 2) = Pq ((k : ℚ) + 10) := by
      rw [show k + 12 - 2 = k + 10 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 10) (by omega)]
      congr 1
      push_cast
      ring
    have t3 : bq f (k + 12 - 3) = Pq ((k : ℚ) + 9) := by
      rw [show k + 12 - 3 = k + 9 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 9) (by omega)]
      congr 1
      push_cast
      ring
    have t4 : bq f (k + 12 - 4) = Pq ((k : ℚ) + 8) := by
      rw [show k + 12 - 4 = k + 8 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 8) (by omega)]
      congr 1
      push_cast
      ring
    have t5 : bq f (k + 12 - 5) = Pq ((k : ℚ) + 7) := by
      rw [show k + 12 - 5 = k + 7 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 7) (by omega)]
      congr 1
      push_cast
      ring
    have t6 : bq f (k + 12 - 6) = Pq ((k : ℚ) + 6) := by
      rw [show k + 12 - 6 = k + 6 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 6) (by omega)]
      congr 1
      push_cast
      ring
    have t7 : bq f (k + 12 - 7) = Pq ((k : ℚ) + 5) := by
      rw [show k + 12 - 7 = k + 5 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 5) (by omega)]
      congr 1
      push_cast
      ring
    have t8 : bq f (k + 12 - 8) = Pq ((k : ℚ) + 4) := by
      rw [show k + 12 - 8 = k + 4 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 4) (by omega)]
      congr 1
      push_cast
      ring
    have t9 : bq f (k + 12 - 9) = Pq ((k : ℚ) + 3) := by
      rw [show k + 12 - 9 = k + 3 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 3) (by omega)]
      congr 1
      push_cast
      ring
    have t10 : bq f (k + 12 - 10) = Pq ((k : ℚ) + 2) := by
      rw [show k + 12 - 10 = k + 2 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 2) (by omega)]
      congr 1
      push_cast
      ring
    have t11 : bq f (k + 12 - 11) = Pq ((k : ℚ) + 1) := by
      rw [show k + 12 - 11 = k + 1 by omega, bq_closed f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (k + 1) (by omega)]
      congr 1
      push_cast
      ring
    rw [if_pos (show 0 ≤ k + 12 by omega), t0, if_pos (show 1 ≤ k + 12 by omega), t1, if_pos (show 2 ≤ k + 12 by omega), t2, if_pos (show 3 ≤ k + 12 by omega), t3, if_pos (show 4 ≤ k + 12 by omega), t4, if_pos (show 5 ≤ k + 12 by omega), t5, if_pos (show 6 ≤ k + 12 by omega), t6, if_pos (show 7 ≤ k + 12 by omega), t7, if_pos (show 8 ≤ k + 12 by omega), t8, if_pos (show 9 ≤ k + 12 by omega), t9, if_pos (show 10 ≤ k + 12 by omega), t10, if_pos (show 11 ≤ k + 12 by omega), t11]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Pq]
    ring

theorem gf_main (f : ℕ → ℕ) (hr : ∀ n, f (n + 12) + 55 * f (n + 10) + 330 * f (n + 8) + 462 * f (n + 6) + 165 * f (n + 4) + 11 * f (n + 2) = 11 * f (n + 11) + 165 * f (n + 9) + 462 * f (n + 7) + 330 * f (n + 5) + 55 * f (n + 3) + f (n + 1))
    (h1 : f 1 = 2) (h2 : f 2 = 7) (h3 : f 3 = 32) (h4 : f 4 = 157) (h5 : f 5 = 786) (h6 : f 6 = 3739) (h7 : f 7 = 15574) (h8 : f 8 = 55410) (h9 : f 9 = 170616) (h10 : f 10 = 465037) (h11 : f 11 = 1145954) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) * (1 - X) ^ 11 =
      X * (2 - 15 * X + 65 * X ^ 2 - 140 * X ^ 3 + 324 * X ^ 4 - 166 * X ^ 5 + 20 * X ^ 6 -
        349 * X ^ 7 + 391 * X ^ 8 - 142 * X ^ 9 + 18 * X ^ 10) := by
  apply gf_mul (bq f) 11 11 (fun j => ([(1 : ℚ), (-11 : ℚ), (55 : ℚ), (-165 : ℚ), (330 : ℚ), (-462 : ℚ), (462 : ℚ), (-330 : ℚ), (165 : ℚ), (-55 : ℚ), (11 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0)
    (fun j => ([(0 : ℚ), (2 : ℚ), (-15 : ℚ), (65 : ℚ), (-140 : ℚ), (324 : ℚ), (-166 : ℚ), (20 : ℚ), (-349 : ℚ), (391 : ℚ), (-142 : ℚ), (18 : ℚ)] : List ℚ).getD j 0)
  · simp [Finset.sum_range_succ, map_ofNat PowerSeries.C]
    ring
  · simp [Finset.sum_range_succ, map_ofNat PowerSeries.C]
    ring
  · intro n hn
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl
  · exact hb_all f hr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

theorem conjecture :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (1 / 453600) * (n : ℚ) ^ 10 + (1 / 2160) * (n : ℚ) ^ 9 +
      (227 / 60480) * (n : ℚ) ^ 8 - (73 / 1260) * (n : ℚ) ^ 7 + (1319 / 10800) * (n : ℚ) ^ 6 +
      (757 / 720) * (n : ℚ) ^ 5 - (881131 / 181440) * (n : ℚ) ^ 4 + (2207 / 540) * (n : ℚ) ^ 3 +
      (396407 / 25200) * (n : ℚ) ^ 2 - (6737 / 210) * (n : ℚ) + 18) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 11 =
      X * (2 - 15 * X + 65 * X ^ 2 - 140 * X ^ 3 + 324 * X ^ 4 - 166 * X ^ 5 + 20 * X ^ 6 -
        349 * X ^ 7 + 391 * X ^ 8 - 142 * X ^ 9 + 18 * X ^ 10) ∧
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3) - 330 * a (n - 4) +
        462 * a (n - 5) - 462 * a (n - 6) + 330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9) -
        11 * a (n - 10) + a (n - 11) := by
  refine ⟨fun n hn => ?_, gf_main a a_rel a_v1 a_v2 a_v3 a_v4 a_v5 a_v6 a_v7 a_v8 a_v9 a_v10 a_v11, fun n hn => recS a a_rel a_v1 a_v2 a_v3 a_v4 a_v5 a_v6 a_v7 a_v8 a_v9 a_v10 a_v11 n hn⟩
  rw [closed a a_rel a_v1 a_v2 a_v3 a_v4 a_v5 a_v6 a_v7 a_v8 a_v9 a_v10 a_v11 n hn]
  simp only [Pq]

end OMA.S_oeis_a201373

theorem OMA.solution : type_of% @OMA.S_oeis_a201373.main :=
  OMA.S_oeis_a201373.conjecture
