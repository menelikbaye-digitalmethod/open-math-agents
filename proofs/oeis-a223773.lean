import OMAStatements.S_oeis_a223773
import Mathlib

/-!
# oeis-a223773: counting the n X 4 arrays with unimodal rows and columns and nondecreasing antidiagonals

For 0..1 entries, unimodality is recognised by a three-state automaton reading the sequence:
state 0 (no 1 seen yet, `Unimodal`), state 1 (inside the block of 1s, nonincreasing) and state 2
(after the block, all 0). The lemmas `U_cons0`, `U_cons1`, `D_cons0`, `D_cons1`, `Z_cons0` and
`Z_cons1` are its transitions. An array is a list of rows; reading the rows one by one updates the
states of the 4 columns, and the antidiagonal condition links consecutive rows. The number
f(c, n, r) of valid continuations of a top row r by n rows from column states c satisfies a linear
recursion over the next row, and so does its ninth difference D. A memoised copy `Fc` of f lets the
kernel check D = 0 at n = 3 on the 109 states (c, r) reachable from the start, a set closed under
the recursion, so D vanishes for n >= 3. Summing over the first row gives the recurrence for a(n);
the generating function follows from it and the first values.

Source: OEIS A223773, https://oeis.org/A223773.
-/
namespace OMA.P_oeis_a223773

open OMA.S_oeis_a223773

def adj (r s : Fin 4 → Fin 2) : Prop := ∀ j : Fin 3, r j.succ ≤ s j.castSucc

instance (r s : Fin 4 → Fin 2) : Decidable (adj r s) := by unfold adj; infer_instance

/-! ### Unimodal 0..1 sequences -/

def Z (l : List ℕ) : Prop := ∀ y ∈ l, y = 0
def D (l : List ℕ) : Prop := l.Pairwise (· ≥ ·)

lemma pw_const {l : List ℕ} {c : ℕ} (R : ℕ → ℕ → Prop) (hR : R c c) (h : ∀ y ∈ l, y = c) :
    l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
    rw [h x (List.mem_cons_self), h y (List.mem_cons_of_mem _ hy)]; exact hR

lemma Z_D {l : List ℕ} (h : Z l) : D l := pw_const _ (le_refl 0) h

lemma U_nil : Unimodal [] := ⟨0, by simp, by simp⟩

lemma U_cons0 (l : List ℕ) : Unimodal (0 :: l) ↔ Unimodal l := by
  constructor
  · rintro ⟨m, h1, h2⟩
    cases m with
    | zero =>
      simp only [List.drop_zero] at h2
      exact ⟨0, by simp, by simpa only [List.drop_zero] using (List.pairwise_cons.mp h2).2⟩
    | succ m =>
      simp only [List.take_succ_cons, List.drop_succ_cons] at h1 h2
      exact ⟨m, (List.pairwise_cons.mp h1).2, h2⟩
  · rintro ⟨m, h1, h2⟩
    refine ⟨m + 1, ?_, by simpa only [List.drop_succ_cons] using h2⟩
    simp only [List.take_succ_cons]
    exact List.pairwise_cons.mpr ⟨fun y _ => Nat.zero_le y, h1⟩

lemma U_cons1 (l : List ℕ) (hl : ∀ y ∈ l, y ≤ 1) : Unimodal (1 :: l) ↔ D l := by
  constructor
  · rintro ⟨m, h1, h2⟩
    cases m with
    | zero =>
      simp only [List.drop_zero] at h2
      exact (List.pairwise_cons.mp h2).2
    | succ m =>
      simp only [List.take_succ_cons, List.drop_succ_cons] at h1 h2
      have hA : ∀ y ∈ l.take m, y = 1 := fun y hy =>
        le_antisymm (hl y (List.mem_of_mem_take hy)) ((List.pairwise_cons.mp h1).1 y hy)
      unfold D
      rw [← List.take_append_drop m l, List.pairwise_append]
      refine ⟨pw_const _ (le_refl 1) hA, h2, fun x hx y hy => ?_⟩
      rw [hA x hx]; exact hl y (List.mem_of_mem_drop hy)
  · intro h
    refine ⟨1, by simp, ?_⟩
    simp only [List.drop_succ_cons, List.drop_zero]
    exact h

lemma D_cons1 (l : List ℕ) (hl : ∀ y ∈ l, y ≤ 1) : D (1 :: l) ↔ D l := by
  unfold D; rw [List.pairwise_cons]
  exact ⟨fun h => h.2, fun h => ⟨fun y hy => hl y hy, h⟩⟩

lemma D_cons0 (l : List ℕ) : D (0 :: l) ↔ Z l := by
  unfold D; rw [List.pairwise_cons]
  exact ⟨fun h y hy => Nat.le_zero.mp (h.1 y hy), fun h => ⟨fun y hy => (h y hy).le, Z_D h⟩⟩

lemma Z_cons0 (l : List ℕ) : Z (0 :: l) ↔ Z l := by simp [Z]

lemma Z_cons1 (l : List ℕ) : ¬ Z (1 :: l) := by simp [Z]

/-- The automaton: state, transition and acceptance. -/
def St (s : Fin 3) (l : List ℕ) : Prop := if s = 0 then Unimodal l else if s = 1 then D l else Z l

def dl : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![2, 1], ![2, 2]]

def okb : Fin 3 → Fin 2 → Bool := ![![true, true], ![true, true], ![true, false]]

lemma dl00 : dl 0 0 = 0 := rfl
lemma dl01 : dl 0 1 = 1 := rfl
lemma dl10 : dl 1 0 = 2 := rfl
lemma dl11 : dl 1 1 = 1 := rfl
lemma dl20 : dl 2 0 = 2 := rfl
lemma dl21 : dl 2 1 = 2 := rfl

def Acc : Fin 3 → List (Fin 2) → Bool
  | _, [] => true
  | s, b :: L => okb s b && Acc (dl s b) L

lemma bin (L : List (Fin 2)) : ∀ y ∈ L.map (fun x : Fin 2 => (x : ℕ)), y ≤ 1 := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact Nat.lt_succ_iff.mp x.isLt

lemma accSt (s : Fin 3) (L : List (Fin 2)) : St s (L.map (fun x : Fin 2 => (x : ℕ))) ↔ Acc s L = true := by
  induction L generalizing s with
  | nil => fin_cases s <;> simp [St, Acc, U_nil, D, Z]
  | cons b L ih =>
    rw [List.map_cons, Acc, Bool.and_eq_true, ← ih]
    have hl := bin L
    fin_cases s <;> fin_cases b <;>
      simp [St, dl, okb, U_cons0, U_cons1 _ hl, D_cons0, D_cons1 _ hl, Z_cons0, Z_cons1]

lemma uniAcc (L : List (Fin 2)) : Unimodal (L.map (fun x : Fin 2 => (x : ℕ))) ↔ Acc 0 L = true := by
  rw [← accSt]; simp [St]

/-! ### Arrays as lists of rows -/

abbrev R := Fin 4 → Fin 2

lemma sumk {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2, ∑ y3 : Fin 2, g ![y0, y1, y2, y3] := by
  let e : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ R :=
    ⟨fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2], fun f => (f 0, f 1, f 2, f 3), fun p => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The condition on the first row from column states `c`. -/
def okT (c : Fin 4 → Fin 3) (r : R) : Prop := Acc 0 (List.ofFn r) = true ∧ ∀ j, okb (c j) (r j) = true

instance (c : Fin 4 → Fin 3) (r : R) : Decidable (okT c r) := by unfold okT; infer_instance

open Classical

def Q (c : Fin 4 → Fin 3) (l : List R) : Prop :=
  ((∀ r ∈ l, Acc 0 (List.ofFn r) = true) ∧ ∀ j, Acc (c j) (l.map (· j)) = true) ∧ l.IsChain adj

lemma rowUni (r : R) : Unimodal (List.ofFn fun j => (r j : ℕ)) ↔ Acc 0 (List.ofFn r) = true := by
  rw [← uniAcc, List.map_ofFn]; rfl

lemma colUni (l : List R) (j : Fin 4) :
    Unimodal (l.map fun r => (r j : ℕ)) ↔ Acc 0 (l.map (· j)) = true := by
  rw [← uniAcc, List.map_map]; rfl

lemma isSol_iff (l : List R) : IsSolution l ↔ Q (fun _ => 0) l := by
  unfold IsSolution Q adj
  simp only [rowUni, colUni, and_assoc]

lemma Q_single (c : Fin 4 → Fin 3) (r : R) : Q c [r] ↔ okT c r := by
  unfold Q okT
  simp [Acc]

lemma Q_cons (c : Fin 4 → Fin 3) (r s : R) (l : List R) :
    Q c (r :: s :: l) ↔ (okT c r ∧ adj r s) ∧ Q (fun j => dl (c j) (r j)) (s :: l) := by
  unfold Q okT
  simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, Acc, Bool.and_eq_true, forall_and,
    List.isChain_cons_cons]
  tauto

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset R) ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih =>
    cases l with
    | nil => simp [LL]
    | cons x m => simp [LL, ih]

lemma card_cons (n : ℕ) (P : List R → Prop) [DecidablePred P] :
    ((LL (n + 1)).filter P).card = ∑ s : R, ((LL n).filter (fun m => P (s :: m))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ (by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_filter]

noncomputable def f (c : Fin 4 → Fin 3) (n : ℕ) (r : R) : ℕ := ((LL n).filter (fun l => Q c (r :: l))).card

lemma a_succ (n : ℕ) : a (n + 1) = ∑ r : R, f (fun _ => 0) n r := by
  have e : {l : List R // l.length = n + 1 ∧ IsSolution l} ≃
      {l // l ∈ (LL (n + 1)).filter (Q fun _ => 0)} :=
    Equiv.subtypeEquivRight (fun l => by simp [mem_LL, isSol_iff])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons]
  rfl

lemma f_zero (c : Fin 4 → Fin 3) (r : R) : f c 0 r = if okT c r then 1 else 0 := by
  unfold f; simp only [LL]; rw [Finset.filter_singleton]
  by_cases h : okT c r
  · rw [if_pos ((Q_single c r).mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h ((Q_single c r).mp h')), if_neg h]; rfl

lemma f_succ (c : Fin 4 → Fin 3) (n : ℕ) (r : R) :
    f c (n + 1) r = ∑ s : R, if okT c r ∧ adj r s then f ![dl (c 0) (r 0), dl (c 1) (r 1), dl (c 2) (r 2), dl (c 3) (r 3)] n s else 0 := by
  unfold f
  rw [card_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hv : (fun j => dl (c j) (r j)) = ![dl (c 0) (r 0), dl (c 1) (r 1), dl (c 2) (r 2), dl (c 3) (r 3)] := by ext j; fin_cases j <;> rfl
  simp only [Q_cons, ← hv]
  split_ifs with h
  · congr 1; ext m; simp [h]
  · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro m _ hm; exact h hm.1

lemma f_dead (c : Fin 4 → Fin 3) (n : ℕ) (r : R) (h : ¬ okT c r) : f c n r = 0 := by
  cases n with
  | zero => rw [f_zero, if_neg h]
  | succ n => rw [f_succ]; simp [h]

set_option maxRecDepth 100000 in
def cs : Fin 109 → Fin 4 → Fin 3 := ![![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![1, 2, 0, 0], ![2, 2, 0, 0], ![1, 2, 2, 0], ![2, 2, 2, 0], ![1, 2, 2, 2], ![2, 2, 2, 2], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 2, 0, 0], ![0, 1, 2, 0], ![1, 1, 2, 0], ![1, 2, 2, 0], ![0, 1, 2, 2], ![1, 1, 2, 2], ![1, 2, 2, 2], ![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![0, 0, 1, 0], ![2, 0, 1, 0], ![0, 0, 1, 2], ![2, 0, 1, 2], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 1, 2], ![0, 1, 1, 2], ![1, 1, 1, 2], ![0, 1, 2, 2], ![1, 1, 2, 2], ![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![1, 2, 0, 0], ![2, 2, 0, 0], ![0, 0, 0, 1], ![2, 0, 0, 1], ![2, 2, 0, 1], ![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![0, 0, 1, 0], ![2, 0, 1, 0], ![0, 0, 0, 1], ![2, 0, 0, 1], ![0, 0, 1, 1], ![2, 0, 1, 1], ![0, 0, 1, 2], ![2, 0, 1, 2], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1], ![0, 0, 1, 2], ![0, 1, 1, 2], ![1, 1, 1, 2], ![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![1, 2, 0, 0], ![2, 2, 0, 0], ![1, 2, 2, 0], ![2, 2, 2, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![1, 2, 0, 0], ![2, 2, 0, 0], ![0, 0, 0, 1], ![2, 0, 0, 1], ![2, 2, 0, 1], ![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0], ![0, 0, 1, 0], ![2, 0, 1, 0], ![0, 0, 0, 1], ![2, 0, 0, 1], ![0, 0, 1, 1], ![2, 0, 1, 1], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]]

set_option maxRecDepth 100000 in
def rs : Fin 109 → R := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]

/-- `fs x k = k x`, written so that the kernel passes a literal to `k`. -/
def fs {α : Type} (x : Fin 3) (k : Fin 3 → α) : α := if x = 0 then k 0 else if x = 1 then k 1 else k 2

lemma fs_eq {α : Type} (x : Fin 3) (k : Fin 3 → α) : fs x k = k x := by fin_cases x <;> rfl

def rl : List R := [![0,0,0,0], ![0,0,0,1], ![0,0,1,0], ![0,0,1,1], ![0,1,0,0], ![0,1,0,1],
  ![0,1,1,0], ![0,1,1,1], ![1,0,0,0], ![1,0,0,1], ![1,0,1,0], ![1,0,1,1], ![1,1,0,0], ![1,1,0,1],
  ![1,1,1,0], ![1,1,1,1]]

lemma rl_sum {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = (rl.map g).sum := by
  rw [sumk]; simp [Fin.sum_univ_two, rl, add_assoc]

noncomputable def Fc (n : ℕ) : (Fin 4 → Fin 3) → R → ℕ :=
  Nat.rec (motive := fun _ => (Fin 4 → Fin 3) → R → ℕ) (fun c r => if okT c r then 1 else 0)
    (fun _ F c r => (rl.map fun s => if okT c r ∧ adj r s then fs (dl (c 0) (r 0)) fun a =>
      fs (dl (c 1) (r 1)) fun b => fs (dl (c 2) (r 2)) fun d => fs (dl (c 3) (r 3)) fun e =>
      F ![a, b, d, e] s else 0).sum) n

lemma Fc_succ (n : ℕ) (c : Fin 4 → Fin 3) (r : R) : Fc (n + 1) c r = (rl.map fun s =>
    if okT c r ∧ adj r s then fs (dl (c 0) (r 0)) fun a => fs (dl (c 1) (r 1)) fun b =>
      fs (dl (c 2) (r 2)) fun d => fs (dl (c 3) (r 3)) fun e => Fc n ![a, b, d, e] s else 0).sum :=
  rfl

lemma FF (n : ℕ) : ∀ c r, f c n r = Fc n c r := by
  induction n with
  | zero => intro c r; rw [f_zero]; rfl
  | succ n ih =>
    intro c r
    rw [f_succ, rl_sum, Fc_succ]
    exact congrArg List.sum (List.map_congr_left fun s _ => by simp only [ih, fs_eq])

lemma hr (s : R) : s ∈ rl := by
  rw [show s = ![s 0, s 1, s 2, s 3] by ext j; fin_cases j <;> rfl]
  generalize s 0 = a, s 1 = b, s 2 = c, s 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- The ninth difference of the counts. -/
noncomputable def Dd (m : ℕ) (c : Fin 4 → Fin 3) (r : R) : ℤ :=
  (f c (m + 9) r : ℤ) - 9 * f c (m + 8) r + 36 * f c (m + 7) r - 84 * f c (m + 6) r +
    126 * f c (m + 5) r - 126 * f c (m + 4) r + 84 * f c (m + 3) r - 36 * f c (m + 2) r +
    9 * f c (m + 1) r - f c m r

lemma D_succ (m : ℕ) (c : Fin 4 → Fin 3) (r : R) : Dd (m + 1) c r = ∑ s : R,
    if okT c r ∧ adj r s then Dd m ![dl (c 0) (r 0), dl (c 1) (r 1), dl (c 2) (r 2), dl (c 3) (r 3)] s
    else 0 := by
  unfold Dd
  rw [show m + 1 + 9 = m + 9 + 1 by omega, show m + 1 + 8 = m + 8 + 1 by omega,
    show m + 1 + 7 = m + 7 + 1 by omega, show m + 1 + 6 = m + 6 + 1 by omega,
    show m + 1 + 5 = m + 5 + 1 by omega, show m + 1 + 4 = m + 4 + 1 by omega,
    show m + 1 + 3 = m + 3 + 1 by omega, show m + 1 + 2 = m + 2 + 1 by omega]
  rw [f_succ c (m + 9), f_succ c (m + 8), f_succ c (m + 7), f_succ c (m + 6), f_succ c (m + 5),
    f_succ c (m + 4), f_succ c (m + 3), f_succ c (m + 2), f_succ c (m + 1), f_succ c m]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

set_option maxHeartbeats 0 in
lemma D_reach (m : ℕ) : ∀ k : Fin 109, Dd (m + 3) (cs k) (rs k) = 0 := by
  induction m with
  | zero =>
    intro k
    have h : ∀ k : Fin 109, Fc 12 (cs k) (rs k) + 36 * Fc 10 (cs k) (rs k) +
        126 * Fc 8 (cs k) (rs k) + 84 * Fc 6 (cs k) (rs k) + 9 * Fc 4 (cs k) (rs k) =
        9 * Fc 11 (cs k) (rs k) + 84 * Fc 9 (cs k) (rs k) + 126 * Fc 7 (cs k) (rs k) +
        36 * Fc 5 (cs k) (rs k) + Fc 3 (cs k) (rs k) := by decide +kernel
    have := h k
    unfold Dd; simp only [FF, Nat.zero_add, Nat.reduceAdd]; omega
  | succ m ih =>
    intro k
    have cl : ∀ k : Fin 109, ∀ s ∈ rl, okT (cs k) (rs k) ∧ adj (rs k) s →
        okT ![dl (cs k 0) (rs k 0), dl (cs k 1) (rs k 1), dl (cs k 2) (rs k 2),
          dl (cs k 3) (rs k 3)] s → ∃ j : Fin 109,
        cs j = ![dl (cs k 0) (rs k 0), dl (cs k 1) (rs k 1), dl (cs k 2) (rs k 2),
          dl (cs k 3) (rs k 3)] ∧ rs j = s := by decide +kernel
    rw [show m + 1 + 3 = m + 3 + 1 by omega, D_succ]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with h
    · by_cases h' : okT ![dl (cs k 0) (rs k 0), dl (cs k 1) (rs k 1), dl (cs k 2) (rs k 2),
          dl (cs k 3) (rs k 3)] s
      · obtain ⟨j, h1, h2⟩ := cl k s (hr s) h h'
        rw [← h1, ← h2]; exact ih j
      · have h0 : ∀ n, f ![dl (cs k 0) (rs k 0), dl (cs k 1) (rs k 1), dl (cs k 2) (rs k 2),
            dl (cs k 3) (rs k 3)] n s = 0 := fun n => f_dead _ n s h'
        simp [Dd, h0]
    · rfl

set_option maxHeartbeats 0 in
lemma Dz (m : ℕ) (r : R) : Dd (m + 3) (fun _ => 0) r = 0 := by
  by_cases h : okT (fun _ => 0) r
  · have k0 : ∀ r ∈ rl, okT (fun _ => 0) r → ∃ k : Fin 109, cs k = (fun _ => 0) ∧ rs k = r := by
      decide +kernel
    obtain ⟨k, h1, h2⟩ := k0 r (hr r) h
    rw [← h1, ← h2]; exact D_reach m k
  · have h0 : ∀ n, f (fun _ => 0) n r = 0 := fun n => f_dead _ n r h
    simp [Dd, h0]

lemma hA (k : ℕ) : ∑ r : R, (f (fun _ => 0) k r : ℤ) = a (k + 1) := by rw [a_succ, Nat.cast_sum]

lemma ha (k : ℕ) : a (k + 1) = (rl.map fun r => Fc k (fun _ => 0) r).sum := by
  rw [a_succ, rl_sum]; exact congrArg List.sum (List.map_congr_left fun r _ => FF k _ r)

set_option maxHeartbeats 0 in
lemma vals : a 1 = 11 ∧ a 2 = 56 ∧ a 3 = 180 ∧ a 4 = 461 ∧ a 5 = 1040 ∧ a 6 = 2164 ∧ a 7 = 4246 ∧
    a 8 = 7950 ∧ a 9 = 14308 ∧ a 10 = 24877 ∧ a 11 = 41945 ∧ a 12 = 68796 := by
  refine ⟨(ha 0).trans ?_, (ha 1).trans ?_, (ha 2).trans ?_, (ha 3).trans ?_, (ha 4).trans ?_,
    (ha 5).trans ?_, (ha 6).trans ?_, (ha 7).trans ?_, (ha 8).trans ?_, (ha 9).trans ?_,
    (ha 10).trans ?_, (ha 11).trans ?_⟩ <;> decide +kernel

lemma arec : ∀ n > 10, (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨-, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := vals
  rcases (show n = 11 ∨ n = 12 ∨ 13 ≤ n by omega) with rfl | rfl | h
  · norm_num [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  · norm_num [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have h := Finset.sum_eq_zero (s := Finset.univ) fun r _ => Dz m r
    simp only [Dd, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hA,
      Nat.add_assoc, Nat.reduceAdd] at h
    simp only [show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega,
      show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega,
      show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega,
      show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega,
      show m + 13 - 9 = m + 4 by omega]
    linarith

set_option maxHeartbeats 4000000 in
open PowerSeries in
theorem full :
    (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 9 =
      11 - 43 * X + 72 * X ^ 2 - 67 * X ^ 3 + 53 * X ^ 4 - 50 * X ^ 5 + 34 * X ^ 6 - 6 * X ^ 7 - 5 * X ^ 8 + 2 * X ^ 9) ∧
    (∀ n > 10, (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)) := by
  refine ⟨?_, fun n hn => ?_⟩
  · have hX : (PowerSeries.mk fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 9 =
        C (1 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 0) + C (-9 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 1) + C (36 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 2) + C (-84 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 3) + C (126 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 4) + C (-126 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 5) + C (84 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 6) + C (-36 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 7) + C (9 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 8) + C (-1 : ℚ) * (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * X ^ 9) := by
      simp only [map_neg, map_ofNat, map_one, neg_mul, one_mul]; ring
    rw [hX, show (11 - 43 * X + 72 * X ^ 2 - 67 * X ^ 3 + 53 * X ^ 4 - 50 * X ^ 5 + 34 * X ^ 6 - 6 * X ^ 7 - 5 * X ^ 8 + 2 * X ^ 9 : PowerSeries ℚ) =
        C (11 : ℚ) * X ^ 0 + C (-43 : ℚ) * X ^ 1 + C (72 : ℚ) * X ^ 2 + C (-67 : ℚ) * X ^ 3 + C (53 : ℚ) * X ^ 4 + C (-50 : ℚ) * X ^ 5 + C (34 : ℚ) * X ^ 6 + C (-6 : ℚ) * X ^ 7 + C (-5 : ℚ) * X ^ 8 + C (2 : ℚ) * X ^ 9 by
      simp only [map_neg, map_ofNat, pow_zero, mul_one]; ring]
    ext c
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -, -⟩ := vals
    rcases Nat.lt_or_ge c 10 with h | h
    · interval_cases c <;> simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 10 := ⟨c - 10, by omega⟩
      simp only [show m + 10 - 0 = m + 10 by omega, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show 0 ≤ m + 10 by omega, show 1 ≤ m + 10 by omega, show 2 ≤ m + 10 by omega, show 3 ≤ m + 10 by omega, show 4 ≤ m + 10 by omega, show 5 ≤ m + 10 by omega, show 6 ≤ m + 10 by omega, show 7 ≤ m + 10 by omega, show 8 ≤ m + 10 by omega, show 9 ≤ m + 10 by omega, if_true]
      simp only [coeff_C, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte, add_zero]
      have h1 := arec (m + 10 + 1) (by omega)
      simp only [show m + 10 + 1 - 1 = m + 9 + 1 by omega, show m + 10 + 1 - 2 = m + 8 + 1 by omega,
        show m + 10 + 1 - 3 = m + 7 + 1 by omega, show m + 10 + 1 - 4 = m + 6 + 1 by omega,
        show m + 10 + 1 - 5 = m + 5 + 1 by omega, show m + 10 + 1 - 6 = m + 4 + 1 by omega,
        show m + 10 + 1 - 7 = m + 3 + 1 by omega, show m + 10 + 1 - 8 = m + 2 + 1 by omega,
        show m + 10 + 1 - 9 = m + 1 + 1 by omega] at h1
      have h2 := congrArg (Int.cast : ℤ → ℚ) h1
      push_cast at h2
      linarith
  · exact arec n hn

end OMA.P_oeis_a223773

theorem OMA.solution : type_of% @OMA.S_oeis_a223773.main := OMA.P_oeis_a223773.full

