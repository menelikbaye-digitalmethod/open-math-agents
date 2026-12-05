import OMAStatements.S_oeis_a270668
import Mathlib

/-!
# OEIS A270668: the generating function of the width-5 column

`T (2 * k) 2` counts domino tilings of the `5 x (4k+1)` board with its central cell removed.
A tiling is re-encoded as a stack of slices of direction codes; valid stacks obey a transfer
recursion over 32 crossing states. The transfer vectors at even levels stay in the span of four
tabulated vectors, so the count is a quadratic form in four integers evolving linearly, which
gives the order-9 recurrence and, with nine initial values, the generating function.
-/

namespace OMA.P_oeis_a270668

abbrev B5 := Fin 5 → Bool
abbrev Row := Fin 5 → Fin 5

lemma eta5 {α} (s : Fin 5 → α) : s = ![s 0, s 1, s 2, s 3, s 4] := by
  funext j; fin_cases j <;> rfl

def up (r : Row) : B5 := fun j => decide (r j = 0)
def dn (r : Row) : B5 := fun j => decide (r j = 1)

abbrev RowOK (h : Bool) (r : Row) : Prop :=
  ∀ j : Fin 5, (r j = 4 ↔ (h = true ∧ j = 2)) ∧
    (r j = 2 → ∃ j' : Fin 5, j'.val = j.val + 1 ∧ r j' = 3) ∧
    (r j = 3 → ∃ j' : Fin 5, j'.val + 1 = j.val ∧ r j' = 2)

def cell (h : Bool) (s t : B5) (j : Fin 5) (o : Bool) : Fin 5 × Bool :=
  if s j then (1, o) else if t j then (0, o) else if (h && j == 2) then (4, o)
  else if o then (3, false) else (2, true)

def rowOf (h : Bool) (s t : B5) : Row :=
  let c0 := cell h s t 0 false
  let c1 := cell h s t 1 c0.2
  let c2 := cell h s t 2 c1.2
  let c3 := cell h s t 3 c2.2
  ![c0.1, c1.1, c2.1, c3.1, (cell h s t 4 c3.2).1]

abbrev Fits (h : Bool) (s t : B5) (r : Row) : Prop := RowOK h r ∧ dn r = s ∧ up r = t

def Mok (h : Bool) (s t : B5) : Bool := decide (Fits h s t (rowOf h s t))

set_option maxRecDepth 100000 in
lemma rowA : ∀ (h : Bool) (a b c d e : Fin 5), RowOK h ![a, b, c, d, e] →
    rowOf h (dn ![a, b, c, d, e]) (up ![a, b, c, d, e]) = ![a, b, c, d, e] := by
  decide +kernel

lemma mok_symm (s t : B5) : Mok false s t = Mok false t s := by
  have h : ∀ a b c d e a' b' c' d' e' : Bool,
      Mok false ![a, b, c, d, e] ![a', b', c', d', e'] =
        Mok false ![a', b', c', d', e'] ![a, b, c, d, e] := by decide +kernel
  rw [eta5 s, eta5 t]; exact h _ _ _ _ _ _ _ _ _ _

open Classical in
lemma row_card (h : Bool) (s t : B5) :
    (Finset.univ.filter (Fits h s t)).card = if Mok h s t then 1 else 0 := by
  have key : ∀ r, Fits h s t r → r = rowOf h s t := by
    rintro r ⟨hr, rfl, rfl⟩; rw [eta5 r] at hr ⊢; exact (rowA h _ _ _ _ _ hr).symm
  by_cases hm : Mok h s t = true
  · rw [if_pos hm, Finset.card_eq_one]
    exact ⟨_, Finset.ext fun r => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨key r, fun e => e ▸ of_decide_eq_true hm⟩⟩
  · rw [if_neg hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun r _ hr => hm (decide_eq_true (key r hr ▸ hr))

def sB (g : Bool → ℤ) : ℤ := g true + g false

def s5 (g : B5 → ℤ) : ℤ :=
  sB fun a => sB fun b => sB fun c => sB fun d => sB fun e => g ![a, b, c, d, e]

lemma sum_B5 (g : B5 → ℤ) : ∑ s : B5, g s = s5 g := by
  unfold s5 sB
  simp only [← (Fin.consEquiv fun _ => Bool).sum_comp, Nat.reduceAdd, Fintype.sum_prod_type,
    Fintype.univ_bool, Finset.univ_unique, Finset.sum_singleton, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_insert]
  rfl

def step (V : B5 → ℤ) (s : B5) : ℤ := ∑ t : B5, if Mok false s t then V t else 0
def stepE (V : B5 → ℤ) (s : B5) : ℤ := s5 fun t => if Mok false s t then V t else 0
lemma step_eq : step = stepE := funext fun _ => funext fun _ => sum_B5 _

def tb (l : List ℤ) (s : B5) : ℤ :=
  l.getD ((s 0).toNat + 2 * (s 1).toNat + 4 * (s 2).toNat + 8 * (s 3).toNat + 16 * (s 4).toNat) 0

def U : Fin 4 → B5 → ℤ := ![fun s => if s = fun _ => false then 1 else 0,
  tb [8, 0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 1],
  tb [95, 0, 0, 41, 0, 0, 25, 0, 0, 16, 0, 0, 25, 0, 0, 15, 0, 0, 16, 0, 0, 0, 0, 0, 41, 0, 0, 15, 0, 0, 15],
  tb [1183, 0, 0, 520, 0, 0, 312, 0, 0, 208, 0, 0, 312, 0, 0, 192, 0, 0, 208, 0, 0, 0, 0, 0, 520, 0, 0, 192, 0, 0, 192]]

def nx (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![-x 3, x 0 + 15 * x 3, x 1 - 32 * x 3, x 2 + 15 * x 3]

lemma st (i : Fin 4) (s : B5) : step (step (U i)) s = ∑ j, nx (Pi.single i 1) j * U j s := by
  have h : ∀ (i : Fin 4) (a b c d e : Bool), stepE (stepE (U i)) ![a, b, c, d, e] =
      nx (Pi.single i 1) 0 * U 0 ![a, b, c, d, e] + nx (Pi.single i 1) 1 * U 1 ![a, b, c, d, e] +
      nx (Pi.single i 1) 2 * U 2 ![a, b, c, d, e] + nx (Pi.single i 1) 3 * U 3 ![a, b, c, d, e] := by
    decide +kernel
  rw [step_eq, eta5 s, Fin.sum_univ_four]; exact h i _ _ _ _ _

lemma step_lin (a : Fin 4 → ℤ) (f : Fin 4 → B5 → ℤ) :
    step (fun s => ∑ i, a i * f i s) = fun s => ∑ i, a i * step (f i) s := by
  funext s; simp only [step, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp only [mul_zero, Finset.sum_const_zero]

def co (x : Fin 4 → ℤ) : ℕ → Fin 4 → ℤ
  | 0 => x
  | k + 1 => nx (co x k)

lemma V_even (k : ℕ) : step^[2 * k] (U 0) = fun s => ∑ i, co (Pi.single 0 1) k i * U i s := by
  induction k with
  | zero =>
    funext s
    simp only [mul_zero, Function.iterate_zero, id_eq, co, Fin.sum_univ_four, Pi.single_eq_same,
      one_mul, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne, zero_mul, add_zero, Fin.reduceEq]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, step_lin, step_lin]
    funext s; simp only [st, co]
    simp only [nx, Pi.single_apply, mul_ite, mul_one, mul_zero, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.zero_eq_one_iff]
    ring

def Bf (f g : B5 → ℤ) : ℤ := ∑ s : B5, ∑ t : B5, if Mok true s t then f s * g t else 0
def BfE (f g : B5 → ℤ) : ℤ := s5 fun s => s5 fun t => if Mok true s t then f s * g t else 0

lemma Bf_eq : Bf = BfE := funext fun _ => funext fun _ =>
  (sum_B5 _).trans (congrArg s5 (funext fun _ => sum_B5 _))

def G : Fin 4 → Fin 4 → ℤ := ![![1, 15, 192, 2415], ![15, 196, 2479, 31137],
  ![192, 2479, 31329, 393472], ![2415, 31137, 393472, 4941729]]

lemma gram : ∀ i j : Fin 4, BfE (U i) (U j) = G i j := by decide +kernel

def Q (x : Fin 4 → ℤ) : ℤ := ∑ i, ∑ j, x i * x j * G i j

def cz (k : ℕ) : ℤ := Bf (step^[2 * k] (U 0)) (step^[2 * k] (U 0))

lemma cz_eq (k : ℕ) : cz k = Q (co (Pi.single 0 1) k) := by
  simp only [cz, V_even, Bf, Q, ← gram, ← Bf_eq, Fin.sum_univ_four, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by split_ifs <;> ring

def L (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  -f k + 192 * f (k + 1) - 5760 * f (k + 2) + 49283 * f (k + 3) - 147264 * f (k + 4) +
    147264 * f (k + 5) - 49283 * f (k + 6) + 5760 * f (k + 7) - 192 * f (k + 8) + f (k + 9)

lemma Q_rec (x : Fin 4 → ℤ) : L (fun m => Q (co x m)) 0 = 0 := by
  simp only [L, Q, co, G, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, nx]
  ring

lemma cz_rec (k : ℕ) : L cz k = 0 := by
  simp only [L, cz_eq]; exact Q_rec (co (Pi.single 0 1) k)

lemma cz_init : cz 0 = 1 ∧ cz 1 = 196 ∧ cz 2 = 31329 ∧ cz 3 = 4941729 ∧ cz 4 = 777852100 ∧
    cz 5 = 122398521025 ∧ cz 6 = 19259046351169 ∧ cz 7 = 3030333168565444 ∧
    cz 8 = 476810204277773601 := by
  simp only [cz_eq]; decide +kernel

open Classical

/-- Validity of a stack of `n` slices entered with crossing set `s`. -/
def Gi (n : ℕ) (hole : ℕ → Bool) (s : B5) (d : Fin n → Row) : Prop :=
  (∀ i : Fin n, RowOK (hole i) (d i)) ∧
  (∀ (i : ℕ) (hi : i + 1 < n), dn (d ⟨i + 1, hi⟩) = up (d ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
  (∀ h : 0 < n, dn (d ⟨0, h⟩) = s ∧ up (d ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩) = fun _ => false) ∧
  (n = 0 → s = fun _ => false)

lemma Gi_cons (n : ℕ) (hole : ℕ → Bool) (s : B5) (r : Row) (d : Fin n → Row) :
    Gi (n + 1) hole s (Fin.cons r d) ↔
      Fits (hole 0) s (up r) r ∧ Gi n (fun i => hole (i + 1)) (up r) d := by
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    obtain ⟨h3a, h3b⟩ := h3 (Nat.succ_pos n)
    refine ⟨⟨h1 0, h3a, rfl⟩, fun i => h1 i.succ, fun i hi => h2 (i + 1) (Nat.succ_lt_succ hi), ?_, ?_⟩
    · intro hn
      cases n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ m => exact ⟨h2 0 (Nat.succ_lt_succ hn), h3b⟩
    · rintro rfl; exact h3b
  · rintro ⟨⟨hr, hs, -⟩, g1, g2, g3, g4⟩
    refine ⟨?_, ?_, fun _ => ⟨hs, ?_⟩, fun hn => absurd hn (Nat.succ_ne_zero n)⟩
    · intro ⟨i, hi⟩
      cases i with
      | zero => exact hr
      | succ i => exact g1 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    · intro i hi
      cases i with
      | zero => exact (g3 (Nat.lt_of_succ_lt_succ hi)).1
      | succ i => exact g2 i (Nat.lt_of_succ_lt_succ hi)
    · cases n with
      | zero => exact g4 rfl
      | succ m => exact (g3 (Nat.succ_pos m)).2

noncomputable def cnt (n : ℕ) (hole : ℕ → Bool) (s : B5) : ℕ :=
  (Finset.univ.filter (Gi n hole s)).card

lemma cnt_zero (hole : ℕ → Bool) (s : B5) : (cnt 0 hole s : ℤ) = U 0 s := by
  have h0 : ∀ d : Fin 0 → Row, Gi 0 hole s d ↔ s = fun _ => false := fun _ =>
    ⟨fun h => h.2.2.2 rfl, fun h => ⟨fun i => i.elim0, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ => h⟩⟩
  simp only [cnt, Finset.card_filter, h0, Finset.univ_unique, Finset.sum_singleton]
  by_cases hs : s = fun _ => false <;>
    simp only [hs, ↓reduceIte, Nat.cast_one, U, Fin.isValue, Matrix.cons_val_zero,
      CharP.cast_eq_zero]

lemma row_sum (h : Bool) (s : B5) (F : B5 → ℤ) :
    (∑ t : B5, if Mok h s t then F t else 0) =
      ∑ r : Row, if Fits h s (up r) r then F (up r) else 0 := by
  have e : ∀ r : Row, (if Fits h s (up r) r then F (up r) else 0) =
      ∑ t : B5, if Fits h s t r then F t else 0 := fun r => by
    rw [Finset.sum_eq_single (up r) (fun t _ ht => if_neg fun hf => ht hf.2.2.symm)
      fun h => absurd (Finset.mem_univ _) h]
  simp only [e]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by
    rw [← Finset.sum_filter, Finset.sum_const, row_card]; split_ifs <;>
      simp only [Int.nsmul_eq_mul, Nat.cast_one, one_mul, zero_nsmul]

lemma cnt_succ (n : ℕ) (hole : ℕ → Bool) (s : B5) :
    (cnt (n + 1) hole s : ℤ) =
      ∑ t : B5, if Mok (hole 0) s t then (cnt n (fun i => hole (i + 1)) t : ℤ) else 0 := by
  rw [row_sum]; unfold cnt
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Gi_cons, Finset.card_filter]
  split_ifs with h <;> [simp only [eq_true h, true_and, Finset.sum_boole, Nat.cast_id];
    simp only [eq_false h, false_and, ↓reduceIte, Finset.sum_const_zero]]

/-! ### From partner maps to stacks of slices -/

variable {N : ℕ}

/-- `R k x y`: the step with direction code `k` leads from `x` to `y`. -/
def R (k : Fin 5) (x y : Fin N × Fin 5) : Prop :=
  y.1.val + ![0, 1, 0, 0, 0] k = x.1.val + ![1, 0, 0, 0, 0] k ∧
    y.2.val + ![0, 0, 0, 1, 0] k = x.2.val + ![0, 0, 1, 0, 0] k

def opp : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]

lemma R_symm (k : Fin 5) (x y : Fin N × Fin 5) : R k x y → R (opp k) y x := by
  fin_cases k <;> simp only [R, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
    add_zero, opp, Matrix.cons_val_one, and_imp, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> omega

lemma R_fun {k : Fin 5} {x y y' : Fin N × Fin 5} (h : R k x y) (h' : R k x y') : y = y' :=
  Prod.ext (Fin.ext (by have := h.1; have := h'.1; omega)) (Fin.ext (by have := h.2; have := h'.2; omega))

lemma R_inj {k k' : Fin 5} {x y : Fin N × Fin 5} : R k x y → R k' x y → k = k' := by
  fin_cases k <;> fin_cases k' <;> simp only [R, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
    add_zero, implies_true, Fin.mk_one, Matrix.cons_val_one, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    imp_false, not_and, and_imp, Fin.reduceFinMk, Matrix.cons_val, Fin.reduceEq, Fin.one_eq_zero_iff] <;> omega

def AdjG (p q : Fin N × Fin 5) : Prop :=
  (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
    (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1))

lemma AdjG_iff (x y : Fin N × Fin 5) : AdjG x y ↔ ∃ k : Fin 5, k ≠ 4 ∧ R k x y := by
  simp only [AdjG, R, Fin.ext_iff, Fin.exists_fin_succ]
  simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.cons_val_zero, add_zero, true_and, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Fin.succ_one_eq_two, Matrix.cons_val, Fin.reduceSucc, not_true_eq_false,
    false_and, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff, or_self, or_false]
  omega

def Vf (c : Fin N) (f : Fin N × Fin 5 → Fin N × Fin 5) : Prop :=
  f (c, 2) = (c, 2) ∧ ∀ x, x ≠ (c, 2) → AdjG x (f x) ∧ f (f x) = x

def Valid (c : Fin N) (d : Fin N → Row) : Prop :=
  ∀ x : Fin N × Fin 5, (d x.1 x.2 = 4 ↔ x = (c, 2)) ∧
    ∃ y, R (d x.1 x.2) x y ∧ d y.1 y.2 = opp (d x.1 x.2)

noncomputable def enc (f : Fin N × Fin 5 → Fin N × Fin 5) : Fin N → Row :=
  fun i j => if h : ∃ k, R k (i, j) (f (i, j)) then h.choose else 4

noncomputable def dec (d : Fin N → Row) (x : Fin N × Fin 5) : Fin N × Fin 5 :=
  if h : ∃ y, R (d x.1 x.2) x y then h.choose else x

lemma enc_eq {f : Fin N × Fin 5 → Fin N × Fin 5} {x : Fin N × Fin 5} {k : Fin 5}
    (h : R k x (f x)) : enc f x.1 x.2 = k :=
  have e : ∃ k, R k x (f x) := ⟨k, h⟩
  (dif_pos e).trans (R_inj e.choose_spec h)

lemma dec_eq {d : Fin N → Row} {x y : Fin N × Fin 5} (h : R (d x.1 x.2) x y) : dec d x = y :=
  have e : ∃ y, R (d x.1 x.2) x y := ⟨y, h⟩
  (dif_pos e).trans (R_fun e.choose_spec h)

lemma encR {c : Fin N} {f : Fin N × Fin 5 → Fin N × Fin 5} (hf : Vf c f) (x : Fin N × Fin 5) :
    f (f x) = x ∧ ∃ k, R k x (f x) ∧ (k = 4 ↔ x = (c, 2)) := by
  by_cases hx : x = (c, 2)
  · subst hx; rw [hf.1, hf.1]; exact ⟨rfl, 4, ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩
  · obtain ⟨k, hk, hR⟩ := (AdjG_iff x (f x)).1 (hf.2 x hx).1
    exact ⟨(hf.2 x hx).2, k, hR, iff_of_false hk hx⟩

lemma card_Vf (c : Fin N) :
    (Finset.univ.filter (Vf c)).card = (Finset.univ.filter (Valid c)).card := by
  refine Finset.card_nbij' enc dec ?_ ?_ ?_ ?_ <;> intro a ha <;>
    have ha := (Finset.mem_filter.1 ha).2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_⟩
    obtain ⟨hff, k, hR, h4⟩ := encR ha x
    rw [enc_eq hR]
    exact ⟨h4, a x, hR, enc_eq (by rw [hff]; exact R_symm k x _ hR)⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
      dec_eq (by rw [((ha (c, 2)).1).2 rfl]; exact ⟨rfl, rfl⟩), fun x hx => ?_⟩
    obtain ⟨h4, y, hR, ho⟩ := ha x
    rw [dec_eq hR]
    exact ⟨(AdjG_iff x y).2 ⟨_, fun h => hx (h4.1 h), hR⟩,
      dec_eq (by rw [ho]; exact R_symm _ x y hR)⟩
  · funext x
    obtain ⟨-, k, hR, -⟩ := encR ha x
    exact dec_eq (by rw [enc_eq hR]; exact hR)
  · funext i j
    obtain ⟨-, y, hR, -⟩ := ha (i, j)
    exact enc_eq (x := (i, j)) (by rw [dec_eq hR]; exact hR)

lemma fin5 : ∀ c : Fin 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by decide

lemma Valid_iff_Gi (c : Fin N) (d : Fin N → Row) :
    Valid c d ↔ Gi N (fun i => decide (i = c.val)) (fun _ => false) d := by
  constructor
  · intro hd
    have key : ∀ (x : Fin N × Fin 5) (k : Fin 5), d x.1 x.2 = k →
        ∃ y, R k x y ∧ d y.1 y.2 = opp k := fun x k h => h ▸ (hd x).2
    refine ⟨fun i j => ⟨?_, fun h => ?_, fun h => ?_⟩,
      fun i hi => funext fun j => decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩,
      fun h => ⟨funext fun j => decide_eq_false fun h1 => ?_,
        funext fun j => decide_eq_false fun h0 => ?_⟩, fun _ => rfl⟩
    · rw [(hd (i, j)).1]
      simp only [Fin.isValue, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        decide_eq_true_eq]
    · obtain ⟨y, hR, ho⟩ := key (i, j) 2 h
      exact ⟨y.2, hR.2, (Fin.ext hR.1 : y.1 = i) ▸ ho⟩
    · obtain ⟨y, hR, ho⟩ := key (i, j) 3 h
      exact ⟨y.2, hR.2, (Fin.ext hR.1 : y.1 = i) ▸ ho⟩
    · obtain ⟨y, hR, ho⟩ := key (⟨i + 1, hi⟩, j) 1 h
      obtain rfl : y = (⟨i, Nat.lt_of_succ_lt hi⟩, j) :=
        Prod.ext (Fin.ext (Nat.add_right_cancel hR.1)) (Fin.ext hR.2)
      exact ho
    · obtain ⟨y, hR, ho⟩ := key (⟨i, Nat.lt_of_succ_lt hi⟩, j) 0 h
      obtain rfl : y = (⟨i + 1, hi⟩, j) := Prod.ext (Fin.ext hR.1) (Fin.ext hR.2)
      exact ho
    · obtain ⟨y, hR, -⟩ := key (⟨0, h⟩, j) 1 h1
      exact Nat.succ_ne_zero _ hR.1
    · obtain ⟨y, hR, -⟩ := key (⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩, j) 0 h0
      have h' : y.1.val = N - 1 + 1 := hR.1
      have := y.1.isLt
      omega
  · rintro ⟨g1, g2, g3, -⟩ ⟨⟨i, hi⟩, j⟩
    refine ⟨by
      rw [(g1 ⟨i, hi⟩ j).1]
      simp only [decide_eq_true_eq, Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Prod.ext_iff], ?_⟩
    rcases fin5 (d ⟨i, hi⟩ j) with h | h | h | h | h <;> rw [h]
    · by_cases hlt : i + 1 < N
      · exact ⟨(⟨i + 1, hlt⟩, j), ⟨rfl, rfl⟩,
          of_decide_eq_true ((congrFun (g2 i hlt) j).trans (decide_eq_true h))⟩
      · obtain rfl : i = N - 1 := by omega
        exact absurd h (of_decide_eq_false (congrFun (g3 (Nat.zero_lt_of_lt hi)).2 j))
    · cases i with
      | zero => exact absurd h (of_decide_eq_false (congrFun (g3 hi).1 j))
      | succ i =>
        exact ⟨(⟨i, Nat.lt_of_succ_lt hi⟩, j), ⟨rfl, rfl⟩,
          of_decide_eq_true ((congrFun (g2 i hi) j).symm.trans (decide_eq_true h))⟩
    · obtain ⟨j', e, h3⟩ := (g1 ⟨i, hi⟩ j).2.1 h
      exact ⟨(⟨i, hi⟩, j'), ⟨rfl, e⟩, h3⟩
    · obtain ⟨j', e, h2⟩ := (g1 ⟨i, hi⟩ j).2.2 h
      exact ⟨(⟨i, hi⟩, j'), ⟨rfl, e⟩, h2⟩
    · exact ⟨_, ⟨rfl, rfl⟩, h⟩

open OMA.S_oeis_a270668 in
lemma T_eq (k : ℕ) :
    T (2 * k) 2 = cnt (2 * (2 * k) + 1) (fun i => decide (i = 2 * k)) fun _ => false := by
  rw [cnt, ← Finset.filter_congr fun d _ =>
    Valid_iff_Gi (⟨2 * k, by omega⟩ : Fin (2 * (2 * k) + 1)) d, ← card_Vf]
  unfold T
  exact congrArg Finset.card (Finset.ext fun f => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl)

lemma cnt_nohole (n : ℕ) : ∀ s : B5, (cnt n (fun _ => false) s : ℤ) = step^[n] (U 0) s := by
  induction n with
  | zero => exact cnt_zero _
  | succ n ih =>
    intro s; rw [cnt_succ, Function.iterate_succ_apply']
    exact Finset.sum_congr rfl fun t _ => by rw [ih t]

lemma fwd : ∀ (m n : ℕ) (hole : ℕ → Bool) (A : B5 → ℤ), (∀ i, i < m → hole i = false) →
    ∑ s : B5, A s * (cnt (m + n) hole s : ℤ) =
      ∑ s : B5, (step^[m] A) s * (cnt n (fun i => hole (i + m)) s : ℤ)
  | 0, _, _, _, _ => by simp only [zero_add, Function.iterate_zero, id_eq, add_zero]
  | m + 1, n, hole, A, h => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    have e2 : (∑ s : B5, A s * (cnt (m + n + 1) hole s : ℤ)) =
        ∑ t : B5, step A t * (cnt (m + n) (fun i => hole (i + 1)) t : ℤ) := by
      simp only [cnt_succ, h 0 (Nat.succ_pos m), Finset.mul_sum, step, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
        rw [mok_symm]; split_ifs <;> ring
    rw [e2, fwd m n (fun i => hole (i + 1)) (step A) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)),
      Function.iterate_succ_apply]
    rfl

lemma cnt_main (k : ℕ) :
    (cnt (2 * (2 * k) + 1) (fun i => decide (i = 2 * k)) (fun _ => false) : ℤ) = cz k := by
  have e := fwd (2 * k) (2 * k + 1) (fun i => decide (i = 2 * k)) (U 0)
    fun i hi => decide_eq_false (by omega)
  simp only [U, Fin.isValue, Matrix.cons_val_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Nat.add_eq_right] at e
  rw [show 2 * (2 * k) + 1 = 2 * k + (2 * k + 1) by omega, e]
  unfold cz Bf
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cnt_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by
    simp only [decide_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, cnt_nohole,
      U, Fin.isValue, Matrix.cons_val_zero, mul_ite, mul_zero]

open OMA.S_oeis_a270668 PowerSeries in
theorem full : type_of% @main := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8⟩ := cz_init
  rw [show (fun k => (T (2 * k) 2 : ℚ)) = fun k => ((cz k : ℤ) : ℚ) from funext fun k => by
      rw [← cnt_main, T_eq]; push_cast; rfl,
    show ((X - 1) * (X ^ 2 - 7 * X + 1) * (X ^ 2 - 23 * X + 1) *
      (X ^ 4 - 161 * X ^ 3 + 576 * X ^ 2 - 161 * X + 1) : ℚ⟦X⟧) =
      -1 + C 192 * X - C 5760 * X ^ 2 + C 49283 * X ^ 3 - C 147264 * X ^ 4 + C 147264 * X ^ 5
        - C 49283 * X ^ 6 + C 5760 * X ^ 7 - C 192 * X ^ 8 + X ^ 9 by
        simp only [map_ofNat]; ring]
  simp only [← map_ofNat (C (R := ℚ))]
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [mul_add, mul_sub, mul_neg, mul_one, ← mul_assoc, mul_comm _ (C _),
      coeff_zero_eq_constantCoeff, map_add, map_sub, map_neg, constantCoeff_mk, Int.cast_one, map_mul,
      constantCoeff_C, constantCoeff_X, mul_zero, add_zero, OfNat.ofNat_ne_zero,
      sub_zero, i0, zero_add, coeff_mk,
      Int.cast_ofNat, coeff_succ_mul_X, coeff_C_mul, coeff_mul_X_pow', Nat.not_ofNat_le_one,
      ↓reduceIte, coeff_one, one_ne_zero, neg_zero, coeff_C, zero_sub, coeff_X_pow,
      OfNat.one_ne_ofNat, i1, Nat.reduceAdd, Std.le_refl, tsub_self, Nat.reduceLeDiff, sub_self, Nat.reduceEqDiff, i2, Nat.reduceSub, i3, i4, i5, i6, i7, i8, le_add_iff_nonneg_left,
      zero_le, Nat.reduceSubDiff, Nat.add_eq_zero_iff, and_false, and_self]
  iterate 8 norm_num
  have h := congrArg (Int.cast : ℤ → ℚ) (cz_rec m)
  simp only [L] at h; push_cast at h; linarith

end OMA.P_oeis_a270668

theorem OMA.solution : type_of% @OMA.S_oeis_a270668.main := OMA.P_oeis_a270668.full
