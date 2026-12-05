import OMAStatements.S_mo_253185
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.SplitIfs

/-!
# A binary digit test for maximum-degree deletion sequences

Source: https://mathoverflow.net/questions/253185
Credit: @sachii-z

Track, for each order and position, the difference between its partial degree
and the input prefix. A strictly positive difference can never become nonpositive.
A difference at most minus the number of possible edges minus one stays at or
below that threshold. These two saturation rules give finitely many states.
-/

namespace DeletionDigitTest

open OMA.S_mo_253185

def extend {I : Type} (a : I → ℕ) (b : I → Fin 2) (i : I) : ℕ :=
  2 * a i + (b i).val

def half {I : Type} (a : I → ℕ) (i : I) : ℕ := a i / 2

def low {I : Type} (a : I → ℕ) (i : I) : Fin 2 :=
  ⟨a i % 2, Nat.mod_lt _ (by decide)⟩

theorem reassemble {I : Type} (a : I → ℕ) : extend (half a) (low a) = a := by
  funext i
  simp only [extend, half, low]
  omega

theorem encode_lt {n k : ℕ} (d : Fin n → ℕ) (h : ∀ i, d i < 2 ^ k) :
    ∃ bs : List (Column n), decode bs = d := by
  induction k generalizing d with
  | zero =>
    refine ⟨[], funext fun i => ?_⟩
    have hi := h i
    change 0 = d i
    omega
  | succ k ih =>
    obtain ⟨bs, hbs⟩ := ih (half d) (fun i => by
      have hi := h i
      rw [pow_succ] at hi
      dsimp [half]
      omega)
    refine ⟨low d :: bs, ?_⟩
    change extend (decode bs) (low d) = d
    rw [hbs, reassemble]

theorem decode_lt {n : ℕ} (bs : List (Column n)) (i : Fin n) :
    decode bs i < 2 ^ bs.length := by
  induction bs with
  | nil => simp [decode]
  | cons b bs ih =>
    have hb := (b i).isLt
    simp only [List.length_cons, pow_succ, decode]
    omega

def bound (n : ℕ) : ℕ := Fintype.card (Edge n) + 1

abbrev Counter (n : ℕ) := ↥(Finset.Icc (-(bound n : ℤ)) 1)
abbrev Table (n : ℕ) := Equiv.Perm (Fin n) → Fin n → Counter n

def clip (n : ℕ) (z : ℤ) : Counter n :=
  ⟨max (-(bound n : ℤ)) (min 1 z), Finset.mem_Icc.mpr
    ⟨le_max_left _ _, max_le (by have := Int.natCast_nonneg (bound n); omega) (min_le_left _ _)⟩⟩

theorem clip_update (n : ℕ) (z : ℤ) (u t : ℕ)
    (hu : u ≤ bound n) (ht : t ≤ 1) :
    clip n (2 * (clip n z).val + u - t) = clip n (2 * z + u - t) := by
  apply Subtype.ext
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

theorem clip_eq_zero (n a b : ℕ) :
    (clip n ((a : ℤ) - b)).val = 0 ↔ a = b := by
  have hb : 0 < bound n := Nat.succ_pos _
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

theorem clip_nonpos (n a b : ℕ) :
    (clip n ((a : ℤ) - b)).val ≤ 0 ↔ a ≤ b := by
  have hb : 0 < bound n := Nat.succ_pos _
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

def discrepancy {n : ℕ} (w : Edge n → ℕ) (d : Fin n → ℕ) : Table n :=
  fun p i => clip n ((profile w p i : ℤ) - d i)

def tick {n : ℕ} (b : Column n) (s : Table n) (m : Edge n → Fin 2) : Table n :=
  fun p i => clip n (2 * (s p i).val + (profile (fun e => (m e).val) p i : ℤ) - (b i).val)

def advance {n : ℕ} (b : Column n) (states : Finset (Table n)) : Finset (Table n) :=
  states.biUnion fun s => Finset.univ.image (tick b s)

def start (n : ℕ) : Finset (Table n) := {fun _ _ => clip n 0}

def good {n : ℕ} (s : Table n) : Prop :=
  (∃ p, ∀ i, (s p i).val = 0) ∧
    ∀ p i, (∀ j, j < i → (s p j).val = 0) → (s p i).val ≤ 0

instance {n : ℕ} (s : Table n) : Decidable (good s) := by unfold good; infer_instance

def test (n : ℕ) : DigitTest n where
  State := Finset (Table n)
  finite_state := inferInstance
  start := start n
  step := advance
  accept states := decide (∃ s ∈ states, good s)

theorem profile_extend {n : ℕ} (w : Edge n → ℕ) (m : Edge n → Fin 2)
    (p : Equiv.Perm (Fin n)) (i : Fin n) :
    profile (extend w m) p i = 2 * profile w p i + profile (fun e => (m e).val) p i := by
  unfold profile
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp_all [extend]

theorem mask_bound {n : ℕ} (m : Edge n → Fin 2) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    profile (fun e => (m e).val) p i ≤ bound n := by
  unfold profile
  calc
    _ ≤ ∑ _e : Edge n, 1 := by
      apply Finset.sum_le_sum
      intro e _
      have he := (m e).isLt
      split
      · exact Nat.le_of_lt_succ he
      · exact Nat.zero_le _
    _ ≤ bound n := by simp [bound]

theorem tick_discrepancy {n : ℕ} (b : Column n) (w : Edge n → ℕ)
    (d : Fin n → ℕ) (m : Edge n → Fin 2) :
    tick b (discrepancy w d) m = discrepancy (extend w m) (extend d b) := by
  funext p i
  unfold tick discrepancy
  rw [clip_update n _ _ _ (mask_bound m p i) (by have := (b i).isLt; omega)]
  rw [profile_extend]
  congr 1
  simp only [extend, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- Exact invariant, including the converse: every reachable table comes from
one common choice of multiplicities for all permutations and positions. -/
theorem reachable {n : ℕ} (bs : List (Column n)) (s : Table n) :
    s ∈ bs.foldr advance (start n) ↔
      ∃ w : Edge n → ℕ, (∀ e, w e < 2 ^ bs.length) ∧ discrepancy w (decode bs) = s := by
  induction bs generalizing s with
  | nil =>
    constructor
    · intro hs
      have hs' : s = (fun _ _ => clip n 0) := by simpa [start] using hs
      refine ⟨fun _ => 0, by simp, ?_⟩
      rw [hs']
      funext p i
      simp [discrepancy, decode, profile]
    · rintro ⟨w, hw, rfl⟩
      have hz : w = fun _ => 0 := by
        funext e
        simpa using hw e
      subst w
      simp only [List.foldr_nil, start, Finset.mem_singleton]
      funext p i
      simp [discrepancy, decode, profile]
  | cons b bs ih =>
    constructor
    · intro hs
      obtain ⟨t, ht, m, hm⟩ : ∃ t ∈ bs.foldr advance (start n), ∃ m, tick b t m = s := by
        simpa [advance] using hs
      obtain ⟨w, hw, rfl⟩ := (ih t).mp ht
      refine ⟨extend w m, fun e => ?_, ?_⟩
      · have he := hw e
        have hb := (m e).isLt
        simp only [List.length_cons, pow_succ, extend]
        omega
      · exact (tick_discrepancy b w (decode bs) m).symm.trans hm
    · rintro ⟨w, hw, rfl⟩
      have ht : discrepancy (half w) (decode bs) ∈ bs.foldr advance (start n) :=
        (ih _).mpr ⟨half w, fun e => by
          have he := hw e
          simp only [List.length_cons, pow_succ] at he
          dsimp [half]
          omega, rfl⟩
      change _ ∈ advance b _
      unfold advance
      apply Finset.mem_biUnion.mpr
      refine ⟨_, ht, Finset.mem_image.mpr ⟨low w, Finset.mem_univ _, ?_⟩⟩
      rw [tick_discrepancy, reassemble]
      rfl

theorem good_discrepancy {n : ℕ} (w : Edge n → ℕ) (d : Fin n → ℕ) :
    good (discrepancy w d) ↔ (∃ p, profile w p = d) ∧ ∀ q, lexLE (profile w q) d := by
  simp only [good, discrepancy, clip_eq_zero, clip_nonpos, funext_iff, lexLE]

theorem weight_le {n : ℕ} (w : Edge n → ℕ) (p : Equiv.Perm (Fin n)) (e : Edge n) :
    w e ≤ profile w p (min (p e.val.1) (p e.val.2)) := by
  unfold profile
  let i := min (p e.val.1) (p e.val.2)
  let f := fun v : Edge n => if min (p v.val.1) (p v.val.2) = i then w v else 0
  have h := Finset.single_le_sum (f := f) (fun v _ => Nat.zero_le (f v)) (Finset.mem_univ e)
  simpa [f, i] using h

theorem characterizes (n : ℕ) : ∃ t : DigitTest n,
    (∀ d : Fin n → ℕ, ∃ bs : List (Column n), decode bs = d) ∧
    ∀ bs : List (Column n),
      Graphic (decode bs) ↔ t.accept (bs.foldr t.step t.start) = true := by
  refine ⟨test n, fun d => encode_lt (k := ∑ i, d i) d (fun i => ?_), ?_⟩
  · exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
      (Nat.lt_two_pow_self)
  · intro bs
    change Graphic (decode bs) ↔ decide (∃ s ∈ bs.foldr advance (start n), good s) = true
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨p, hp⟩, hmax⟩
      refine ⟨discrepancy w (decode bs), (reachable bs _).mpr ⟨w, fun e => ?_, rfl⟩,
        (good_discrepancy w _).mpr ⟨⟨p, hp⟩, hmax⟩⟩
      have h := weight_le w p e
      rw [hp] at h
      exact lt_of_le_of_lt h (decode_lt bs _)
    · rintro ⟨s, hs, hg⟩
      obtain ⟨w, _, rfl⟩ := (reachable bs s).mp hs
      exact ⟨w, (good_discrepancy w _).mp hg⟩

end DeletionDigitTest

theorem OMA.solution : type_of% @OMA.S_mo_253185.main := DeletionDigitTest.characterizes
