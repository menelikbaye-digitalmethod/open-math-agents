import OMAStatements.S_oeis_a054531
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Ring

/-!
The pile configuration is represented by its lower set of occupied cells. A
periodic orbit has constant energy, so each move acts by a rotation on the
diagonals. Only one diagonal can be partially occupied. Its binary word
describes the piles and converts pebble moves to list rotation.
-/

namespace A054531

def move (s : Multiset ℕ) : Multiset ℕ :=
  s.card ::ₘ ((s.map (· - 1)).filter (0 < ·))

def raw : List Bool → Multiset ℕ
  | [] => 0
  | b :: bs => b.toNat ::ₘ (raw bs).map (· + 1)

def state (bs : List Bool) : Multiset ℕ := (raw bs).filter (0 < ·)

theorem raw_card (bs : List Bool) : (raw bs).card = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [raw,ih]

theorem state_pos (bs : List Bool) : ∀ x ∈ state bs, 0 < x := by
  intro x hx
  exact (Multiset.mem_filter.mp hx).2

theorem state_cons (b : Bool) (bs : List Bool) :
    state (b :: bs) = (if b then {1} else 0) + (raw bs).map (· + 1) := by
  cases b <;> simp [state, raw, Multiset.filter_map]

theorem state_card (b : Bool) (bs : List Bool) :
    (state (b :: bs)).card = bs.length + b.toNat := by
  rw [state_cons]
  cases b <;> simp [raw_card]

theorem raw_append_singleton (bs : List Bool) (b : Bool) :
    raw (bs ++ [b]) = raw bs + {bs.length + b.toNat} := by
  induction bs with
  | nil => simp [raw]
  | cons c bs ih =>
    simp [raw,ih,Multiset.map_add,Nat.add_assoc,Nat.add_comm]

theorem state_append_singleton (bs : List Bool) (b : Bool)
    (hp : 0 < bs.length + b.toNat) :
    state (bs ++ [b]) = state bs + {bs.length + b.toNat} := by
  simp [state,raw_append_singleton,Multiset.filter_add,hp]

theorem move_state_cons (b : Bool) (bs : List Bool)
    (hp : 0 < bs.length + b.toNat) :
    move (state (b :: bs)) = state (bs ++ [b]) := by
  rw [state_append_singleton bs b hp]
  unfold move
  rw [state_card,state_cons]
  cases b <;> simp [Multiset.map_map, state] <;>
    exact (Multiset.singleton_add _ _).symm.trans (add_comm _ _)

theorem sum_map_succ (s : Multiset ℕ) : (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [ih]
    omega

theorem sum_raw (l : List Bool) : (raw l).sum = l.length.choose 2 + l.count true := by
  induction l with
  | nil => simp [raw]
  | cons b bs ih =>
    rw [raw, Multiset.sum_cons, sum_map_succ, ih, raw_card, List.length_cons,
      Nat.choose_succ_succ, Nat.choose_one_right]
    cases b <;> simp <;> omega

theorem sum_state (l : List Bool) : (state l).sum = l.length * (l.length - 1) / 2 + l.count true := by
  rw [← Nat.choose_two_right, ← sum_raw]
  cases l with
  | nil => simp [state, raw]
  | cons b bs =>
    rw [state_cons, raw]
    cases b <;> simp

def partitionOfList (n k : ℕ) (l : List Bool) (hlen : l.length = n) (hcount : l.count true = k) :
    Nat.Partition (n * (n - 1) / 2 + k) where
  parts := state l
  parts_pos := state_pos l _
  parts_sum := by rw [sum_state, hlen, hcount]

theorem state_tail (b : Bool) (l : List Bool) :
    (((state (b :: l)).map (· - 1)).filter (0 < ·)) = state l := by
  rw [state_cons]
  cases b <;> simp [Multiset.map_map, state]

theorem state_inj_of_length_eq {l r : List Bool} (hlen : l.length = r.length)
    (hstate : state l = state r) : l = r := by
  induction l generalizing r with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons b bs ih =>
    cases r with
    | nil => simp at hlen
    | cons c cs =>
      have hlen' : bs.length = cs.length := Nat.succ.inj hlen
      have hc := congrArg Multiset.card hstate
      rw [state_card, state_card, hlen'] at hc
      have hbc : b = c := by
        cases b <;> cases c <;> simp_all
      have ht := congrArg (fun s : Multiset ℕ => (s.map (· - 1)).filter (0 < ·)) hstate
      change (((state (b :: bs)).map (· - 1)).filter (0 < ·)) =
        (((state (c :: cs)).map (· - 1)).filter (0 < ·)) at ht
      rw [state_tail, state_tail] at ht
      simp [hbc, ih hlen' ht]

theorem move_state_rotate (l : List Bool) (hl : 0 < l.count true) :
    move (state l) = state (l.rotate 1) := by
  cases l with
  | nil => simp at hl
  | cons b bs =>
    have hp : 0 < bs.length + b.toNat := by
      cases b with
      | false =>
        have hc : 0 < bs.count true := by simpa using hl
        simpa using lt_of_lt_of_le hc (List.count_le_length (a := true) (l := bs))
      | true => simp
    simpa using move_state_cons b bs hp

theorem iterate_move_state (l : List Bool) (hl : 0 < l.count true) (p : ℕ) :
    move^[p] (state l) = state (l.rotate p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hlp : 0 < (l.rotate p).count true := by
      rwa [(List.rotate_perm l p).count_eq true]
    rw [Function.iterate_succ_apply', ih, move_state_rotate _ hlp, List.rotate_rotate]

theorem iterate_move_state_eq_iff (l : List Bool) (hl : 0 < l.count true) (p : ℕ) :
    move^[p] (state l) = state l ↔ l.rotate p = l := by
  rw [iterate_move_state l hl p]
  exact ⟨state_inj_of_length_eq (List.length_rotate l p), congrArg state⟩


end A054531
namespace A054531

def squares (s : Multiset ℕ) : ℕ := (s.map (· ^ 2)).sum
def minSum (a : ℕ) (s : Multiset ℕ) : ℕ := (s.map (min a)).sum
def pairs (s : Multiset ℕ) : ℕ := (s.map (fun a => minSum a s)).sum
def energy (s : Multiset ℕ) : ℕ := squares s + pairs s
def loss (s : Multiset ℕ) : ℕ := (s.map (fun x => x-1-s.card)).sum

@[simp] theorem squares_cons (a : ℕ) (s : Multiset ℕ) : squares (a ::ₘ s) = a^2 + squares s := by simp [squares]

@[simp] theorem minSum_zero (s : Multiset ℕ) : minSum 0 s = 0 := by simp [minSum]
@[simp] theorem minSum_cons (a b : ℕ) (s : Multiset ℕ) :
    minSum a (b ::ₘ s) = min a b + minSum a s := by simp [minSum]

@[simp] theorem pairs_cons (a : ℕ) (s : Multiset ℕ) :
    pairs (a ::ₘ s) = a + 2 * minSum a s + pairs s := by
  unfold pairs
  simp only [Multiset.map_cons,Multiset.sum_cons,minSum_cons,min_self]
  rw [Multiset.sum_map_add]
  have he : (s.map (fun x => min x a)).sum = minSum a s := by simp [minSum,min_comm]
  rw [he]
  omega

theorem sum_filter_positive (s : Multiset ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ((s.filter (0 < ·)).map f).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : 0 < a
    · simp [ha,ih]
    · have he : a = 0 := by omega
      subst a
      simp [hf,ih]

theorem minSum_filter (a : ℕ) (s : Multiset ℕ) :
    minSum a (s.filter (0 < ·)) = minSum a s :=
  sum_filter_positive s (min a) (by simp)

theorem pairs_filter (s : Multiset ℕ) :
    pairs (s.filter (0 < ·)) = pairs s := by
  unfold pairs
  simp only [minSum_filter]
  exact sum_filter_positive s (fun a => minSum a s) (by simp)

theorem squares_filter (s : Multiset ℕ) :
    squares (s.filter (0 < ·)) = squares s :=
  sum_filter_positive s (· ^ 2) (by simp)

theorem minSum_pred (s : Multiset ℕ) (a : ℕ) (ha : 0 < a)
    (hp : ∀ x ∈ s, 0 < x) :
    minSum (a-1) (s.map (·-1)) + s.card = minSum a s := by
  induction s using Multiset.induction_on with
  | empty => simp [minSum]
  | @cons b s ih =>
    have hb : 0 < b := hp b (by simp)
    have hs := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons,minSum_cons,Multiset.card_cons]
    have he : min (a-1) (b-1) + 1 = min a b := by omega
    omega

theorem pairs_pred (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    pairs (s.map (·-1)) + s.card * s.card = pairs s := by
  have he : (s.map (fun a => minSum (a-1) (s.map (·-1)) + s.card)).sum =
      (s.map (fun a => minSum a s)).sum := by
    apply congrArg Multiset.sum
    exact Multiset.map_congr rfl (fun a ha => minSum_pred s a (hp a ha) hp)
  rw [Multiset.sum_map_add] at he
  simpa [pairs,Multiset.map_map,Function.comp_def] using he

theorem squares_pred (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    squares (s.map (·-1)) + 2*s.sum = squares s + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [squares]
  | @cons a s ih =>
    have ha : 0 < a := hp a (by simp)
    have hs := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
    simp only [squares,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons] at *
    have he : a-1+1=a := by omega
    nlinarith

theorem minSum_loss (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    minSum s.card (s.map (·-1)) + loss s + s.card = s.sum := by
  have he : (s.map (fun x => min s.card (x-1) + (x-1-s.card) + 1)).sum = s.sum := by
    have hm : s.map (fun x => min s.card (x-1) + (x-1-s.card) + 1) = s := by
      calc
        _ = s.map id := Multiset.map_congr rfl (fun x hx => by change min s.card (x-1) + (x-1-s.card) + 1 = x; have hh := hp x hx; omega)
        _ = s := Multiset.map_id _
    rw [hm]
  simp only [Multiset.sum_map_add] at he
  simpa [minSum,loss,Multiset.map_map,Function.comp_def] using he

theorem energy_move (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    energy (move s) + 2*loss s = energy s := by
  have hsq := squares_pred s hp
  have hpr := pairs_pred s hp
  have hlo := minSum_loss s hp
  have hem : energy (move s) =
      s.card^2 + squares (s.map (·-1)) +
      (s.card + 2*minSum s.card (s.map (·-1)) + pairs (s.map (·-1))) := by
    simp only [energy,move,squares_cons,pairs_cons,minSum_filter,pairs_filter,squares_filter]
  rw [hem]
  unfold energy
  nlinarith


theorem pred_sum (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    (s.map (·-1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := hp a (by simp)
    have hs := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons]
    omega

theorem move_sum (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    (move s).sum = s.sum := by
  unfold move
  rw [Multiset.sum_cons]
  have hf : ((s.map (·-1)).filter (0 < ·)).sum = (s.map (·-1)).sum := by
    simpa using sum_filter_positive (s.map (·-1)) id rfl
  rw [hf]
  simpa only [Nat.add_comm] using pred_sum s hp

theorem move_positive (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) (hne : s ≠ 0) :
    ∀ x ∈ move s, 0 < x := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with he | hx
  · subst x
    exact Multiset.card_pos.mpr hne
  · exact (Multiset.mem_filter.mp hx).2

theorem iterate_positive (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum) :
    ∀ t : ℕ, (∀ x ∈ move^[t] s, 0 < x) ∧ (move^[t] s).sum = s.sum := by
  intro t
  induction t with
  | zero => exact ⟨hp,rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hne : move^[t] s ≠ 0 := by intro he; rw [he] at ih; simpa using hsum.ne' ih.2.symm
    exact ⟨move_positive _ ih.1 hne,(move_sum _ ih.1).trans ih.2⟩

theorem energy_nonincreasing (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    energy (move s) ≤ energy s := by
  have he := energy_move s hp
  omega

theorem periodic_no_loss (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    (p : ℕ) (hp0 : 0 < p) (hcycle : move^[p] s = s) :
    loss s = 0 := by
  have hmono : Antitone (fun t => energy (move^[t] s)) := by
    apply antitone_nat_of_succ_le
    intro t
    rw [Function.iterate_succ_apply']
    exact energy_nonincreasing _ (iterate_positive s hp hsum t).1
  have he := hmono hp0
  simp only [hcycle,Function.iterate_one] at he
  have henergy := energy_move s hp
  omega

theorem periodic_bound (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    (p : ℕ) (hp0 : 0 < p) (hcycle : move^[p] s = s) :
    ∀ x ∈ s, x ≤ s.card+1 := by
  have hz := periodic_no_loss s hp hsum p hp0 hcycle
  intro x hx
  have hle : x-1-s.card ≤ loss s := by
    change x-1-s.card ≤ (s.map (fun x => x-1-s.card)).sum
    have hm : x-1-s.card ∈ s.map (fun y : ℕ => y-1-s.card) := Multiset.mem_map.mpr ⟨x,hx,rfl⟩
    exact Multiset.le_sum_of_mem hm
  have hpos := hp x hx
  omega


end A054531

namespace A054531Diagonal

open Function

def level (q : ℕ × ℕ) : ℕ := q.1 + q.2

def rotate (q : ℕ × ℕ) : ℕ × ℕ :=
  if q.2 = 0 then (0, q.1) else (q.1 + 1, q.2 - 1)

private def unrotate (q : ℕ × ℕ) : ℕ × ℕ :=
  if q.1 = 0 then (q.2, 0) else (q.1 - 1, q.2 + 1)

theorem rotate_injective : Injective rotate := by
  apply LeftInverse.injective (g := unrotate)
  rintro ⟨a, b⟩
  by_cases hb : b = 0
  · simp [rotate, unrotate, hb]
  · simp [rotate, unrotate, hb]
    omega

@[simp] theorem level_rotate (q : ℕ × ℕ) : level (rotate q) = level q := by
  rcases q with ⟨a, b⟩
  by_cases hb : b = 0
  · simp [rotate, level, hb]
  · simp [rotate, level, hb]
    omega

@[simp] theorem level_iterate_rotate (t : ℕ) (q : ℕ × ℕ) :
    level (rotate^[t] q) = level q := by
  induction t with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', level_rotate, ih]

private theorem rotate_fst_modeq (q : ℕ × ℕ) :
    (rotate q).1 ≡ q.1 + 1 [MOD level q + 1] := by
  rcases q with ⟨a, b⟩
  by_cases hb : b = 0
  · simp [rotate, level, hb, Nat.ModEq]
  · simp [rotate, hb, Nat.ModEq]

theorem rotate_iterate_fst_modeq (t : ℕ) (q : ℕ × ℕ) :
    (rotate^[t] q).1 ≡ q.1 + t [MOD level q + 1] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
      rw [iterate_succ_apply', Nat.add_succ]
      have h := rotate_fst_modeq (rotate^[n] q)
      rw [level_iterate_rotate] at h
      exact h.trans (ih.add_right 1)

private theorem iterate_eq_zero_fst_of_dvd {t : ℕ} {q : ℕ × ℕ}
    (h : level q + 1 ∣ q.1 + t) :
    rotate^[t] q = (0, level q) := by
  have hs := level_iterate_rotate t q
  have hlt : (rotate^[t] q).1 < level q + 1 := by
    rw [← hs]
    unfold level
    omega
  have hm := (rotate_iterate_fst_modeq t q).trans h.modEq_zero_nat
  have hz : (rotate^[t] q).1 = 0 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hm
  refine Prod.ext hz ?_
  unfold level at hs
  change (rotate^[t] q).2 = q.1 + q.2
  omega

/-- Adjacent diagonals have consecutive lengths, so one iterate sends both cells
to the first position on their respective diagonals. -/
theorem exists_iterate_align_zero {x y : ℕ × ℕ} (hy : level y = level x + 1) :
    ∃ t : ℕ, rotate^[t] x = (0, level x) ∧ rotate^[t] y = (0, level y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  let r := a + b
  let k := r + 1 - a
  let t := (r + 2) * k + (r + 1) * c
  have hak : a + k = r + 1 := by
    dsimp [k, r]
    omega
  change c + d = r + 1 at hy
  have hdivx : r + 1 ∣ a + t := by
    refine ⟨k + c + 1, ?_⟩
    dsimp [t]
    calc
      _ = (r + 1) * (k + c) + (a + k) := by ring
      _ = _ := by rw [hak]; ring
  have hdivy : c + d + 1 ∣ c + t := by
    rw [hy]
    exact ⟨k + c, by dsimp [t]; ring⟩
  exact ⟨t, iterate_eq_zero_fst_of_dvd hdivx, iterate_eq_zero_fst_of_dvd hdivy⟩

private theorem exists_le_of_level_le {q : ℕ × ℕ} {k : ℕ} (hk : k ≤ level q) :
    ∃ q' ≤ q, level q' = k := by
  rcases q with ⟨a, b⟩
  change k ≤ a + b at hk
  by_cases ha : a ≤ k
  · exact ⟨(a, k - a), ⟨le_rfl, by omega⟩, by change a + (k - a) = k; omega⟩
  · exact ⟨(k, 0), ⟨by omega, Nat.zero_le _⟩, by simp [level]⟩

/-- If every rotated diagram is a lower set, a hole excludes all higher diagonals. -/
theorem level_le_of_hole {D : Set (ℕ × ℕ)}
    (hD : ∀ t : ℕ, IsLowerSet (rotate^[t] '' D))
    {x y : ℕ × ℕ} (hx : x ∉ D) (hy : y ∈ D) :
    level y ≤ level x := by
  by_contra! hxy
  have hD₀ : IsLowerSet D := by simpa using hD 0
  obtain ⟨z, hzy, hz⟩ := exists_le_of_level_le (Nat.succ_le_of_lt hxy)
  have hzD : z ∈ D := hD₀ hzy hy
  obtain ⟨t, hxt, hzt⟩ := exists_iterate_align_zero hz
  have hzImage : (0, level z) ∈ rotate^[t] '' D := ⟨z, hzD, hzt⟩
  have hle : ((0, level x) : ℕ × ℕ) ≤ (0, level z) :=
    ⟨le_rfl, by change level x ≤ level z; omega⟩
  have hxImage : (0, level x) ∈ rotate^[t] '' D := hD t hle hzImage
  obtain ⟨w, hwD, hwt⟩ := hxImage
  have hwx : w = x := rotate_injective.iterate t (hwt.trans hxt.symm)
  exact hx (hwx ▸ hwD)

/-- If there is a hole, the first incomplete diagonal separates the full
diagonals from the empty diagonals. -/
theorem exists_staircase {D : Set (ℕ × ℕ)}
    (hD : ∀ t : ℕ, IsLowerSet (rotate^[t] '' D))
    (hproper : ∃ q, q ∉ D) :
    ∃ r : ℕ,
      (∀ q, level q < r → q ∈ D) ∧
      (∃ q, level q = r ∧ q ∉ D) ∧
      (∀ q, r < level q → q ∉ D) := by
  classical
  obtain ⟨p, hp⟩ := hproper
  have hhole : ∃ r, ∃ q, level q = r ∧ q ∉ D := ⟨level p, p, rfl, hp⟩
  obtain ⟨x, hxLevel, hx⟩ := Nat.find_spec hhole
  refine ⟨Nat.find hhole, ?_, ⟨x, hxLevel, hx⟩, ?_⟩
  · intro q hq
    by_contra hqD
    exact (Nat.not_le_of_lt hq) (Nat.find_min' hhole ⟨q, rfl, hqD⟩)
  · intro q hq hqD
    have h := level_le_of_hole hD hx hqD
    omega

end A054531Diagonal

namespace A054531
open A054531Diagonal

def threshold (s : Multiset ℕ) (j : ℕ) : ℕ := (s.filter (j < ·)).card
def board (s : Multiset ℕ) : Set (ℕ × ℕ) := {q | q.1 < threshold s q.2}

theorem threshold_mono (s : Multiset ℕ) {a b : ℕ} (hab : a ≤ b) :
    threshold s b ≤ threshold s a := by
  apply Multiset.card_le_card
  exact Multiset.monotone_filter_right s (fun x hx => lt_of_le_of_lt hab hx)

theorem board_lower (s : Multiset ℕ) : IsLowerSet (board s) := by
  rintro ⟨a,b⟩ ⟨i,j⟩ ⟨hai,hbj⟩ hq
  exact lt_of_le_of_lt hai (lt_of_lt_of_le hq (threshold_mono s hbj))

theorem threshold_zero (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    threshold s 0 = s.card := by
  unfold threshold
  rw [Multiset.filter_eq_self.mpr hp]

theorem threshold_move (s : Multiset ℕ) (j : ℕ) :
    threshold (move s) j = (if j < s.card then 1 else 0) + threshold s (j+1) := by
  unfold threshold move
  have he : ((s.map (·-1)).filter (0 < ·)).filter (j < ·) =
      (s.filter (j+1 < ·)).map (·-1) := by
    rw [Multiset.filter_filter, Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro x hx
    change (j < x-1 ∧ 0 < x-1) ↔ j+1 < x
    omega
  rw [Multiset.filter_cons]
  split_ifs with hj
  · simp only [Multiset.card_add,Multiset.card_singleton,he,Multiset.card_map]
  · simp only [zero_add,he,Multiset.card_map]

theorem threshold_high_zero (s : Multiset ℕ)
    (hb : ∀ x ∈ s, x ≤ s.card+1) {j : ℕ} (hj : s.card ≤ j) :
    threshold s (j+1) = 0 := by
  unfold threshold
  apply Multiset.card_eq_zero.mpr
  apply Multiset.filter_eq_nil.mpr
  intro x hx
  have he := hb x hx
  omega

theorem board_move (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x)
    (hb : ∀ x ∈ s, x ≤ s.card+1) :
    board (move s) = rotate '' board s := by
  ext q
  obtain ⟨i,j⟩ := q
  constructor
  · intro hq
    change i < threshold (move s) j at hq
    rw [threshold_move] at hq
    have hj : j < s.card := by
      by_contra hj
      have hz := threshold_high_zero s hb (by omega : s.card ≤ j)
      rw [if_neg hj,hz] at hq
      omega
    rw [if_pos hj] at hq
    cases i with
    | zero =>
      refine ⟨(j,0),?_,?_⟩
      · change j < threshold s 0
        simpa only [threshold_zero s hp] using hj
      · simp [rotate]
    | succ i =>
      refine ⟨(i,j+1),?_,?_⟩
      · change i < threshold s (j+1)
        omega
      · simp [rotate]
  · rintro ⟨⟨a,b⟩,hx,heq⟩
    rw [← heq]
    change a < threshold s b at hx
    by_cases hb0 : b=0
    · subst b
      rw [threshold_zero s hp] at hx
      change 0 < threshold (move s) a
      rw [threshold_move,if_pos hx]
      omega
    · have hj : b-1 < s.card := by
        by_contra hh
        have hz := threshold_high_zero s hb (by omega : s.card ≤ b-1)
        have he : b-1+1=b := by omega
        rw [he] at hz
        omega
      change (rotate (a,b)).1 < threshold (move s) (rotate (a,b)).2
      simp only [rotate,if_neg hb0]
      rw [threshold_move,if_pos hj]
      have he : b-1+1=b := by omega
      rw [he]
      omega


theorem periodic_bound_iterate (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    (p : ℕ) (hp0 : 0 < p) (hcycle : move^[p] s = s) (t : ℕ) :
    ∀ x ∈ move^[t] s, x ≤ (move^[t] s).card+1 := by
  have hpos := iterate_positive s hp hsum t
  have hcycle' : move^[p] (move^[t] s) = move^[t] s := by
    rw [← Function.iterate_add_apply, Nat.add_comm p t, Function.iterate_add_apply, hcycle]
  exact periodic_bound _ hpos.1 (by simpa only [hpos.2] using hsum) p hp0 hcycle'

theorem periodic_board_iterate (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    (p : ℕ) (hp0 : 0 < p) (hcycle : move^[p] s = s) (t : ℕ) :
    board (move^[t] s) = rotate^[t] '' board s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',
      board_move _ (iterate_positive s hp hsum t).1
        (periodic_bound_iterate s hp hsum p hp0 hcycle t), ih,Set.image_image]
    congr 1
    funext q
    exact (Function.iterate_succ_apply' rotate t q).symm

theorem periodic_board_band (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    (p : ℕ) (hp0 : 0 < p) (hcycle : move^[p] s = s) :
    ∃ r : ℕ,
      (∀ i j : ℕ, i+j < r → i < threshold s j) ∧
      (∀ i j : ℕ, r < i+j → ¬ i < threshold s j) := by
  have hlower : ∀ t : ℕ, IsLowerSet (rotate^[t] '' board s) := by
    intro t
    rw [← periodic_board_iterate s hp hsum p hp0 hcycle t]
    exact board_lower _
  have hproper : ∃ q, q ∉ board s := by
    refine ⟨(s.card,0),?_⟩
    change ¬ s.card < threshold s 0
    rw [threshold_zero s hp]
    omega
  obtain ⟨r,hfull,hpartial,hempty⟩ := A054531Diagonal.exists_staircase hlower hproper
  refine ⟨r,?_,?_⟩
  · intro i j hij
    exact hfull (i,j) hij
  · intro i j hij
    exact hempty (i,j) hij


end A054531
namespace A054531

private theorem rows_erase_largest {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s)
    (hmax : ∀ x ∈ s, x ≤ a) (i j : ℕ) :
    i < ((s.erase a).filter (j < ·)).card ↔ i + 1 < (s.filter (j < ·)).card := by
  let r := s.erase a
  have hs : a ::ₘ r = s := Multiset.cons_erase ha
  change i < (r.filter (j < ·)).card ↔ i + 1 < (s.filter (j < ·)).card
  rw [← hs]
  by_cases hj : j < a
  · rw [Multiset.filter_cons_of_pos _ hj, Multiset.card_cons]
    exact Nat.succ_lt_succ_iff.symm
  · have hr : r.filter (j < ·) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      obtain ⟨hx, hjx⟩ := Multiset.mem_filter.mp hx
      exact hj (hjx.trans_le (hmax x (Multiset.mem_of_mem_erase hx)))
    rw [Multiset.filter_cons_of_neg _ hj, hr]
    simp

theorem state_of_board_sandwich (n : ℕ) (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (hlower : ∀ i j : ℕ, i + j < n - 1 → i < (s.filter (j < ·)).card)
    (hupper : ∀ i j : ℕ, n ≤ i + j → ¬ i < (s.filter (j < ·)).card) :
    ∃ l : List Bool, l.length = n ∧ state l = s := by
  induction n generalizing s with
  | zero =>
      have hs : s = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        exact hupper 0 0 (by simp) (Multiset.card_pos_iff_exists_mem.mpr
          ⟨x, Multiset.mem_filter.mpr ⟨hx, hpos x hx⟩⟩)
      exact ⟨[], rfl, by simp [state, raw, hs]⟩
  | succ n ih =>
      let b := decide (n + 1 ∈ s)
      let largest := n + b.toNat
      have hmax (x : ℕ) (hx : x ∈ s) : x ≤ largest := by
        have hxle : x ≤ n + 1 := by
          by_contra! hxlt
          exact hupper 0 (n + 1) (by simp) (Multiset.card_pos_iff_exists_mem.mpr
            ⟨x, Multiset.mem_filter.mpr ⟨hx, hxlt⟩⟩)
        cases hb : b with
        | false =>
            have hntop : n + 1 ∉ s := by simpa [b] using hb
            have hxne : x ≠ n + 1 := fun h => hntop (h ▸ hx)
            simp [largest, hb]
            omega
        | true => simpa [largest, hb] using hxle
      by_cases hlarge : 0 < largest
      · have hmem : largest ∈ s := by
          cases hb : b with
          | true =>
              have htop : n + 1 ∈ s := by simpa [b] using hb
              simpa [largest, hb] using htop
          | false =>
              have hn : 0 < n := by simpa [largest, hb] using hlarge
              have hrow := hlower 0 (n - 1) (by omega)
              obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hrow
              obtain ⟨hxs, hxn⟩ := Multiset.mem_filter.mp hx
              have hxle := hmax x hxs
              have hl : largest = n := by simp [largest, hb]
              have heq : x = largest := by omega
              exact heq ▸ hxs
        have hrows := rows_erase_largest hmem hmax
        obtain ⟨l, hlen, hstate⟩ := ih (s.erase largest)
          (fun x hx => hpos x (Multiset.mem_of_mem_erase hx))
          (fun i j h => (hrows i j).2 (hlower (i + 1) j (by omega)))
          (fun i j h hr => hupper (i + 1) j (by omega) ((hrows i j).1 hr))
        refine ⟨l ++ [b], by simp [hlen], ?_⟩
        rw [state_append_singleton l b (by simpa [hlen, largest] using hlarge), hstate, hlen]
        exact (add_comm _ _).trans ((Multiset.singleton_add _ _).trans (Multiset.cons_erase hmem))
      · have hn : n = 0 := by dsimp [largest] at hlarge; omega
        have hs : s = 0 := by
          apply Multiset.eq_zero_of_forall_notMem
          intro x hx
          have hle := hmax x hx
          have hp := hpos x hx
          omega
        exact ⟨[false], by simp [hn], by simp [state, raw, hs]⟩

private theorem raw_replicate_true (n : ℕ) :
    raw (List.replicate n true) = (raw (List.replicate n false)).map (· + 1) := by
  induction n with
  | zero => simp [raw]
  | succ n ih => simp [List.replicate_succ, raw, ih]

private theorem state_false_succ_eq_true (n : ℕ) :
    state (List.replicate (n + 1) false) = state (List.replicate n true) := by
  rw [List.replicate_succ, state_cons]
  simp only [Bool.false_eq_true, if_false, zero_add]
  rw [state, raw_replicate_true]
  symm
  apply Multiset.filter_eq_self.mpr
  intro x hx
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
  exact Nat.succ_pos a

private theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  calc
    (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    _ = _ := by rw [Nat.choose_one_right, Nat.add_comm]

theorem normalize_state_of_mass {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (l : List Bool)
    (hmass : (state l).sum = n * (n - 1) / 2 + k) :
    ∃ r : List Bool, r.length = n ∧ r.count true = k ∧ state r = state l := by
  have heq : l.length.choose 2 + l.count true = n.choose 2 + k := by
    simpa only [Nat.choose_two_right] using (sum_state l).symm.trans hmass
  have hcount := List.count_le_length (a := true) (l := l)
  have hlo : n ≤ l.length := by
    by_contra! hn
    have h := Nat.choose_le_choose 2 (Nat.succ_le_iff.mpr hn)
    rw [choose_two_succ] at h
    omega
  have hhi : l.length ≤ n + 1 := by
    by_contra! hn
    have h := Nat.choose_le_choose 2 (show (n + 1).succ ≤ l.length by omega)
    rw [choose_two_succ, choose_two_succ] at h
    omega
  rcases (show l.length = n ∨ l.length = n + 1 by omega) with hlen | hlen
  · exact ⟨l, hlen, by rw [hlen] at heq; omega, rfl⟩
  · rw [hlen, choose_two_succ] at heq
    have hc : l.count true = 0 := by omega
    have hfalse : l = List.replicate (n + 1) false := by
      refine List.eq_replicate_iff.mpr ⟨hlen, ?_⟩
      intro b hb
      cases b
      · rfl
      · exact ((List.count_eq_zero.mp hc) hb).elim
    refine ⟨List.replicate n true, List.length_replicate, by rw [List.count_replicate_self]; omega, ?_⟩
    rw [hfalse, state_false_succ_eq_true]

end A054531
namespace A054531

theorem periodic_classification {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℕ) (hp0 : 0 < p) (μ : Nat.Partition (n*(n-1)/2+k))
    (hcycle : move^[p] μ.parts = μ.parts) :
    ∃ l : List Bool, l.length = n ∧ l.count true = k ∧ state l = μ.parts := by
  have hp : ∀ x ∈ μ.parts, 0 < x := fun x hx => μ.parts_pos hx
  have hsum : 0 < μ.parts.sum := by rw [μ.parts_sum]; omega
  obtain ⟨r,hfull,hempty⟩ := periodic_board_band μ.parts hp hsum p hp0 hcycle
  obtain ⟨l,hlen,hstate⟩ := state_of_board_sandwich (r+1) μ.parts hp
    (fun i j hij => hfull i j (by omega))
    (fun i j hij => hempty i j (by omega))
  have hmass : (state l).sum = n*(n-1)/2+k := by rw [hstate,μ.parts_sum]
  obtain ⟨l',hlen',hcount',heq⟩ := normalize_state_of_mass hk hkn l hmass
  exact ⟨l',hlen',hcount',heq.trans hstate⟩

end A054531

namespace OMA.A054531Rotation

private def rotateOne {α : Type*} (l : List α) := l.rotate 1

private theorem rotateOne_iterate {α : Type*} (l : List α) (p : ℕ) :
    rotateOne^[p] l = l.rotate p := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply', ih, rotateOne, List.rotate_rotate]

private theorem rotate_gcd {α : Type*} (l : List α) (p : ℕ) (hp : l.rotate p = l) :
    l.rotate (Nat.gcd l.length p) = l := by
  have hpi : Function.IsPeriodicPt rotateOne p l := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    exact (rotateOne_iterate l p).trans hp
  have hlen : Function.IsPeriodicPt rotateOne l.length l := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    exact (rotateOne_iterate l l.length).trans (List.rotate_length l)
  have hgd : Function.IsPeriodicPt rotateOne (Nat.gcd l.length p) l :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (Nat.dvd_gcd hlen.minimalPeriod_dvd hpi.minimalPeriod_dvd)
  exact (rotateOne_iterate l _).symm.trans hgd

private theorem repeated_of_commute {α : Type*} (a b : List α) (q : ℕ)
    (hlen : b.length = q * a.length) (hcomm : b ++ a = a ++ b) :
    b = (List.replicate q a).flatten := by
  induction q generalizing b with
  | zero =>
      simpa using hlen
  | succ q ih =>
      have hle : a.length ≤ b.length := by rw [hlen, Nat.succ_mul]; omega
      have htake : b.take a.length = a := by
        have ht := congrArg (List.take a.length) hcomm
        simpa only [List.take_append_of_le_length hle, List.take_left] using ht
      have hb : b = a ++ b.drop a.length := by
        calc
          b = b.take a.length ++ b.drop a.length := (List.take_append_drop _ _).symm
          _ = a ++ b.drop a.length := congrArg (· ++ b.drop a.length) htake
      have htail : b.drop a.length ++ a = a ++ b.drop a.length := by
        apply (List.append_right_inj a).mp
        calc
          a ++ (b.drop a.length ++ a) = b ++ a := by rw [← List.append_assoc, ← hb]
          _ = a ++ b := hcomm
          _ = a ++ (a ++ b.drop a.length) := congrArg (a ++ ·) hb
      have hdl : (b.drop a.length).length = q * a.length := by
        rw [List.length_drop, hlen, Nat.succ_mul, Nat.add_sub_cancel]
      calc
        b = a ++ b.drop a.length := hb
        _ = (List.replicate (q + 1) a).flatten := by rw [ih _ hdl htail]; rfl

private theorem repeated_length {α : Type*} (a : List α) (q : ℕ) :
    (List.replicate q a).flatten.length = q * a.length := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem repeated_count (a : List Bool) (q : ℕ) :
    ((List.replicate q a).flatten).count true = q * a.count true := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.replicate_succ, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem repeated_rotate {α : Type*} (a : List α) (q : ℕ) :
    ((List.replicate q a).flatten).rotate a.length = (List.replicate q a).flatten := by
  cases q with
  | zero => simp
  | succ q =>
      rw [List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq]
      induction q with
      | zero => simp
      | succ q ih =>
          simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]

theorem rotation_lower_bound (l : List Bool) (p : ℕ) (hp : 0 < p)
    (hne : l ≠ []) (h : l.rotate p = l) :
    l.length / Nat.gcd l.length (l.count true) ≤ p := by
  have hn : 0 < l.length := by cases l <;> simp_all
  let d := Nat.gcd l.length p
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hdvd : d ∣ l.length := Nat.gcd_dvd_left _ _
  have hdl : d ≤ l.length := Nat.le_of_dvd hn hdvd
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hdl hd).ne'
  have hlen : l.length = (q + 1) * d := by
    change l.length = q.succ * d
    rw [← hq, Nat.div_mul_cancel hdvd]
  let a := l.take d
  let b := l.drop d
  have hab : l = a ++ b := (List.take_append_drop _ _).symm
  have hal : a.length = d := by simp [a, Nat.min_eq_left hdl]
  have hbl : b.length = q * a.length := by
    simp [b, hal, hlen, Nat.succ_mul]
  have hcomm : b ++ a = a ++ b := by
    calc
      b ++ a = l.rotate d := (List.rotate_eq_drop_append_take hdl).symm
      _ = l := rotate_gcd l p h
      _ = a ++ b := hab
  have hcount : l.count true = (q + 1) * a.count true := by
    calc
      l.count true = (a ++ b).count true := congrArg (·.count true) hab
      _ = (q + 1) * a.count true := by
        rw [List.count_append, repeated_of_commute a b q hbl hcomm, repeated_count, Nat.succ_mul]
        omega
  have hgd : q + 1 ∣ Nat.gcd l.length (l.count true) :=
    Nat.dvd_gcd ⟨d, hlen⟩ ⟨a.count true, hcount⟩
  have hle : q + 1 ≤ Nat.gcd l.length (l.count true) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) hgd
  calc
    _ ≤ l.length / (q + 1) := Nat.div_le_div_left hle (by omega)
    _ = d := by rw [hlen, Nat.mul_div_cancel_left _ (by omega)]
    _ ≤ p := Nat.gcd_le_right _ hp

theorem rotation_witness (n k : ℕ) (hk : k ≤ n) (hn : 0 < n) :
    ∃ l : List Bool, l.length = n ∧ l.count true = k ∧
      l.rotate (n / Nat.gcd n k) = l := by
  let g := Nat.gcd n k
  let m := n / g
  let t := k / g
  let a := List.replicate t true ++ List.replicate (m - t) false
  have ht : t ≤ m := Nat.div_le_div_right hk
  have hl : a.length = m := by simp [a]; omega
  have hc : a.count true = t := by simp [a, List.count_append, List.count_replicate]
  refine ⟨(List.replicate g a).flatten, ?_, ?_, ?_⟩
  · rw [repeated_length, hl]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  · rw [repeated_count, hc]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  · simpa only [hl] using repeated_rotate a g


end OMA.A054531Rotation

namespace A054531

theorem least_period_from_necklaces {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (rotationLowerBound : ∀ (l : List Bool) (p : ℕ), 0 < p → l ≠ [] →
      l.rotate p = l → l.length / Nat.gcd l.length (l.count true) ≤ p)
    (rotationWitness : ∃ l : List Bool, l.length = n ∧ l.count true = k ∧
      l.rotate (n / Nat.gcd n k) = l)
    (classify : ∀ (p : ℕ), 0 < p →
      ∀ μ : Nat.Partition (n * (n - 1) / 2 + k), move^[p] μ.parts = μ.parts →
        ∃ l : List Bool, l.length = n ∧ l.count true = k ∧ state l = μ.parts) :
    IsLeast {p : ℕ | 0 < p ∧
      ∃ μ : Nat.Partition (n * (n - 1) / 2 + k), move^[p] μ.parts = μ.parts}
      (n / Nat.gcd n k) := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  refine ⟨?_, ?_⟩
  · obtain ⟨l, hlen, hcount, hrot⟩ := rotationWitness
    have hpositive : 0 < l.count true := by rw [hcount]; omega
    refine ⟨Nat.div_pos (Nat.gcd_le_left k hn) (Nat.gcd_pos_of_pos_left k hn),
      partitionOfList n k l hlen hcount, ?_⟩
    exact (iterate_move_state_eq_iff l hpositive _).2 hrot
  · intro p hp
    obtain ⟨hp, μ, hcycle⟩ := hp
    obtain ⟨l, hlen, hcount, hstate⟩ := classify p hp μ hcycle
    have hpositive : 0 < l.count true := by rw [hcount]; omega
    have hne : l ≠ [] := by
      intro h
      simp [h] at hpositive
    rw [← hstate] at hcycle
    have hrot := (iterate_move_state_eq_iff l hpositive p).1 hcycle
    simpa only [hlen, hcount] using rotationLowerBound l p hp hne hrot

end A054531

theorem OMA.solution : type_of% @OMA.S_oeis_a054531.main := by
  intro n k hk hkn
  exact A054531.least_period_from_necklaces hk hkn
    OMA.A054531Rotation.rotation_lower_bound
    (OMA.A054531Rotation.rotation_witness n k hkn (lt_of_lt_of_le hk hkn))
    (A054531.periodic_classification hk hkn)
