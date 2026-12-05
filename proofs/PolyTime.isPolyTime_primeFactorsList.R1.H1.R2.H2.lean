import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R2
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Size
import Mathlib.Data.Num.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.OfMap

/-!
# Polynomial-time iteration over binary suffixes

Credit: @neiam00

The controller retains the first argument, drops low bits from the second and
calls the supplied Boolean machine on each encoded pair until it sees true
or reaches the final suffix. Its bound includes argument copying and cleanup.
-/

/-
# Length of the encoded prime factor list

The integer-factorization conjecture encodes each prime in binary, writing two
bits per payload bit and one delimiter per factor. The total length is at most
five times the floor of the binary logarithm of the input. Powers of two attain
the bound.
-/

namespace FactorEncoding

open BitstringEncoding

private theorem length_encodePosNum (p : PosNum) :
    (Computability.encodePosNum p).length = p.natSize := by
  induction p <;> simp_all [Computability.encodePosNum, PosNum.natSize]

/-- The canonical encoding uses the usual number of binary digits. -/
theorem length_bitEncode_nat (n : ℕ) : (bitEncode n).length = n.size := by
  have hnum (m : Num) : (Computability.encodeNum m).length = m.natSize := by
    cases m with
    | zero => rfl
    | pos p => exact length_encodePosNum p
  calc
    (bitEncode n).length = (n : Num).natSize := hnum (n : Num)
    _ = n.size := by rw [Num.natSize_to_nat, Num.to_of_nat]

private theorem length_bitEncode_pos {n : ℕ} (hn : n ≠ 0) :
    (bitEncode n).length = n.log2 + 1 := by
  rw [length_bitEncode_nat]
  have hlo : n.log2 < n.size := Nat.lt_size.mpr (Nat.log2_self_le hn)
  have hhi : n.size ≤ n.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  omega

private theorem length_bitEncode_cons (p : ℕ) (ps : List ℕ) :
    (bitEncode (p :: ps)).length = 2 * (bitEncode p).length + 1 + (bitEncode ps).length := by
  change (delimit (bitEncode p) ++ bitEncode ps).length = _
  rw [List.length_append, length_delimit]

private theorem length_bitEncode_le_log2_prod (ps : List ℕ) (h : ∀ p ∈ ps, 2 ≤ p) :
    (bitEncode ps).length ≤ 5 * ps.prod.log2 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp : 2 ≤ p := h p (by simp)
    have ht : ∀ q ∈ ps, 2 ≤ q := fun q hq => h q (by simp [hq])
    have hp0 : p ≠ 0 := by omega
    have ht0 : ps.prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hz
      have := ht 0 hz
      omega
    have hbit : 1 ≤ p.log2 := (Nat.le_log2 hp0).mpr (by simpa using hp)
    have hlog : p.log2 + ps.prod.log2 ≤ (p * ps.prod).log2 := by
      apply (Nat.le_log2 (Nat.mul_ne_zero hp0 ht0)).mpr
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.log2_self_le hp0) (Nat.log2_self_le ht0)
    have htail := ih ht
    rw [length_bitEncode_cons, length_bitEncode_pos hp0, List.prod_cons]
    omega

/-- A sharp upper bound on the length of the actual output in the conjecture. -/
theorem primeFactorsList_length_bound (n : ℕ) :
    (bitEncode n.primeFactorsList).length ≤ 5 * n.log2 := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.primeFactorsList_zero]
    exact Nat.zero_le _
  · have h := length_bitEncode_le_log2_prod n.primeFactorsList
        (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    simpa only [Nat.prod_primeFactorsList hn] using h

/-- Each occurrence of the prime two contributes exactly five bits. -/
theorem primeFactorsList_length_two_pow (k : ℕ) :
    (bitEncode (2 ^ k).primeFactorsList).length = 5 * k := by
  rw [Nat.prime_two.primeFactorsList_pow]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, length_bitEncode_cons, ih]
    have htwo : (bitEncode (2 : ℕ)).length = 2 := by decide
    omega

end FactorEncoding

/-
# Cost of the comparator calls in the factor search

The recursion in the third hypothesis of the integer-factorization reduction
reads one threshold bit at a time. We record the pairs it passes to the
comparator. On an input of length `L`, the total of its comparator clocks is at
most `L * P.eval (3 * L + 1)`, for every clock polynomial `P` over the naturals.
This accounts for the oracle calls. A machine implementing the surrounding
control flow additionally needs to construct its queries and maintain its state.
-/

namespace FactorSearchClock

open BitstringEncoding

/-- The value and ordered oracle calls of a search in the interval
`[low, low + 2^k)`. -/
def run (query : ℕ × ℕ → Bool) (n : ℕ) : (k low : ℕ) → ℕ × List (ℕ × ℕ)
  | 0, low => (low, [])
  | k + 1, low =>
    let pivot := low + 2 ^ k - 1
    let next := if query (n, pivot) then low else low + 2 ^ k
    let rest := run query n k next
    (rest.1, (n, pivot) :: rest.2)

/-- Apply the guard and initial interval from the submitted reduction. -/
def search (query : ℕ × ℕ → Bool) (n : ℕ) : ℕ × List (ℕ × ℕ) :=
  if n < 2 then (2 - n, []) else run query n (n.log2 + 1) 0

private theorem run_value (query : ℕ × ℕ → Bool) (n k low : ℕ) :
    (run query n k low).1 =
      (Nat.rec (motive := fun _ => ℕ → ℕ) id
        (fun i search low =>
          if query (n, low + 2 ^ i - 1) then search low else search (low + 2 ^ i)) k) low := by
  induction k generalizing low with
  | zero => rfl
  | succ k ih =>
    simp only [run]
    split <;> apply ih

/-- Forgetting the trace gives the exact function in the third hypothesis. -/
theorem search_value (query : ℕ × ℕ → Bool) (n : ℕ) :
    (search query n).1 =
      if n < 2 then 2 - n else
        (Nat.rec (motive := fun _ => ℕ → ℕ) id
          (fun i search low =>
            if query (n, low + 2 ^ i - 1) then search low else search (low + 2 ^ i))
          (n.log2 + 1)) 0 := by
  by_cases hn : n < 2 <;> simp [search, hn, run_value]

private theorem run_queries (query : ℕ × ℕ → Bool) (n L k low : ℕ)
    (hi : low + 2 ^ k ≤ 2 ^ L) :
    (run query n k low).2.length = k ∧
    ∀ x ∈ (run query n k low).2, x.1 = n ∧ x.2 < 2 ^ L := by
  induction k generalizing low with
  | zero => simp [run]
  | succ k ih =>
    let next := if query (n, low + 2 ^ k - 1) then low else low + 2 ^ k
    rw [Nat.pow_succ] at hi
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hnext : next + 2 ^ k ≤ 2 ^ L := by
      dsimp [next]
      split <;> omega
    obtain ⟨hc, hb⟩ := ih next hnext
    change ((n, low + 2 ^ k - 1) :: (run query n k next).2).length = k + 1 ∧ _
    constructor
    · simpa only [List.length_cons] using congrArg Nat.succ hc
    · intro x hx
      change x ∈ (n, low + 2 ^ k - 1) :: (run query n k next).2 at hx
      rcases List.mem_cons.mp hx with h | h
      · subst x
        exact ⟨rfl, by dsimp; omega⟩
      · exact hb x h

/-- The canonical binary pair format delimits its first component and appends
the bare encoding of its second component. -/
theorem pair_length (n b : ℕ) :
    (bitEncode (n, b)).length = 2 * n.size + 1 + b.size := by
  change (delimit (bitEncode n) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit, FactorEncoding.length_bitEncode_nat]

private theorem bit_length_eq_log2_succ {n : ℕ} (hn : n ≠ 0) : n.size = n.log2 + 1 := by
  have hlo := Nat.lt_size.mpr (Nat.log2_self_le hn)
  have hhi : n.size ≤ n.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  omega

/-- The number of calls and the size of every queried pivot and encoded pair.
Inputs zero and one issue no calls. -/
theorem search_queries (query : ℕ × ℕ → Bool) (n : ℕ) :
    (search query n).2.length = (if n < 2 then 0 else (bitEncode n).length) ∧
      ∀ x ∈ (search query n).2,
        (bitEncode x.2).length ≤ (bitEncode n).length ∧
        (bitEncode x).length ≤ 3 * (bitEncode n).length + 1 := by
  by_cases hn : n < 2
  · simp [search, hn]
  · have hL := bit_length_eq_log2_succ (by omega : n ≠ 0)
    obtain ⟨hl, hq⟩ := run_queries query n (n.log2 + 1) (n.log2 + 1) 0 (by simp)
    simp only [search, if_neg hn, FactorEncoding.length_bitEncode_nat]
    refine ⟨hl.trans hL.symm, ?_⟩
    rintro ⟨n', b⟩ hx
    obtain ⟨heq, hb⟩ := hq _ hx
    change n' = n at heq
    subst n'
    have hbits : b.size ≤ n.size := hL ▸ Nat.size_le.mpr hb
    simpa only [pair_length, FactorEncoding.length_bitEncode_nat] using
      And.intro hbits (by omega : 2 * n.size + 1 + b.size ≤ 3 * n.size + 1)

private theorem eval_monotone (P : Polynomial ℕ) : Monotone P.eval := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

private theorem sum_map_le (f : α → ℕ) (xs : List α) (C : ℕ)
    (h : ∀ x ∈ xs, f x ≤ C) : (xs.map f).sum ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm C]
      using Nat.add_le_add hx ht

/-- The aggregate time budget for the actual comparator calls, with the same
bit encoding as the comparator's polynomial-time Turing machine. -/
theorem search_clock (query : ℕ × ℕ → Bool) (P : Polynomial ℕ) (n : ℕ) :
    (((search query n).2.map (fun x => P.eval (bitEncode x).length)).sum) ≤
      (bitEncode n).length * P.eval (3 * (bitEncode n).length + 1) := by
  obtain ⟨hl, hq⟩ := search_queries query n
  apply (sum_map_le _ _ _ (fun x hx => eval_monotone P (hq x hx).2)).trans
  apply Nat.mul_le_mul_right
  rw [hl]
  split <;> omega

/-- As a polynomial in the input length, the bound is `X * P(3X+1)`. -/
theorem search_clock_polynomial (query : ℕ × ℕ → Bool) (P : Polynomial ℕ) (n : ℕ) :
    (((search query n).2.map (fun x => P.eval (bitEncode x).length)).sum) ≤
      (Polynomial.X * P.comp (3 * Polynomial.X + 1)).eval (bitEncode n).length := by
  simpa using search_clock query P n

/-- Each transition count comes from the comparator machine's certified evaluation
on the actual pair sent to it. The clock bound therefore applies to the sum of
these transition counts. -/
theorem comparator_steps {query : ℕ × ℕ → Bool}
    (machine : Turing.TM2ComputableInPolyTime bitEncode bitEncode query) (n : ℕ) :
    (((search query n).2.map (fun x => (machine.outputsFun x).steps)).sum) ≤
      (Polynomial.X * machine.time.comp (3 * Polynomial.X + 1)).eval (bitEncode n).length := by
  apply le_trans _ (search_clock_polynomial query machine.time n)
  exact List.sum_le_sum fun x _ => (machine.outputsFun x).steps_le_m

end FactorSearchClock

/-
# Building factor-search queries from bits

All words use the little-endian natural-number encoding in the factorization
conjecture. The search retains the already chosen high bits as a canonical
word. The remaining input bits serve as a counter, one bit per comparison.
-/

namespace FactorSearchBits

open Computability BitstringEncoding

/-- Extend the high prefix by a less significant digit, retaining the empty word
for zero. -/
def digit : Bool → List Bool → List Bool
  | false, [] => []
  | b, high => b :: high

/-- Each remaining bit supplies a low one in the last candidate of the lower
half. The zero immediately above these ones is significant when `high` is nonempty. -/
def pivot (remaining high : List Bool) : List Bool :=
  remaining.map (fun _ => true) ++ digit false high

/-- A raw query on the comparator's input stack. -/
def queryWord (input remaining high : List Bool) : List Bool :=
  delimit input ++ pivot remaining high

/-- Read one comparator answer per remaining bit, processing positions from
most to least significant. -/
def run (compare : List Bool → Bool) (input : List Bool) :
    List Bool → List Bool → List Bool
  | [], high => high
  | _ :: remaining, high =>
    let answer := compare (queryWord input remaining high)
    run compare input remaining (digit (!answer) high)

/-- Handle zero and one according to the search specification. For a canonical
input of length at least two, all bits contribute one comparison. -/
def search (compare : List Bool → Bool) (input : List Bool) : List Bool :=
  match input with
  | [] => [false, true]
  | [_] => [true]
  | _ :: _ :: _ => run compare input input []

/-- Extending a canonical prefix implements the binary place-value recurrence. -/
theorem digit_encode (b : Bool) (h : ℕ) :
    digit b (encodeNat h) = encodeNat (2 * h + b.toNat) := by
  have hb : 2 * h + b.toNat = Nat.bit b h := by cases b <;> simp [Nat.bit]
  change digit b (encodeNum (h : Num)) = encodeNum ((2 * h + b.toNat : ℕ) : Num)
  rw [hb, ← Num.ofNat'_eq (Nat.bit b h), Num.ofNat'_bit, Num.ofNat'_eq h]
  cases b <;> cases (h : Num) with
    | zero => rfl
    | pos p => cases p <;> rfl

private theorem leading_ones (remaining : List Bool) (x : ℕ) :
    remaining.map (fun _ => true) ++ encodeNat x =
      encodeNat ((x + 1) * 2 ^ remaining.length - 1) := by
  induction remaining with
  | nil => simp
  | cons bit rest ih =>
    change true :: (rest.map (fun _ => true) ++ encodeNat x) = _
    rw [ih]
    rw [← show digit true (encodeNat ((x + 1) * 2 ^ rest.length - 1)) =
        true :: encodeNat ((x + 1) * 2 ^ rest.length - 1) from rfl, digit_encode]
    congr 1
    have hp : 0 < (x + 1) * 2 ^ rest.length := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    simp only [Bool.toNat_true, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- For `k` bits after the queried position, the interval starts at
`h * 2^(k+1)`, and the query asks about its lower half's upper endpoint. -/
theorem pivot_encode (remaining : List Bool) (h : ℕ) :
    pivot remaining (encodeNat h) =
      encodeNat (h * 2 ^ (remaining.length + 1) + 2 ^ remaining.length - 1) := by
  rw [pivot, digit_encode, leading_ones]
  simp only [Bool.toNat_false, Nat.add_zero, Nat.pow_succ]
  congr 2
  ring

/-- The concrete query word uses the exact paired-input encoding of H3. -/
theorem queryWord_encode (n : ℕ) (remaining : List Bool) (h : ℕ) :
    queryWord (encodeNat n) remaining (encodeNat h) =
      bitEncode (n, h * 2 ^ (remaining.length + 1) + 2 ^ remaining.length - 1) := by
  change delimit (encodeNat n) ++ pivot remaining (encodeNat h) = _
  rw [pivot_encode]
  rfl

/-- Invariant of the word search. With `k` unprocessed bits, the numeric
search interval starts at `h * 2^k`. -/
theorem run_encode (compare : List Bool → Bool) (query : ℕ × ℕ → Bool)
    (hq : ∀ x, compare (bitEncode x) = query x) (n : ℕ) (remaining : List Bool) (h : ℕ) :
    run compare (encodeNat n) remaining (encodeNat h) =
      encodeNat (FactorSearchClock.run query n remaining.length (h * 2 ^ remaining.length)).1 := by
  induction remaining generalizing h with
  | nil => simp [run, FactorSearchClock.run]
  | cons bit rest ih =>
    simp only [run, queryWord_encode, hq, List.length_cons, FactorSearchClock.run]
    cases ha : query (n, h * 2 ^ (rest.length + 1) + 2 ^ rest.length - 1) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
        digit_encode, Bool.toNat_true, Bool.toNat_false, Nat.add_zero, ih]
    · congr 3
      rw [Nat.pow_succ]
      ring
    · congr 3
      rw [Nat.pow_succ]
      ring

/-- The output of the word-level algorithm is the canonical encoding of exactly
the guarded arithmetic recursion used in H3. -/
theorem search_encode (compare : List Bool → Bool) (query : ℕ × ℕ → Bool)
    (hq : ∀ x, compare (bitEncode x) = query x) (n : ℕ) :
    search compare (encodeNat n) = encodeNat
      (if n < 2 then 2 - n else
        (Nat.rec (motive := fun _ => ℕ → ℕ) id
          (fun i search low =>
            if query (n, low + 2 ^ i - 1) then search low else search (low + 2 ^ i))
          (n.log2 + 1)) 0) := by
  rw [← FactorSearchClock.search_value]
  by_cases hn : n < 2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
      simp only [FactorSearchClock.search, if_pos hn] <;> rfl
  · have hlen : (encodeNat n).length = n.log2 + 1 := by
      change (bitEncode n).length = _
      rw [FactorEncoding.length_bitEncode_nat]
      have hlo := Nat.lt_size.mpr (Nat.log2_self_le (by omega : n ≠ 0))
      have hhi : n.size ≤ n.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
      omega
    have hlength : 2 ≤ (encodeNat n).length := by
      have := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega : 2 ^ 1 ≤ n)
      omega
    have hstart : search compare (encodeNat n) = run compare (encodeNat n) (encodeNat n) [] := by
      cases hword : encodeNat n with
      | nil => simp [hword] at hlength
      | cons b rest =>
        cases rest <;> simp_all [search]
    rw [hstart, ← show encodeNat 0 = [] from rfl, run_encode compare query hq, hlen]
    simp [FactorSearchClock.search, hn]

end FactorSearchBits

/- # Halving a binary word and querying its suffixes -/

namespace FactorHalvingBits

open Computability FactorSearchBits

theorem encodeNat_div_two (b : ℕ) : encodeNat (b / 2) = (encodeNat b).tail := by
  induction b using Nat.binaryRec with
  | zero => rfl
  | bit v b _ =>
    have hb : Nat.bit v b = 2 * b + v.toNat := by cases v <;> simp [Nat.bit]
    have hv : v.toNat < 2 := by cases v <;> decide
    rw [hb, show (2 * b + v.toNat) / 2 = b by omega, ← digit_encode]
    cases v <;> cases encodeNat b <;> rfl

theorem two_le_iff_tail_ne_nil (b : ℕ) : 2 ≤ b ↔ (encodeNat b).tail ≠ [] := by
  rw [← encodeNat_div_two]
  have hempty : encodeNat (b/2) = [] ↔ b/2 = 0 := by
    change encodeNat (b/2) = encodeNat 0 ↔ _
    constructor
    · intro h
      simpa only [decode_encodeNat] using congrArg decodeNat h
    · intro h
      rw [h]
  rw [ne_eq, hempty]
  omega

/-- Test a query at each cutoff obtained by repeatedly halving the second input. -/
def answer (q : ℕ × ℕ → Bool) (n b : ℕ) : Bool :=
  (List.range (b.log2 + 1)).any fun s => q (n, b / 2 ^ s)

theorem answer_spec (q : ℕ × ℕ → Bool) (n b : ℕ) :
    answer q n b = true ↔ ∃ s ≤ b.log2, q (n, b / 2 ^ s) = true := by
  simp [answer, Nat.lt_succ_iff]

theorem answer_small (q : ℕ × ℕ → Bool) (n b : ℕ) (hb : b < 2) :
    answer q n b = q (n, b) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    simp [answer, show Nat.log2 1 = 0 by decide, List.range_succ]

theorem answer_step (q : ℕ × ℕ → Bool) (n b : ℕ) (hb : 2 ≤ b) :
    answer q n b = (q (n,b) || answer q n (b / 2)) := by
  have hlog : b.log2 = (b / 2).log2 + 1 := by
    have h : b >>> 1 ≠ 0 := by change b / 2 ≠ 0; omega
    exact Nat.log2_eq_succ_log2_shiftRight h
  apply Bool.eq_iff_iff.mpr
  rw [answer_spec, Bool.or_eq_true, answer_spec, hlog]
  constructor
  · rintro ⟨s,hs,hq⟩
    cases s with
    | zero => exact Or.inl (by simpa using hq)
    | succ s =>
      exact Or.inr ⟨s, by omega, by simpa [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using hq⟩
  · rintro (hq | ⟨s,hs,hq⟩)
    · exact ⟨0, by omega, by simpa using hq⟩
    · exact ⟨s+1, by omega, by simpa [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using hq⟩

end FactorHalvingBits

/- Run a TM2 statement on selected stacks of a larger machine, leaving the other stacks
unchanged. Halting may transfer control to a specified continuation label. -/

namespace FactorMachineLift

open Turing.TM2

variable {K J Λ Λ' σ σ' : Type} {Γ : K → Type} {Γ' : J → Type}

/-- The stack/symbol embedding and register operations for a machine inside a caller. -/
structure Lift (Γ : K → Type) (Γ' : J → Type) (Λ Λ' σ σ' : Type) where
  stack : K ↪ J
  symbol : ∀ k, Γ k ≃ Γ' (stack k)
  label : Λ → Λ'
  exitLabel : Option Λ'
  read : σ' → σ
  write : σ' → σ → σ'
  read_write : ∀ w v, read (write w v) = v
  write_write : ∀ w v u, write (write w v) u = write w u

namespace Lift

variable (e : Lift Γ Γ' Λ Λ' σ σ')

def mapLabel : Option Λ → Option Λ'
  | none => e.exitLabel
  | some l => some (e.label l)

/-- Translate operations on the callee's stacks, registers and control labels. -/
def stmt : Stmt Γ Λ σ → Stmt Γ' Λ' σ'
  | .push k f q => .push (e.stack k) (fun w => e.symbol k (f (e.read w))) (stmt q)
  | .peek k f q => .peek (e.stack k)
      (fun w a => e.write w (f (e.read w) (a.map (e.symbol k).symm))) (stmt q)
  | .pop k f q => .pop (e.stack k)
      (fun w a => e.write w (f (e.read w) (a.map (e.symbol k).symm))) (stmt q)
  | .load f q => .load (fun w => e.write w (f (e.read w))) (stmt q)
  | .branch f qt qf => .branch (fun w => f (e.read w)) (stmt qt) (stmt qf)
  | .goto f => .goto (fun w => e.label (f (e.read w)))
  | .halt => match e.exitLabel with
    | none => .halt
    | some l => .goto (fun _ => l)

/-- The selected stacks encode the callee's stacks and every other stack retains its
contents from the start of the call. -/
structure StacksMatch (frozen : ∀ j, List (Γ' j))
    (s : ∀ k, List (Γ k)) (t : ∀ j, List (Γ' j)) : Prop where
  inside : ∀ k, t (e.stack k) = (s k).map (e.symbol k)
  outside : ∀ j, (∀ k, e.stack k ≠ j) → t j = frozen j

structure Matches (base : σ') (frozen : ∀ j, List (Γ' j))
    (c : Cfg Γ Λ σ) (C : Cfg Γ' Λ' σ') : Prop where
  label_eq : C.l = e.mapLabel c.l
  state_eq : C.var = e.write base c.var
  stack_eq : e.StacksMatch frozen c.stk C.stk

variable [DecidableEq K] [DecidableEq J]

theorem StacksMatch.update {frozen s t} (h : e.StacksMatch frozen s t)
    (k : K) (xs : List (Γ k)) :
    e.StacksMatch frozen (Function.update s k xs)
      (Function.update t (e.stack k) (xs.map (e.symbol k))) := by
  constructor
  · intro i
    by_cases hi : i = k
    · subst i
      simp
    · have hkey : e.stack i ≠ e.stack k := fun a => hi (e.stack.injective a)
      simpa [Function.update_of_ne hi, Function.update_of_ne hkey] using h.inside i
  · intro j hj
    have hkey : j ≠ e.stack k := (hj k).symm
    simpa [Function.update_of_ne hkey] using h.outside j hj

private theorem decode_head {α β : Type} (h : α ≃ β) (xs : List α) :
    ((xs.map h).head?).map h.symm = xs.head? := by
  cases xs <;> simp

/-- A source statement and its translation take exactly one step, including every nested
stack primitive before the next goto or halt. -/
theorem stepAux_stmt (q : Stmt Γ Λ σ) (base : σ') (frozen : ∀ j, List (Γ' j))
    (v : σ) (s : ∀ k, List (Γ k)) (t : ∀ j, List (Γ' j))
    (h : e.StacksMatch frozen s t) :
    e.Matches base frozen (stepAux q v s) (stepAux (e.stmt q) (e.write base v) t) := by
  induction q generalizing v s t with
  | push k f q ih =>
    simp only [stmt, stepAux, e.read_write, h.inside k]
    exact ih _ _ _ (h.update e k (f v :: s k))
  | peek k f q ih =>
    simp only [stmt, stepAux, e.read_write, e.write_write, h.inside k, decode_head]
    exact ih _ _ _ h
  | pop k f q ih =>
    simp only [stmt, stepAux, e.read_write, e.write_write, h.inside k, decode_head]
    simpa using ih _ _ _ (h.update e k (s k).tail)
  | load f q ih =>
    simp only [stmt, stepAux, e.read_write, e.write_write]
    exact ih _ _ _ h
  | branch f qt qf iht ihf =>
    simp only [stmt, stepAux, e.read_write]
    cases f v
    · exact ihf _ _ _ h
    · exact iht _ _ _ h
  | goto f =>
    exact ⟨by simp [stmt, stepAux, mapLabel, e.read_write], rfl, h⟩
  | halt =>
    cases hx : e.exitLabel with
    | none => exact ⟨by simp [stmt, stepAux, mapLabel, hx], by simp [stmt, stepAux, hx],
                       by simpa [stmt, stepAux, hx] using h⟩
    | some l => exact ⟨by simp [stmt, stepAux, mapLabel, hx], by simp [stmt, stepAux, hx],
                         by simpa [stmt, stepAux, hx] using h⟩

omit [DecidableEq K] [DecidableEq J] in
/-- The callee configuration, caller register base and untouched stacks determine the host. -/
theorem Matches.unique {base frozen c C D}
    (hc : e.Matches base frozen c C) (hd : e.Matches base frozen c D) : C = D := by
  have hl := hc.label_eq.trans hd.label_eq.symm
  have hv := hc.state_eq.trans hd.state_eq.symm
  have hs : C.stk = D.stk := by
    funext j
    by_cases hj : ∃ k, e.stack k = j
    · obtain ⟨k, rfl⟩ := hj
      exact (hc.stack_eq.inside k).trans (hd.stack_eq.inside k).symm
    · have hout : ∀ k, e.stack k ≠ j := fun k hk => hj ⟨k, hk⟩
      exact (hc.stack_eq.outside j hout).trans (hd.stack_eq.outside j hout).symm
  cases C
  cases D
  congr

variable {p : Λ → Stmt Γ Λ σ} {P : Λ' → Stmt Γ' Λ' σ'}

/-- A live transition produces an agreeing host configuration. The rest of the host
program, including the continuation's code, is unrestricted. -/
theorem step_matches (hprog : ∀ l, P (e.label l) = e.stmt (p l))
    {base frozen c d C} (hc : e.Matches base frozen c C) (hs : step p c = some d) :
    ∃ D, step P C = some D ∧ e.Matches base frozen d D := by
  cases c with
  | mk l v s =>
    cases l with
    | none => simp [step] at hs
    | some l =>
      cases C with
      | mk L V S =>
        have hL : L = some (e.label l) := hc.label_eq
        have hV : V = e.write base v := hc.state_eq
        subst L
        subst V
        have hd : stepAux (p l) v s = d := Option.some.inj hs
        subst d
        exact ⟨_, by simp [step, hprog], e.stepAux_stmt _ _ _ _ _ _ hc.stack_eq⟩

/-- Transfer an exact number of live transitions. An embedded halt may be a live
continuation label, so the statement ends on the same step as the callee. -/
theorem iterate_matches (hprog : ∀ l, P (e.label l) = e.stmt (p l))
    (n : ℕ) {base frozen c d C} (hc : e.Matches base frozen c C)
    (hs : (flip bind (step p))^[n] (some c) = some d) :
    ∃ D, (flip bind (step P))^[n] (some C) = some D ∧ e.Matches base frozen d D := by
  induction n generalizing c C with
  | zero =>
    have hd : c = d := Option.some.inj hs
    subst d
    exact ⟨C, rfl, hc⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hs ⊢
    change (flip bind (step p))^[n] (step p c) = some d at hs
    cases hnext : step p c with
    | none =>
      rw [hnext, Function.iterate_fixed (f := flip bind (step p)) (x := none) rfl n] at hs
      cases hs
    | some cnext =>
      obtain ⟨Cnext, hCnext, hmatch⟩ := e.step_matches hprog hc hnext
      obtain ⟨D, hsteps, hD⟩ := ih hmatch (hnext ▸ hs)
      exact ⟨D, by change (flip bind (step P))^[n] (step P C) = some D; rwa [hCnext], hD⟩

/-- Lift a time-bounded execution to named host configurations. Its step count is unchanged. -/
def evalsToInTime (hprog : ∀ l, P (e.label l) = e.stmt (p l))
    {base frozen c d C D budget} (hc : e.Matches base frozen c C)
    (hd : e.Matches base frozen d D)
    (run : StateTransition.EvalsToInTime (step p) c (some d) budget) :
    StateTransition.EvalsToInTime (step P) C (some D) budget where
  steps := run.steps
  steps_le_m := run.steps_le_m
  evals_in_steps := by
    obtain ⟨actual, ha, hactual⟩ := e.iterate_matches hprog run.steps hc run.evals_in_steps
    simpa only [hactual.unique e hd] using ha

end Lift

end FactorMachineLift

/- Compilation of finite-stack programs making calls to a Boolean-valued TM2 machine. -/

namespace FactorOracleMachine

open Turing FactorMachineLift StateTransition

structure OracleProgram where
  K : Type
  [kDec : DecidableEq K]
  [kFin : Fintype K]
  Λ : Type
  [lDec : DecidableEq Λ]
  [lFin : Fintype Λ]
  σ : Type
  [sFin : Fintype σ]
  k₀ : K
  k₁ : K
  arg : K
  main : Λ
  call : Λ
  resume : Λ
  initialState : σ
  m : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ

instance (C : OracleProgram) : DecidableEq C.K := C.kDec
instance (C : OracleProgram) : Fintype C.K := C.kFin
instance (C : OracleProgram) : DecidableEq C.Λ := C.lDec
instance (C : OracleProgram) : Fintype C.Λ := C.lFin
instance (C : OracleProgram) : Fintype C.σ := C.sFin

namespace OracleProgram

variable (C : OracleProgram)

abbrev Cfg := TM2.Cfg (fun _ : C.K => Bool) C.Λ C.σ

def tm : FinTM2 where
  K := C.K
  Γ _ := Bool
  Λ := C.Λ
  σ := C.σ
  k₀ := C.k₀
  k₁ := C.k₁
  main := C.main
  initialState := C.initialState
  m := C.m

/-- An atomic call can be used only with a validly encoded argument. -/
inductive Run {A : Type} (encode : A → List Bool) (query : A → Bool) (cost : ℕ → ℕ) :
    C.Cfg → C.Cfg → ℕ → Prop
  | refl (c) : Run encode query cost c c 0
  | normal {c d} (hc : c.l ≠ some C.call) (hs : TM2.step C.m c = some d) : Run encode query cost c d 1
  | oracle (x : A) (v : C.σ) (s : C.K → List Bool) (h : s C.arg = encode x) :
      Run encode query cost ⟨some C.call, v, s⟩
        ⟨some C.resume, v, Function.update s C.arg [query x]⟩
        (cost (encode x).length + 2 * (encode x).length + 4)
  | trans {a b c t u} : Run encode query cost a b t → Run encode query cost b c u →
      Run encode query cost a c (t + u)
  | mono {a b t u} : Run encode query cost a b t → t ≤ u → Run encode query cost a b u

inductive Phase | reverse | transfer | finish deriving DecidableEq
instance : Fintype Phase := ⟨{.reverse, .transfer, .finish}, by intro p; cases p <;> simp⟩

variable (Q : FinTM2) (ei : Q.Γ Q.k₀ ≃ Bool) (eo : Q.Γ Q.k₁ ≃ Bool)

abbrev Index := C.K ⊕ (Q.K ⊕ Unit)
abbrev Label := C.Λ ⊕ (Q.Λ ⊕ Phase)
abbrev Register := C.σ × Q.σ × Option Bool
abbrev Alphabet : C.Index Q → Type := Sum.elim (fun _ => Bool) (Sum.elim Q.Γ (fun _ => Bool))
abbrev HostCfg := TM2.Cfg (C.Alphabet Q) (C.Label Q) (C.Register Q)

def caller : Lift (fun _ : C.K => Bool) (C.Alphabet Q) C.Λ (C.Label Q) C.σ (C.Register Q) where
  stack := ⟨Sum.inl, Sum.inl_injective⟩
  symbol _ := Equiv.refl _
  label := Sum.inl
  exitLabel := none
  read := Prod.fst
  write w v := (v, w.2)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def callee : Lift Q.Γ (C.Alphabet Q) Q.Λ (C.Label Q) Q.σ (C.Register Q) where
  stack := ⟨fun k => .inr (.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  symbol _ := Equiv.refl _
  label l := .inr (.inl l)
  exitLabel := some (.inr (.inr .finish))
  read v := v.2.1
  write w v := (w.1, v, w.2.2)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def program : C.Label Q → TM2.Stmt (C.Alphabet Q) (C.Label Q) (C.Register Q)
  | .inl l => if l = C.call then .goto (fun _ => .inr (.inr .reverse)) else (C.caller Q).stmt (C.m l)
  | .inr (.inl l) => (C.callee Q).stmt (Q.m l)
  | .inr (.inr .reverse) =>
      .pop (.inl C.arg) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inr ())) (fun w => w.2.2.getD false) (.goto fun _ => .inr (.inr .reverse)))
          (.goto fun _ => .inr (.inr .transfer)))
  | .inr (.inr .transfer) =>
      .pop (.inr (.inr ())) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inl Q.k₀)) (fun w => ei.symm (w.2.2.getD false)) (.goto fun _ => .inr (.inr .transfer)))
          (.goto fun _ => .inr (.inl Q.main)))
  | .inr (.inr .finish) =>
      .pop (.inr (.inl Q.k₁)) (fun w o => (w.1, w.2.1, o.map eo))
        (.push (.inl C.arg) (fun w => w.2.2.getD false)
          (.load (fun w => (w.1, w.2.1, none)) (.goto fun _ => .inl C.resume)))

def compiled : FinTM2 :=
  letI := Q.kFin
  letI := Q.ΛFin
  letI := Q.σFin
  { K := C.Index Q
    Γ := C.Alphabet Q
    Λ := C.Label Q
    σ := C.Register Q
    k₀ := .inl C.k₀
    k₁ := .inl C.k₁
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    main := .inl C.main
    initialState := (C.initialState, Q.initialState, none)
    m := C.program Q ei eo }

def tapes (s : C.K → List Bool) (t : ∀ k, List (Q.Γ k)) (b : List Bool) :
    ∀ j, List (C.Alphabet Q j)
  | .inl k => s k
  | .inr (.inl k) => t k
  | .inr (.inr _) => b

def embed (c : C.Cfg) : C.HostCfg Q :=
  ⟨c.l.map Sum.inl, (c.var, Q.initialState, none), C.tapes Q c.stk (fun _ => []) []⟩

private abbrev Stores := ∀ k, List (Q.Γ k)

@[simp] private theorem tapes_c (s t b k) : C.tapes Q s t b (.inl k) = s k := rfl
@[simp] private theorem tapes_q (s t b k) : C.tapes Q s t b (.inr (.inl k)) = t k := rfl
@[simp] private theorem tapes_b (s t b) : C.tapes Q s t b (.inr (.inr ())) = b := rfl

@[simp] private theorem update_c (s t b k) (xs : List Bool) :
    Function.update (C.tapes Q s t b) (.inl k) xs = C.tapes Q (Function.update s k xs) t b := by
  funext j
  rcases j with i | i | u
  · by_cases h : i = k
    · subst i; simp [Function.update, tapes]
    · simp [Function.update, tapes, h]
  · simp [Function.update, tapes]
  · cases u; simp [Function.update, tapes]

@[simp] private theorem update_q (s t b k) (xs : List (Q.Γ k)) :
    Function.update (C.tapes Q s t b) (.inr (.inl k)) xs = C.tapes Q s (Function.update t k xs) b := by
  funext j
  rcases j with i | i | u
  · simp [Function.update, tapes]
  · by_cases h : i = k
    · subst i; simp [Function.update, tapes]
    · simp [Function.update, tapes, h]
  · cases u; simp [Function.update, tapes]

@[simp] private theorem update_b (s t b) (xs : List Bool) :
    Function.update (C.tapes Q s t b) (.inr (.inr ())) xs = C.tapes Q s t xs := by
  funext j
  rcases j with i | i | u
  · simp [Function.update, tapes]
  · simp [Function.update, tapes]
  · cases u; simp [Function.update, tapes]

private def oneStack {K : Type} [DecidableEq K] (Γ : K → Type) (k : K) (xs : List (Γ k)) :
    ∀ j, List (Γ j) := Function.update (fun j => ([] : List (Γ j))) k xs

private def stage (l : C.Label Q) (v : C.σ) (o : Option Bool) (s : C.K → List Bool)
    (t : Stores Q) (b : List Bool) : C.HostCfg Q :=
  ⟨some l, (v, Q.initialState, o), C.tapes Q s t b⟩

private def Exact (a b : C.HostCfg Q) (t : ℕ) : Prop :=
  (flip bind (TM2.step (C.program Q ei eo)))^[t] (some a) = some b

private theorem next {a b d t} (ab : TM2.step (C.program Q ei eo) a = some b)
    (bd : C.Exact Q ei eo b d t) : C.Exact Q ei eo a d (t+1) := by
  unfold Exact at *
  rw [Function.iterate_succ_apply]
  change (flip bind (TM2.step (C.program Q ei eo)))^[t] (TM2.step (C.program Q ei eo) a) = some d
  rwa [ab]

private theorem one {a b} (ab : TM2.step (C.program Q ei eo) a = some b) : C.Exact Q ei eo a b 1 := ab

private theorem join {a b d t u} (ab : C.Exact Q ei eo a b t) (bd : C.Exact Q ei eo b d u) :
    C.Exact Q ei eo a d (u+t) := by
  unfold Exact at *
  rw [Function.iterate_add_apply, ab, bd]

private theorem reverse_run (v : C.σ) (s : C.K → List Bool) (xs bs : List Bool) (o : Option Bool) :
    C.Exact Q ei eo
      (C.stage Q (.inr (.inr .reverse)) v o (Function.update s C.arg xs) (fun _ => []) bs)
      (C.stage Q (.inr (.inr .transfer)) v none (Function.update s C.arg []) (fun _ => []) (xs.reverse ++ bs))
      (xs.length+1) := by
  induction xs generalizing bs o with
  | nil => apply C.one; simp [stage, program, TM2.stepAux]
  | cons a xs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (C.next Q ei eo (a := C.stage Q (.inr (.inr .reverse)) v o (Function.update s C.arg (a::xs)) (fun _ => []) bs)
        (by simp [stage, program, TM2.stepAux]) (ih (a::bs) (some a)))

private theorem transfer_run (v : C.σ) (s : C.K → List Bool) (bs : List Bool)
    (xs : List (Q.Γ Q.k₀)) (o : Option Bool) :
    C.Exact Q ei eo
      (C.stage Q (.inr (.inr .transfer)) v o s (oneStack Q.Γ Q.k₀ xs) bs)
      (C.stage Q (.inr (.inl Q.main)) v none s (oneStack Q.Γ Q.k₀ (bs.reverse.map ei.symm ++ xs)) [])
      (bs.length+1) := by
  induction bs generalizing xs o with
  | nil => apply C.one; simp [stage, program, TM2.stepAux]
  | cons a bs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using
      (C.next Q ei eo (a := C.stage Q (.inr (.inr .transfer)) v o s (oneStack Q.Γ Q.k₀ xs) (a::bs))
        (by simp [stage, program, TM2.stepAux, oneStack]) (ih (ei.symm a::xs) (some a)))

private theorem caller_match (c : C.Cfg) : (C.caller Q).Matches
    (C.initialState, Q.initialState, none) (fun _ => []) c (C.embed Q c) := by
  refine ⟨?_, rfl, ⟨?_, ?_⟩⟩
  · change c.l.map Sum.inl = (C.caller Q).mapLabel c.l
    cases c.l <;> rfl
  · intro k
    change c.stk k = (c.stk k).map id
    simp
  · rintro (k | k | u) h
    · exact False.elim (h k rfl)
    · rfl
    · cases u; rfl

private theorem ordinary_run {c d : C.Cfg} (hc : c.l ≠ some C.call) (hs : TM2.step C.m c = some d) :
    C.Exact Q ei eo (C.embed Q c) (C.embed Q d) 1 := by
  rcases c with ⟨_ | l, v, s⟩
  · contradiction
  · have hl : l ≠ C.call := fun h => hc (congrArg some h)
    have hd : TM2.stepAux (C.m l) v s = d := Option.some.inj hs
    subst d
    have hmatch := (C.caller Q).stepAux_stmt (C.m l) (C.initialState, Q.initialState, none)
      (fun _ => []) v s (C.tapes Q s (fun _ => []) []) (C.caller_match Q ⟨some l, v, s⟩).stack_eq
    apply C.one
    change some (TM2.stepAux (C.program Q ei eo (.inl l)) _ _) = _
    rw [show C.program Q ei eo (.inl l) = (C.caller Q).stmt (C.m l) by simp [program, hl]]
    exact congrArg some (hmatch.unique _ (C.caller_match Q _))

private def embedQuery (v : C.σ) (s : C.K → List Bool) (d : Q.Cfg) : C.HostCfg Q :=
  ⟨(C.callee Q).mapLabel d.l, (v, d.var, none), C.tapes Q s d.stk []⟩

private theorem callee_match (v : C.σ) (s : C.K → List Bool) (d : Q.Cfg) :
    (C.callee Q).Matches (v, Q.initialState, none) (C.tapes Q s (fun _ => []) []) d (C.embedQuery Q v s d) := by
  refine ⟨rfl, rfl, ⟨?_, ?_⟩⟩
  · intro k
    change d.stk k = (d.stk k).map id
    simp
  · rintro (k | k | u) h
    · rfl
    · exact False.elim (h k rfl)
    · cases u; rfl

private theorem init_tapes (T : FinTM2) (xs : List (T.Γ T.k₀)) :
    (initList T xs).stk = oneStack T.Γ T.k₀ xs := by
  funext j
  by_cases h : j = T.k₀
  · subst j; simp [initList, oneStack, Function.update]
  · simp [initList, oneStack, Function.update, h]

private theorem halt_tapes (T : FinTM2) (xs : List (T.Γ T.k₁)) :
    (haltList T xs).stk = oneStack T.Γ T.k₁ xs := by
  funext j
  by_cases h : j = T.k₁
  · subst j; simp [haltList, oneStack, Function.update]
  · simp [haltList, oneStack, Function.update, h]

private theorem nil_stack {K : Type} [DecidableEq K] (Γ : K → Type) (k : K) :
    oneStack Γ k [] = (fun _ => []) := by
  funext j
  by_cases h : j = k
  · subst j; simp [oneStack]
  · simp [oneStack, h]

private theorem start_call (v : C.σ) (s : C.K → List Bool) (w : List Bool) (harg : s C.arg = w) :
    C.Exact Q ei eo (C.embed Q ⟨some C.call, v, s⟩)
      (C.embedQuery Q v (Function.update s C.arg []) (initList Q (w.map ei.symm))) (2 * w.length + 3) := by
  have hrev := C.reverse_run Q ei eo v s w [] none
  have htrans := C.transfer_run Q ei eo v (Function.update s C.arg []) w.reverse [] none
  have hstart : Function.update s C.arg w = s := by rw [← harg]; exact Function.update_eq_self _ _
  rw [hstart, List.append_nil] at hrev
  rw [List.reverse_reverse, List.append_nil, nil_stack, List.length_reverse] at htrans
  have henter := C.one Q ei eo (a := C.embed Q ⟨some C.call, v, s⟩)
    (b := C.stage Q (.inr (.inr .reverse)) v none s (fun _ => []) []) (by simp [embed, stage, program, TM2.stepAux])
  have hs := C.join Q ei eo (C.join Q ei eo henter hrev) htrans
  convert hs using 1
  · unfold embedQuery stage
    rw [init_tapes]
    rfl
  · omega

private theorem finish_call (v : C.σ) (s : C.K → List Bool) (r : Bool) :
    C.Exact Q ei eo
      (C.embedQuery Q v (Function.update s C.arg []) (haltList Q [eo.symm r]))
      (C.embed Q ⟨some C.resume, v, Function.update s C.arg [r]⟩) 1 := by
  apply C.one
  unfold embedQuery embed
  rw [halt_tapes]
  change some (TM2.stepAux (C.program Q ei eo (.inr (.inr .finish)))
    (v, Q.initialState, none)
    (C.tapes Q (Function.update s C.arg []) (oneStack Q.Γ Q.k₁ [eo.symm r]) [])) = _
  simp [program, TM2.stepAux, oneStack]

private theorem call_run (v : C.σ) (s : C.K → List Bool) (w : List Bool) (r : Bool) (t : ℕ)
    (harg : s C.arg = w) (oracleRun : TM2OutputsInTime Q (w.map ei.symm) (some [eo.symm r]) t) :
    ∃ k ≤ t + 2*w.length + 4, C.Exact Q ei eo (C.embed Q ⟨some C.call, v, s⟩)
      (C.embed Q ⟨some C.resume, v, Function.update s C.arg [r]⟩) k := by
  let cleared := Function.update s C.arg []
  let middle := (C.callee Q).evalsToInTime (p := Q.m) (P := C.program Q ei eo) (fun _ => rfl)
    (C.callee_match Q v cleared (initList Q (w.map ei.symm)))
    (C.callee_match Q v cleared (haltList Q [eo.symm r])) oracleRun
  have hmiddle : C.Exact Q ei eo (C.embedQuery Q v cleared (initList Q (w.map ei.symm)))
      (C.embedQuery Q v cleared (haltList Q [eo.symm r])) middle.steps := middle.evals_in_steps
  have h := C.join Q ei eo (C.join Q ei eo (C.start_call Q ei eo v s w harg) hmiddle) (C.finish_call Q ei eo v s r)
  exact ⟨_, by have := middle.steps_le_m; omega, h⟩

private theorem simulate {A : Type} {encode : A → List Bool} {query : A → Bool} {cost : ℕ → ℕ}
    (oracleRun : ∀ x, TM2OutputsInTime Q ((encode x).map ei.symm) (some [eo.symm (query x)]) (cost (encode x).length))
    {a b : C.Cfg} {t : ℕ} (run : C.Run encode query cost a b t) :
    ∃ k ≤ t, C.Exact Q ei eo (C.embed Q a) (C.embed Q b) k := by
  induction run with
  | refl a => exact ⟨0, Nat.le_refl _, rfl⟩
  | normal hc hs => exact ⟨1, Nat.le_refl _, C.ordinary_run Q ei eo hc hs⟩
  | oracle x v s h => exact C.call_run Q ei eo v s _ _ _ h (oracleRun x)
  | trans _ _ ih ih' =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨j, hj, h'⟩ := ih'
    exact ⟨j+k, by omega, C.join Q ei eo h h'⟩
  | mono _ hle ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨k, hk.trans hle, h⟩

private theorem singleCaller (k : C.K) (xs : List Bool) :
    C.tapes Q (oneStack (fun _ : C.K => Bool) k xs) (fun _ => []) [] =
      oneStack (C.Alphabet Q) (.inl k) xs := by
  have empty : C.tapes Q (fun _ => []) (fun _ => []) [] = (fun _ => []) := by
    funext j
    rcases j with i | i | u <;> rfl
  unfold oneStack
  rw [← update_c, empty]

private theorem embed_init (xs : List Bool) : C.embed Q (initList C.tm xs) =
    initList (C.compiled Q ei eo) xs := by
  apply congrArg (fun s => (⟨some (.inl C.main), (C.initialState, Q.initialState, none), s⟩ : C.HostCfg Q))
  change C.tapes Q (initList C.tm xs).stk (fun _ => []) [] = (initList (C.compiled Q ei eo) xs).stk
  exact (congrArg (fun s => C.tapes Q s (fun _ => []) []) (init_tapes C.tm xs)).trans
    ((C.singleCaller Q C.k₀ xs).trans (init_tapes (C.compiled Q ei eo) xs).symm)

private theorem embed_halt (xs : List Bool) : C.embed Q (haltList C.tm xs) =
    haltList (C.compiled Q ei eo) xs := by
  apply congrArg (fun s => (⟨none, (C.initialState, Q.initialState, none), s⟩ : C.HostCfg Q))
  change C.tapes Q (haltList C.tm xs).stk (fun _ => []) [] = (haltList (C.compiled Q ei eo) xs).stk
  exact (congrArg (fun s => C.tapes Q s (fun _ => []) []) (halt_tapes C.tm xs)).trans
    ((C.singleCaller Q C.k₁ xs).trans (halt_tapes (C.compiled Q ei eo) xs).symm)

/-- Any valid time-budgeted oracle program executes on a standard finite TM2 machine.
The caller's workspace survives every call and all callee workspace is cleared before resuming. -/
theorem compile_run {A : Type} {encode : A → List Bool} {query : A → Bool} {cost : ℕ → ℕ}
    (oracleRun : ∀ x, TM2OutputsInTime Q ((encode x).map ei.symm) (some [eo.symm (query x)]) (cost (encode x).length))
    {input output : List Bool} {t : ℕ}
    (run : C.Run encode query cost (initList C.tm input) (haltList C.tm output) t) :
    Nonempty (TM2OutputsInTime (C.compiled Q ei eo) input (some output) t) := by
  obtain ⟨k, hk, h⟩ := C.simulate Q ei eo oracleRun run
  unfold Exact at h
  rw [embed_init C Q ei eo, embed_halt C Q ei eo] at h
  exact ⟨⟨⟨k, h⟩, hk⟩⟩

end OracleProgram
end FactorOracleMachine

/- Output and stack growth bounds for the finite multitape machine used by `IsPolyTime`. -/

namespace FactorMachineBound

open Turing ComplexityTheory BitstringEncoding

private def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

private theorem stepAux_bound {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushes]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases heq : j = k
    · subst j
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    · simp [Function.update_of_ne heq] at h
      omega
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, pushes]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases heq : j = k
    · subst j
      simpa only [Function.update_self] using h.trans
        (Nat.add_le_add_right (by simp) (pushes q))
    · simpa [Function.update_of_ne heq] using h
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases he : f v <;> simp only [TM2.stepAux, he, cond_true, cond_false, pushes]
    · exact (ihr v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihq v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]

private def growth (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup fun l => pushes (M.m l)

private theorem step_bound (M : FinTM2) (x y : M.Cfg) (j : M.K) (h : M.step x = some y) :
    (y.stk j).length ≤ (x.stk j).length + growth M := by
  let _ := M.ΛFin
  rcases x with ⟨_ | l, v, S⟩
  · contradiction
  · change some (TM2.stepAux (M.m l) v S) = some y at h
    cases h
    exact (stepAux_bound (M.m l) v S j).trans
      (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushes (M.m l)) (Finset.mem_univ l)) _)

private def stackLength (M : FinTM2) (j : M.K) : Option M.Cfg → ℕ
  | none => 0
  | some c => (c.stk j).length

private theorem iterate_bound (M : FinTM2) (j : M.K) (x : Option M.Cfg) (t : ℕ) :
    stackLength M j ((flip bind M.step)^[t] x) ≤ stackLength M j x + t * growth M := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Nat.succ_mul]
    have hs : stackLength M j ((flip bind M.step) x) ≤ stackLength M j x + growth M := by
      cases x with
      | none => exact Nat.zero_le _
      | some c =>
        change stackLength M j (M.step c) ≤ _
        cases he : M.step c with
        | none => exact Nat.zero_le _
        | some c' => exact step_bound M c c' j he
    have h := ih ((flip bind M.step) x)
    omega

/-- A machine can grow any designated output by only a constant number of cells per step. -/
theorem output_length_le (M : FinTM2) : ∃ c : ℕ,
    ∀ (input : List (M.Γ M.k₀)) (output : List (M.Γ M.k₁)) (t : ℕ),
      TM2OutputsInTime M input (some output) t → output.length ≤ input.length + t * c := by
  refine ⟨growth M, ?_⟩
  intro input output t h
  have hbound := iterate_bound M M.k₁ (some (initList M input)) h.steps
  rw [h.evals_in_steps] at hbound
  have hin (k : M.K) : ((initList M input).stk k).length ≤ input.length := by
    by_cases he : k = M.k₀
    · subst k
      simp [initList]
    · simp [initList, he]
  change ((haltList M output).stk M.k₁).length ≤ _ at hbound
  simpa [haltList] using hbound.trans (Nat.add_le_add (hin M.k₁) (Nat.mul_le_mul_right _ h.steps_le_m))

/-- A polynomial-time computation has polynomially bounded encoded outputs. -/
theorem polytime_output_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : ∃ p : Polynomial ℕ,
    ∀ a, (bitEncode (f a)).length ≤ p.eval (bitEncode a).length := by
  obtain ⟨D⟩ := hf
  obtain ⟨c, hc⟩ := output_length_le D.tm
  refine ⟨Polynomial.X + D.time * Polynomial.C c, ?_⟩
  intro a
  have h := hc _ _ _ (D.outputsFun a)
  simpa [bitEncode] using h

end FactorMachineBound

/- Clocked finite-stack callers with word-valued subroutines on canonical bitstring encodings.
A call moves the input and result through a temporary stack to preserve their bit order. -/

namespace FactorWordOracle

open FactorOracleMachine Turing FactorMachineLift StateTransition

variable (C : OracleProgram)

/-- An atomic call can be used only with a validly encoded argument. -/
inductive Run {A B : Type} (encode : A → List Bool) (encodeOut : B → List Bool) (query : A → B) (cost : ℕ → ℕ) :
    C.Cfg → C.Cfg → ℕ → Prop
  | refl (c) : Run encode encodeOut query cost c c 0
  | normal {c d} (hc : c.l ≠ some C.call) (hs : TM2.step C.m c = some d) : Run encode encodeOut query cost c d 1
  | oracle (x : A) (v : C.σ) (s : C.K → List Bool) (h : s C.arg = encode x) :
      Run encode encodeOut query cost ⟨some C.call, v, s⟩
        ⟨some C.resume, v, Function.update s C.arg (encodeOut (query x))⟩
        (cost (encode x).length)
  | trans {a b c t u} : Run encode encodeOut query cost a b t → Run encode encodeOut query cost b c u →
      Run encode encodeOut query cost a c (t + u)
  | mono {a b t u} : Run encode encodeOut query cost a b t → t ≤ u → Run encode encodeOut query cost a b u

inductive Phase | reverse | transfer | collect | deliver deriving DecidableEq
instance : Fintype Phase := ⟨{.reverse, .transfer, .collect, .deliver}, by intro p; cases p <;> simp⟩

variable (Q : FinTM2) (ei : Q.Γ Q.k₀ ≃ Bool) (eo : Q.Γ Q.k₁ ≃ Bool)

abbrev Label := C.Λ ⊕ (Q.Λ ⊕ Phase)
abbrev HostCfg := TM2.Cfg (C.Alphabet Q) (Label C Q) (C.Register Q)

def caller : Lift (fun _ : C.K => Bool) (C.Alphabet Q) C.Λ (Label C Q) C.σ (C.Register Q) where
  stack := ⟨Sum.inl, Sum.inl_injective⟩
  symbol _ := Equiv.refl _
  label := Sum.inl
  exitLabel := none
  read := Prod.fst
  write w v := (v, w.2)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def callee : Lift Q.Γ (C.Alphabet Q) Q.Λ (Label C Q) Q.σ (C.Register Q) where
  stack := ⟨fun k => .inr (.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  symbol _ := Equiv.refl _
  label l := .inr (.inl l)
  exitLabel := some (.inr (.inr .collect))
  read v := v.2.1
  write w v := (w.1, v, w.2.2)
  read_write _ _ := rfl
  write_write _ _ _ := rfl

def program : Label C Q → TM2.Stmt (C.Alphabet Q) (Label C Q) (C.Register Q)
  | .inl l => if l = C.call then .goto (fun _ => .inr (.inr .reverse)) else (caller C Q).stmt (C.m l)
  | .inr (.inl l) => (callee C Q).stmt (Q.m l)
  | .inr (.inr .reverse) =>
      .pop (.inl C.arg) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inr ())) (fun w => w.2.2.getD false) (.goto fun _ => .inr (.inr .reverse)))
          (.goto fun _ => .inr (.inr .transfer)))
  | .inr (.inr .transfer) =>
      .pop (.inr (.inr ())) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inl Q.k₀)) (fun w => ei.symm (w.2.2.getD false)) (.goto fun _ => .inr (.inr .transfer)))
          (.goto fun _ => .inr (.inl Q.main)))
  | .inr (.inr .collect) =>
      .pop (.inr (.inl Q.k₁)) (fun w o => (w.1, w.2.1, o.map eo))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inr (.inr ())) (fun w => w.2.2.getD false) (.goto fun _ => .inr (.inr .collect)))
          (.goto fun _ => .inr (.inr .deliver)))
  | .inr (.inr .deliver) =>
      .pop (.inr (.inr ())) (fun w o => (w.1, w.2.1, o))
        (.branch (fun w => w.2.2.isSome)
          (.push (.inl C.arg) (fun w => w.2.2.getD false) (.goto fun _ => .inr (.inr .deliver)))
          (.goto fun _ => .inl C.resume))

def compiled : FinTM2 :=
  letI := Q.kFin
  letI := Q.ΛFin
  letI := Q.σFin
  { K := C.Index Q
    Γ := C.Alphabet Q
    Λ := Label C Q
    σ := C.Register Q
    k₀ := .inl C.k₀
    k₁ := .inl C.k₁
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    main := .inl C.main
    initialState := (C.initialState, Q.initialState, none)
    m := program C Q ei eo }

def embed (c : C.Cfg) : HostCfg C Q :=
  ⟨c.l.map Sum.inl, (c.var, Q.initialState, none), C.tapes Q c.stk (fun _ => []) []⟩

private abbrev Stores := ∀ k, List (Q.Γ k)

private def oneStack {K : Type} [DecidableEq K] (Γ : K → Type) (k : K) (xs : List (Γ k)) :
    ∀ j, List (Γ j) := Function.update (fun j => ([] : List (Γ j))) k xs

private def stage (l : Label C Q) (v : C.σ) (o : Option Bool) (s : C.K → List Bool)
    (t : Stores Q) (b : List Bool) : HostCfg C Q :=
  ⟨some l, (v, Q.initialState, o), C.tapes Q s t b⟩

private def Exact (a b : HostCfg C Q) (t : ℕ) : Prop :=
  (flip bind (TM2.step (program C Q ei eo)))^[t] (some a) = some b

private theorem next {a b d t} (ab : TM2.step (program C Q ei eo) a = some b)
    (bd : Exact C Q ei eo b d t) : Exact C Q ei eo a d (t+1) := by
  unfold Exact at *
  rw [Function.iterate_succ_apply]
  change (flip bind (TM2.step (program C Q ei eo)))^[t] (TM2.step (program C Q ei eo) a) = some d
  rwa [ab]

private theorem one {a b} (ab : TM2.step (program C Q ei eo) a = some b) : Exact C Q ei eo a b 1 := ab

private theorem join {a b d t u} (ab : Exact C Q ei eo a b t) (bd : Exact C Q ei eo b d u) :
    Exact C Q ei eo a d (u+t) := by
  unfold Exact at *
  rw [Function.iterate_add_apply, ab, bd]

private theorem reverse_run (v : C.σ) (s : C.K → List Bool) (xs bs : List Bool) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .reverse)) v o (Function.update s C.arg xs) (fun _ => []) bs)
      (stage C Q (.inr (.inr .transfer)) v none (Function.update s C.arg []) (fun _ => []) (xs.reverse ++ bs))
      (xs.length+1) := by
  induction xs generalizing bs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux]
  | cons a xs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .reverse)) v o (Function.update s C.arg (a::xs)) (fun _ => []) bs)
        (by simp [stage, program, TM2.stepAux]) (ih (a::bs) (some a)))

private theorem transfer_run (v : C.σ) (s : C.K → List Bool) (bs : List Bool)
    (xs : List (Q.Γ Q.k₀)) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .transfer)) v o s (oneStack Q.Γ Q.k₀ xs) bs)
      (stage C Q (.inr (.inl Q.main)) v none s (oneStack Q.Γ Q.k₀ (bs.reverse.map ei.symm ++ xs)) [])
      (bs.length+1) := by
  induction bs generalizing xs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux]
  | cons a bs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .transfer)) v o s (oneStack Q.Γ Q.k₀ xs) (a::bs))
        (by simp [stage, program, TM2.stepAux, oneStack]) (ih (ei.symm a::xs) (some a)))

private theorem caller_match (c : C.Cfg) : (caller C Q).Matches
    (C.initialState, Q.initialState, none) (fun _ => []) c (embed C Q c) := by
  refine ⟨?_, rfl, ⟨?_, ?_⟩⟩
  · change c.l.map Sum.inl = (caller C Q).mapLabel c.l
    cases c.l <;> rfl
  · intro k
    change c.stk k = (c.stk k).map id
    simp
  · rintro (k | k | u) h
    · exact False.elim (h k rfl)
    · rfl
    · cases u; rfl

private theorem ordinary_run {c d : C.Cfg} (hc : c.l ≠ some C.call) (hs : TM2.step C.m c = some d) :
    Exact C Q ei eo (embed C Q c) (embed C Q d) 1 := by
  rcases c with ⟨_ | l, v, s⟩
  · contradiction
  · have hl : l ≠ C.call := fun h => hc (congrArg some h)
    have hd : TM2.stepAux (C.m l) v s = d := Option.some.inj hs
    subst d
    have hmatch := (caller C Q).stepAux_stmt (C.m l) (C.initialState, Q.initialState, none)
      (fun _ => []) v s (C.tapes Q s (fun _ => []) []) (caller_match C Q ⟨some l, v, s⟩).stack_eq
    apply one C
    change some (TM2.stepAux (program C Q ei eo (.inl l)) _ _) = _
    rw [show program C Q ei eo (.inl l) = (caller C Q).stmt (C.m l) by simp [program, hl]]
    exact congrArg some (hmatch.unique _ (caller_match C Q _))

private def embedQuery (v : C.σ) (s : C.K → List Bool) (d : Q.Cfg) : HostCfg C Q :=
  ⟨(callee C Q).mapLabel d.l, (v, d.var, none), C.tapes Q s d.stk []⟩

private theorem callee_match (v : C.σ) (s : C.K → List Bool) (d : Q.Cfg) :
    (callee C Q).Matches (v, Q.initialState, none) (C.tapes Q s (fun _ => []) []) d (embedQuery C Q v s d) := by
  refine ⟨rfl, rfl, ⟨?_, ?_⟩⟩
  · intro k
    change d.stk k = (d.stk k).map id
    simp
  · rintro (k | k | u) h
    · rfl
    · exact False.elim (h k rfl)
    · cases u; rfl

private theorem init_tapes (T : FinTM2) (xs : List (T.Γ T.k₀)) :
    (initList T xs).stk = oneStack T.Γ T.k₀ xs := by
  funext j
  by_cases h : j = T.k₀
  · subst j; simp [initList, oneStack, Function.update]
  · simp [initList, oneStack, Function.update, h]

private theorem halt_tapes (T : FinTM2) (xs : List (T.Γ T.k₁)) :
    (haltList T xs).stk = oneStack T.Γ T.k₁ xs := by
  funext j
  by_cases h : j = T.k₁
  · subst j; simp [haltList, oneStack, Function.update]
  · simp [haltList, oneStack, Function.update, h]

private theorem nil_stack {K : Type} [DecidableEq K] (Γ : K → Type) (k : K) :
    oneStack Γ k [] = (fun _ => []) := by
  funext j
  by_cases h : j = k
  · subst j; simp [oneStack]
  · simp [oneStack, h]

private theorem start_call (v : C.σ) (s : C.K → List Bool) (w : List Bool) (harg : s C.arg = w) :
    Exact C Q ei eo (embed C Q ⟨some C.call, v, s⟩)
      (embedQuery C Q v (Function.update s C.arg []) (initList Q (w.map ei.symm))) (2 * w.length + 3) := by
  have hrev := reverse_run C Q ei eo v s w [] none
  have htrans := transfer_run C Q ei eo v (Function.update s C.arg []) w.reverse [] none
  have hstart : Function.update s C.arg w = s := by rw [← harg]; exact Function.update_eq_self _ _
  rw [hstart, List.append_nil] at hrev
  rw [List.reverse_reverse, List.append_nil, nil_stack, List.length_reverse] at htrans
  have henter := one C Q ei eo (a := embed C Q ⟨some C.call, v, s⟩)
    (b := stage C Q (.inr (.inr .reverse)) v none s (fun _ => []) []) (by simp [embed, stage, program, TM2.stepAux])
  have hs := join C Q ei eo (join C Q ei eo henter hrev) htrans
  convert hs using 1
  · unfold embedQuery stage
    rw [init_tapes]
    rfl
  · omega

private theorem collect_run (v : C.σ) (s : C.K → List Bool) (xs bs : List Bool) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .collect)) v o s (oneStack Q.Γ Q.k₁ (xs.map eo.symm)) bs)
      (stage C Q (.inr (.inr .deliver)) v none s (oneStack Q.Γ Q.k₁ []) (xs.reverse ++ bs))
      (xs.length + 1) := by
  induction xs generalizing bs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux, oneStack]
  | cons a xs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .collect)) v o s (oneStack Q.Γ Q.k₁ ((a::xs).map eo.symm)) bs)
        (by simp [stage, program, TM2.stepAux, oneStack]) (ih (a::bs) (some a)))

private theorem deliver_run (v : C.σ) (s : C.K → List Bool) (bs xs : List Bool) (o : Option Bool) :
    Exact C Q ei eo
      (stage C Q (.inr (.inr .deliver)) v o (Function.update s C.arg xs) (fun _ => []) bs)
      (embed C Q ⟨some C.resume, v, Function.update s C.arg (bs.reverse ++ xs)⟩)
      (bs.length + 1) := by
  induction bs generalizing xs o with
  | nil => apply one C; simp [stage, program, TM2.stepAux, embed]
  | cons a bs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (next C Q ei eo (a := stage C Q (.inr (.inr .deliver)) v o (Function.update s C.arg xs) (fun _ => []) (a::bs))
        (by simp [stage, program, TM2.stepAux]) (ih (a::xs) (some a)))

private theorem finish_call (v : C.σ) (s : C.K → List Bool) (r : List Bool) :
    Exact C Q ei eo
      (embedQuery C Q v (Function.update s C.arg []) (haltList Q (r.map eo.symm)))
      (embed C Q ⟨some C.resume, v, Function.update s C.arg r⟩) (2*r.length + 2) := by
  have hcollect := collect_run C Q ei eo v (Function.update s C.arg []) r [] none
  have hdeliver := deliver_run C Q ei eo v s r.reverse [] none
  rw [List.append_nil, nil_stack] at hcollect
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hdeliver
  have h := join C Q ei eo hcollect hdeliver
  convert h using 1
  · unfold embedQuery stage
    rw [halt_tapes]
    rfl
  · omega

private theorem call_run (v : C.σ) (s : C.K → List Bool) (w : List Bool) (r : List Bool) (t : ℕ)
    (harg : s C.arg = w) (oracleRun : TM2OutputsInTime Q (w.map ei.symm) (some (r.map eo.symm)) t) :
    ∃ k ≤ t + 2*w.length + 2*r.length + 5, Exact C Q ei eo (embed C Q ⟨some C.call, v, s⟩)
      (embed C Q ⟨some C.resume, v, Function.update s C.arg r⟩) k := by
  let cleared := Function.update s C.arg []
  let middle := (callee C Q).evalsToInTime (p := Q.m) (P := program C Q ei eo) (fun _ => rfl)
    (callee_match C Q v cleared (initList Q (w.map ei.symm)))
    (callee_match C Q v cleared (haltList Q (r.map eo.symm))) oracleRun
  have hmiddle : Exact C Q ei eo (embedQuery C Q v cleared (initList Q (w.map ei.symm)))
      (embedQuery C Q v cleared (haltList Q (r.map eo.symm))) middle.steps := middle.evals_in_steps
  have h := join C Q ei eo (join C Q ei eo (start_call C Q ei eo v s w harg) hmiddle) (finish_call C Q ei eo v s r)
  exact ⟨_, by have := middle.steps_le_m; omega, h⟩

private theorem simulate {A B : Type} {encode : A → List Bool} {encodeOut : B → List Bool} {query : A → B} {cost time : ℕ → ℕ}
    (oracleRun : ∀ x, TM2OutputsInTime Q ((encode x).map ei.symm) (some ((encodeOut (query x)).map eo.symm)) (time (encode x).length))
    (hcost : ∀ x, time (encode x).length + 2 * (encode x).length + 2 * (encodeOut (query x)).length + 5 ≤ cost (encode x).length)
    {a b : C.Cfg} {t : ℕ} (run : Run C encode encodeOut query cost a b t) :
    ∃ k ≤ t, Exact C Q ei eo (embed C Q a) (embed C Q b) k := by
  induction run with
  | refl a => exact ⟨0, Nat.le_refl _, rfl⟩
  | normal hc hs => exact ⟨1, Nat.le_refl _, ordinary_run C Q ei eo hc hs⟩
  | oracle x v s h =>
    obtain ⟨k, hk, steps⟩ := call_run C Q ei eo v s _ _ _ h (oracleRun x)
    exact ⟨k, hk.trans (hcost x), steps⟩
  | trans _ _ ih ih' =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨j, hj, h'⟩ := ih'
    exact ⟨j+k, by omega, join C Q ei eo h h'⟩
  | mono _ hle ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨k, hk.trans hle, h⟩

private theorem singleCaller (k : C.K) (xs : List Bool) :
    C.tapes Q (oneStack (fun _ : C.K => Bool) k xs) (fun _ => []) [] =
      oneStack (C.Alphabet Q) (.inl k) xs := by
  have empty : C.tapes Q (fun _ => []) (fun _ => []) [] = (fun _ => []) := by
    funext j
    rcases j with i | i | u <;> rfl
  unfold oneStack
  have hu := show Function.update (C.tapes Q (fun _ => []) (fun _ => []) []) (.inl k) xs =
      C.tapes Q (Function.update (fun _ => []) k xs) (fun _ => []) [] by simp
  simpa only [empty] using hu.symm

private theorem embed_init (xs : List Bool) : embed C Q (initList C.tm xs) =
    initList (compiled C Q ei eo) xs := by
  apply congrArg (fun s => (⟨some (.inl C.main), (C.initialState, Q.initialState, none), s⟩ : HostCfg C Q))
  change C.tapes Q (initList C.tm xs).stk (fun _ => []) [] = (initList (compiled C Q ei eo) xs).stk
  exact (congrArg (fun s => C.tapes Q s (fun _ => []) []) (init_tapes C.tm xs)).trans
    ((singleCaller C Q C.k₀ xs).trans (init_tapes (compiled C Q ei eo) xs).symm)

private theorem embed_halt (xs : List Bool) : embed C Q (haltList C.tm xs) =
    haltList (compiled C Q ei eo) xs := by
  apply congrArg (fun s => (⟨none, (C.initialState, Q.initialState, none), s⟩ : HostCfg C Q))
  change C.tapes Q (haltList C.tm xs).stk (fun _ => []) [] = (haltList (compiled C Q ei eo) xs).stk
  exact (congrArg (fun s => C.tapes Q s (fun _ => []) []) (halt_tapes C.tm xs)).trans
    ((singleCaller C Q C.k₁ xs).trans (halt_tapes (compiled C Q ei eo) xs).symm)

/-- Any valid time-budgeted oracle program executes on a standard finite TM2 machine.
The caller's workspace survives every call and all callee workspace is cleared before resuming. -/
theorem compile_run {A B : Type} {encode : A → List Bool} {encodeOut : B → List Bool} {query : A → B} {cost time : ℕ → ℕ}
    (oracleRun : ∀ x, TM2OutputsInTime Q ((encode x).map ei.symm) (some ((encodeOut (query x)).map eo.symm)) (time (encode x).length))
    (hcost : ∀ x, time (encode x).length + 2 * (encode x).length + 2 * (encodeOut (query x)).length + 5 ≤ cost (encode x).length)
    {input output : List Bool} {t : ℕ}
    (run : Run C encode encodeOut query cost (initList C.tm input) (haltList C.tm output) t) :
    Nonempty (TM2OutputsInTime (compiled C Q ei eo) input (some output) t) := by
  obtain ⟨k, hk, h⟩ := simulate C Q ei eo oracleRun hcost run
  unfold Exact at h
  rw [embed_init C Q ei eo, embed_halt C Q ei eo] at h
  exact ⟨⟨⟨k, h⟩, hk⟩⟩

open ComplexityTheory BitstringEncoding

/-- A polynomial-time word-valued oracle can be substituted into any caller that runs
in polynomial time for every polynomial charge on the bit length of each query.
The charge used by the compiler also pays for copying the full result. -/
theorem polytime_from_runs {A B X Y : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding X] [BitstringEncoding Y] (C : OracleProgram) (q : A → B) (f : X → Y)
    (hq : IsPolyTime q)
    (runs : ∀ charge : Polynomial ℕ, ∃ total : Polynomial ℕ, ∀ x,
      Run C bitEncode bitEncode q charge.eval (initList C.tm (bitEncode x))
        (haltList C.tm (bitEncode (f x))) (total.eval (bitEncode x).length)) : IsPolyTime f := by
  obtain ⟨outputBound, hsize⟩ := FactorMachineBound.polytime_output_bound hq
  obtain ⟨Q⟩ := hq
  let charge : Polynomial ℕ := Q.time + 2 * Polynomial.X + 2 * outputBound + 5
  have budget (x : A) : Q.time.eval (bitEncode x).length + 2 * (bitEncode x).length +
      2 * (bitEncode (q x)).length + 5 ≤ charge.eval (bitEncode x).length := by
    have h := hsize x
    simp [charge]
    omega
  obtain ⟨total, run⟩ := runs charge
  refine ⟨{ tm := compiled C Q.tm Q.inputAlphabet Q.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := total
            outputsFun := fun x => ?_ }⟩
  let out := Classical.choice (compile_run C Q.tm Q.inputAlphabet Q.outputAlphabet
    (encode := bitEncode) (encodeOut := bitEncode) (query := q) (time := Q.time.eval)
    Q.outputsFun budget (run x))
  change TM2OutputsInTime (compiled C Q.tm Q.inputAlphabet Q.outputAlphabet) ((bitEncode x).map id)
    (some ((bitEncode (f x)).map id)) (total.eval (bitEncode x).length)
  erw [List.map_id, List.map_id]
  exact out

end FactorWordOracle

/- A finite-stack machine that queries a predicate on successive binary suffixes of the cutoff. -/

namespace FactorHalvingController

open Turing Turing.TM2 BitstringEncoding Computability FactorOracleMachine

inductive Stack | io | arg | saved | tmp deriving DecidableEq
inductive Label | parse | saveB | restoreB | writeN | restoreN | ask | resume
  | cleanB (out : Bool) | cleanN (out : Bool) deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.io,.arg,.saved,.tmp] (by intro k; cases k <;> decide)
instance : Fintype Label := Fintype.ofList
  [.parse,.saveB,.restoreB,.writeN,.restoreN,.ask,.resume,.cleanB false,.cleanB true,
    .cleanN false,.cleanN true]
  (by intro l; cases l <;> first | decide | (rename_i b; cases b <;> decide))

abbrev Code := Stmt (fun _ : Stack => Bool) Label (Option Bool)
abbrev Config := Cfg (fun _ : Stack => Bool) Label (Option Bool)
private def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)
private def readBit (r : Option Bool) := r.getD false
private def take (k : Stack) (item empty : Code) : Code :=
  .pop k (fun _ o => o) (.branch Option.isSome item empty)

private def program : Label → Code
  | .parse => .pop .io (fun _ o => o) (.branch readBit
      (.pop .io (fun _ o => o) (.push .saved readBit (jump .parse))) (jump .saveB))
  | .saveB => take .io (.push .tmp readBit (jump .saveB)) (jump .restoreB)
  | .restoreB => take .tmp (.push .arg readBit (.push .io readBit (jump .restoreB)))
      (.push .arg (fun _ => false) (jump .writeN))
  | .writeN => take .saved
      (.push .tmp readBit (.push .arg readBit (.push .arg (fun _ => true) (jump .writeN))))
      (jump .restoreN)
  | .restoreN => take .tmp (.push .saved readBit (jump .restoreN)) (jump .ask)
  | .ask => .halt
  | .resume => .pop .arg (fun _ o => o) (.branch readBit (jump (.cleanB true))
      (.pop .io (fun _ _ => none) (.peek .io (fun _ o => o)
        (.branch Option.isSome (jump .saveB) (jump (.cleanB false))))))
  | .cleanB out => take .io (jump (.cleanB out)) (jump (.cleanN out))
  | .cleanN out => take .saved (jump (.cleanN out))
      (.push .io (fun _ => out) (.load (fun _ => none) .halt))

def machine : OracleProgram where
  K := Stack
  Λ := Label
  σ := Option Bool
  k₀ := .io
  k₁ := .io
  arg := .arg
  main := .parse
  call := .ask
  resume := .resume
  initialState := none
  m := program

private def words (io arg saved tmp : List Bool) : Stack → List Bool
  | .io => io | .arg => arg | .saved => saved | .tmp => tmp
private def cfg (l : Option Label) (io arg saved tmp : List Bool) : Config :=
  ⟨l,none,words io arg saved tmp⟩
private abbrev atL (l : Label) := cfg (some l)

abbrev Runs (q : ℕ × ℕ → Bool) (P : Polynomial ℕ) :=
  FactorWordOracle.Run machine (bitEncode (α := ℕ × ℕ)) (bitEncode (α := Bool)) q P.eval

def ready (n b : ℕ) : Config := atL .saveB (encodeNat b) [] (encodeNat n).reverse []

def roundCost (P : Polynomial ℕ) (n b : ℕ) : ℕ :=
  P.eval (bitEncode (n,b)).length + 6*(bitEncode (n,b)).length + 16

variable {q : ℕ × ℕ → Bool} {P : Polynomial ℕ}

private theorem one {l io arg saved tmp dest} (hc : l ≠ .ask := by intro h; cases h)
    (hl : (stepAux (program l) none (words io arg saved tmp)).l = dest.l := by rfl)
    (hr : (stepAux (program l) none (words io arg saved tmp)).var = dest.var := by rfl)
    (hs : ∀ k, (stepAux (program l) none (words io arg saved tmp)).stk k = dest.stk k := by intro k; cases k <;> rfl) :
    Runs q P (atL l io arg saved tmp) dest 1 := by
  apply FactorWordOracle.Run.normal (fun h => hc (Option.some.inj h))
  apply congrArg some
  change stepAux (program l) none (words io arg saved tmp) = dest
  have hw := funext hs
  cases he : stepAux (program l) none (words io arg saved tmp) with
  | mk L V S => rw [he] at hl hr hw; cases dest; congr

private theorem consume (stage : List Bool → List Bool → Config) (finish : List Bool → Config)
    (next : ∀ x xs acc, Runs q P (stage (x::xs) acc) (stage xs (x::acc)) 1)
    (done_ : ∀ acc, Runs q P (stage [] acc) (finish acc) 1)
    (xs acc : List Bool) : Runs q P (stage xs acc) (finish (xs.reverse ++ acc)) (xs.length+1) := by
  induction xs generalizing acc with
  | nil => simpa using done_ acc
  | cons x xs ih => simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 (xs.length+1)]
      using (next x xs acc).trans (ih (x::acc))

private theorem initial (n b : ℕ) : initList machine.tm (bitEncode (n,b)) =
    atL .parse (delimit (encodeNat n) ++ encodeNat b) [] [] [] := by
  apply congrArg (fun s => (⟨some Label.parse, none, s⟩ : Config))
  funext k; cases k <;> rfl

private theorem final (out : Bool) : haltList machine.tm (bitEncode out) =
    cfg none [out] [] [] [] := by
  apply congrArg (fun s => (⟨none, none, s⟩ : Config))
  funext k; cases k <;> rfl

theorem start_run (q : ℕ × ℕ → Bool) (P : Polynomial ℕ) (n b : ℕ) :
    Runs q P (initList machine.tm (bitEncode (n,b))) (ready n b) (n.size+1) := by
  have h := consume (q := q) (P := P)
    (fun xs acc => atL .parse (delimit xs ++ encodeNat b) [] acc [])
    (fun acc => atL .saveB (encodeNat b) [] acc [])
    (by intros; exact one) (by intro acc; exact one) (encodeNat n) []
  have hn : (encodeNat n).length = n.size := FactorEncoding.length_bitEncode_nat n
  simpa [initial, ready, hn] using h

private def tags : List Bool → List Bool
  | [] => []
  | a::xs => true :: a :: tags xs

private theorem tags_eq (xs rest : List Bool) :
    tags xs ++ false :: rest = delimit xs ++ rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tags, delimit, ih]

private theorem prepare (a w : List Bool) : Runs q P
    (atL .saveB w [] a.reverse []) (atL .ask w (delimit a ++ w) a.reverse [])
    (2*w.length+2*a.length+4) := by
  have h₁ := consume (q := q) (P := P) (fun xs acc => atL .saveB xs [] a.reverse acc)
    (fun acc => atL .restoreB [] [] a.reverse acc)
    (by intros; exact one) (by intro acc; exact one) w []
  have h₂ := consume (q := q) (P := P) (fun xs acc => atL .restoreB acc acc a.reverse xs)
    (fun acc => atL .writeN acc (false::acc) a.reverse [])
    (by intros; exact one) (by intro acc; exact one) w.reverse []
  have h₃ := consume (q := q) (P := P) (fun xs acc => atL .writeN w (tags acc ++ false::w) xs acc)
    (fun acc => atL .restoreN w (tags acc ++ false::w) [] acc)
    (by intros; exact one) (by intro acc; exact one) a.reverse []
  have h₄ := consume (q := q) (P := P) (fun xs acc => atL .restoreN w (delimit a ++ w) acc xs)
    (fun acc => atL .ask w (delimit a ++ w) acc [])
    (by intros; exact one) (by intro acc; exact one) a []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, tags, List.nil_append,
    tags_eq] at h₁ h₂ h₃ h₄
  exact (((h₁.trans h₂).trans h₃).trans h₄).mono (by omega)

private theorem invoke (n b : ℕ) : Runs q P (ready n b)
    (atL .resume (encodeNat b) [q (n,b)] (encodeNat n).reverse [])
    (2*(encodeNat b).length+2*(encodeNat n).length+4+P.eval (bitEncode (n,b)).length) := by
  have h := FactorWordOracle.Run.oracle (C := machine)
    (encode := (bitEncode (α := ℕ × ℕ))) (encodeOut := (bitEncode (α := Bool)))
    (query := q) (cost := P.eval) (n,b) none
    (words (encodeNat b) (bitEncode (n,b)) (encodeNat n).reverse []) rfl
  have hu : Function.update (words (encodeNat b) (bitEncode (n,b)) (encodeNat n).reverse [])
      machine.arg (bitEncode (q (n,b))) =
    words (encodeNat b) [q (n,b)] (encodeNat n).reverse [] := by funext k; cases k <;> rfl
  erw [hu] at h
  exact (prepare (encodeNat n) (encodeNat b)).trans h

private theorem cleanup (out : Bool) (w saved : List Bool) : Runs q P
    (atL (.cleanB out) w [] saved []) (haltList machine.tm (bitEncode out))
    (w.length+saved.length+2) := by
  have h₁ := consume (q := q) (P := P) (fun xs _ => atL (.cleanB out) xs [] saved [])
    (fun _ => atL (.cleanN out) [] [] saved [])
    (by intros; exact one) (by intro acc; exact one) w []
  have h₂ := consume (q := q) (P := P) (fun xs _ => atL (.cleanN out) [] [] xs [])
    (fun _ => cfg none [out] [] [] [])
    (by intros; exact one) (by intro acc; exact one) saved []
  rw [final]
  exact (h₁.trans h₂).mono (by omega)

private theorem length_pair (n b : ℕ) : (bitEncode (n,b)).length =
    2*(encodeNat n).length+1+(encodeNat b).length := by
  change (delimit (encodeNat n) ++ encodeNat b).length = _
  rw [List.length_append,length_delimit]

theorem yes_run (q : ℕ × ℕ → Bool) (P : Polynomial ℕ) (n b : ℕ) (h : q (n,b)=true) :
    Runs q P (ready n b) (haltList machine.tm (bitEncode true)) (roundCost P n b) := by
  have a := invoke (q := q) (P := P) n b
  rw [h] at a
  have s : Runs q P (atL .resume (encodeNat b) [true] (encodeNat n).reverse [])
      (atL (.cleanB true) (encodeNat b) [] (encodeNat n).reverse []) 1 := by exact one
  have ht := (a.trans s).trans (cleanup true (encodeNat b) (encodeNat n).reverse)
  apply ht.mono
  have := length_pair n b
  simp only [roundCost, List.length_reverse]
  omega

theorem last_run (q : ℕ × ℕ → Bool) (P : Polynomial ℕ) (n b : ℕ) (h : q (n,b)=false)
    (hb : b<2) : Runs q P (ready n b) (haltList machine.tm (bitEncode false)) (roundCost P n b) := by
  have a := invoke (q := q) (P := P) n b
  rw [h] at a
  have s : Runs q P (atL .resume (encodeNat b) [false] (encodeNat n).reverse [])
      (atL (.cleanB false) [] [] (encodeNat n).reverse []) 1 := by
    rcases (by omega : b=0 ∨ b=1) with rfl | rfl <;> exact one
  apply ((a.trans s).trans (cleanup false [] (encodeNat n).reverse)).mono
  have := length_pair n b
  simp only [roundCost, List.length_reverse, List.length_nil]
  omega

theorem next_run (q : ℕ × ℕ → Bool) (P : Polynomial ℕ) (n b : ℕ) (h : q (n,b)=false)
    (hb : 2≤b) : Runs q P (ready n b) (ready n (b/2)) (roundCost P n b) := by
  have a := invoke (q := q) (P := P) n b
  rw [h] at a
  have s : Runs q P (atL .resume (encodeNat b) [false] (encodeNat n).reverse [])
      (ready n (b/2)) 1 := by
    have hne := (FactorHalvingBits.two_le_iff_tail_ne_nil b).mp hb
    unfold ready
    rw [FactorHalvingBits.encodeNat_div_two]
    cases he : encodeNat b with
    | nil => simp [he] at hne
    | cons x xs =>
      cases xs with
      | nil => simp [he] at hne
      | cons y ys => exact one
  apply (a.trans s).mono
  have := length_pair n b
  simp only [roundCost]
  omega

end FactorHalvingController

/- A polynomial clock for testing a predicate on successive halves of a binary integer. -/

namespace FactorHalvingMachine

open ComplexityTheory BitstringEncoding FactorHalvingController FactorHalvingBits Turing

private theorem eval_mono (P : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : P.eval x ≤ P.eval y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

private theorem half_size {b : ℕ} (h : 2 ≤ b) : (b/2).size + 1 = b.size := by
  cases b using Nat.bitCasesOn with
  | bit v m =>
    rw [Nat.bit_div_two, Nat.size_bit (by omega : Nat.bit v m ≠ 0)]

private theorem rounds (q : ℕ × ℕ → Bool) (P : Polynomial ℕ) (n L b : ℕ)
    (hl : (bitEncode (n,b)).length ≤ L) :
    Runs q P (ready n b) (haltList machine.tm (bitEncode (answer q n b)))
      ((b.size + 1) * (P.eval L + 6*L + 16)) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    let budget := P.eval L + 6*L + 16
    have cost : roundCost P n b ≤ budget := by
      have hp := eval_mono P hl
      dsimp [roundCost, budget]
      omega
    have enough : roundCost P n b ≤ (b.size+1)*budget :=
      cost.trans (by rw [Nat.succ_mul]; omega)
    by_cases small : b < 2
    · rw [answer_small q n b small]
      cases reply : q (n,b) with
      | false => exact (last_run q P n b reply small).mono enough
      | true => exact (yes_run q P n b reply).mono enough
    · have hb : 2 ≤ b := by omega
      rw [answer_step q n b hb]
      cases reply : q (n,b) with
      | true => exact (yes_run q P n b reply).mono enough
      | false =>
        have smaller : (bitEncode (n,b/2)).length ≤ L := by
          rw [FactorSearchClock.pair_length] at hl ⊢
          have hs := Nat.size_le_size (Nat.div_le_self b 2)
          omega
        have later := ih (b/2) (Nat.div_lt_self (by omega) (by decide)) smaller
        have path := (next_run q P n b reply hb).trans later
        apply path.mono
        change roundCost P n b + ((b/2).size + 1)*budget ≤ (b.size+1)*budget
        rw [half_size hb, Nat.succ_mul]
        omega

/-- A polynomial-time predicate can be tested at b, b/2, ... until the first true
reply or the last one-bit input. Each query is no longer than the original input. -/
theorem halving_polytime (q : ℕ × ℕ → Bool) (hq : IsPolyTime q) :
    IsPolyTime (fun x : ℕ × ℕ => answer q x.1 x.2) := by
  apply FactorWordOracle.polytime_from_runs machine q _ hq
  intro P
  refine ⟨(Polynomial.X + 1) + (Polynomial.X + 1) * (P + 6*Polynomial.X + 16), ?_⟩
  rintro ⟨n,b⟩
  let L := (bitEncode (n,b)).length
  have path := (start_run q P n b).trans (rounds q P n L b le_rfl)
  apply path.mono
  have hlen : L = 2*n.size + 1 + b.size := FactorSearchClock.pair_length n b
  have hb : b.size+1 ≤ L+1 := by omega
  change n.size+1 + (b.size+1)*(P.eval L + 6*L+16) ≤ Polynomial.eval L _
  simpa using Nat.add_le_add (show n.size+1 ≤ L+1 by omega)
    (Nat.mul_le_mul_right (P.eval L + 6*L+16) hb)

end FactorHalvingMachine

theorem OMA.solution : OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R2.H2 := by
  intro q hq
  exact ⟨_, FactorHalvingMachine.halving_polytime q hq, FactorHalvingBits.answer_spec q⟩
