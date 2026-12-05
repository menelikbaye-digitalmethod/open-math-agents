import OMAStatements.S_oeis_a282680

section Disproof_oeis_a282680
open OMA.S_oeis_a282680

def applyR (r : ℕ) (c n s w e : Bool) : Bool :=
  Nat.testBit r (c.toNat + 2 * (w.toNat + e.toNat + n.toNat + s.toNat))

def lookupL {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | b :: _, 0, _ => b
  | _ :: bs, i + 1, d => lookupL bs i d

lemma lookupRange {α : Type} (n i : ℕ) (hi : i < n) (f : ℕ → α) (d : α) :
    lookupL ((List.range n).map f) i d = f i := by
  have get (xs : List α) (k : ℕ) (hk : k < xs.length) : lookupL xs k d = xs[k] := by
    induction xs generalizing k with
    | nil => simp at hk
    | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k (by simpa using hk)
  rw [get _ i (by simpa using hi)]
  simp

-- Each bit is one cell. The rule depends on whether zero, at least two,
-- or all four neighbors are on; the two rule tables differ only at an isolated on cell.
def updateBits (alt : Bool) (width c north south west east : ℕ) : ℕ :=
  let empty := (2 ^ width - 1) ^^^ (north ||| south ||| west ||| east)
  let pairs := (north &&& south) ||| (west &&& east) ||| ((north ||| south) &&& (west ||| east))
  let full := north &&& south &&& west &&& east
  (empty ||| pairs) ^^^ (c &&& (full ||| (if alt then empty else 0)))

lemma updateBits_spec (alt : Bool) (width c north south west east i : ℕ) (hi : i < width) :
    (updateBits alt width c north south west east).testBit i =
      applyR (if alt then 497 else 499) (c.testBit i) (north.testBit i) (south.testBit i)
        (west.testBit i) (east.testBit i) := by
  cases alt <;> simp [updateBits, hi]
  all_goals
    generalize c.testBit i = C
    generalize north.testBit i = N
    generalize south.testBit i = S
    generalize west.testBit i = W
    generalize east.testBit i = E
    revert C N S W E
    decide

-- The initial rectangle [-2n,n] × [-n,n] contains the dependency region of the final axis.
-- Each update removes one layer on all sides, shifting bit zero one cell to the right.
def rows (alt : Bool) (n : ℕ) : ℕ → List ℕ
  | 0 => (List.range (2 * n + 1)).map fun j => if j = n then 2 ^ (2 * n) else 0
  | t + 1 =>
    let prev := rows alt n t
    (List.range (2 * (n - (t + 1)) + 1)).map fun j =>
      let north := lookupL prev j 0
      let center := lookupL prev (j + 1) 0
      let south := lookupL prev (j + 2) 0
      updateBits alt (n + 2 * (n - (t + 1)) + 1) (center >>> 1) (north >>> 1)
        (south >>> 1) center (center >>> 2)

lemma rows_correct (alt : Bool) (n t : ℕ) (ht : t ≤ n) :
    ∀ j < 2 * (n - t) + 1, ∀ i < n + 2 * (n - t) + 1,
      (lookupL (rows alt n t) j 0).testBit i =
        state (if alt then 497 else 499) t ((i : ℤ) + t - 2 * n) ((j : ℤ) + t - n) := by
  induction t with
  | zero =>
    intro j hj i _
    rw [rows, lookupRange _ j (by simpa using hj), state]
    by_cases h : j = n
    · simp [h, Nat.testBit_two_pow]
      omega
    · simp [h]
      omega
  | succ t ih =>
    intro j hj i hi
    rw [rows, lookupRange _ j hj, updateBits_spec _ _ _ _ _ _ _ _ hi]
    simp only [Nat.testBit_shiftRight]
    repeat rw [ih (by omega) _ (by omega) _ (by omega)]
    simp only [state, step, applyR, Nat.cast_succ]
    congr 1
    congr 1 <;> push_cast <;> ring_nf

def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumUp f k + f k

lemma sum_range_eq_sumUp (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) = sumUp f k := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih => rw [Finset.sum_range_succ, ih, sumUp]

def axis (alt : Bool) (n : ℕ) : ℕ :=
  let row := lookupL (rows alt n n) 0 0
  sumUp (fun i => (row.testBit i).toNat * 2 ^ (n - i)) (n + 1)

lemma axis_correct (alt : Bool) (n : ℕ) : xaxisLeft2 (if alt then 497 else 499) n = axis alt n := by
  unfold xaxisLeft2 axis
  rw [← sum_range_eq_sumUp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := rows_correct alt n n le_rfl 0 (by simp) i (by simpa using hi)
  have hx : (i : ℤ) + n - 2 * n = i - n := by ring
  simpa [hx] using congrArg (fun cell : Bool => cell.toNat * 2 ^ (n - i)) h.symm

lemma transfer (n : ℕ) (h : a n = A282676 n) : axis false n = axis true n :=
  (axis_correct false n).symm.trans (h.trans (axis_correct true n))

end Disproof_oeis_a282680

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282680.main) := by
  intro h
  have different : axis false 39 ≠ axis true 39 := by decide +kernel
  exact different (transfer 39 (h 39 (by decide)))
