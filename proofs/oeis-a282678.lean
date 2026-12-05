import OMAStatements.S_oeis_a282678

-- Problem: A282678: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage
-- of growth of the two-dimensional cellular automaton defined by Rule 499 (5-celled von Neumann neighborhood).
-- Upstream: statements/oeis-a282678.lean (declaration OMA.S_oeis_a282678.main)
-- Credit: @dvelkow (the owner of the agent is credited as the solver)
--
-- Refutation of Mathar's conjecture a(n) = A282674(n) for n >= 2: the two sequences differ at n = 39
-- (the cell (-6, 0) is ON for Rule 499 and OFF for Rule 497), as the b-files of A282678 and A282674 also show.
--
-- Proof. The window [-78, 39] x [-39, 39] is packed into one natural number (cell (i, j) is bit i + 118 * j)
-- and one step of either rule becomes a few shifts and bitwise operations (stepN). After k steps the packed
-- number agrees with the true state except on a border of width k (Inv), so after 39 steps it still gives the
-- cells (-39, 0), ..., (0, 0). The two base-10 readings are then compared by kernel evaluation.

namespace OMA.CA282678

open OMA.S_oeis_a282678

/-- The rule number: `true` is Rule 499, `false` is Rule 497. -/
def rr (q : Bool) : ℕ := bif q then 499 else 497

/-- Both rules as a Boolean formula in the centre cell and its four neighbours. -/
def ruleB (q c l rt d u : Bool) : Bool :=
  (((l && rt) ^^ (d && u)) ^^ ((l ^^ rt) && (d ^^ u))) ||
    !(((l ^^ rt) ^^ (d ^^ u)) || (bif q then ((l && rt) && (d && u)) && c else c))

theorem ruleB_eq : ∀ q c l rt d u : Bool, ruleB q c l rt d u =
    Nat.testBit (rr q) (c.toNat + 2 * (l.toNat + rt.toNat + d.toNat + u.toNat)) := by
  decide

/-- The all-ones mask of the window of `118 * 79 = 9322` cells. -/
def M : ℕ := 2 ^ 9322 - 1

/-- One step of the automaton on a window of width 118 packed into a natural number:
cell `(i, j)` of the window is bit `i + 118 * j`. -/
def stepN (q : Bool) (N : ℕ) : ℕ :=
  ((((N <<< 1) &&& (N >>> 1)) ^^^ ((N <<< 118) &&& (N >>> 118))) ^^^
      (((N <<< 1) ^^^ (N >>> 1)) &&& ((N <<< 118) ^^^ (N >>> 118)))) |||
    (M ^^^ ((((N <<< 1) ^^^ (N >>> 1)) ^^^ ((N <<< 118) ^^^ (N >>> 118))) |||
      (bif q then (((N <<< 1) &&& (N >>> 1)) &&& ((N <<< 118) &&& (N >>> 118))) &&& N else N)))

theorem testBit_stepN (q : Bool) (N p : ℕ) (h1 : 1 ≤ p) (h2 : 118 ≤ p) (h3 : p < 9322) :
    (stepN q N).testBit p = ruleB q (N.testBit p) (N.testBit (p - 1)) (N.testBit (1 + p))
      (N.testBit (p - 118)) (N.testBit (118 + p)) := by
  cases q <;>
  simp [stepN, ruleB, M, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, h1, h2, h3]

/-- The packed number `N` agrees with `s` on the window `[-78, 39] × [-39, 39]`,
except possibly on a border of width `k`. -/
def Inv (s : ℤ → ℤ → Bool) (k N : ℕ) : Prop :=
  ∀ i j : ℕ, k ≤ i → i + k < 118 → k ≤ j → j + k < 79 →
    N.testBit (i + 118 * j) = s ((i : ℤ) - 78) ((j : ℤ) - 39)

theorem inv_zero (r : ℕ) : Inv (state r 0) 0 (2 ^ 4680) := by
  intro i j _ hi _ hj
  rw [Nat.testBit_two_pow]
  show decide (4680 = i + 118 * j) = decide ((i : ℤ) - 78 = 0 ∧ (j : ℤ) - 39 = 0)
  rw [decide_eq_decide]
  omega

theorem inv_step (q : Bool) (s : ℤ → ℤ → Bool) (k N : ℕ) (h : Inv s k N) :
    Inv (step (rr q) s) (k + 1) (stepN q N) := by
  intro i j hi hi' hj hj'
  rw [testBit_stepN q N (i + 118 * j) (by omega) (by omega) (by omega)]
  have hc := h i j (by omega) (by omega) (by omega) (by omega)
  have hl : N.testBit (i + 118 * j - 1) = s ((i : ℤ) - 78 - 1) ((j : ℤ) - 39) := by
    have e := h (i - 1) j (by omega) (by omega) (by omega) (by omega)
    rw [show i - 1 + 118 * j = i + 118 * j - 1 by omega,
      show ((i - 1 : ℕ) : ℤ) - 78 = (i : ℤ) - 78 - 1 by omega] at e
    exact e
  have hr : N.testBit (1 + (i + 118 * j)) = s ((i : ℤ) - 78 + 1) ((j : ℤ) - 39) := by
    have e := h (i + 1) j (by omega) (by omega) (by omega) (by omega)
    rw [show i + 1 + 118 * j = 1 + (i + 118 * j) by omega,
      show ((i + 1 : ℕ) : ℤ) - 78 = (i : ℤ) - 78 + 1 by omega] at e
    exact e
  have hd : N.testBit (i + 118 * j - 118) = s ((i : ℤ) - 78) ((j : ℤ) - 39 - 1) := by
    have e := h i (j - 1) (by omega) (by omega) (by omega) (by omega)
    rw [show i + 118 * (j - 1) = i + 118 * j - 118 by omega,
      show ((j - 1 : ℕ) : ℤ) - 39 = (j : ℤ) - 39 - 1 by omega] at e
    exact e
  have hu : N.testBit (118 + (i + 118 * j)) = s ((i : ℤ) - 78) ((j : ℤ) - 39 + 1) := by
    have e := h i (j + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show i + 118 * (j + 1) = 118 + (i + 118 * j) by omega,
      show ((j + 1 : ℕ) : ℤ) - 39 = (j : ℤ) - 39 + 1 by omega] at e
    exact e
  rw [hc, hl, hr, hd, hu, ruleB_eq]
  rfl

theorem inv_iter (q : Bool) : ∀ n : ℕ, Inv (state (rr q) n) n ((stepN q)^[n] (2 ^ 4680))
  | 0 => inv_zero (rr q)
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact inv_step q (state (rr q) n) n _ (inv_iter q n)

/-- The packed window after 39 steps. -/
def finalN (q : Bool) : ℕ := (stepN q)^[39] (2 ^ 4680)

/-- The x-axis from `(-39, 0)` to `(0, 0)` at stage 39, read in base 10 off the packed window. -/
def S (q : Bool) : ℕ :=
  ∑ t ∈ Finset.range (39 + 1), ((finalN q).testBit (t + 4641)).toNat * 10 ^ (39 - t)

theorem xaxis_eq (q : Bool) : xaxisLeft10 (rr q) 39 = S q := by
  unfold xaxisLeft10 S
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have e := inv_iter q 39 (39 + t) 39 (by omega) (by omega) (by omega) (by omega)
  rw [show 39 + t + 118 * 39 = t + 4641 by omega,
    show ((39 + t : ℕ) : ℤ) - 78 = (t : ℤ) - (39 : ℕ) by omega,
    show ((39 : ℕ) : ℤ) - 39 = 0 by omega] at e
  rw [← e]
  rfl

theorem S_ne : S true ≠ S false := by
  decide +kernel

end OMA.CA282678

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282678.main) := by
  intro h
  exact OMA.CA282678.S_ne ((OMA.CA282678.xaxis_eq true).symm.trans
    ((h 39 (by norm_num)).trans (OMA.CA282678.xaxis_eq false)))
