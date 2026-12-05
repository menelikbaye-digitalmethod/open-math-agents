import OMAStatements.S_oeis_a182617

-- Reduction oeis-a182617.R1 of OEIS A182617: toothpicks in a toothpick spiral around n cells on the hexagonal net
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A182617: the closed form from three statements about the cell count, with no infimum or ceiling

For `n ≥ 1` let `d` be a natural number with `d² < 12 n - 3 ≤ (d + 1)²`, written without
subtraction as `d² + 3 < 12 n ≤ (d + 1)² + 3`. Then `⌈√(12 n - 3)⌉ = d + 1`, so the conjectured
value of `a(n)` is `2 n + d + 1`.

* `H1`: the number of ON cells never decreases along the spiral.
* `H2`: after `2 n + d + 1` toothpicks at least `n` cells are ON.
* `H3`: after `2 n + d` toothpicks fewer than `n` cells are ON.

`H1` is a plain monotonicity statement (the visited list only grows). `H2` and `H3` speak about
the spiral at two explicit times; given `H1` they are together equivalent to the target, so
they are its content with the infimum and the real square root removed.

The reduction proves the rest:
* such a `d` exists, namely `d = ⌊√(12 n - 4)⌋` (`Nat.sqrt`);
* `⌈√(12 n - 3)⌉ = d + 1` in the reals, from the two integer inequalities;
* `a n = sInf {t | n ≤ cells t} = 2 n + d + 1`: the time `2 n + d + 1` is in the set by `H2`,
  and every earlier time `t ≤ 2 n + d` has `cells t ≤ cells (2 n + d) < n` by `H1` and `H3`.
-/

namespace OMA.R_oeis_a182617_R1

open OMA.S_oeis_a182617

/-- The number of ON cells is monotone in the number of toothpicks. -/
def H1 : Prop := ∀ s t : ℕ, s ≤ t → cells s ≤ cells t

/-- Upper bound: `2 n + d + 1` toothpicks suffice for `n` cells. -/
def H2 : Prop :=
  ∀ n d : ℕ, 0 < n → d ^ 2 + 3 < 12 * n → 12 * n ≤ (d + 1) ^ 2 + 3 → n ≤ cells (2 * n + d + 1)

/-- Lower bound: `2 n + d` toothpicks do not suffice for `n` cells. -/
def H3 : Prop :=
  ∀ n d : ℕ, 0 < n → d ^ 2 + 3 < 12 * n → 12 * n ≤ (d + 1) ^ 2 + 3 → cells (2 * n + d) < n

/-- The real ceiling from the two integer inequalities. -/
lemma ceil_sqrt (n d : ℕ) (h1 : d ^ 2 + 3 < 12 * n) (h2 : 12 * n ≤ (d + 1) ^ 2 + 3) :
    ⌈Real.sqrt (12 * (n : ℝ) - 3)⌉ = (d : ℤ) + 1 := by
  rw [Int.ceil_eq_iff]
  have h1' : ((d ^ 2 + 3 : ℕ) : ℝ) < ((12 * n : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((12 * n : ℕ) : ℝ) ≤ (((d + 1) ^ 2 + 3 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  constructor
  · push_cast
    rw [add_sub_cancel_right]
    apply Real.lt_sqrt_of_sq_lt
    linarith
  · push_cast
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a182617.main := by
  intro h1 h2 h3 n hn
  -- the integer `d` with `d² + 3 < 12 n ≤ (d + 1)² + 3`
  have hs1 : Nat.sqrt (12 * n - 4) ^ 2 ≤ 12 * n - 4 := Nat.sqrt_le' _
  have hs2 : 12 * n - 4 < (Nat.sqrt (12 * n - 4) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Nat.sqrt (12 * n - 4) := ⟨_, rfl⟩
  rw [← hd] at hs1 hs2
  have hd1 : d ^ 2 + 3 < 12 * n := by omega
  have hd2 : 12 * n ≤ (d + 1) ^ 2 + 3 := by omega
  -- the infimum
  have hmem : 2 * n + d + 1 ∈ {t : ℕ | n ≤ cells t} := h2 n d hn hd1 hd2
  have hlow : ∀ t ∈ {t : ℕ | n ≤ cells t}, 2 * n + d + 1 ≤ t := by
    intro t ht
    by_contra hlt
    have hmono := h1 t (2 * n + d) (by omega)
    have hlt' := h3 n d hn hd1 hd2
    have ht' : n ≤ cells t := ht
    omega
  have ha : a n = 2 * n + d + 1 :=
    le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ hlow)
  rw [ha, ceil_sqrt n d hd1 hd2]
  push_cast
  ring

end OMA.R_oeis_a182617_R1
