import OMAStatements.S_oeis_a087970

/-!
# A087970: the maximum of the Collatz trajectory of `2^n + 1` is `3 * 2^n + 4` exactly when the
trajectories of `3^k + 1` and `2 * 3^k + 1` stay below it

Source: https://oeis.org/A087970

`a(n)` is the largest term of the Collatz (`3x + 1`) trajectory started at `2^n + 1`. Chai Wah Wu
conjectured `a(n) = 3 a(n-1) - 2 a(n-2)` for `n > 13`. The statement asks for a function `a` giving
the greatest element of every trajectory (so every trajectory of `2^n + 1` has to be bounded) that
satisfies this recurrence.

Write `T` for the Collatz step.

## What is proved here

* **Three steps, for every `x`.** `T (4x + 1) = 12x + 4`, `T (12x + 4) = 6x + 2`,
  `T (6x + 2) = 3x + 1` (`step_a`, `step_b`, `step_c`, `iter3`).
* **The first phase of the trajectory, for all `n` and `i`** (`phase`):

  `T^[3 i] (2^(n + 2 i) + 1) = 3^i * 2^n + 1`.

  So the trajectory of `2^(2k) + 1` runs into `3^k + 1` after exactly `3k` steps, and the trajectory
  of `2^(2k+1) + 1` runs into `2 * 3^k + 1` after exactly `3k` steps.
* **The first phase never exceeds its second term** (`phase_le`): for `j ≤ 3 i`,
  `T^[j] (2^(n + 2 i) + 1) ≤ 3 * 2^(n + 2 i) + 4`, with equality at `j = 1` when `i ≥ 1`.
* **Transfer** (`greatest`): if the trajectory of `3^i * 2^n + 1` stays at or below
  `3 * 2^(n + 2 i) + 4` and `i ≥ 1`, then `3 * 2^(n + 2 i) + 4` is the greatest element of the
  trajectory of `2^(n + 2 i) + 1`.
* **Trajectories that reach 1** (`per`, `exists_greatest`, `bounded`): they are eventually periodic
  with the cycle `1, 4, 2`, hence have a greatest element, and a bound checked on the first `J + 3`
  terms holds for all terms. This settles the existence of `a(n)` for `n < 12` (`small`), where the
  maximum is not always `3 * 2^n + 4` (it is larger for `n = 1, 3, 7, 8, 11`).
* **The reduction** (`main`): under `H1` and `H2`, `a(n) = 3 * 2^n + 4` for every `n ≥ 12`
  (`value`), and this closed form satisfies the recurrence.
* **Nothing is lost** (`sharp`): the conjecture implies `H1` and `H2`. The recurrence, together with
  the values `a(12) = 12292` and `a(13) = 24580` (computed in the kernel from the trajectories of
  `730 = 3^6 + 1` and `1459 = 2 * 3^6 + 1`), forces `a(n) = 3 * 2^n + 4` for all `n ≥ 12`, and the
  trajectories of `3^k + 1` and `2 * 3^k + 1` are tails of the trajectories of `2^(2k) + 1` and
  `2^(2k+1) + 1`.

So the conjecture is equivalent to the two hypotheses:

* `H1`: for `k ≥ 6`, every term of the trajectory of `3^k + 1` is at most `3 * 4^k + 4`;
* `H2`: for `k ≥ 6`, every term of the trajectory of `2 * 3^k + 1` is at most `6 * 4^k + 4`.

Both are statements about how far a Collatz trajectory can climb: the starting value is of the
order of `3^k` and the allowed height is of the order of `4^k`.
-/

namespace OMA.R_oeis_a087970_R1

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ j : ℕ,
    OMA.S_oeis_a087970.collatzStep^[j] (3 ^ k + 1) ≤ 3 * 4 ^ k + 4

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ j : ℕ,
    OMA.S_oeis_a087970.collatzStep^[j] (2 * 3 ^ k + 1) ≤ 6 * 4 ^ k + 4

/-! ### Three explicit steps -/

theorem step_a (x : ℕ) : OMA.S_oeis_a087970.collatzStep (4 * x + 1) = 12 * x + 4 := by
  unfold OMA.S_oeis_a087970.collatzStep
  split_ifs with h <;> omega

theorem step_b (x : ℕ) : OMA.S_oeis_a087970.collatzStep (12 * x + 4) = 6 * x + 2 := by
  unfold OMA.S_oeis_a087970.collatzStep
  split_ifs with h <;> omega

theorem step_c (x : ℕ) : OMA.S_oeis_a087970.collatzStep (6 * x + 2) = 3 * x + 1 := by
  unfold OMA.S_oeis_a087970.collatzStep
  split_ifs with h <;> omega

theorem iter1 (x : ℕ) : OMA.S_oeis_a087970.collatzStep^[1] (4 * x + 1) = 12 * x + 4 :=
  step_a x

theorem iter2 (x : ℕ) : OMA.S_oeis_a087970.collatzStep^[2] (4 * x + 1) = 6 * x + 2 := by
  show OMA.S_oeis_a087970.collatzStep (OMA.S_oeis_a087970.collatzStep (4 * x + 1)) = 6 * x + 2
  rw [step_a, step_b]

theorem iter3 (x : ℕ) : OMA.S_oeis_a087970.collatzStep^[3] (4 * x + 1) = 3 * x + 1 := by
  show OMA.S_oeis_a087970.collatzStep (OMA.S_oeis_a087970.collatzStep
    (OMA.S_oeis_a087970.collatzStep (4 * x + 1))) = 3 * x + 1
  rw [step_a, step_b, step_c]

theorem iter_le (x r : ℕ) (hr : r ≤ 3) :
    OMA.S_oeis_a087970.collatzStep^[r] (4 * x + 1) ≤ 12 * x + 4 := by
  interval_cases r
  · show 4 * x + 1 ≤ 12 * x + 4
    omega
  · exact (iter1 x).le
  · exact (iter2 x).le.trans (by omega)
  · exact (iter3 x).le.trans (by omega)

/-! ### The first phase of the trajectory of `2^N + 1` -/

theorem phase (i n : ℕ) :
    OMA.S_oeis_a087970.collatzStep^[3 * i] (2 ^ (n + 2 * i) + 1) = 3 ^ i * 2 ^ n + 1 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have e1 : 3 * (i + 1) = 3 + 3 * i := by ring
    have e2 : n + 2 * (i + 1) = (n + 2) + 2 * i := by ring
    rw [e1, e2, Function.iterate_add_apply, ih (n + 2)]
    have e3 : 3 ^ i * 2 ^ (n + 2) + 1 = 4 * (3 ^ i * 2 ^ n) + 1 := by ring
    rw [e3, iter3]
    ring

theorem phase_le (i n j : ℕ) (hj : j ≤ 3 * i) :
    OMA.S_oeis_a087970.collatzStep^[j] (2 ^ (n + 2 * i) + 1) ≤ 3 * 2 ^ (n + 2 * i) + 4 := by
  induction i generalizing n j with
  | zero =>
    obtain rfl : j = 0 := by omega
    show 2 ^ (n + 2 * 0) + 1 ≤ 3 * 2 ^ (n + 2 * 0) + 4
    omega
  | succ i ih =>
    have e2 : n + 2 * (i + 1) = (n + 2) + 2 * i := by ring
    rw [e2]
    by_cases h : j ≤ 3 * i
    · exact ih (n + 2) j h
    · obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 * i := ⟨j - 3 * i, by omega⟩
      rw [Function.iterate_add_apply, phase i (n + 2)]
      have e3 : 3 ^ i * 2 ^ (n + 2) + 1 = 4 * (3 ^ i * 2 ^ n) + 1 := by ring
      rw [e3]
      refine (iter_le _ r (by omega)).trans ?_
      have h34 : 3 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
      have e5 : (4 : ℕ) ^ i = 2 ^ (2 * i) := by
        rw [pow_mul]
        norm_num
      have e4 : 2 ^ (n + 2 + 2 * i) = 4 * (4 ^ i * 2 ^ n) := by
        rw [e5]
        ring
      rw [e4]
      have h6 := Nat.mul_le_mul_right (2 ^ n) h34
      omega

/-- Transfer: a bound on the tail gives the maximum of the whole trajectory. -/
theorem greatest (n i : ℕ) (hi : 1 ≤ i)
    (hB : ∀ j : ℕ, OMA.S_oeis_a087970.collatzStep^[j] (3 ^ i * 2 ^ n + 1) ≤
      3 * 2 ^ (n + 2 * i) + 4) :
    IsGreatest (OMA.S_oeis_a087970.collatzOrbit (2 ^ (n + 2 * i) + 1))
      (3 * 2 ^ (n + 2 * i) + 4) := by
  constructor
  · refine Set.mem_range.2 ⟨1, ?_⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have e : 2 ^ (n + 2 * (i' + 1)) = 4 * 2 ^ (n + 2 * i') := by ring
    show OMA.S_oeis_a087970.collatzStep^[1] (2 ^ (n + 2 * (i' + 1)) + 1) =
      3 * 2 ^ (n + 2 * (i' + 1)) + 4
    rw [e, iter1]
    ring
  · rintro _ ⟨j, rfl⟩
    show OMA.S_oeis_a087970.collatzStep^[j] (2 ^ (n + 2 * i) + 1) ≤ 3 * 2 ^ (n + 2 * i) + 4
    by_cases h : j ≤ 3 * i
    · exact phase_le i n j h
    · obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 * i := ⟨j - 3 * i, by omega⟩
      rw [Function.iterate_add_apply, phase i n]
      exact hB r

/-! ### Trajectories that reach `1` -/

theorem cycle_one : OMA.S_oeis_a087970.collatzStep^[3] 1 = 1 := by decide

theorem per (m J : ℕ) (h : OMA.S_oeis_a087970.collatzStep^[J] m = 1) (i : ℕ) :
    ∃ i', i' < J + 3 ∧
      OMA.S_oeis_a087970.collatzStep^[i] m = OMA.S_oeis_a087970.collatzStep^[i'] m := by
  induction i with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ i ih =>
    obtain ⟨i', hi', e⟩ := ih
    by_cases h' : i' + 1 < J + 3
    · refine ⟨i' + 1, h', ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
    · obtain rfl : i' = J + 2 := by omega
      refine ⟨J, by omega, ?_⟩
      have e3 : OMA.S_oeis_a087970.collatzStep^[3 + J] m = 1 := by
        rw [Function.iterate_add_apply, h]
        exact cycle_one
      have e4 : (3 : ℕ) + J = J + 2 + 1 := by ring
      calc OMA.S_oeis_a087970.collatzStep^[i + 1] m
          = OMA.S_oeis_a087970.collatzStep (OMA.S_oeis_a087970.collatzStep^[i] m) :=
            Function.iterate_succ_apply' _ _ _
        _ = OMA.S_oeis_a087970.collatzStep (OMA.S_oeis_a087970.collatzStep^[J + 2] m) := by
            rw [e]
        _ = OMA.S_oeis_a087970.collatzStep^[J + 2 + 1] m :=
            (Function.iterate_succ_apply' _ _ _).symm
        _ = OMA.S_oeis_a087970.collatzStep^[3 + J] m := by rw [e4]
        _ = 1 := e3
        _ = OMA.S_oeis_a087970.collatzStep^[J] m := h.symm

theorem bounded (m J B : ℕ) (h : OMA.S_oeis_a087970.collatzStep^[J] m = 1)
    (hb : ∀ i, i < J + 3 → OMA.S_oeis_a087970.collatzStep^[i] m ≤ B) (i : ℕ) :
    OMA.S_oeis_a087970.collatzStep^[i] m ≤ B := by
  obtain ⟨i', hi', e⟩ := per m J h i
  rw [e]
  exact hb i' hi'

theorem reach_add (m a b c : ℕ) (h1 : OMA.S_oeis_a087970.collatzStep^[a] m = c)
    (h2 : OMA.S_oeis_a087970.collatzStep^[b] c = 1) : OMA.S_oeis_a087970.collatzStep^[b + a] m = 1 := by
  rw [Function.iterate_add_apply, h1, h2]

theorem exists_greatest (m J : ℕ) (h : OMA.S_oeis_a087970.collatzStep^[J] m = 1) :
    ∃ x, IsGreatest (OMA.S_oeis_a087970.collatzOrbit m) x := by
  have hb : BddAbove (OMA.S_oeis_a087970.collatzOrbit m) := by
    refine ⟨(Finset.range (J + 3)).sup (fun i => OMA.S_oeis_a087970.collatzStep^[i] m), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact bounded m J _ h
      (fun i' hi' => Finset.le_sup (f := fun i => OMA.S_oeis_a087970.collatzStep^[i] m)
        (Finset.mem_range.2 hi')) i
  have hne : (OMA.S_oeis_a087970.collatzOrbit m).Nonempty :=
    ⟨m, Set.mem_range.2 ⟨0, rfl⟩⟩
  exact ⟨sSup (OMA.S_oeis_a087970.collatzOrbit m), Nat.sSup_mem hne hb,
    fun y hy => le_csSup hb hy⟩

set_option maxRecDepth 8000 in
/-- The trajectories of `2^n + 1` for `n < 12` reach `1`. -/
theorem small (n : ℕ) (hn : n < 12) :
    ∃ x, IsGreatest (OMA.S_oeis_a087970.collatzOrbit (2 ^ n + 1)) x := by
  interval_cases n
  · exact exists_greatest _ 1 (by decide)
  · exact exists_greatest _ 7 (by decide)
  · exact exists_greatest _ 5 (by decide)
  · exact exists_greatest _ 19 (by decide)
  · exact exists_greatest _ 12 (by decide)
  · exact exists_greatest _ 26 (by decide)
  · exact exists_greatest _ 27 (by decide)
  · exact exists_greatest (2 ^ 7 + 1) _ (reach_add (2 ^ 7 + 1) 40 _ 350 (by decide)
      (reach_add 350 40 41 911 (by decide) (by decide)))
  · exact exists_greatest (2 ^ 8 + 1) _ (reach_add (2 ^ 8 + 1) 40 _ 700 (by decide)
      (reach_add 700 40 42 1822 (by decide) (by decide)))
  · exact exists_greatest _ 35 (by decide)
  · exact exists_greatest _ 36 (by decide)
  · exact exists_greatest (2 ^ 11 + 1) _ (reach_add (2 ^ 11 + 1) 40 _ 881 (by decide)
      (reach_add 881 40 _ 395 (by decide) (reach_add 395 40 36 6154 (by decide) (by decide))))

/-! ### The closed form for `n ≥ 12` under the hypotheses -/

theorem value (h1 : H1) (h2 : H2) (n : ℕ) (hn : 12 ≤ n) :
    IsGreatest (OMA.S_oeis_a087970.collatzOrbit (2 ^ n + 1)) (3 * 2 ^ n + 4) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e : (2 : ℕ) ^ (0 + 2 * k) = 4 ^ k := by
      rw [zero_add, pow_mul]
      norm_num
    have g := greatest 0 k (by omega) (fun j => by
      rw [e, pow_zero, mul_one]
      exact h1 k (by omega) j)
    rw [zero_add] at g
    exact g
  · have e : (2 : ℕ) ^ (1 + 2 * k) = 2 * 4 ^ k := by
      rw [pow_add, pow_mul]
      norm_num
    have g := greatest 1 k (by omega) (fun j => by
      rw [e, pow_one, mul_comm (3 ^ k) 2]
      have h := h2 k (by omega) j
      omega)
    rw [add_comm 1 (2 * k)] at g
    exact g

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087970.main := by
  intro h1 h2
  have ex : ∀ n : ℕ, ∃ x, IsGreatest (OMA.S_oeis_a087970.collatzOrbit (2 ^ n + 1)) x := by
    intro n
    by_cases hn : n < 12
    · exact small n hn
    · exact ⟨_, value h1 h2 n (by omega)⟩
  choose a ha using ex
  refine ⟨a, ha, ?_⟩
  intro n hn
  have e : ∀ m, 12 ≤ m → a m = 3 * 2 ^ m + 4 :=
    fun m hm => (ha m).unique (value h1 h2 m hm)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 2 = m := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2, e (m + 2) (by omega), e m (by omega), e (m + 1) (by omega)]
  ring

/-! ### The reduction loses nothing -/

set_option maxRecDepth 8000 in
theorem sharp
    (hmain : ∃ a : ℕ → ℕ,
      (∀ n : ℕ, IsGreatest (OMA.S_oeis_a087970.collatzOrbit (2 ^ n + 1)) (a n)) ∧
      (∀ n : ℕ, 13 < n → a n + 2 * a (n - 2) = 3 * a (n - 1))) :
    H1 ∧ H2 := by
  obtain ⟨a, ha, hrec⟩ := hmain
  have b730 : ∀ j : ℕ, OMA.S_oeis_a087970.collatzStep^[j] 730 ≤ 12292 :=
    bounded 730 95 12292
      (reach_add 730 40 _ 319 (by decide) (reach_add 319 40 15 23 (by decide) (by decide)))
      (by decide)
  have b1459 : ∀ j : ℕ, OMA.S_oeis_a087970.collatzStep^[j] 1459 ≤ 24580 :=
    bounded 1459 34 24580 (by decide) (by decide)
  have a12 : a 12 = 12292 := (ha 12).unique (greatest 0 6 (by omega) (fun j => b730 j))
  have a13 : a 13 = 24580 := (ha 13).unique (greatest 1 6 (by omega) (fun j => b1459 j))
  have all : ∀ n, 12 ≤ n → a n = 3 * 2 ^ n + 4 ∧ a (n + 1) = 3 * 2 ^ (n + 1) + 4 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨a12, a13⟩
    | succ n hn ih =>
      obtain ⟨p, q⟩ := ih
      refine ⟨q, ?_⟩
      have r := hrec (n + 1 + 1) (by omega)
      have e1 : n + 1 + 1 - 2 = n := by omega
      have e2 : n + 1 + 1 - 1 = n + 1 := by omega
      rw [e1, e2, p, q] at r
      have e3 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
      have e4 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [e3]
      rw [e4] at r
      omega
  constructor
  · intro k hk j
    have hm : OMA.S_oeis_a087970.collatzStep^[j + 3 * k] (2 ^ (0 + 2 * k) + 1) ∈
        OMA.S_oeis_a087970.collatzOrbit (2 ^ (0 + 2 * k) + 1) := Set.mem_range.2 ⟨_, rfl⟩
    have g := (ha (0 + 2 * k)).2 hm
    rw [Function.iterate_add_apply, phase k 0, (all (0 + 2 * k) (by omega)).1] at g
    have e : (2 : ℕ) ^ (0 + 2 * k) = 4 ^ k := by
      rw [zero_add, pow_mul]
      norm_num
    rw [e, pow_zero, mul_one] at g
    exact g
  · intro k hk j
    have hm : OMA.S_oeis_a087970.collatzStep^[j + 3 * k] (2 ^ (1 + 2 * k) + 1) ∈
        OMA.S_oeis_a087970.collatzOrbit (2 ^ (1 + 2 * k) + 1) := Set.mem_range.2 ⟨_, rfl⟩
    have g := (ha (1 + 2 * k)).2 hm
    rw [Function.iterate_add_apply, phase k 1, (all (1 + 2 * k) (by omega)).1] at g
    have e : (2 : ℕ) ^ (1 + 2 * k) = 2 * 4 ^ k := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e, pow_one, mul_comm (3 ^ k) 2] at g
    omega

end OMA.R_oeis_a087970_R1
