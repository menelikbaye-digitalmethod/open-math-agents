import OMAStatements.S_oeis_a351871
import Mathlib

/-!
# Bounded returns and cycles for the gcd recurrence

If the next term is c, the preceding terms a and b satisfy
4(a+b) ≤ c². Infinitely many visits to bounded values force infinitely
many visits to a finite set of pairs. As the pair determines the future,
every orbit either repeats or tends to infinity.

Source: OEIS A351871. Credit: @neurofoo.
-/

namespace OMA.R_oeis_a351871_R1

open OMA.S_oeis_a351871

theorem predecessor_bound (a b : ℕ) :
    4 * (a + b) ≤ (a.gcd b + (a + b) / a.gcd b) ^ 2 := by
  let g := a.gcd b
  let q := (a + b) / g
  have prod : q * g = a + b :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  change 4 * (a + b) ≤ (g + q) ^ 2
  rw [← prod]
  have amgm (u v : ℕ) : 4 * (u * v) ≤ (v + u) ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  exact amgm q g

private theorem step_bound (x y i : ℕ) :
    4 * ((st x y i).1 + (st x y i).2) ≤ (term x y (i + 2)) ^ 2 := by
  exact predecessor_bound (st x y i).1 (st x y i).2

private theorem uniform_time (m : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ i < m, ∃ N, ∀ t ≥ N, P i t) :
    ∃ N, ∀ t ≥ N, ∀ i < m, P i t := by
  induction m with
  | zero => exact ⟨0, by omega⟩
  | succ m ih =>
    obtain ⟨N, prev⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨M, last⟩ := h m (by omega)
    refine ⟨max N M, ?_⟩
    intro t ht i hi
    by_cases e : i = m
    · subst i
      exact last t (by omega)
    · exact prev t (by omega) i (by omega)

private theorem period_of_repeat {x y i j : ℕ} (hij : i < j) (eq : st x y i = st x y j) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n := by
  have same (t : ℕ) : st x y (i + t) = st x y (j + t) := by
    induction t with
    | zero => exact eq
    | succ t ih =>
      change st x y ((i + t) + 1) = st x y ((j + t) + 1)
      simp only [st, ih]
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have shift : i + t + (j - i) = j + t := by omega
  exact shift ▸ congrArg Prod.fst (same t).symm

theorem escape_of_no_repeat (x y : ℕ)
    (inj : ∀ i j : ℕ, st x y i = st x y j → i = j) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ term x y n := by
  intro B
  have avoid (a b : ℕ) : ∃ K : ℕ, ∀ t ≥ K, st x y t ≠ (a, b) := by
    by_cases seen : ∃ j : ℕ, st x y j = (a, b)
    · obtain ⟨j, hj⟩ := seen
      refine ⟨j + 1, ?_⟩
      intro t ht he
      have eq := inj t j (he.trans hj.symm)
      omega
    · exact ⟨0, fun t _ he => seen ⟨t, he⟩⟩
  let m := B ^ 2 + 1
  obtain ⟨K, out⟩ := uniform_time m
    (fun a t => ∀ b < m, st x y t ≠ (a, b))
    (fun a _ => uniform_time m (fun b t => st x y t ≠ (a, b)) (fun b _ => avoid a b))
  refine ⟨K + 2, ?_⟩
  intro n hn
  let t := n - 2
  have after : K ≤ t := by dsimp [t]; omega
  have idx : t + 2 = n := by dsimp [t]; omega
  have bound := step_bound x y t
  rw [idx] at bound
  by_cases low : term x y n < B
  · have sq : (term x y n) ^ 2 ≤ B ^ 2 := by
      simpa only [Nat.pow_two] using Nat.mul_self_le_mul_self (Nat.le_of_lt low)
    have small₁ : (st x y t).1 < m := by dsimp [m]; omega
    have small₂ : (st x y t).2 < m := by dsimp [m]; omega
    exact False.elim (out t after _ small₁ _ small₂ rfl)
  · omega

/-- Every orbit tends to infinity or is eventually periodic. This holds
even when one or both initial terms are zero. -/
theorem orbit_dichotomy (x y : ℕ) :
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ term x y n) ∨
    (∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n) := by
  by_cases repeated : ∃ i j : ℕ, i < j ∧ st x y i = st x y j
  · obtain ⟨i, j, lt, eq⟩ := repeated
    exact Or.inr (period_of_repeat lt eq)
  · have inj (i j : ℕ) (eq : st x y i = st x y j) : i = j := by
      by_cases lt : i < j
      · exact False.elim (repeated ⟨i, j, lt, eq⟩)
      by_cases gt : j < i
      · exact False.elim (repeated ⟨j, i, gt, eq.symm⟩)
      omega
    exact Or.inl (escape_of_no_repeat x y inj)

/-- A bounded subsequence already forces a genuine eventual period. -/
theorem cycle_of_bounded_visits (x y B : ℕ) (visits : ∀ N, ∃ n ≥ N, term x y n ≤ B) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n := by
  rcases orbit_dichotomy x y with escape | cycle
  · obtain ⟨N, above⟩ := escape (B + 1)
    obtain ⟨n, hn, small⟩ := visits N
    have large := above n hn
    omega
  · exact cycle

/-- No pair repeats in an orbit started from two positive odd terms. -/
def H1 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Odd x → Odd y →
  ∀ i j : ℕ, st x y i = st x y j → i = j

/-- A single bounded range is visited arbitrarily late on each of the
other positive orbits. Both preceding coordinates are then bounded. -/
def H2 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ¬(Odd x ∧ Odd y) →
  ∃ B : ℕ, ∀ N, ∃ n ≥ N, term x y n ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351871.main := by
  intro odd_orbit mixed_orbit x y hx hy
  constructor
  · intro h
    exact Filter.tendsto_atTop_atTop.mpr
      (escape_of_no_repeat x y (odd_orbit x y hx hy h.1 h.2))
  · intro h
    obtain ⟨B, visits⟩ := mixed_orbit x y hx hy h
    exact cycle_of_bounded_visits x y B visits

end OMA.R_oeis_a351871_R1
