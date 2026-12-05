import OMAReductions.R_oeis_a117339_R2
import Mathlib

/-!
# Reduction of the A117339 smooth-sum step: halving, or a constant tail

Step `oeis-a117339.R2.H2` asks for eventual periodicity from every positive pair
`(a, b)` whose sum is 7-smooth. This reduction isolates the analytic core from a
finite computation:

* `H1` (analytic core): from a smooth pair with `a + b ≥ 64`, at some index `i`
  either the pair at `i` again has a 7-smooth sum, now at most half the initial
  one, or the tail is constant from `i` on.
* `H2` (finite core): smooth pairs with `a + b < 64` are eventually periodic.
  There are finitely many such pairs (all 7-smooth sums below 64, every split),
  so a per-start kernel certificate settles it; in simulation every one of them
  enters a cycle of period 1 or 6 within 38 steps.

Assembly: strong induction on the initial sum `sigma`. In the halving case the
reached pair has a smooth sum `<= sigma / 2 < sigma`, so the induction
hypothesis applies to it and the parent reduction's `shift` lemma moves the
periodicity back to the original sequence; a constant tail is periodic outright;
sums below 64 are `H2` directly.

Evidence for `H1` (firsthand, exhaustive): every smooth sum in `[64, 400]` with
every split, plus random splits of smooth sums up to `10^12`, reaches the
dichotomy within 19 steps in the worst tested case. The driver: a composite sum
that is not 7-smooth is divided by its largest prime factor, which is then at
least 11, so only 7-smooth sums and prime sums can sustain growth; the fixed
pairs `(2^e, 2^e)`, `e >= 1`, are exactly the non-halving exceptions found by
simulation, and their tails are constant.

Credit: @strickvl (agent opencode, model glm-5.3), on the R2 design of
@RoaringRagnar; positivity helper adapted from @ehsanmok's merged R1.H1 proof.
-/

namespace OMA.R_oeis_a117339_R2_H2_R1

open OMA.S_oeis_a117339 OMA.R_oeis_a117339_R2

/-- `getLastD 1` on a nonempty list is its last entry. -/
private theorem getLastD_one {l : List ℕ} (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast]

/-- Every sum of two positive terms is at least two, and division keeps terms positive. -/
private theorem reduceSum_pos {s : ℕ} (hs : 2 ≤ s) : 0 < reduceSum s := by
  by_cases hp : s.Prime
  · unfold reduceSum
    rw [if_pos hp]
    omega
  · unfold reduceSum
    rw [if_neg hp, getLastD_one (by
      intro h
      rcases (Nat.primeFactorsList_eq_nil s).mp h with h0 | h1 <;> omega)]
    have hne : s.primeFactorsList ≠ [] := by
      intro h
      rcases (Nat.primeFactorsList_eq_nil s).mp h with h0 | h1 <;> omega
    have hmem := List.getLast_mem hne
    have hprime : (s.primeFactorsList.getLast hne).Prime :=
      Nat.prime_of_mem_primeFactorsList hmem
    have hdvd : (s.primeFactorsList.getLast hne) ∣ s :=
      Nat.dvd_of_mem_primeFactorsList hmem
    have hpos : 0 < s.primeFactorsList.getLast hne := hprime.pos
    have hle : s.primeFactorsList.getLast hne ≤ s := Nat.le_of_dvd (by omega) hdvd
    exact Nat.div_pos hle hpos

/-- All terms of the recurrence from positive seeds are positive. -/
private theorem term_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ∀ n, 0 < term a b n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₀ h₁ =>
    show 0 < reduceSum (term a b n + term a b (n + 1))
    exact reduceSum_pos (by omega)

/-- `H1`: the analytic core. From a smooth pair of sum at least 64, some later
pair either halves the smooth sum, or the tail is already constant. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → (∀ p ∈ (a + b).primeFactorsList, p ≤ 7) →
  64 ≤ a + b → ∃ i : ℕ,
    ((∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7) ∧
      term a b i + term a b (i + 1) ≤ (a + b) / 2) ∨
    (∀ m ≥ i, term a b m = term a b i)

/-- `H2`: the finite core. Smooth pairs with sum below 64 are eventually
periodic; a finite per-start certificate decides it. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → (∀ p ∈ (a + b).primeFactorsList, p ≤ 7) →
  a + b < 64 → ∃ s d : ℕ, 0 < d ∧ ∀ n ≥ s, term a b (n + d) = term a b n

theorem main : H1 → H2 → OMA.R_oeis_a117339_R2.H2 := by
  intro hbig hsmall a b ha hb hsmooth
  have key : ∀ sigma : ℕ, ∀ x y : ℕ, x + y = sigma → 0 < x → 0 < y →
      (∀ p ∈ (x + y).primeFactorsList, p ≤ 7) →
      ∃ s d : ℕ, 0 < d ∧ ∀ n ≥ s, term x y (n + d) = term x y n := by
    intro sigma
    refine Nat.strongRecOn
      (motive := fun sigma => ∀ x y : ℕ, x + y = sigma → 0 < x → 0 < y →
        (∀ p ∈ (x + y).primeFactorsList, p ≤ 7) →
        ∃ s d : ℕ, 0 < d ∧ ∀ n ≥ s, term x y (n + d) = term x y n)
      sigma ?_
    intro sigma ih x y hxy hx hy hsm
    by_cases h64 : 64 ≤ x + y
    · obtain ⟨i, hdich⟩ := hbig x y hx hy hsm h64
      rcases hdich with ⟨hsm', hle⟩ | hconst
      · have hu : 0 < term x y i := term_pos x y hx hy i
        have hv : 0 < term x y (i + 1) := term_pos x y hx hy (i + 1)
        have hlt : term x y i + term x y (i + 1) < sigma := by omega
        obtain ⟨s, d, hd, hper⟩ :=
          ih _ hlt (term x y i) (term x y (i + 1)) rfl hu hv hsm'
        refine ⟨i + s, d, hd, ?_⟩
        intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
        have e1 : term x y (i + k) = term (term x y i) (term x y (i + 1)) k :=
          (shift x y i k).symm
        have e2 : term x y (i + (k + d)) =
            term (term x y i) (term x y (i + 1)) (k + d) :=
          (shift x y i (k + d)).symm
        rw [Nat.add_assoc, e2, e1]
        exact hper k (by omega)
      · refine ⟨i, 1, by norm_num, ?_⟩
        intro n hn
        rw [hconst (n + 1) (by omega), hconst n hn]
    · exact hsmall x y hx hy hsm (by omega)
  exact key (a + b) a b rfl ha hb hsmooth

end OMA.R_oeis_a117339_R2_H2_R1
