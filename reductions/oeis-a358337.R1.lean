import OMAStatements.S_oeis_a358337
import Mathlib

-- Reduction oeis-a358337.R1 of A358337: Earliest infinite sequence of distinct integers on a square spiral such that every number equals the sum of its four adjacent neig
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target asks for the earliest sum spiral (injective, every value the sum of its four
neighbours, earliest in the priority order 0, 1, -1, 2, -2, ...) and for its surjectivity.
`main` builds the earliest sum spiral from the existence of any sum spiral (`H1`), by the
greedy construction of the OEIS entry ("an extra check is needed to keep the sequence
infinite"): at step `n`, among all sum spirals that agree with the prefix built so far, take one
whose value at `n` has the least priority (`step`, via `Nat.find`). The prefixes are consistent
and each one extends to a sum spiral, so the limit `a` is a sum spiral: injectivity and the
neighbour-sum identity only involve finitely many indices, where `a` agrees with some sum spiral.
By construction no sum spiral agreeing with `a` before `n` has an earlier value at `n`.
`H2` is the open part: the earliest sum spiral is surjective (OEIS conjecture: a permutation of
the integers).
`H1` asks for one injective integer solution of the four-neighbour sum rule on the spiral (values
can be propagated row by row from two free rows; injectivity is the work).
-/

namespace OMA.R_oeis_a358337_R1

open OMA.S_oeis_a358337

/-- Some sum spiral exists. -/
def H1 : Prop := ∃ a : ℕ → ℤ, IsSumSpiral a

/-- The earliest sum spiral is surjective. -/
def H2 : Prop := ∀ a : ℕ → ℤ, IsSumSpiral a →
    (∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n)) →
    ∀ x : ℤ, x ∈ Set.range a

/-- One greedy step: if the prefix `q` below `n` extends to a sum spiral, some extension has the
earliest possible value at `n`. -/
theorem step (q : ℕ → ℤ) (n : ℕ) :
    ∃ v : ℤ, (∃ b, IsSumSpiral b ∧ ∀ i < n, b i = q i) →
      (∃ b, IsSumSpiral b ∧ (∀ i < n, b i = q i) ∧ b n = v) ∧
      ∀ b, IsSumSpiral b → (∀ i < n, b i = q i) → priority v ≤ priority (b n) := by
  classical
  by_cases h : ∃ b, IsSumSpiral b ∧ ∀ i < n, b i = q i
  · have hne : ∃ k : ℕ, ∃ b, IsSumSpiral b ∧ (∀ i < n, b i = q i) ∧ priority (b n) = k := by
      obtain ⟨b, hb, hbq⟩ := h
      exact ⟨_, b, hb, hbq, rfl⟩
    obtain ⟨b, hb, hbq, hbk⟩ := Nat.find_spec hne
    refine ⟨b n, fun _ => ⟨⟨b, hb, hbq, rfl⟩, ?_⟩⟩
    intro b' hb' hb'q
    rw [hbk]
    exact Nat.find_min' hne ⟨b', hb', hb'q, rfl⟩
  · exact ⟨0, fun h' => absurd h' h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358337.main := by
  intro h1 h2
  choose f hf using step
  let P : ℕ → ℕ → ℤ := fun n =>
    Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => (0 : ℤ))
      (fun k qk => Function.update qk k (f qk k)) n
  have hP : ∀ k, P (k + 1) = Function.update (P k) k (f (P k) k) := fun k => rfl
  -- the prefixes are consistent
  have hstab : ∀ k i, i < k → P k i = P (i + 1) i := by
    intro k
    induction k with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [hP k, Function.update_apply, if_neg (by omega)]
        exact ih i hlt
      · subst heq
        rfl
  -- every prefix extends to a sum spiral
  have hgood : ∀ k, ∃ b, IsSumSpiral b ∧ ∀ i < k, b i = P k i := by
    intro k
    induction k with
    | zero =>
      obtain ⟨b, hb⟩ := h1
      exact ⟨b, hb, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨⟨b, hb, hbq, hbk⟩, _⟩ := hf (P k) k ih
      refine ⟨b, hb, fun i hi => ?_⟩
      rw [hP k, Function.update_apply]
      split_ifs with hik
      · subst hik
        exact hbk
      · exact hbq i (by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ n, a n = P (n + 1) n := ⟨_, fun n => rfl⟩
  -- `a` agrees with the extension of the prefix of length `k` below `k`
  have hagree : ∀ k, ∃ b, IsSumSpiral b ∧ ∀ i < k, b i = a i := by
    intro k
    obtain ⟨b, hb, hbq⟩ := hgood k
    exact ⟨b, hb, fun i hi => by rw [hbq i hi, hstab k i hi, ha i]⟩
  have hspiral : IsSumSpiral a := by
    constructor
    · have key : ∀ i j, i < j → a i = a j → False := by
        intro i j hlt he
        obtain ⟨b, hb, hbq⟩ := hagree (j + 1)
        have := hb.1 ((hbq i (by omega)).trans (he.trans (hbq j (by omega)).symm))
        omega
      intro i j hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact key i j hlt hij
      · exact key j i hlt hij.symm
    · intro n
      obtain ⟨b0, hb0⟩ := h1
      obtain ⟨N, hN, -⟩ := hb0.2 n
      obtain ⟨b, hb, hbq⟩ := hagree (N.sup id + n + 1)
      have hlt : ∀ i ∈ N, i < N.sup id + n + 1 := by
        intro i hi
        have := Finset.le_sup (f := id) hi
        simp only [id] at this
        omega
      obtain ⟨N', hN', hbn⟩ := hb.2 n
      have hNN : N' = N := by
        ext i
        rw [hN', hN]
      refine ⟨N, hN, ?_⟩
      rw [← hbq n (by omega), hbn, hNN]
      exact Finset.sum_congr rfl (fun i hi => hbq i (hlt i hi))
  have hmin : ∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n) := by
    intro b hb n hbn
    have hv : a n = f (P n) n := by
      rw [ha n, hP n, Function.update_apply, if_pos rfl]
    rw [hv]
    exact (hf (P n) n (hgood n)).2 b hb (fun i hi => by rw [← hbn i hi, ha i, hstab n i hi])
  exact ⟨a, hspiral, hmin, h2 a hspiral hmin⟩

end OMA.R_oeis_a358337_R1
