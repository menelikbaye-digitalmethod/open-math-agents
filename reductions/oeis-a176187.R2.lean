import OMAStatements.S_oeis_a176187

/-! Weight each iterate by its residue modulo four to absorb the possible doubling at prime moduli. -/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a176187_R2

open OMA.S_oeis_a176187

/-- The only shapes where the weight can increase. The weight is the maximum of n and
four times the odd part of n. The order divides the totient, so its odd part divides
the odd part of the totient. At prime powers with base 1 mod 8, the order also divides
half the totient by the supplementary law for 2. At moduli with multiple prime factors,
the order divides the least common multiple of the orders at the prime powers. -/
def H1 : Prop :=
  let weight := fun n : ℕ => if n % 4 = 0 then n else if n % 2 = 0 then 2 * n else 4 * n
  ∀ n : ℕ, 0 < n → weight n < weight (f n) →
    (∃ q e : ℕ, q.Prime ∧ q % 8 ≠ 1 ∧ 0 < e ∧ Even e ∧ 2 * n + 1 = q ^ e) ∨
    (∃ q r a b : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q % 4 = 3 ∧ r % 4 = 3 ∧
      0 < a ∧ 0 < b ∧ n % 4 = 0 ∧ 2 * n + 1 = q ^ a * r ^ b)

/-- Bound the weighted growth at even powers of a prime, along each orbit. -/
def H2 : Prop :=
  let weight := fun n : ℕ => if n % 4 = 0 then n else if n % 2 = 0 then 2 * n else 4 * n
  ∀ start : ℕ, ∃ bound : ℕ, ∀ time : ℕ,
    let n := f^[time] start
    weight n < weight (f n) →
    (∃ q e : ℕ, q.Prime ∧ q % 8 ≠ 1 ∧ 0 < e ∧ Even e ∧ 2 * n + 1 = q ^ e) →
    weight (f n) ≤ bound

/-- Bound the weighted growth at the remaining moduli with two distinct prime factors. -/
def H3 : Prop :=
  let weight := fun n : ℕ => if n % 4 = 0 then n else if n % 2 = 0 then 2 * n else 4 * n
  ∀ start : ℕ, ∃ bound : ℕ, ∀ time : ℕ,
    let n := f^[time] start
    weight n < weight (f n) →
    (∃ q r a b : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q % 4 = 3 ∧ r % 4 = 3 ∧
      0 < a ∧ 0 < b ∧ n % 4 = 0 ∧ 2 * n + 1 = q ^ a * r ^ b) →
    weight (f n) ≤ bound

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a176187.main := by
  intro hShape hSquare hTwo start
  let weight := fun n : ℕ => if n % 4 = 0 then n else if n % 2 = 0 then 2 * n else 4 * n
  obtain ⟨squareBound, hSquare⟩ := hSquare start
  obtain ⟨twoBound, hTwo⟩ := hTwo start
  let bound := max (max 4 (weight start)) (max squareBound twoBound)
  have hFour : 4 ≤ bound := (le_max_left _ _).trans (le_max_left _ _)
  have hStart : weight start ≤ bound := (le_max_right _ _).trans (le_max_left _ _)
  have hSquareBound : squareBound ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have hTwoBound : twoBound ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  have hZero : f 0 = 1 := by
    change orderOf (2 : ZMod 1) = 1
    rw [show (2 : ZMod 1) = 1 from Subsingleton.elim _ _, orderOf_one]
  have hWeightZero : weight (f 0) = 4 := by rw [hZero]; rfl
  have hOrbit : ∀ time : ℕ, weight (f^[time] start) ≤ bound := by
    intro time
    induction time with
    | zero => exact hStart
    | succ time ih =>
      rw [Function.iterate_succ_apply']
      by_cases hz : f^[time] start = 0
      · rw [hz, hWeightZero]
        exact hFour
      by_cases hg : weight (f^[time] start) < weight (f (f^[time] start))
      · rcases hShape _ (Nat.pos_of_ne_zero hz) hg with hs | ht
        · exact (hSquare time hg hs).trans hSquareBound
        · exact (hTwo time hg ht).trans hTwoBound
      · exact (le_of_not_gt hg).trans ih
  have hLe (n : ℕ) : n ≤ weight n := by
    dsimp [weight]
    split
    · exact le_rfl
    · split <;> omega
  let orbit : ℕ → Fin (bound + 1) := fun time =>
    ⟨f^[time] start, Nat.lt_succ_of_le ((hLe _).trans (hOrbit time))⟩
  obtain ⟨j, k, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  have repeatFrom {a b : ℕ} (hab : a < b) (h : f^[a] start = f^[b] start) :
      ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, f^[m + p] start = f^[m] start := by
    refine ⟨a, b - a, by omega, ?_⟩
    intro m hm
    calc
      f^[m + (b - a)] start = f^[m - a] (f^[b] start) := by
        rw [← Function.iterate_add_apply, show m + (b - a) = (m - a) + b by omega]
      _ = f^[m - a] (f^[a] start) := congrArg _ h.symm
      _ = f^[m] start := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact repeatFrom hjk (congrArg Fin.val heq)
  · exact repeatFrom hkj (congrArg Fin.val heq.symm)

end OMA.R_oeis_a176187_R2
