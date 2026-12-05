import OMAStatements.S_oeis_a319940

-- Reduction oeis-a319940.R1 of A319940: O.g.f. A(x) satisfies [x^n] exp( -n*A(x) ) / (1 - n*x)^n = 0, for n > 0.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a319940_R1

open OMA.S_oeis_a319940

-- Integrality of the diagonal recursion, independently of the congruences.
def H1 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → ∀ n : ℕ, (PowerSeries.coeff n A).den = 1

-- The parity induction step for even row indices.
def H2 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    ∀ n : ℕ, 2 < n → Even n →
      (∀ j : ℕ, 2 < j → j < n → (PowerSeries.coeff j A).num % 2 = 0) →
      (PowerSeries.coeff n A).num % 2 = 0

-- The parity induction step for odd row indices.
def H3 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    ∀ n : ℕ, 2 < n → Odd n →
      (∀ j : ℕ, 2 < j → j < n → (PowerSeries.coeff j A).num % 2 = 0) →
      (PowerSeries.coeff n A).num % 2 = 0

-- The stronger residue on the sparse subsequence, given integrality and parity.
def H4 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    (∀ j : ℕ, 2 < j → (PowerSeries.coeff j A).num % 2 = 0) →
    ∀ k : ℕ, 1 ≤ k → (PowerSeries.coeff (2 ^ k + 1) A).num % 4 = 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a319940.main := by
  intro integral evenStep oddStep sparse A hA
  have hd := integral A hA
  have hparity (n : ℕ) (hn : 2 < n) : (PowerSeries.coeff n A).num % 2 = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have earlier (j : ℕ) (hj : 2 < j) (hjn : j < n) := ih j hjn hj
      rcases Nat.even_or_odd n with he | ho
      · exact evenStep A hA hd n hn he earlier
      · exact oddStep A hA hd n hn ho earlier
  constructor
  · intro n hn
    let a := PowerSeries.coeff n A
    have hmod : a.num % 2 = 0 := hparity n hn
    refine ⟨a.num / 2, ?_⟩
    calc
      a = (a.num : ℚ) := (Rat.coe_int_num_of_den_eq_one (hd n)).symm
      _ = 2 * ((a.num / 2 : ℤ) : ℚ) := by exact_mod_cast (show a.num = 2 * (a.num / 2) by omega)
  · intro k hk
    let a := PowerSeries.coeff (2 ^ k + 1) A
    have hmod : a.num % 4 = 2 := sparse A hA hd hparity k hk
    refine ⟨a.num / 4, ?_⟩
    calc
      a = (a.num : ℚ) := (Rat.coe_int_num_of_den_eq_one (hd (2 ^ k + 1))).symm
      _ = 4 * ((a.num / 4 : ℤ) : ℚ) + 2 :=
        by exact_mod_cast (show a.num = 4 * (a.num / 4) + 2 by omega)

end OMA.R_oeis_a319940_R1
