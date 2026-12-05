import Mathlib

/-!
# Eventual coefficientwise monotonicity of stretched spherical Kazhdan–Lusztig polynomials

Source: https://mathoverflow.net/questions/496091
Credit: @betaww

We use the alternating type-A q-Kostant formula for the ordinary Kostka–Foulkes
polynomial. Its degree-m partition function counts unordered sums of exactly m
positive roots, with repetitions. Evaluating the coefficient at
n(η_N) - n(Nλ) - d implements the reversal in the question. Both this exponent and
the determinant shift are computed in the integers. A negative entry of the
content gives an empty tableau set.

The type-A formula is given by Lecouvey, Lenart and Schultze, §2,
https://arxiv.org/abs/2110.15394 . The integral Weyl shift (n-1,...,0)
differs from the usual half-sum of positive roots by a permutation-invariant
constant. The sum can use a permutation or its inverse since their signs agree.
-/

namespace OMA.S_mo_496091

open scoped BigOperators

abbrev PositiveRoot (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Coordinate i of the positive root e_a - e_b, a < b. -/
def rootCoord {n : ℕ} (p : PositiveRoot n) (i : Fin n) : ℤ :=
  (if p.val.1 = i then 1 else 0) - (if p.val.2 = i then 1 else 0)

/-- Multiplicities in a partition into exactly m roots never exceed m. -/
def rootWays {n : ℕ} (m : ℕ) (β : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun a : PositiveRoot n → Fin (m + 1) =>
    (∑ p, (a p).val) = m ∧ ∀ i, ∑ p, ((a p).val : ℤ) * rootCoord p i = β i)).card

def weylShift {n : ℕ} (i : Fin n) : ℤ := n - 1 - (i.val : ℤ)

/-- Coefficient of q^m in the ordinary Kostka–Foulkes polynomial K_{L,E}(q). -/
def kostkaCoeff {n : ℕ} (L E : Fin n → ℤ) (m : ℤ) : ℤ :=
  if m < 0 then 0 else
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
      (rootWays m.toNat (fun i => L (σ i) + weylShift (σ i) - (E i + weylShift i)) : ℤ)

/-- The source statistic n(α), with zero-based row numbers. -/
def rowStat {n : ℕ} (x : Fin n → ℤ) : ℤ := ∑ i, (i.val : ℤ) * x i

/-- Coefficient of q^d in P_{μ,Nλ} with η_N = μ + ((N-1)r+k) in each row. -/
def sphericalCoeff {n : ℕ} (lam mu : Fin n → ℕ) (r : ℕ) (k : ℤ) (N d : ℕ) : ℤ :=
  let L : Fin n → ℤ := fun i => (N : ℤ) * lam i
  let E : Fin n → ℤ := fun i => (mu i : ℤ) + ((N : ℤ) - 1) * r + k
  if ∃ i, E i < 0 then 0 else kostkaCoeff L E (rowStat E - rowStat L - d)

/-- One threshold must work for every coefficient d at once. Partitions are
padded with zeroes to n entries, including their possible nth nonzero part. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d := by
  sorry

end OMA.S_mo_496091
