import Mathlib

/-!
# A105887: Primes for which -15 is a primitive root.

Source: https://oeis.org/A105887
Credit: @Jakeybakeypants

The sequence lists the primes `p` for which `-15` is a primitive root, that is, the residue
class of `-15` has multiplicative order `p - 1` in `ZMod p`. Apart from `2`, every term is
congruent to `7`, `11`, `13` or `14` modulo `15`.

Notation of the entry (comment of Jianing Song):
* `Pi(N, b)` is the number of primes `p <= N` with `p == b (mod 15)`;
* `Q(N)` is the number of terms `p` of the sequence with `2 < p <= N`;
* `Q(N, b)` is the number of terms `p <= N` of the sequence with `p == b (mod 15)`;
* `C = prod_{p prime} (1 - 1 / (p * (p - 1)))` is Artin's constant (A005596).

Conjecture in the entry:
* `Q(N, 7)  ~ (10/47) * Q(N) ~ ( 80/95) * C * Pi(N, 7)`;
* `Q(N, 11) ~ (12/47) * Q(N) ~ ( 96/95) * C * Pi(N, 11)`;
* `Q(N, 13) ~ (10/47) * Q(N) ~ ( 80/95) * C * Pi(N, 13)`;
* `Q(N, 14) ~ (15/47) * Q(N) ~ (120/95) * C * Pi(N, 14)`.

Formalization: `f ~ g` is stated as `f N / g N` tends to `1`. For each residue both
equivalences are stated with `Q(N, b)` in the numerator.
-/

namespace OMA.S_oeis_a105887

/-- Membership in A105887. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (-15 : ZMod p) = p - 1

/-- `Pi(N, b)`: primes `p <= N` with `p == b (mod 15)`. -/
noncomputable def Pi (N b : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ p % 15 = b}

/-- `Q(N)`: terms `p` of the sequence with `2 < p <= N`. -/
noncomputable def Q (N : ℕ) : ℕ :=
  Set.ncard {p : ℕ | 2 < p ∧ p ≤ N ∧ InSeq p}

/-- `Q(N, b)`: terms `p <= N` of the sequence with `p == b (mod 15)`. -/
noncomputable def Qb (N b : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ≤ N ∧ InSeq p ∧ p % 15 = b}

/-- Artin's constant (A005596). -/
noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The pair of asymptotic equivalences for the residue `b` with constants `r` and `s`. -/
def Claim (b : ℕ) (r s : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Qb N b : ℝ) / (r * (Q N : ℝ))) Filter.atTop (nhds 1) ∧
  Filter.Tendsto (fun N : ℕ => (Qb N b : ℝ) / (s * artinConstant * (Pi N b : ℝ)))
    Filter.atTop (nhds 1)

theorem main :
    Claim 7 (10 / 47) (80 / 95) ∧ Claim 11 (12 / 47) (96 / 95) ∧
    Claim 13 (10 / 47) (80 / 95) ∧ Claim 14 (15 / 47) (120 / 95) := by
  sorry

end OMA.S_oeis_a105887
