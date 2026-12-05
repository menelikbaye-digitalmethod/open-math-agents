import OMAStatements.S_oeis_a001171

/-!
Reduction of OEIS A001171 by the degree-two coefficients of the square Wishart moment
polynomials. The two inputs follow from Cunden, Mezzadri, Simm and Vivo, J. Math.
Phys. 57 (2016), 111901, equations (42) and (43), doi:10.1063/1.4966642.

For a complex Wick pairing indexed by p, the row labels i and p(i) coincide and the
column labels i and p(i)+1 (cyclically) coincide. Its monomial in the square case is
(z-1) to the power given by the total number of row and column components.
The polynomial U below sums these monomials. The real moment uses the matchings
from the original statement. Its coefficient at degree two is a, since both
component counts are positive.
-/

namespace OMA.R_oeis_a001171_R1

open scoped BigOperators
open OMA.S_oeis_a001171 (a)

-- Degree-two complex forcing recurrence. In equation (42), specialize the
-- dimensions to z-1 and z-1. Set B(k) = (2z-k-1)U(k)-U(k+1). Then
-- (k+3)B(k+1) = k(2z+k+1)B(k)-4kz²U(k).
-- The initial value B(2) = -z²(z-1)² follows from U(1) = (z-1)²,
-- U(2) = 2(z-1)³ and equation (42) at k = 2. Thus z² divides B(k).
-- The constant term of U(k) is (-1)^(k+1) k!.
def H1 : Prop :=
  let U (n : ℕ) : Polynomial ℚ := ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)
  let b (k : ℕ) : ℚ := ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) *
    U k - U (k + 1)).coeff 2
  ∀ k : ℕ, 2 ≤ k →
    ((k : ℚ) + 3) * b (k + 1) = k * ((k : ℚ) + 1) * b k -
      4 * k * ((-1 : ℚ)^(k + 1) * (Nat.factorial k : ℚ))

-- The degree-two coefficient of the real-complex coupling in equation (43)
-- at equal real Wishart dimensions z and z.
def H2 : Prop :=
  let U (n : ℕ) : Polynomial ℚ := ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)
  let b (k : ℕ) : ℚ := ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) *
    U k - U (k + 1)).coeff 2
  ∀ k : ℕ, 2 ≤ k →
    ((k : ℚ) - 1) * ((a (k + 1) : ℚ) + 2 * (a k : ℚ) -
      (2 * (k : ℚ) - 1)^2 * (a (k - 1) : ℚ)) = 3 * b k

theorem eliminate (a b u : ℕ → ℚ)
    (forcing : ∀ k : ℕ, 2 ≤ k →
      ((k : ℚ) + 3) * b (k + 1) = k * ((k : ℚ) + 1) * b k - 4 * k * u k)
    (constantTerm : ∀ k : ℕ, 2 ≤ k → u (k + 1) = -((k : ℚ) + 1) * u k)
    (realMoment : ∀ k : ℕ, 2 ≤ k →
      ((k : ℚ) - 1) * (a (k + 1) + 2 * a k - (2 * (k : ℚ) - 1)^2 * a (k - 1)) =
        3 * b k) :
    ∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 1) * a n =
        -(4 * (n : ℚ) - 1) * a (n - 1)
        + (5 * (n : ℚ)^3 - 16 * (n : ℚ)^2 + 13 * (n : ℚ) - 1) * a (n - 2)
        + (10 * (n : ℚ)^3 - 68 * (n : ℚ)^2 + 150 * (n : ℚ) - 107) * a (n - 3)
        - ((n : ℚ) - 4) * ((n : ℚ) - 2)^2 * (2 * (n : ℚ) - 7)^2 * a (n - 4) := by
  intro n hn
  let k := n - 3
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hn' : n = k + 3 := by dsimp [k]; omega
  have e0 := forcing k hk
  have e1 := forcing (k + 1) (by omega)
  rw [constantTerm k hk] at e1
  simp only [Nat.cast_add, Nat.cast_one] at e1
  have hB : (k : ℚ) * ((k : ℚ) + 4) * b (k + 2) +
      ((k : ℚ) + 1) * (2 * (k : ℚ) + 3) * b (k + 1) -
      (k : ℚ) * ((k : ℚ) + 1)^3 * b k = 0 := by
    linear_combination (k : ℚ) * e1 + ((k : ℚ) + 1)^2 * e0
  let v (j : ℕ) := a (j + 1) + 2 * a j - (2 * (j : ℚ) - 1)^2 * a (j - 1)
  have eV0 : ((k : ℚ) - 1) * v k = 3 * b k := realMoment k hk
  have eV1 : (k : ℚ) * v (k + 1) = 3 * b (k + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, v] using realMoment (k + 1) (by omega)
  have eV2 : ((k : ℚ) + 1) * v (k + 2) = 3 * b (k + 2) := by
    convert realMoment (k + 2) (by omega) using 1
    rw [← show ((k + 2 : ℕ) : ℚ) - 1 = (k : ℚ) + 1 by push_cast; ring]
  have hVprod : ((k : ℚ) * ((k : ℚ) + 1)) *
      (((k : ℚ) + 4) * v (k + 2) + (2 * (k : ℚ) + 3) * v (k + 1) -
        ((k : ℚ) + 1)^2 * ((k : ℚ) - 1) * v k) = 0 := by
    linear_combination 3 * hB + (k : ℚ) * ((k : ℚ) + 4) * eV2 +
      ((k : ℚ) + 1) * (2 * (k : ℚ) + 3) * eV1 -
      (k : ℚ) * ((k : ℚ) + 1)^3 * eV0
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1pos : (0 : ℚ) < (k : ℚ) + 1 := add_pos hkpos (by decide)
  have hV := (mul_eq_zero.mp hVprod).resolve_left (mul_ne_zero (ne_of_gt hkpos) (ne_of_gt hk1pos))
  rw [hn']
  have h1 : k + 3 - 1 = k + 2 := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  have h3 : k + 3 - 3 = k := by omega
  have h4 : k + 3 - 4 = k - 1 := by omega
  have hv1 : k + 1 - 1 = k := by omega
  have hv2 : k + 2 - 1 = k + 1 := by omega
  simp only [h1, h2, h3, h4, Nat.cast_add, Nat.cast_ofNat]
  simp only [v, hv1, hv2, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hV
  linear_combination hV


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001171.main := by
  intro h1 h2 n hn
  let U (j : ℕ) : Polynomial ℚ := ∑ p : Equiv.Perm (Fin j),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i l : Fin j => p i = l)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i l : Fin j =>
         l.val = ((p i).val + 1) % j)).ConnectedComponent)
  let b (j : ℕ) : ℚ := ((2 * Polynomial.X - Polynomial.C ((j : ℚ) + 1)) *
    U j - U (j + 1)).coeff 2
  let u (j : ℕ) : ℚ := (-1)^(j + 1) * (Nat.factorial j : ℚ)
  have hu (j : ℕ) (_ : 2 ≤ j) : u (j + 1) = -((j : ℚ) + 1) * u j := by
    dsimp only [u]
    rw [pow_succ (-1 : ℚ) (j + 1), Nat.factorial_succ]
    push_cast
    ring
  have result := eliminate (fun j => (a j : ℚ)) b u h1 hu h2 n hn
  exact_mod_cast result

end OMA.R_oeis_a001171_R1
