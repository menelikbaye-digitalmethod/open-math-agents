import Mathlib

/-!
# A200785: T(n,k) is the number of arrays of n+2 elements from {0,1,...,k} with no two consecutive ascents.

Source: https://oeis.org/A200785
Credit: @xor2k

N. J. A. Sloane (May 21 2013), comment in A200785:
  All the conjectured formulas are true, and follow from the Burstein-Mansour paper.

The conjectured (empirical) formulas of the entry (R. H. Hardin, Nov 22 2011), all stated here:
  Empirical formulas for columns:
  k=1: a(n) = 2*a(n-1)
  k=2: a(n) = 3*a(n-1) -a(n-3)
  k=3: a(n) = 4*a(n-1) -4*a(n-3) +a(n-4)
  k=4: a(n) = 5*a(n-1) -10*a(n-3) +5*a(n-4)
  k=5: a(n) = 6*a(n-1) -20*a(n-3) +15*a(n-4) -a(n-6)
  k=6: a(n) = 7*a(n-1) -35*a(n-3) +35*a(n-4) -7*a(n-6) +a(n-7)
  k=7: a(n) = 8*a(n-1) -56*a(n-3) +70*a(n-4) -28*a(n-6) +8*a(n-7)
  Empirical recurrence for general column k:
  0 = sum{i=0..floor(k/3) (binomial(k+1,3*i+1)*T(n-(3*i+1),k))}
      - sum{i=0..floor((k+1)/3) (binomial(k+1,3*i)*T(n-3*i,k))}
  Formulae for rows:
  T(1,k) = (5/6)*k^3 + 3*k^2 + (19/6)*k + 1
  ... (T(2,k), ..., T(7,k), polynomials of degree n+2 in k, copied below in `main`).

Formalization notes:
* T(n,k) for n ≥ 1, k ≥ 1 (the table of the entry, offset 1,1). An array of n+2 elements from
  {0,...,k} is a function `x : Fin (n + 2) → Fin (k + 1)`; it has two consecutive ascents if
  x(i) < x(i+1) < x(i+2) for some i (with i + 2 ≤ n + 1), so T(n,k) counts the functions with
  no such i. The definition makes sense for every n, k; only n, k ≥ 1 are used in `main`.
* The table is read by antidiagonals: the data 8, 26, 16, 60, 75, 32, ... is
  T(1,1), T(1,2), T(2,1), T(1,3), T(2,2), T(3,1), ...  A Python evaluation of this definition
  (brute force for small n, k, and a transfer count otherwise) gives
  8, 26, 16, 60, 75, 32, 115, 225, 216, 64, 196, 530, 840, 622, 128, 308, 1071, 2425, 3136, 1791,
  ... compared with DATA: identical for all 45 terms of the entry.
* In the column formulas a(n) means T(n,k) for the fixed k. No range of n is given in the entry;
  the recurrences are stated (in ℤ) for every n for which all terms are in the table, i.e. all
  indices are ≥ 1: for the general column k ≥ 1 this is n > 3*floor(k/3) + 1 and
  n > 3*floor((k+1)/3); for k = 1..7 it is n > 1, 3, 4, 4, 6, 7, 7 respectively.
* The row formulas are stated in ℚ for every k ≥ 1 (the columns of the table).
* Max Alekseyev's Bell-polynomial formula (proved by him, not a conjecture) is not part of the
  claim.
-/

namespace OMA.S_oeis_a200785

/-- T(n,k): the number of arrays `x(0..n+1)` with entries in `{0,...,k}` and no two consecutive
ascents, i.e. no `i` with `x(i) < x(i+1) < x(i+2)`. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 2) → Fin (k + 1))).filter (fun x =>
    ∀ i : Fin n, ¬ (x ⟨i, by omega⟩ < x ⟨i + 1, by omega⟩ ∧
      x ⟨i + 1, by omega⟩ < x ⟨i + 2, by omega⟩))).card

/-- All the conjectured formulas of the entry: the general column recurrence, the column
recurrences for k = 1..7, and the row polynomials T(1,k), ..., T(7,k). -/
theorem main :
    (∀ k n : ℕ, 1 ≤ k → 3 * (k / 3) + 1 < n → 3 * ((k + 1) / 3) < n →
      (0 : ℤ) = (∑ i ∈ Finset.range (k / 3 + 1),
          ((k + 1).choose (3 * i + 1) : ℤ) * T (n - (3 * i + 1)) k) -
        ∑ i ∈ Finset.range ((k + 1) / 3 + 1), ((k + 1).choose (3 * i) : ℤ) * T (n - 3 * i) k) ∧
    (∀ n : ℕ, 1 < n → (T n 1 : ℤ) = 2 * T (n - 1) 1) ∧
    (∀ n : ℕ, 3 < n → (T n 2 : ℤ) = 3 * T (n - 1) 2 - T (n - 3) 2) ∧
    (∀ n : ℕ, 4 < n → (T n 3 : ℤ) = 4 * T (n - 1) 3 - 4 * T (n - 3) 3 + T (n - 4) 3) ∧
    (∀ n : ℕ, 4 < n → (T n 4 : ℤ) = 5 * T (n - 1) 4 - 10 * T (n - 3) 4 + 5 * T (n - 4) 4) ∧
    (∀ n : ℕ, 6 < n → (T n 5 : ℤ) =
      6 * T (n - 1) 5 - 20 * T (n - 3) 5 + 15 * T (n - 4) 5 - T (n - 6) 5) ∧
    (∀ n : ℕ, 7 < n → (T n 6 : ℤ) =
      7 * T (n - 1) 6 - 35 * T (n - 3) 6 + 35 * T (n - 4) 6 - 7 * T (n - 6) 6 + T (n - 7) 6) ∧
    (∀ n : ℕ, 7 < n → (T n 7 : ℤ) =
      8 * T (n - 1) 7 - 56 * T (n - 3) 7 + 70 * T (n - 4) 7 - 28 * T (n - 6) 7 + 8 * T (n - 7) 7) ∧
    (∀ k : ℕ, 1 ≤ k → (T 1 k : ℚ) = (5/6) * k^3 + 3 * k^2 + (19/6) * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (T 2 k : ℚ) =
      (17/24) * k^4 + (43/12) * k^3 + (151/24) * k^2 + (53/12) * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (T 3 k : ℚ) =
      (7/12) * k^5 + (47/12) * k^4 + (39/4) * k^3 + (133/12) * k^2 + (17/3) * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (T 4 k : ℚ) = (349/720) * k^6 + (321/80) * k^5 + (1883/144) * k^4 +
      (1013/48) * k^3 + (3139/180) * k^2 + (413/60) * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (T 5 k : ℚ) = (2017/5040) * k^7 + (1427/360) * k^6 + (5759/360) * k^5 +
      (607/18) * k^4 + (28459/720) * k^3 + (9113/360) * k^2 + (848/105) * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (T 6 k : ℚ) = (6679/20160) * k^8 + (4799/1260) * k^7 +
      (26449/1440) * k^6 + (2162/45) * k^5 + (212153/2880) * k^4 + (6019/90) * k^3 +
      (174571/5040) * k^2 + (3893/420) * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (T 7 k : ℚ) = (99377/362880) * k^9 + (48247/13440) * k^8 +
      (243673/12096) * k^7 + (60529/960) * k^6 + (2076437/17280) * k^5 + (274529/1920) * k^4 +
      (952027/9072) * k^3 + (152461/3360) * k^2 + (26399/2520) * k + 1) := by
  sorry

end OMA.S_oeis_a200785
