import OMAStatements.S_oeis_a078444

-- Reduction oeis-a078444.R2 of A078444: Floor of geometric mean of two consecutive primes.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A078444 states `√(p_n p_(n+1)) > (p_n + p_(n+1))/2 - 1` for `n ≥ 1`.

`main` splits it at `n = 50`.  The indices `n < 50` are proved here from the table of the
first 51 primes: for consecutive primes `p ≤ q` with `(q - p - 1)^2 < 4 p` one gets
`√q - √p < 1`.  The open part is `H1`: Andrica's inequality `√p_(n+1) - √p_n < 1` from
index `50` on (the OEIS entry notes that Andrica's conjecture implies this statement).
`H2` is the elementary real step: `0 < a ≤ b` and `√b - √a < 1` force
`√(a b) > (a + b)/2 - 1`, because `(a + b)/2 - √(a b) = (√b - √a)^2 / 2 < 1/2`.

A counterexample search over the first 148,933 primes (all primes below 2,000,000) found none;
the smallest slack of the target inequality on that range is `√77 - 15/2 ≈ 0.775` at `n = 3`.
-/

namespace OMA.R_oeis_a078444_R2

/-- Andrica's inequality from index `50` on. -/
def H1 : Prop := ∀ n : ℕ, 50 ≤ n →
  Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1

/-- The real-algebra bridge from Andrica's inequality to the geometric-mean inequality. -/
def H2 : Prop := ∀ a b : ℝ, 0 < a → a ≤ b →
  Real.sqrt b - Real.sqrt a < 1 → Real.sqrt (a * b) > (a + b) / 2 - 1

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma tab : ∀ i < 51,
    Nat.Prime (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0) ∧ Nat.count Nat.Prime (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0) = i := by
  decide +kernel

/-- Consecutive gaps on the table: `p ≤ q` and `(q - p - 1)^2 < 4 p`. -/
lemma gaps : ∀ n < 50,
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD n 0 + 1 ≤ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD (n + 1) 0 ∧
    (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD (n + 1) 0 - ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD n 0 - 1) ^ 2 < 4 * ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD n 0 := by
  decide +kernel

lemma nth_eq (i : ℕ) (hi : i < 51) :
    Nat.nth Nat.Prime i = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0 := by
  obtain ⟨h1, h2⟩ := tab i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- `√q - √p < 1` from `p + 1 ≤ q` and `(q - p - 1)^2 < 4 p`. -/
lemma key (p q : ℕ) (hpq : p + 1 ≤ q) (h : (q - p - 1) ^ 2 < 4 * p) :
    Real.sqrt q - Real.sqrt p < 1 := by
  set d := q - p - 1 with hd
  have hq : (q : ℝ) = p + 1 + d := by
    have : q = p + 1 + d := by omega
    rw [this]; push_cast; ring
  have hdr : ((d : ℝ) / 2) ^ 2 < p := by
    have : ((d ^ 2 : ℕ) : ℝ) < ((4 * p : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  have hs : (d : ℝ) / 2 < Real.sqrt p :=
    (Real.lt_sqrt (by positivity)).mpr hdr
  have hsp := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hsp0 := Real.sqrt_nonneg (p : ℝ)
  have hlt : Real.sqrt q < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by positivity), hq]
    nlinarith
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078444.main := by
  intro h1 h2 n hn
  have hpos : (0 : ℝ) < (n.nth Nat.Prime : ℝ) := by
    have := (Nat.prime_nth_prime n).two_le
    exact_mod_cast (by omega : 0 < n.nth Nat.Prime)
  have hle : (n.nth Nat.Prime : ℝ) ≤ ((n + 1).nth Nat.Prime : ℝ) := by
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)).le
  refine h2 _ _ hpos hle ?_
  rcases Nat.lt_or_ge n 50 with hn50 | hn50
  · rw [nth_eq n (by omega), nth_eq (n + 1) (by omega)]
    obtain ⟨g1, g2⟩ := gaps n hn50
    exact key _ _ g1 g2
  · exact h1 n hn50

end OMA.R_oeis_a078444_R2
