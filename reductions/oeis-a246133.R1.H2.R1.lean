import OMAReductions.R_oeis_a246133_R1

/-!
# Reduction of step oeis-a246133.R1.H2 to its arithmetic core

Credit: @Pampasgras

The step says: an odd `n > 1` that is not a prime power never satisfies `n ^ 3 ∣ C(2n, n) - 2`.
For odd `n` this is the converse of Wolstenholme's theorem (the conjecture of J. P. Jones that
`C(2n-1, n-1) ≡ 1` modulo `n ^ 3` only for primes), restricted to `n` with at least two prime
factors. It is open: checked numerically up to `10 ^ 9` (R. J. McIntosh, Acta Arith. 71, 1995), with
some infinite families settled by C. Helou and G. Terjanian (J. Number Theory 128, 2008); see also the
survey of R. Meštrović, arXiv:1111.3057. So the step cannot be proved as it stands. This file proves
the known ingredient for primes `p ≥ 5` and isolates what is left.

Proved here, with no hypothesis:
* `jacobsthal`: for a prime `p ≥ 5`, `C(2 p^(j+1) c, p^(j+1) c) ≡ C(2 p^j c, p^j c)` modulo
  `p ^ (3 (j + 1))` (E. Jacobsthal 1952; the case `a = 2b` of `C(pa, pb) ≡ C(a, b)` modulo
  `p ^ (3 + v_p(a b (a - b)))`). For `j = 0`, `c = 1` it is Wolstenholme's theorem.

Hypotheses:
* `H1` (known): the same congruence for `p = 3`, where it holds only with a correction factor:
  `C(2·3m, 3m) ≡ C(2m, m) (1 + 9 m^3)` modulo `3 ^ (3 (j + 1))` for `m = 3^j c`. Without the factor
  the congruence is one power of `3` short, which is why the prime `3` needs its own statement.
* `H2` (open): the arithmetic core. Every odd `n > 1` that is not a prime power has a prime `p`,
  with `p ^ e` the exact power of `p` dividing `n`, such that `C(2n/p, n/p)` (times
  `1 + 9 (n/3)^3` when `p = 3`) is not `2` modulo `p ^ (3e)`.

`main`: if `n ^ 3 ∣ C(2n, n) - 2` then `C(2n, n) ≡ 2` modulo `p ^ (3e)` for every prime `p` of `n`.
`jacobsthal` (for `p ≥ 5`) or `H1` (for `p = 3`) replaces `C(2n, n)` by the expression at `n / p`,
which contradicts `H2`.

Nothing is lost: given `jacobsthal` and `H1`, the new `H2` is equivalent to the step. For `n = p q`
with primes `5 ≤ p < q` it reads: not both `q ^ 3 ∣ C(2p, p) - 2` and `p ^ 3 ∣ C(2q, q) - 2`.

Proof of `jacobsthal`. Put `N = p^(j+1) c`, `M = p^(j+1)`, let `S` be the set of `k < N` prime to
`p`, `F = ∏_S k` and `Q = ∏_S (N + k)`. Exactly, `C(2N, N) * F = C(2N/p, N/p) * Q` (`cb_mul_prod`,
from `(pm)! = p^m m! ∏_{k < pm, p ∤ k} k`). Work in `ZMod (M ^ 3)`. Reflecting `k ↦ N - k` gives
`Q ^ 2 = ∏_S (N + k)(2N - k)` and `F ^ 2 = ∏_S k (N - k)`. By Euler's theorem,
`(N + k)(2N - k) = k (N - k) (1 - 2 N^2 k^(φ(M) - 2))`, and since `(2 N^2)^2 = 0` the product of the
last factors is `1 - 2 N^2 ∑_S k^(φ(M) - 2)`. `M` divides that power sum: the multiples of `p` can be
added back because `φ(M) - 2 ≥ j + 1`, the sum over `k < N` is `c` times the sum over `ZMod M`, and
doubling permutes `ZMod M` while `2^(φ(M) - 2) = 1/4`, so three times the sum is `0` (this is where
`p ≥ 5` enters). Hence `Q ^ 2 = F ^ 2`, and `Q ≡ F` modulo `p` selects `Q = F`.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1

open Finset

/-! ## Part 1: an exact identity for `C(2pm, pm)` -/

theorem factorial_add_eq (n q : ℕ) :
    (n + q).factorial = n.factorial * ∏ i ∈ range q, (n + (i + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, ← add_assoc, Nat.factorial_succ, ih]
    ring

/-- Going from `m` to `m + 1` adds the block `pm + 1, …, pm + (p - 1)` (here `p = q + 1`). -/
theorem prod_filter_step {R : Type*} [CommMonoid R] (q m : ℕ) (f : ℕ → R) :
    ∏ k ∈ (range ((q + 1) * (m + 1))).filter (fun k => ¬ (q + 1) ∣ k), f k =
      (∏ k ∈ (range ((q + 1) * m)).filter (fun k => ¬ (q + 1) ∣ k), f k) *
        ∏ i ∈ range q, f ((q + 1) * m + (i + 1)) := by
  rw [Finset.prod_filter, Finset.prod_filter, mul_add, mul_one, Finset.prod_range_add]
  congr 1
  rw [Finset.prod_range_succ']
  have h0 : (q + 1) ∣ (q + 1) * m + 0 := by simp
  rw [if_neg (not_not.2 h0), mul_one]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have h1 : ¬ (q + 1) ∣ (q + 1) * m + (i + 1) := by
    rw [Nat.dvd_add_right (dvd_mul_right _ _)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [if_pos h1]

/-- The numbers below `2pm` prime to `p` are those below `pm` and their shifts by `pm`. -/
theorem prod_filter_double {R : Type*} [CommMonoid R] (p m : ℕ) (f : ℕ → R) :
    ∏ k ∈ (range (p * (2 * m))).filter (fun k => ¬ p ∣ k), f k =
      (∏ k ∈ (range (p * m)).filter (fun k => ¬ p ∣ k), f k) *
        ∏ k ∈ (range (p * m)).filter (fun k => ¬ p ∣ k), f (p * m + k) := by
  rw [show p * (2 * m) = p * m + p * m by ring, Finset.prod_filter, Finset.prod_filter,
    Finset.prod_filter, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl (fun k _ => ?_)
  simp only [Nat.dvd_add_right (dvd_mul_right p m)]

/-- `(pm)! = p^m * m! * ∏ {k < pm, p ∤ k} k` (here `p = q + 1`). -/
theorem factorial_mul_eq (q m : ℕ) :
    ((q + 1) * m).factorial = (q + 1) ^ m * m.factorial *
      ∏ k ∈ (range ((q + 1) * m)).filter (fun k => ¬ (q + 1) ∣ k), k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_filter_step q m (fun k => k), mul_add, mul_one,
      factorial_add_eq ((q + 1) * m) (q + 1), ih, Finset.prod_range_succ, Nat.factorial_succ,
      pow_succ]
    ring

theorem centralBinom_mul_factorial_sq (n : ℕ) :
    Nat.centralBinom n * n.factorial * n.factorial = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rwa [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h

theorem prod_filter_pos (p N : ℕ) : 0 < ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), k := by
  refine Finset.prod_pos (fun k hk => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact absurd (dvd_zero p) (Finset.mem_filter.1 hk).2
  · exact h

/-- `C(2pm, pm) * F = C(2m, m) * Q`, where `F` is the product of the `k < pm` prime to `p` and `Q`
the product of the `pm + k` over the same `k` (here `p = q + 1`). -/
theorem cb_mul_prod (q m : ℕ) :
    Nat.centralBinom ((q + 1) * m) *
        ∏ k ∈ (range ((q + 1) * m)).filter (fun k => ¬ (q + 1) ∣ k), k =
      Nat.centralBinom m *
        ∏ k ∈ (range ((q + 1) * m)).filter (fun k => ¬ (q + 1) ∣ k), ((q + 1) * m + k) := by
  have h1 := factorial_mul_eq q m
  have h2 := factorial_mul_eq q (2 * m)
  rw [prod_filter_double (q + 1) m (fun k => k)] at h2
  have c1 := centralBinom_mul_factorial_sq ((q + 1) * m)
  have c2 := centralBinom_mul_factorial_sq m
  rw [show 2 * ((q + 1) * m) = (q + 1) * (2 * m) by ring] at c1
  have hF := prod_filter_pos (q + 1) ((q + 1) * m)
  generalize (∏ k ∈ (range ((q + 1) * m)).filter (fun k => ¬ (q + 1) ∣ k), k) = F at *
  generalize (∏ k ∈ (range ((q + 1) * m)).filter (fun k => ¬ (q + 1) ∣ k),
    ((q + 1) * m + k)) = Q at *
  have hpos : 0 < (q + 1) ^ (2 * m) * (m.factorial * m.factorial) * F :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hF
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (q + 1) ^ (2 * m) * (m.factorial * m.factorial) * F *
        (Nat.centralBinom ((q + 1) * m) * F)
      = Nat.centralBinom ((q + 1) * m) * ((q + 1) ^ m * m.factorial * F) *
          ((q + 1) ^ m * m.factorial * F) := by ring
    _ = ((q + 1) * (2 * m)).factorial := by rw [← h1, c1]
    _ = (q + 1) ^ (2 * m) * (Nat.centralBinom m * m.factorial * m.factorial) * (F * Q) := by
        rw [h2, c2]
    _ = (q + 1) ^ (2 * m) * (m.factorial * m.factorial) * F * (Nat.centralBinom m * Q) := by
        ring

/-! ## Part 2: the two products agree modulo `(p^(j+1))^3` -/

/-- First-order expansion of a product when `ε * ε = 0`. -/
theorem prod_one_sub_of_sq_zero {R ι : Type*} [CommRing R] (ε : R) (h : ε * ε = 0)
    (s : Finset ι) (b : ι → R) :
    ∏ k ∈ s, (1 - ε * b k) = 1 - ε * ∑ k ∈ s, b k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (b a * ∑ k ∈ s, b k) * h

/-- Reflection `k ↦ N - k` on the numbers below `N` prime to `p`, when `p ∣ N`. -/
theorem prod_filter_reflect {R : Type*} [CommMonoid R] (p N : ℕ) (hpN : p ∣ N) (f : ℕ → R) :
    ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), f (N - k) =
      ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), f k := by
  have hmem : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k),
      N - k ∈ (range N).filter (fun k => ¬ p ∣ k) := by
    intro k hk
    obtain ⟨hkN, hpk⟩ := Finset.mem_filter.1 hk
    have hkN' := Finset.mem_range.1 hkN
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hpk (dvd_zero p)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun h => hpk ?_⟩
    have h2 := Nat.dvd_sub hpN h
    rwa [Nat.sub_sub_self hkN'.le] at h2
  have hinv : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k), N - (N - k) = k := by
    intro k hk
    have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    omega
  exact Finset.prod_nbij' (fun k => N - k) (fun k => N - k) hmem hmem hinv hinv (fun _ _ => rfl)

theorem totient_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) :
    j + 3 ≤ Nat.totient (p ^ (j + 1)) := by
  rw [Nat.totient_prime_pow_succ hp j]
  have h1 : j + 1 ≤ p ^ j := Nat.lt_pow_self (by omega)
  have h2 : 4 ≤ p - 1 := by omega
  calc j + 3 ≤ (j + 1) * 4 := by omega
    _ ≤ p ^ j * (p - 1) := Nat.mul_le_mul h1 h2

/-- Power sums are periodic modulo `M`. -/
theorem sum_range_mul_pow (M c e : ℕ) :
    ∑ k ∈ range (M * c), ((k : ℕ) : ZMod M) ^ e =
      (c : ZMod M) * ∑ k ∈ range M, ((k : ℕ) : ZMod M) ^ e := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have h : ∀ x ∈ range M, (((M * c + x : ℕ)) : ZMod M) ^ e = ((x : ℕ) : ZMod M) ^ e := by
      intro x _
      push_cast
      simp
    rw [Finset.sum_congr rfl h]
    push_cast
    ring

/-- For `p ≥ 5` the sum of the `(φ(M) - 2)`-th powers over `ZMod M`, `M = p^(j+1)`, vanishes:
doubling permutes `ZMod M`, and `2^(φ(M) - 2) = 1/4` is not `1` because `3` is a unit. -/
theorem sum_zmod_pow_eq_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ)
    [NeZero (p ^ (j + 1))] :
    ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) = 0 := by
  have hφ := totient_bound p hp hp5 j
  have h2c : Nat.Coprime 2 (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
  have h3c : Nat.Coprime 3 (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hp).2 (by omega))
  obtain ⟨u, hu⟩ : ∃ u : (ZMod (p ^ (j + 1)))ˣ, (u : ZMod (p ^ (j + 1))) = 2 :=
    ⟨ZMod.unitOfCoprime 2 h2c, by simp⟩
  have h3u : IsUnit (3 : ZMod (p ^ (j + 1))) := by
    have := (ZMod.unitOfCoprime 3 h3c).isUnit
    simpa using this
  have hpow : (2 : ZMod (p ^ (j + 1))) ^ (Nat.totient (p ^ (j + 1)) - 2 + 2) = 1 := by
    have h := congrArg Units.val (ZMod.pow_totient u)
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu] at h
    rwa [show Nat.totient (p ^ (j + 1)) - 2 + 2 = Nat.totient (p ^ (j + 1)) by omega]
  have hsum : ∑ x : ZMod (p ^ (j + 1)),
      ((u : ZMod (p ^ (j + 1))) * x) ^ (Nat.totient (p ^ (j + 1)) - 2) =
      ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) :=
    Equiv.sum_comp (Units.mulLeft u) (fun x => x ^ (Nat.totient (p ^ (j + 1)) - 2))
  simp only [mul_pow, ← Finset.mul_sum, hu] at hsum
  have h4 : (3 : ZMod (p ^ (j + 1))) *
      ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) = 0 := by
    linear_combination (-4 : ZMod (p ^ (j + 1))) * hsum +
      (∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2)) * hpow
  exact (IsUnit.mul_right_eq_zero h3u).1 h4

/-- `p^(j+1)` divides the sum of `k^(φ(p^(j+1)) - 2)` over the `k < p^(j+1) c` prime to `p`. -/
theorem dvd_sum_pow_filter (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j c : ℕ) :
    p ^ (j + 1) ∣ ∑ k ∈ (range (p ^ (j + 1) * c)).filter (fun k => ¬ p ∣ k),
      k ^ (Nat.totient (p ^ (j + 1)) - 2) := by
  have : NeZero (p ^ (j + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hφ := totient_bound p hp hp5 j
  have htot : p ^ (j + 1) ∣ ∑ k ∈ range (p ^ (j + 1) * c),
      k ^ (Nat.totient (p ^ (j + 1)) - 2) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [sum_range_mul_pow]
    have h2 : ∑ k ∈ range (p ^ (j + 1)),
        ((k : ℕ) : ZMod (p ^ (j + 1))) ^ (Nat.totient (p ^ (j + 1)) - 2) =
        ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) := by
      refine Finset.sum_nbij' (fun k => (k : ZMod (p ^ (j + 1)))) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
      · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
      · intro x _; exact ZMod.natCast_zmod_val x
      · intro k _; rfl
    rw [h2, sum_zmod_pow_eq_zero p hp hp5 j, mul_zero]
  have hmult : p ^ (j + 1) ∣ ∑ k ∈ (range (p ^ (j + 1) * c)).filter (fun k => p ∣ k),
      k ^ (Nat.totient (p ^ (j + 1)) - 2) := by
    refine Finset.dvd_sum (fun k hk => ?_)
    have hpk := (Finset.mem_filter.1 hk).2
    exact (pow_dvd_pow_of_dvd hpk (j + 1)).trans (pow_dvd_pow k (by omega))
  have hsplit := Finset.sum_filter_add_sum_filter_not (range (p ^ (j + 1) * c))
    (fun k => p ∣ k) (fun k => k ^ (Nat.totient (p ^ (j + 1)) - 2))
  rw [← hsplit] at htot
  exact (Nat.dvd_add_right hmult).1 htot

theorem not_dvd_prod_filter (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ¬ p ∣ ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), k := by
  intro h
  obtain ⟨k, hk, hpk⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).1 h
  exact (Finset.mem_filter.1 hk).2 hpk

/-- The shifted product `Q = ∏ (N + k)` and `F = ∏ k`, over the `k < N` prime to `p`, agree modulo
`M^3` when `M = p^(j+1)` divides `N` and `p ≥ 5`. -/
theorem prod_shift_modEq (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j c M N : ℕ)
    (hM : M = p ^ (j + 1)) (hN : N = M * c) :
    ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N + k) ≡
      ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), k [MOD M ^ 3] := by
  have hpN : p ∣ N := by
    rw [hN, hM]
    exact (dvd_pow_self p (Nat.succ_ne_zero j)).mul_right c
  have hφ : Nat.totient M - 2 + 2 = Nat.totient M := by
    have := totient_bound p hp hp5 j
    rw [← hM] at this
    omega
  have hM3 : ((M : ℕ) : ZMod (M ^ 3)) ^ 3 = 0 := by
    have := ZMod.natCast_self (M ^ 3)
    push_cast at this
    exact this
  have hNc : ((N : ℕ) : ZMod (M ^ 3)) = (M : ZMod (M ^ 3)) * (c : ZMod (M ^ 3)) := by
    rw [hN]
    push_cast
    rfl
  have hεN : 2 * (N : ZMod (M ^ 3)) ^ 2 * (N : ZMod (M ^ 3)) = 0 := by
    rw [hNc]
    linear_combination (2 * (c : ZMod (M ^ 3)) ^ 3) * hM3
  have hεM : 2 * (N : ZMod (M ^ 3)) ^ 2 * (M : ZMod (M ^ 3)) = 0 := by
    rw [hNc]
    linear_combination (2 * (c : ZMod (M ^ 3)) ^ 2) * hM3
  have hεε : 2 * (N : ZMod (M ^ 3)) ^ 2 * (2 * (N : ZMod (M ^ 3)) ^ 2) = 0 := by
    rw [hNc]
    linear_combination (4 * (M : ZMod (M ^ 3)) * (c : ZMod (M ^ 3)) ^ 4) * hM3
  have hterm : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k),
      ((N + k : ℕ) : ZMod (M ^ 3)) * ((N + (N - k) : ℕ) : ZMod (M ^ 3)) =
      ((k : ℕ) : ZMod (M ^ 3)) * ((N - k : ℕ) : ZMod (M ^ 3)) *
        (1 - 2 * (N : ZMod (M ^ 3)) ^ 2 *
          ((k : ℕ) : ZMod (M ^ 3)) ^ (Nat.totient M - 2)) := by
    intro k hk
    obtain ⟨hkN, hpk⟩ := Finset.mem_filter.1 hk
    have hkN' := (Finset.mem_range.1 hkN).le
    have hcop : Nat.Coprime k M := by
      rw [hM]
      exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk).symm
    have h1 : k ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hpk (dvd_zero p))
    have hle : 1 ≤ k ^ Nat.totient M := Nat.one_le_pow _ _ hk0
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).1 h1.symm
    have h3 : k ^ (Nat.totient M - 2 + 2) = 1 + M * t := by
      rw [hφ]
      omega
    have h4 : (k : ZMod (M ^ 3)) ^ (Nat.totient M - 2 + 2) =
        1 + (M : ZMod (M ^ 3)) * (t : ZMod (M ^ 3)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (M ^ 3)) h3
      push_cast at this
      exact this
    push_cast [Nat.cast_sub hkN']
    linear_combination (-(2 * (N : ZMod (M ^ 3)) ^ 2)) * h4 - (t : ZMod (M ^ 3)) * hεM +
      (k : ZMod (M ^ 3)) ^ (Nat.totient M - 2 + 1) * hεN
  obtain ⟨t, ht⟩ : M ∣ ∑ k ∈ (range N).filter (fun k => ¬ p ∣ k), k ^ (Nat.totient M - 2) := by
    rw [hN, hM]
    exact dvd_sum_pow_filter p hp hp5 j c
  have e2 : ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k),
      (1 - 2 * (N : ZMod (M ^ 3)) ^ 2 * ((k : ℕ) : ZMod (M ^ 3)) ^ (Nat.totient M - 2)) = 1 := by
    rw [prod_one_sub_of_sq_zero (2 * (N : ZMod (M ^ 3)) ^ 2) hεε]
    have hs : (∑ k ∈ (range N).filter (fun k => ¬ p ∣ k),
        ((k : ℕ) : ZMod (M ^ 3)) ^ (Nat.totient M - 2)) =
        (M : ZMod (M ^ 3)) * (t : ZMod (M ^ 3)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (M ^ 3)) ht
      push_cast at this
      exact this
    rw [hs]
    linear_combination (-(t : ZMod (M ^ 3))) * hεM
  have hQ' : ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N + (N - k)) =
      ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N + k) :=
    prod_filter_reflect p N hpN (fun k => N + k)
  have hF' : ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N - k) =
      ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), k :=
    prod_filter_reflect p N hpN (fun k => k)
  have hsq : ((∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N + k) : ℕ) : ZMod (M ^ 3)) ^ 2 =
      ((∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), k : ℕ) : ZMod (M ^ 3)) ^ 2 := by
    have e1 : ((∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N + k) : ℕ) : ZMod (M ^ 3)) ^ 2 =
        ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k),
          (((N + k : ℕ) : ZMod (M ^ 3)) * ((N + (N - k) : ℕ) : ZMod (M ^ 3))) := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hQ', sq]
    rw [e1, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Nat.cast_prod, ← Nat.cast_prod, hF', e2]
    ring
  have hFnd := not_dvd_prod_filter p hp N
  have hQF : ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N + k) ≡
      ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), k [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).2 hpN
    push_cast
    simp [hN0]
  generalize (∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), (N + k)) = Q at *
  generalize (∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), k) = F at *
  have hnd : ¬ p ∣ Q + F := by
    intro h
    have h2F : p ∣ F + F :=
      Nat.modEq_zero_iff_dvd.1 ((hQF.add_right F).symm.trans (Nat.modEq_zero_iff_dvd.2 h))
    rw [← two_mul] at h2F
    rcases (Nat.Prime.dvd_mul hp).1 h2F with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · exact hFnd h
  have hunit : IsUnit ((Q + F : ℕ) : ZMod (M ^ 3)) := by
    rw [ZMod.isUnit_iff_coprime, hM]
    exact Nat.Coprime.pow_right 3
      (Nat.Coprime.pow_right (j + 1) ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm)
  have hz : (Q : ZMod (M ^ 3)) - (F : ZMod (M ^ 3)) = 0 := by
    have h : ((Q + F : ℕ) : ZMod (M ^ 3)) * ((Q : ZMod (M ^ 3)) - (F : ZMod (M ^ 3))) =
        ((Q + F : ℕ) : ZMod (M ^ 3)) * 0 := by
      push_cast
      linear_combination hsq
    exact hunit.mul_left_cancel h
  rw [← ZMod.natCast_eq_natCast_iff]
  exact sub_eq_zero.1 hz

/-- **Jacobsthal's congruence** for central binomial coefficients: for a prime `p ≥ 5`,
`C(2 p^(j+1) c, p^(j+1) c) ≡ C(2 p^j c, p^j c)` modulo `p^(3(j+1))`. -/
theorem jacobsthal (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j c : ℕ) :
    Nat.centralBinom (p ^ (j + 1) * c) ≡ Nat.centralBinom (p ^ j * c) [MOD (p ^ (j + 1)) ^ 3] := by
  have hsh := prod_shift_modEq p hp hp5 j c (p ^ (j + 1)) (p ^ (j + 1) * c) rfl rfl
  have hFnd := not_dvd_prod_filter p hp (p ^ (j + 1) * c)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hid := cb_mul_prod q ((q + 1) ^ j * c)
  rw [show (q + 1) * ((q + 1) ^ j * c) = (q + 1) ^ (j + 1) * c by ring] at hid
  have hcop : Nat.gcd (((q + 1) ^ (j + 1)) ^ 3)
      (∏ k ∈ (range ((q + 1) ^ (j + 1) * c)).filter (fun k => ¬ (q + 1) ∣ k), k) = 1 :=
    Nat.Coprime.pow_left 3 (Nat.Coprime.pow_left (j + 1)
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hFnd))
  refine Nat.ModEq.cancel_right_of_coprime hcop ?_
  rw [hid]
  exact Nat.ModEq.mul_left _ hsh

/-! ## The reduction -/

/-- Known (the 3-adic form of Jacobsthal's congruence): for `p = 3` the congruence
`C(2·3m, 3m) ≡ C(2m, m)` holds only up to the factor `1 + 9 m^3`. -/
def H1 : Prop :=
  ∀ j c : ℕ, Nat.centralBinom (3 ^ (j + 1) * c) ≡
    Nat.centralBinom (3 ^ j * c) * (1 + 9 * (3 ^ j * c) ^ 3) [MOD (3 ^ (j + 1)) ^ 3]

/-- Open: the arithmetic core. An odd `n` with at least two prime factors has a prime `p` with
`p^e ∥ n` at which the congruence for `n / p` fails modulo `p^(3e)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ IsPrimePow n →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧
      ¬ Nat.centralBinom (n / p) ≡ 2 [MOD p ^ (3 * n.factorization p)]) ∨
    (3 ∣ n ∧ ¬ Nat.centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2
      [MOD 3 ^ (3 * n.factorization 3)])

/-- A prime `p ∣ n` with `p^(j+1) ∥ n`: then `n = p^(j+1) c` and `n / p = p^j c`. -/
theorem exists_split (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ j c : ℕ, n = p ^ (j + 1) * c ∧ n / p = p ^ j * c ∧ n.factorization p = j + 1 := by
  have he : 0 < n.factorization p := hp.factorization_pos_of_dvd hn hpn
  obtain ⟨j, hj⟩ : ∃ j, n.factorization p = j + 1 := ⟨n.factorization p - 1, by omega⟩
  have h := Nat.ordProj_mul_ordCompl_eq_self n p
  rw [hj] at h
  refine ⟨j, n / p ^ (j + 1), h.symm, ?_, hj⟩
  refine Nat.div_eq_of_eq_mul_left hp.pos ?_
  calc n = p ^ (j + 1) * (n / p ^ (j + 1)) := h.symm
    _ = p ^ j * (n / p ^ (j + 1)) * p := by ring

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1.H2 := by
  intro h3 hcore n hodd hn hpp hd
  have hn0 : n ≠ 0 := by omega
  have h2le : 2 ≤ Nat.centralBinom n := Nat.two_le_centralBinom n (by omega)
  have hmod : Nat.centralBinom n ≡ 2 [MOD n ^ 3] := ((Nat.modEq_iff_dvd' h2le).2 hd).symm
  rcases hcore n hodd hn hpp with ⟨p, hp, hp5, hpn, hnot⟩ | ⟨h3n, hnot⟩
  · obtain ⟨j, c, hn_eq, hdiv, hfac⟩ := exists_split n p hn0 hp hpn
    apply hnot
    rw [hdiv, hfac, mul_comm 3 (j + 1), pow_mul]
    have hJ := jacobsthal p hp hp5 j c
    rw [← hn_eq] at hJ
    have hdvd : (p ^ (j + 1)) ^ 3 ∣ n ^ 3 := pow_dvd_pow_of_dvd (Dvd.intro _ hn_eq.symm) 3
    exact hJ.symm.trans (hmod.of_dvd hdvd)
  · obtain ⟨j, c, hn_eq, hdiv, hfac⟩ := exists_split n 3 hn0 Nat.prime_three h3n
    apply hnot
    rw [hdiv, hfac, mul_comm 3 (j + 1), pow_mul]
    have hJ := h3 j c
    rw [← hn_eq] at hJ
    have hdvd : (3 ^ (j + 1)) ^ 3 ∣ n ^ 3 := pow_dvd_pow_of_dvd (Dvd.intro _ hn_eq.symm) 3
    exact hJ.symm.trans (hmod.of_dvd hdvd)

end OMA.R_oeis_a246133_R1_H2_R1
