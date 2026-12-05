import OMAReductions.R_oeis_a246133_R1_H1_R1

/-!
# Jacobsthal's congruence for central binomial coefficients

Step oeis-a246133.R1.H1.R1.H1. Credit: @Pampasgras

For a prime `p ≥ 5`: `C(2 p^(j+1) c, p^(j+1) c) ≡ C(2 p^j c, p^j c)` modulo `p ^ (3 (j + 1))`.

Proof. Put `m = p^j c`, `N = p m`, `M = p^(j+1)`, and let `S` be the set of `x < N` prime to `p`,
`F = ∏_S x`, `Q = ∏_S (N + x)`.

1. Exactly, `(p m)! = p^m m! F`, hence `C(2N, N) * F = C(2m, m) * Q`.
2. In `ZMod (M ^ 3)`: reflecting `x ↦ N - x` gives `Q^2 = ∏_S (N + x)(2N - x)` and
   `F^2 = ∏_S x (N - x)`. With `E = φ(M) - 2`, Euler gives
   `(N + x)(2N - x) = x (N - x) (1 - 2 N^2 x^E)`, and since `(2 N^2)^2 = 0` the product of the last
   factors is `1 - 2 N^2 ∑_S x^E`.
3. `M` divides `∑_S x^E`: modulo `M` the multiples of `p` contribute `0` (as `E ≥ j + 1`), the sum
   over `x < N` is `c` times the sum over `ZMod M`, and doubling permutes `ZMod M` while
   `2^E = 1/4`, so `3 ∑ y^E = 0`. This is where `p ≥ 5` is used.
4. So `Q^2 = F^2`. As `Q + F ≡ 2F` is prime to `p`, `Q = F`, and `F` is a unit: `C(2N, N) = C(2m, m)`.
-/

namespace OMA.JacobsthalCentralBinom

open Finset

/-- The integers below `N` that are prime to `p`. -/
def S (p N : ℕ) : Finset ℕ := (range N).filter (fun x => ¬ p ∣ x)

theorem mem_S {p N x : ℕ} : x ∈ S p N ↔ x < N ∧ ¬ p ∣ x := by
  simp [S]

theorem pos_of_mem_S {p N x : ℕ} (hx : x ∈ S p N) : 0 < x :=
  Nat.pos_of_ne_zero (by rintro rfl; exact (mem_S.1 hx).2 (dvd_zero p))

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

/-! ## Part 1: an exact identity -/

/-- One block of `q + 1` consecutive integers. -/
theorem block (q m : ℕ) :
    (∏ r ∈ range (q + 1), (if ¬ (q + 1) ∣ (q + 1) * m + r then (q + 1) * m + r else 1)) *
      ((q + 1) * (m + 1)) = ∏ r ∈ range (q + 1), ((q + 1) * m + 1 + r) := by
  rw [Finset.prod_range_succ', Finset.prod_range_succ]
  have h0 : (q + 1) ∣ (q + 1) * m + 0 := by simp
  rw [if_neg (not_not.2 h0), mul_one]
  have hc : ∏ r ∈ range q,
      (if ¬ (q + 1) ∣ (q + 1) * m + (r + 1) then (q + 1) * m + (r + 1) else 1) =
      ∏ r ∈ range q, ((q + 1) * m + 1 + r) := by
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr' := Finset.mem_range.1 hr
    have hnd : ¬ (q + 1) ∣ (q + 1) * m + (r + 1) := by
      rw [Nat.dvd_add_right (dvd_mul_right _ _)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) (by omega)
    rw [if_pos hnd]
    ring
  rw [hc]
  ring

/-- `(p m)! = p ^ m * m! * U`, where `U` is the product of the integers below `p m` prime to `p`. -/
theorem factorial_mul (p m : ℕ) (hp : 0 < p) :
    (p * m).factorial = p ^ m * m.factorial * ∏ x ∈ S p (p * m), x := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  induction m with
  | zero => simp [S]
  | succ m ih =>
    have hb := block q m
    have hf : ((q + 1) * (m + 1)).factorial =
        ((q + 1) * m).factorial * ∏ r ∈ range (q + 1), ((q + 1) * m + 1 + r) := by
      rw [← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial]
      congr 1
    have hS : ∏ x ∈ S (q + 1) ((q + 1) * (m + 1)), x =
        (∏ x ∈ S (q + 1) ((q + 1) * m), x) *
          ∏ r ∈ range (q + 1),
            (if ¬ (q + 1) ∣ (q + 1) * m + r then (q + 1) * m + r else 1) := by
      rw [S, S, Finset.prod_filter, Finset.prod_filter,
        show (q + 1) * (m + 1) = (q + 1) * m + (q + 1) by ring, Finset.prod_range_add]
    rw [hf, hS, ih, ← hb, Nat.factorial_succ, pow_succ]
    ring

theorem prod_S_double (p N : ℕ) (hpN : p ∣ N) :
    ∏ x ∈ S p (N + N), x = (∏ x ∈ S p N, x) * ∏ x ∈ S p N, (N + x) := by
  rw [S, S, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl (fun x _ => ?_)
  have h : p ∣ N + x ↔ p ∣ x := Nat.dvd_add_right hpN
  simp only [h]

/-- `C(2pm, pm) * F = C(2m, m) * Q` with `F = ∏ x` and `Q = ∏ (pm + x)` over the `x < pm` prime
to `p`. -/
theorem cb_mul_prod (p m : ℕ) (hp : 0 < p) :
    Nat.centralBinom (p * m) * ∏ x ∈ S p (p * m), x =
      Nat.centralBinom m * ∏ x ∈ S p (p * m), (p * m + x) := by
  have hF : 0 < ∏ x ∈ S p (p * m), x := Finset.prod_pos (fun x hx => pos_of_mem_S hx)
  have h1 := factorial_mul p m hp
  have h2 := factorial_mul p (m + m) hp
  rw [mul_add, prod_S_double p (p * m) (dvd_mul_right p m)] at h2
  have h3 : Nat.centralBinom (p * m) * (p * m).factorial * (p * m).factorial =
      (p * m + p * m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  have h4 : Nat.centralBinom m * m.factorial * m.factorial = (m + m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  rw [h1, h2, pow_add, ← h4] at h3
  have hpos : 0 < p ^ m * p ^ m * m.factorial * m.factorial * ∏ x ∈ S p (p * m), x :=
    Nat.mul_pos (by positivity) hF
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ m * p ^ m * m.factorial * m.factorial * (∏ x ∈ S p (p * m), x) *
        (Nat.centralBinom (p * m) * ∏ x ∈ S p (p * m), x)
      = Nat.centralBinom (p * m) * (p ^ m * m.factorial * ∏ x ∈ S p (p * m), x) *
          (p ^ m * m.factorial * ∏ x ∈ S p (p * m), x) := by ring
    _ = p ^ m * p ^ m * (Nat.centralBinom m * m.factorial * m.factorial) *
          ((∏ x ∈ S p (p * m), x) * ∏ x ∈ S p (p * m), (p * m + x)) := h3
    _ = p ^ m * p ^ m * m.factorial * m.factorial * (∏ x ∈ S p (p * m), x) *
        (Nat.centralBinom m * ∏ x ∈ S p (p * m), (p * m + x)) := by ring

/-! ## Part 2: a power sum -/

theorem sum_range_cast (M : ℕ) [NeZero M] (f : ZMod M → ZMod M) :
    ∑ x ∈ range M, f (x : ZMod M) = ∑ y : ZMod M, f y := by
  refine Finset.sum_nbij' (fun k => (k : ZMod M)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k _; rfl

/-- Doubling permutes `ZMod M`, and `2 ^ E = 1 / 4`, so `3 * ∑ y ^ E = 0`. -/
theorem sum_univ_pow_eq_zero (M E : ℕ) [NeZero M] (hc2 : Nat.Coprime 2 M)
    (hc3 : Nat.Coprime 3 M) (hE : E + 2 = Nat.totient M) :
    ∑ y : ZMod M, y ^ E = 0 := by
  have h1 : (2 : ZMod M) ^ E * ∑ y : ZMod M, y ^ E = ∑ y : ZMod M, y ^ E := by
    have h := Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime 2 hc2))
      (fun y : ZMod M => y ^ E)
    simp only [Units.mulLeft_apply, ZMod.coe_unitOfCoprime, mul_pow, ← Finset.mul_sum] at h
    simpa using h
  have h2 : (2 : ZMod M) ^ E * 4 = 1 := by
    have h := Nat.ModEq.pow_totient hc2
    rw [← hE] at h
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    push_cast at h'
    rw [← h']
    ring
  have h3 : ((3 : ℕ) : ZMod M) * ∑ y : ZMod M, y ^ E = ((3 : ℕ) : ZMod M) * 0 := by
    push_cast
    linear_combination (-4) * h1 + (∑ y : ZMod M, y ^ E) * h2
  exact ((ZMod.isUnit_iff_coprime 3 _).2 hc3).mul_left_cancel h3

theorem sum_range_mul_pow_eq_zero (M c E : ℕ)
    (h0 : ∑ x ∈ range M, ((x : ℕ) : ZMod M) ^ E = 0) :
    ∑ x ∈ range (M * c), ((x : ℕ) : ZMod M) ^ E = 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, ← h0]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp

/-- `p ^ (j + 1)` divides the sum of `x ^ E` over the `x < p ^ (j + 1) c` prime to `p`. -/
theorem dvd_sum_S_pow (p j c E : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hE : E + 2 = Nat.totient (p ^ (j + 1))) (hEj : j + 1 ≤ E) :
    p ^ (j + 1) ∣ ∑ x ∈ S p (p ^ (j + 1) * c), x ^ E := by
  have : NeZero (p ^ (j + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hc2 : Nat.Coprime 2 (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
  have hc3 : Nat.Coprime 3 (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hp).2 (by omega))
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h0 : ∑ x ∈ range (p ^ (j + 1)), ((x : ℕ) : ZMod (p ^ (j + 1))) ^ E = 0 := by
    rw [sum_range_cast (p ^ (j + 1)) (fun y => y ^ E)]
    exact sum_univ_pow_eq_zero (p ^ (j + 1)) E hc2 hc3 hE
  refine Eq.trans ?_ (sum_range_mul_pow_eq_zero (p ^ (j + 1)) c E h0)
  rw [S, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : p ∣ x
  · rw [if_neg (not_not.2 h)]
    obtain ⟨y, rfl⟩ := h
    obtain ⟨d, rfl⟩ : ∃ d, E = (j + 1) + d := ⟨E - (j + 1), by omega⟩
    have hz : ((p : ℕ) : ZMod (p ^ (j + 1))) ^ (j + 1) = 0 := by
      have := ZMod.natCast_self (p ^ (j + 1))
      push_cast at this
      exact this
    rw [Nat.cast_mul, mul_pow, pow_add _ (j + 1) d, hz, zero_mul, zero_mul]
  · rw [if_pos h]

/-! ## Part 3: the congruence -/

theorem prod_S_reflect {R : Type*} [CommMonoid R] (p N : ℕ) (hpN : p ∣ N) (g : ℕ → R) :
    ∏ x ∈ S p N, g (N - x) = ∏ x ∈ S p N, g x := by
  have hmem : ∀ x ∈ S p N, N - x ∈ S p N := by
    intro x hx
    obtain ⟨hlt, hnd⟩ := mem_S.1 hx
    have hpos := pos_of_mem_S hx
    refine mem_S.2 ⟨by omega, fun h => hnd ?_⟩
    have h2 := Nat.dvd_sub hpN h
    rwa [Nat.sub_sub_self hlt.le] at h2
  have hinv : ∀ x ∈ S p N, N - (N - x) = x := by
    intro x hx
    exact Nat.sub_sub_self (mem_S.1 hx).1.le
  exact Finset.prod_nbij' (fun x => N - x) (fun x => N - x) hmem hmem hinv hinv (fun x _ => rfl)

/-- Euler, lifted: `N ^ 2 * x ^ φ(M) = N ^ 2` in `ZMod (M ^ 3)` when `M ∣ N` and `x` is prime
to `M`. -/
theorem euler_lift (M N x : ℕ) (hMN : M ∣ N) (hx : 0 < x) (hcop : Nat.Coprime x M) :
    (N : ZMod (M ^ 3)) ^ 2 * (x : ZMod (M ^ 3)) ^ Nat.totient M = (N : ZMod (M ^ 3)) ^ 2 := by
  obtain ⟨c, rfl⟩ := hMN
  have h1 : x ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop
  have hle : 1 ≤ x ^ Nat.totient M := Nat.one_le_pow _ _ hx
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).1 h1.symm
  have h3 : x ^ Nat.totient M = 1 + M * t := by omega
  have hM3 : (M : ZMod (M ^ 3)) ^ 3 = 0 := by
    have := ZMod.natCast_self (M ^ 3)
    push_cast at this
    exact this
  have h4 : (x : ZMod (M ^ 3)) ^ Nat.totient M =
      1 + (M : ZMod (M ^ 3)) * (t : ZMod (M ^ 3)) := by
    have := congrArg (Nat.cast : ℕ → ZMod (M ^ 3)) h3
    push_cast at this
    exact this
  rw [h4]
  push_cast
  linear_combination ((c : ZMod (M ^ 3)) ^ 2 * (t : ZMod (M ^ 3))) * hM3

/-- `Q ^ 2 = F ^ 2` in `ZMod (M ^ 3)`. -/
theorem sq_prod_shift (p M c E t : ℕ) (hpM : p ∣ M)
    (hcop : ∀ x, ¬ p ∣ x → Nat.Coprime x M) (hE : E + 2 = Nat.totient M)
    (ht : ∑ x ∈ S p (M * c), x ^ E = M * t) :
    ((∏ x ∈ S p (M * c), (M * c + x) : ℕ) : ZMod (M ^ 3)) ^ 2 =
      ((∏ x ∈ S p (M * c), x : ℕ) : ZMod (M ^ 3)) ^ 2 := by
  have hpN : p ∣ M * c := Dvd.dvd.mul_right hpM c
  have hM3 : (M : ZMod (M ^ 3)) ^ 3 = 0 := by
    have := ZMod.natCast_self (M ^ 3)
    push_cast at this
    exact this
  have hN3 : ((M * c : ℕ) : ZMod (M ^ 3)) ^ 3 = 0 := by
    push_cast
    rw [mul_pow, hM3, zero_mul]
  have hterm : ∀ x ∈ S p (M * c),
      ((M * c + x : ℕ) : ZMod (M ^ 3)) * ((M * c + (M * c - x) : ℕ) : ZMod (M ^ 3)) =
      ((x : ℕ) : ZMod (M ^ 3)) * ((M * c - x : ℕ) : ZMod (M ^ 3)) *
        (1 - 2 * ((M * c : ℕ) : ZMod (M ^ 3)) ^ 2 * ((x : ℕ) : ZMod (M ^ 3)) ^ E) := by
    intro x hx
    obtain ⟨hlt, hnd⟩ := mem_S.1 hx
    have hf := euler_lift M (M * c) x (Dvd.intro c rfl) (pos_of_mem_S hx) (hcop x hnd)
    rw [← hE, pow_add] at hf
    push_cast [Nat.cast_sub hlt.le] at hf hN3 ⊢
    linear_combination (-2) * hf + 2 * (x : ZMod (M ^ 3)) ^ (E + 1) * hN3
  have e2 : ∏ x ∈ S p (M * c),
      (1 - 2 * ((M * c : ℕ) : ZMod (M ^ 3)) ^ 2 * ((x : ℕ) : ZMod (M ^ 3)) ^ E) = 1 := by
    rw [prod_one_sub_of_sq_zero (2 * ((M * c : ℕ) : ZMod (M ^ 3)) ^ 2)
      (by linear_combination (4 * ((M * c : ℕ) : ZMod (M ^ 3))) * hN3)]
    have hs : (∑ x ∈ S p (M * c), ((x : ℕ) : ZMod (M ^ 3)) ^ E) =
        (M : ZMod (M ^ 3)) * (t : ZMod (M ^ 3)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (M ^ 3)) ht
      push_cast at this
      exact this
    rw [hs]
    push_cast
    linear_combination (-2 * (c : ZMod (M ^ 3)) ^ 2 * (t : ZMod (M ^ 3))) * hM3
  have hQ' : ∏ x ∈ S p (M * c), (M * c + (M * c - x)) = ∏ x ∈ S p (M * c), (M * c + x) :=
    prod_S_reflect p (M * c) hpN (fun x => M * c + x)
  have hF' : ∏ x ∈ S p (M * c), (M * c - x) = ∏ x ∈ S p (M * c), x :=
    prod_S_reflect p (M * c) hpN (fun x => x)
  have e1 : ((∏ x ∈ S p (M * c), (M * c + x) : ℕ) : ZMod (M ^ 3)) ^ 2 =
      ∏ x ∈ S p (M * c),
        (((M * c + x : ℕ) : ZMod (M ^ 3)) * ((M * c + (M * c - x) : ℕ) : ZMod (M ^ 3))) := by
    rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hQ', sq]
  rw [e1, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Nat.cast_prod, ← Nat.cast_prod, hF', e2]
  ring

/-- **Jacobsthal's congruence for central binomial coefficients.** -/
theorem jacobsthal_centralBinom (p j c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.centralBinom (p ^ (j + 1) * c) ≡ Nat.centralBinom (p ^ j * c)
      [MOD (p ^ (j + 1)) ^ 3] := by
  have : Fact p.Prime := ⟨hp⟩
  have hφ : Nat.totient (p ^ (j + 1)) = p ^ j * (p - 1) := Nat.totient_prime_pow_succ hp j
  have hj : j + 1 ≤ p ^ j := Nat.lt_pow_self (by omega)
  have hφ4 : (j + 1) * 4 ≤ p ^ j * (p - 1) := Nat.mul_le_mul hj (by omega)
  obtain ⟨E, hE⟩ : ∃ E, E + 2 = Nat.totient (p ^ (j + 1)) :=
    ⟨Nat.totient (p ^ (j + 1)) - 2, by omega⟩
  have hEj : j + 1 ≤ E := by omega
  have hpM : p ∣ p ^ (j + 1) := dvd_pow_self p (Nat.succ_ne_zero j)
  have hpN : p ∣ p ^ (j + 1) * c := Dvd.dvd.mul_right hpM c
  have hcop : ∀ x, ¬ p ∣ x → Nat.Coprime x (p ^ (j + 1)) := fun x hx =>
    Nat.Coprime.pow_right (j + 1) ((Nat.Prime.coprime_iff_not_dvd hp).2 hx).symm
  obtain ⟨t, ht⟩ := dvd_sum_S_pow p j c E hp hp5 hE hEj
  have hsq := sq_prod_shift p (p ^ (j + 1)) c E t hpM hcop hE ht
  have hid := cb_mul_prod p (p ^ j * c) hp.pos
  rw [show p * (p ^ j * c) = p ^ (j + 1) * c by ring] at hid
  -- `F` is prime to `p`
  have hFnd : ¬ p ∣ ∏ x ∈ S p (p ^ (j + 1) * c), x := by
    rw [Prime.dvd_finsetProd_iff (Nat.Prime.prime hp)]
    rintro ⟨x, hx, hdx⟩
    exact (mem_S.1 hx).2 hdx
  -- `Q + F` is prime to `p`
  have hQFnd : ¬ p ∣ (∏ x ∈ S p (p ^ (j + 1) * c), (p ^ (j + 1) * c + x)) +
      ∏ x ∈ S p (p ^ (j + 1) * c), x := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hN0 : ((p ^ (j + 1) * c : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
    have hQF : ((∏ x ∈ S p (p ^ (j + 1) * c), (p ^ (j + 1) * c + x) : ℕ) : ZMod p) =
        ((∏ x ∈ S p (p ^ (j + 1) * c), x : ℕ) : ZMod p) := by
      rw [Nat.cast_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun x _ => ?_)
      rw [Nat.cast_add, hN0, zero_add]
    rw [Nat.cast_add, hQF, ← two_mul]
    refine mul_ne_zero ?_ ?_
    · intro h2
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at h2'
      have := Nat.le_of_dvd (by norm_num) h2'
      omega
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hFnd
  have hunitF : IsUnit ((∏ x ∈ S p (p ^ (j + 1) * c), x : ℕ) : ZMod ((p ^ (j + 1)) ^ 3)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right 3 (hcop _ hFnd)
  have hunitQF : IsUnit (((∏ x ∈ S p (p ^ (j + 1) * c), (p ^ (j + 1) * c + x)) +
      ∏ x ∈ S p (p ^ (j + 1) * c), x : ℕ) : ZMod ((p ^ (j + 1)) ^ 3)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right 3 (hcop _ hQFnd)
  have hQeqF : ((∏ x ∈ S p (p ^ (j + 1) * c), (p ^ (j + 1) * c + x) : ℕ) :
      ZMod ((p ^ (j + 1)) ^ 3)) =
      ((∏ x ∈ S p (p ^ (j + 1) * c), x : ℕ) : ZMod ((p ^ (j + 1)) ^ 3)) := by
    refine hunitQF.mul_left_cancel ?_
    rw [Nat.cast_add]
    linear_combination hsq
  have hcast := congrArg (Nat.cast : ℕ → ZMod ((p ^ (j + 1)) ^ 3)) hid
  rw [Nat.cast_mul, Nat.cast_mul, hQeqF] at hcast
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hunitF.mul_right_cancel hcast)

end OMA.JacobsthalCentralBinom

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1.H1 := by
  intro p j c hp hp5
  exact OMA.JacobsthalCentralBinom.jacobsthal_centralBinom p j c hp hp5
