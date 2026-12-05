import OMAReductions.R_oeis_a130654_R1
import Mathlib

/-!
# Step oeis-a130654.R1.H1: the order-two Kummer congruence

For a prime `p ≥ 5` and `a, b ≥ 4` with `p - 1 ∤ a` and `a ≡ b (mod p (p - 1))`, the divided
Bernoulli numbers satisfy `B_a / a ≡ B_b / b (mod p^2)` (`kummer`), so `v_p(B_a / a) ≥ 2` implies
`v_p(B_b / b) ≥ 2`. This is the case of exponent two of Kummer's congruences (E. E. Kummer,
J. Reine Angew. Math. 41 (1851) 368-372). The proof derives it from Voronoi's congruence
(DLMF 24.10.7; K. Ireland and M. Rosen, A Classical Introduction to Modern Number Theory,
2nd ed., Springer 1990, p. 237). `V p k x` says that the `p`-adic norm of `x` is at most `p^(-k)`.

1. `V_bernoulli`: by von Staudt-Clausen (`Bernoulli.vonStaudt_clausen`), `p B_i` is `p`-integral.
2. `powsum`: by Faulhaber's formula (`sum_range_pow`), `∑_{m < p^k} m^n ≡ p^k B_n (mod p^(2k))` for
   even `n ≥ 4`; the term with `B_{n-1}` vanishes and every other term has `p`-adic order at least
   `j k - v_p(j) - 1 ≥ 2k` with `j = n + 1 - i ≥ 3`.
3. `voronoi_int`: writing `c m = N q_m + r_m`, `(N q + r)^(n+1) ≡ r^(n+1) + (n+1) N q r^n (mod N^2)`
   and the permutation `m ↦ c m mod N` give
   `(c^(n+1) - 1) ∑ m^(n+1) ≡ (n+1) N ∑ q_m (c m)^n (mod N^2)` for `c` prime to `N`.
4. `voronoi`: with `N = p^k`, steps 2 and 3 give
   `(c^n - 1) B_n / n ≡ ∑_{m < N} q_m (c m)^(n-1) (mod p^(k - v_p(n)))`.
5. `kummer`: take `c` a primitive root modulo `p` (`exists_c`, so `p ∤ c^a - 1`) and
   `k = v_p(a) + v_p(b) + 2`. The right sides for `a` and `b` agree modulo `p^2` by Euler's theorem
   modulo `p^2` (`euler2`; multiples of `p` vanish since the exponents are at least `3`), and so do
   `c^a` and `c^b`; dividing by the unit `c^a - 1` gives the congruence, and `B_b / b` is
   `p`-integral by the same step.

For odd `a` the hypothesis fails since `B_a = 0`; for even `b`, `B_b ≠ 0` because `ζ(b) ≠ 0`
(`riemannZeta_two_mul_nat`).
-/

namespace OMA.Kummer

open Finset

/-- `V p k x`: the `p`-adic norm of `x` is at most `p ^ (-k)`. -/
def V (p : ℕ) (k : ℤ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ) ^ (-k)

variable {p : ℕ} [hp : Fact p.Prime]

theorem p_pos : (0 : ℚ) < p := by exact_mod_cast hp.out.pos

theorem p_one_lt : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt

theorem V.zero (k : ℤ) : V p k 0 := by
  unfold V
  rw [padicNorm.zero]
  exact (zpow_pos p_pos _).le

theorem V.add {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p k y) : V p k (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

theorem V.sub {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p k y) : V p k (x - y) :=
  padicNorm.sub.trans (max_le hx hy)

theorem V.mono {j k : ℤ} {x : ℚ} (h : j ≤ k) (hx : V p k x) : V p j x :=
  hx.trans (zpow_le_zpow_right₀ p_one_lt.le (by omega))

theorem V.mul {j k : ℤ} {x y : ℚ} (hx : V p j x) (hy : V p k y) : V p (j + k) (x * y) := by
  unfold V at *
  rw [padicNorm.mul, neg_add, zpow_add₀ p_pos.ne']
  exact mul_le_mul hx hy (padicNorm.nonneg _) (zpow_pos p_pos _).le

theorem V.mul_int {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p 0 y) : V p k (x * y) := by
  simpa using hx.mul hy

theorem V.sum {ι : Type*} (s : Finset ι) {k : ℤ} {f : ι → ℚ} (h : ∀ i ∈ s, V p k (f i)) :
    V p k (∑ i ∈ s, f i) :=
  padicNorm.sum_le' h (zpow_pos p_pos _).le

theorem V.int (z : ℤ) : V p 0 z := by
  unfold V
  simpa using padicNorm.of_int z

theorem V.of_eq_int {x : ℚ} (z : ℤ) (h : x = z) : V p 0 x := h ▸ V.int z

theorem V.dvd {k : ℕ} {z : ℤ} (h : (p : ℤ) ^ k ∣ z) : V p k z :=
  (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := z)).mp (by exact_mod_cast h)

theorem V.dvd2 {z : ℤ} (h : (p : ℤ) ^ 2 ∣ z) : V p 2 z := by
  simpa using V.dvd (p := p) (k := 2) h

theorem V.div_nat {k : ℤ} {x : ℚ} {n : ℕ} (hn : n ≠ 0) (hx : V p k x) :
    V p (k - padicValNat p n) (x / n) := by
  unfold V at *
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [padicNorm.div, padicNorm.eq_zpow_of_nonzero hn', padicValRat.of_nat,
    div_le_iff₀ (zpow_pos p_pos _), ← zpow_add₀ p_pos.ne']
  have e : -(k - (padicValNat p n : ℤ)) + -(padicValNat p n : ℤ) = -k := by ring
  rw [e]
  exact hx

theorem V.div_unit {k : ℤ} {x : ℚ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (hx : V p k x) : V p k (x / c) := by
  unfold V at *
  rw [padicNorm.div, (padicNorm.int_eq_one_iff c).mpr hc, div_one]
  exact hx

theorem V.of_le {k : ℤ} {x : ℚ} (hx : x ≠ 0) (h : k ≤ padicValRat p x) : V p k x := by
  unfold V
  rw [padicNorm.eq_zpow_of_nonzero hx]
  exact zpow_le_zpow_right₀ p_one_lt.le (by omega)

theorem V.le {k : ℤ} {x : ℚ} (hx : x ≠ 0) (h : V p k x) : k ≤ padicValRat p x := by
  unfold V at h
  rw [padicNorm.eq_zpow_of_nonzero hx] at h
  have := (zpow_le_zpow_iff_right₀ p_one_lt).mp h
  omega

/-- Each `1 / q`, `q` prime, has `p`-adic norm at most `p`. -/
theorem V_one_div_prime {q : ℕ} (hq : q.Prime) : V p (-1) (1 / q) := by
  unfold V
  rw [neg_neg, zpow_one, padicNorm.div, padicNorm.one]
  by_cases h : q = p
  · rw [h, padicNorm.padicNorm_p_of_prime, one_div, inv_inv]
  · have h1 : padicNorm p q = 1 := by
      rw [padicNorm.nat_eq_one_iff]
      intro hd
      exact h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd).symm
    rw [h1, div_one]
    exact p_one_lt.le

/-- von Staudt-Clausen: `p * B_i` is `p`-integral (for odd `p`). -/
theorem V_bernoulli (hp3 : 3 ≤ p) (i : ℕ) : V p (-1) (bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ho
  · obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
    have e : bernoulli (k + k) = I - ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k,
        (1 : ℚ) / q := by
      rw [← two_mul, hI]
      ring
    rw [e]
    refine V.sub ((V.int I).mono (by norm_num)) (V.sum _ fun q hq => ?_)
    exact V_one_div_prime (Finset.mem_filter.mp hq).2.1
  · rcases Nat.lt_or_ge i 2 with h | h
    · have h1 : i = 1 := by
        obtain ⟨j, rfl⟩ := ho
        omega
      rw [h1, bernoulli_one]
      have e : (-1 / 2 : ℚ) = ((-1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) := by norm_num
      rw [e]
      refine (V.div_unit ?_ (V.int _)).mono (by norm_num)
      intro h2
      have := Int.le_of_dvd (by norm_num) h2
      omega
    · rw [bernoulli_eq_zero_of_odd ho (by omega)]
      exact V.zero _

theorem four_le_pow (w : ℕ) : w + 4 ≤ 5 ^ (w + 1) := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    rw [pow_succ]
    omega

omit hp in
theorem vp_add_three_le (hp5 : 5 ≤ p) {j : ℕ} (hj : 3 ≤ j) : padicValNat p j + 3 ≤ j := by
  have hle : p ^ padicValNat p j ≤ j := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h5 : 5 ^ padicValNat p j ≤ p ^ padicValNat p j := Nat.pow_le_pow_left hp5 _
  rcases Nat.eq_zero_or_pos (padicValNat p j) with h0 | hpos
  · omega
  · obtain ⟨w, hw⟩ : ∃ w, padicValNat p j = w + 1 := ⟨padicValNat p j - 1, by omega⟩
    have := four_le_pow w
    rw [hw] at hle h5 ⊢
    omega

/-- Faulhaber's formula with von Staudt-Clausen: `∑_{m < p^k} m^n ≡ p^k B_n (mod p^(2k))`
for even `n ≥ 4` and `p ≥ 5`. -/
theorem powsum (hp5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    V p (2 * k) (∑ m ∈ range (p ^ k), (m : ℚ) ^ n - ((p ^ k : ℕ) : ℚ) * bernoulli n) := by
  rw [sum_range_pow, sum_range_succ]
  have hlast : bernoulli n * ((n + 1).choose n) * ((p ^ k : ℕ) : ℚ) ^ (n + 1 - n) / (n + 1)
      = ((p ^ k : ℕ) : ℚ) * bernoulli n := by
    rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one]
    push_cast
    field_simp
  rw [hlast, add_sub_cancel_right]
  apply V.sum
  intro i hi
  rw [mem_range] at hi
  rcases Nat.lt_or_ge i (n - 1) with h | h
  · have hj3 : 3 ≤ n + 1 - i := by omega
    have hc : (n.choose i : ℚ) * (n + 1) = ((n + 1).choose i) * ((n + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n i
    have hj0 : ((n + 1 - i : ℕ) : ℚ) ≠ 0 := by
      have : 0 < n + 1 - i := by omega
      positivity
    have key : bernoulli i * ((n + 1).choose i) * ((p ^ k : ℕ) : ℚ) ^ (n + 1 - i) / (n + 1)
        = bernoulli i * (n.choose i) * ((p : ℚ) ^ (k * (n + 1 - i)) / ((n + 1 - i : ℕ) : ℚ)) := by
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_pow, ← pow_mul, mul_div_assoc', div_eq_div_iff hn1 hj0]
      linear_combination (-(bernoulli i * (p : ℚ) ^ (k * (n + 1 - i)))) * hc
    rw [key]
    have h1 := V_bernoulli (p := p) (by omega) i
    have h2 := V.int (p := p) (n.choose i)
    have h3 : V p (k * (n + 1 - i) : ℕ) ((p : ℚ) ^ (k * (n + 1 - i))) := by
      have := V.dvd (p := p) (k := k * (n + 1 - i)) (z := (p : ℤ) ^ (k * (n + 1 - i))) dvd_rfl
      simpa using this
    have h4 := V.div_nat (n := n + 1 - i) (by omega) h3
    have h5 := (h1.mul (by simpa using h2)).mul h4
    refine h5.mono ?_
    have hv := vp_add_three_le hp5 hj3
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hj' : (3 : ℤ) ≤ ((n + 1 - i : ℕ) : ℤ) := by exact_mod_cast hj3
    have hv' : (padicValNat p (n + 1 - i) : ℤ) + 3 ≤ ((n + 1 - i : ℕ) : ℤ) := by exact_mod_cast hv
    have hprod := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hj')
    push_cast at hprod ⊢
    nlinarith
  · have hodd : Odd i := by
      obtain ⟨t, ht⟩ := he
      exact ⟨t - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp only [zero_mul, zero_div]
    exact V.zero _

omit hp in
theorem binom_two (r N q : ℤ) (n : ℕ) :
    ∃ E : ℤ, (r + N * q) ^ (n + 1) = r ^ (n + 1) + ((n : ℤ) + 1) * N * q * r ^ n + N ^ 2 * E := by
  induction n with
  | zero => exact ⟨0, by ring⟩
  | succ n ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E * r + ((n : ℤ) + 1) * q ^ 2 * r ^ n + N * q * E, ?_⟩
    rw [pow_succ, hE]
    push_cast
    ring

omit hp in
/-- Multiplication by a unit permutes the residues modulo `N`. -/
theorem perm_sum {N c : ℕ} (hN : 0 < N) (hc : Nat.Coprime c N) (f : ℕ → ℤ) :
    ∑ m ∈ range N, f (c * m % N) = ∑ m ∈ range N, f m := by
  have hinj : Set.InjOn (fun m => c * m % N) (range N) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    have h1 : c * x ≡ c * y [MOD N] := hxy
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm h1).eq_of_lt_of_lt hx hy
  have himg : (range N).image (fun m => c * m % N) = range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨a, -, rfl⟩ := hx
      exact Nat.mod_lt _ hN
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image (f := f) hinj, himg]

omit hp in
/-- Voronoi's congruence over the integers: with `q_m = ⌊c m / N⌋`,
`(c^(n+1) - 1) ∑ m^(n+1) ≡ (n+1) N ∑ q_m (c m)^n (mod N^2)`. -/
theorem voronoi_int {N c : ℕ} (hN : 0 < N) (hc : Nat.Coprime c N) (n : ℕ) :
    ((N : ℤ) ^ 2) ∣ ((c : ℤ) ^ (n + 1) - 1) * ∑ m ∈ range N, (m : ℤ) ^ (n + 1)
      - ((n : ℤ) + 1) * N * ∑ m ∈ range N, ((c * m / N : ℕ) : ℤ) * ((c : ℤ) * m) ^ n := by
  have key : ∀ m : ℕ, ∃ G : ℤ, ((c : ℤ) * m) ^ (n + 1) = ((c * m % N : ℕ) : ℤ) ^ (n + 1)
      + ((n : ℤ) + 1) * N * (((c * m / N : ℕ) : ℤ) * ((c : ℤ) * m) ^ n) + N ^ 2 * G := by
    intro m
    have hcm : (c : ℤ) * m = ((c * m % N : ℕ) : ℤ) + N * ((c * m / N : ℕ) : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (c * m) N)
      simp only [Nat.cast_add, Nat.cast_mul] at h
      exact h.symm
    obtain ⟨E, hE⟩ := binom_two ((c * m % N : ℕ) : ℤ) N ((c * m / N : ℕ) : ℤ) n
    obtain ⟨F, hF⟩ : (N : ℤ) ∣ ((c * m % N : ℕ) : ℤ) ^ n - ((c : ℤ) * m) ^ n := by
      have h1 := sub_dvd_pow_sub_pow (((c * m % N : ℕ) : ℤ)) ((c : ℤ) * m) n
      have h2 : (N : ℤ) ∣ ((c * m % N : ℕ) : ℤ) - (c : ℤ) * m := ⟨-((c * m / N : ℕ) : ℤ), by
        rw [hcm]
        ring⟩
      exact h2.trans h1
    refine ⟨E + ((n : ℤ) + 1) * ((c * m / N : ℕ) : ℤ) * F, ?_⟩
    have h3 : ((c : ℤ) * m) ^ (n + 1) = (((c * m % N : ℕ) : ℤ) + N * ((c * m / N : ℕ) : ℤ)) ^ (n + 1) := by
      rw [← hcm]
    linear_combination h3 + hE + ((n : ℤ) + 1) * N * ((c * m / N : ℕ) : ℤ) * hF
  choose G hG using key
  refine ⟨∑ m ∈ range N, G m, ?_⟩
  have h1 : (c : ℤ) ^ (n + 1) * ∑ m ∈ range N, (m : ℤ) ^ (n + 1)
      = ∑ m ∈ range N, ((c : ℤ) * m) ^ (n + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ m ∈ range N, ((c : ℤ) * m) ^ (n + 1) = ∑ m ∈ range N, ((c * m % N : ℕ) : ℤ) ^ (n + 1)
      + ((n : ℤ) + 1) * N * ∑ m ∈ range N, ((c * m / N : ℕ) : ℤ) * ((c : ℤ) * m) ^ n
      + N ^ 2 * ∑ m ∈ range N, G m := by
    rw [Finset.sum_congr rfl fun m _ => hG m, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum]
  have h3 : ∑ m ∈ range N, ((c * m % N : ℕ) : ℤ) ^ (n + 1) = ∑ m ∈ range N, (m : ℤ) ^ (n + 1) :=
    perm_sum hN hc (fun m => (m : ℤ) ^ (n + 1))
  linear_combination h1 + h2 + h3

/-- Voronoi's congruence, `p`-adic form: for even `n ≥ 4`, `p ≥ 5`, `p ∤ c` and `N = p^k`,
`(c^n - 1) B_n / n ≡ ∑_{m < N} ⌊c m / N⌋ (c m)^(n-1) (mod p^(k - v_p(n)))`. -/
theorem voronoi (hp5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) {c : ℕ} (hc : ¬ p ∣ c) {n : ℕ} (hn : 4 ≤ n)
    (he : Even n) :
    V p ((k : ℤ) - padicValNat p n) (((c : ℚ) ^ n - 1) * bernoulli n / n
      - ∑ m ∈ range (p ^ k), ((c * m / p ^ k : ℕ) : ℚ) * ((c : ℚ) * m) ^ (n - 1)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hN : 0 < p ^ k := pow_pos hp.out.pos k
  have hcop : Nat.Coprime c (p ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hc))
  obtain ⟨D, hD⟩ := voronoi_int hN hcop n'
  have hDq : V p (2 * k) (((c : ℚ) ^ (n' + 1) - 1) * ∑ m ∈ range (p ^ k), (m : ℚ) ^ (n' + 1)
      - ((n' : ℚ) + 1) * ((p ^ k : ℕ) : ℚ)
        * ∑ m ∈ range (p ^ k), ((c * m / p ^ k : ℕ) : ℚ) * ((c : ℚ) * m) ^ n') := by
    have hv : V p (2 * k : ℕ) ((((p ^ k : ℕ) : ℤ) ^ 2 * D : ℤ) : ℚ) := by
      apply V.dvd
      push_cast
      rw [← pow_mul, mul_comm k 2]
      exact Dvd.intro _ rfl
    have e : ((((p ^ k : ℕ) : ℤ) ^ 2 * D : ℤ) : ℚ) = ((c : ℚ) ^ (n' + 1) - 1)
        * ∑ m ∈ range (p ^ k), (m : ℚ) ^ (n' + 1) - ((n' : ℚ) + 1) * ((p ^ k : ℕ) : ℚ)
        * ∑ m ∈ range (p ^ k), ((c * m / p ^ k : ℕ) : ℚ) * ((c : ℚ) * m) ^ n' := by
      rw [← hD]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_one,
        Int.cast_natCast, Int.cast_sum]
    rw [e] at hv
    exact_mod_cast hv
  have hS := powsum hp5 hk (n := n' + 1) hn he
  have hint : V p 0 ((c : ℚ) ^ (n' + 1) - 1) := V.of_eq_int ((c : ℤ) ^ (n' + 1) - 1) (by push_cast; rfl)
  have h4 : V p (2 * k) (((c : ℚ) ^ (n' + 1) - 1) * ((p ^ k : ℕ) : ℚ) * bernoulli (n' + 1)
      - ((n' : ℚ) + 1) * ((p ^ k : ℕ) : ℚ)
        * ∑ m ∈ range (p ^ k), ((c * m / p ^ k : ℕ) : ℚ) * ((c : ℚ) * m) ^ n') := by
    have := hDq.sub (hS.mul_int hint)
    convert this using 1
    ring
  have h5 := V.div_nat (n := p ^ k) hN.ne' h4
  rw [padicValNat.prime_pow] at h5
  have h6 := V.div_nat (n := n' + 1) (by omega) h5
  have hpk : ((p ^ k : ℕ) : ℚ) ≠ 0 := by positivity
  have hn0 : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  convert h6 using 1
  · push_cast
    ring
  · field_simp
    push_cast
    ring

/-- A primitive root modulo `p`: some `c` with `p ∤ c` and `c^a ≢ 1 (mod p)` when `p - 1 ∤ a`. -/
theorem exists_c {a : ℕ} (ha : ¬ (p - 1) ∣ a) : ∃ c : ℕ, ¬ p ∣ c ∧ ¬ (p : ℤ) ∣ (c : ℤ) ^ a - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  refine ⟨(g : ZMod p).val, fun h => ?_, fun h => ?_⟩
  · have h0 : (((g : ZMod p).val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ZMod.natCast_zmod_val] at h0
    exact g.ne_zero h0
  · have h0 : ((((g : ZMod p).val : ℤ) ^ a - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    rw [ZMod.natCast_zmod_val, sub_eq_zero] at h0
    have h1 : g ^ a = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h0)
    exact ha (hord ▸ orderOf_dvd_of_pow_eq_one h1)

/-- Euler's theorem modulo `p^2`, with the multiples of `p` included for exponents `≥ 2`. -/
theorem euler2 (x : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ≡ b [MOD p * (p - 1)]) :
    ((p : ℤ) ^ 2) ∣ (x : ℤ) ^ a - (x : ℤ) ^ b := by
  by_cases hx : p ∣ x
  · have hx' : (p : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr hx
    exact dvd_sub ((pow_dvd_pow (p : ℤ) ha).trans (pow_dvd_pow_of_dvd hx' a))
      ((pow_dvd_pow (p : ℤ) hb).trans (pow_dvd_pow_of_dvd hx' b))
  · have hcop : Nat.Coprime x (p ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hx))
    have ht : Nat.totient (p ^ 2) = p * (p - 1) := by
      rw [Nat.totient_prime_pow hp.out (by norm_num)]
      simp
    have hM := Nat.ModEq.pow_totient hcop
    rw [ht] at hM
    have red : ∀ e, x ^ e ≡ x ^ (e % (p * (p - 1))) [MOD p ^ 2] := by
      intro e
      have e1 : x ^ e = (x ^ (p * (p - 1))) ^ (e / (p * (p - 1))) * x ^ (e % (p * (p - 1))) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [e1]
      have := (hM.pow (e / (p * (p - 1)))).mul_right (x ^ (e % (p * (p - 1))))
      rwa [one_pow, one_mul] at this
    have hab' : a % (p * (p - 1)) = b % (p * (p - 1)) := hab
    have h1 := red a
    rw [hab'] at h1
    have h := Nat.modEq_iff_dvd.mp (h1.trans (red b).symm).symm
    push_cast at h
    exact h

omit hp in
/-- `B_n ≠ 0` for even `n ≥ 2`, from `ζ(n) ≠ 0` and Euler's formula for `ζ(2t)`. -/
theorem bernoulli_ne_zero_of_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) : bernoulli n ≠ 0 := by
  obtain ⟨t, rfl⟩ := he
  have ht : t ≠ 0 := by omega
  intro h
  have hz := riemannZeta_two_mul_nat ht
  rw [← two_mul] at h
  rw [h] at hz
  simp only [Rat.cast_zero, mul_zero, zero_div] at hz
  have hre : 1 < (2 * (t : ℂ)).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    exact_mod_cast (by omega : 1 < 2 * t)
  exact riemannZeta_ne_zero_of_one_lt_re hre hz

theorem even_of_modEq (hp5 : 5 ≤ p) {a b : ℕ} (hab : a ≡ b [MOD p * (p - 1)]) (hev : Even a) :
    Even b := by
  have h2 : 2 ∣ p * (p - 1) := by
    have : Odd p := hp.out.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := this
    exact Dvd.dvd.mul_left ⟨t, by omega⟩ p
  have h := Nat.ModEq.of_dvd h2 hab
  rw [Nat.even_iff] at hev ⊢
  unfold Nat.ModEq at h
  omega

/-- The order-two Kummer congruence `B_a / a ≡ B_b / b (mod p^2)`. -/
theorem kummer (hp5 : 5 ≤ p) {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hpa : ¬ (p - 1) ∣ a)
    (hab : a ≡ b [MOD p * (p - 1)]) (hev : Even a) :
    V p 2 (bernoulli a / a - bernoulli b / b) := by
  obtain ⟨c, hc, hca⟩ := exists_c (p := p) hpa
  have hevb := even_of_modEq hp5 hab hev
  have hab1 : a - 1 ≡ b - 1 [MOD p * (p - 1)] := by
    have h : (a - 1) + 1 ≡ (b - 1) + 1 [MOD p * (p - 1)] := by
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact Nat.ModEq.add_right_cancel' 1 h
  have hA := (voronoi hp5 (k := padicValNat p a + padicValNat p b + 2) (by omega) hc ha hev).mono
    (j := 2) (by omega)
  have hB := (voronoi hp5 (k := padicValNat p a + padicValNat p b + 2) (by omega) hc hb hevb).mono
    (j := 2) (by omega)
  set N := p ^ (padicValNat p a + padicValNat p b + 2)
  set Ya := ∑ m ∈ range N, ((c * m / N : ℕ) : ℚ) * ((c : ℚ) * m) ^ (a - 1) with hYa
  set Yb := ∑ m ∈ range N, ((c * m / N : ℕ) : ℚ) * ((c : ℚ) * m) ^ (b - 1) with hYb
  have hY : V p 2 (Ya - Yb) := by
    have e : Ya - Yb = ((∑ m ∈ range N, ((c * m / N : ℕ) : ℤ)
        * (((c * m : ℕ) : ℤ) ^ (a - 1) - ((c * m : ℕ) : ℤ) ^ (b - 1)) : ℤ) : ℚ) := by
      rw [hYa, hYb]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
        Nat.cast_mul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    exact V.dvd2 (Finset.dvd_sum fun m _ =>
      Dvd.dvd.mul_left (euler2 (c * m) (by omega) (by omega) hab1) _)
  have hcab : V p 2 ((c : ℚ) ^ a - (c : ℚ) ^ b) := by
    have := V.dvd2 (p := p) (euler2 c (by omega) (by omega) hab)
    push_cast at this
    exact this
  have hcb : ¬ (p : ℤ) ∣ (c : ℤ) ^ b - 1 := by
    intro h
    apply hca
    have h1 : (p : ℤ) ∣ (c : ℤ) ^ a - (c : ℤ) ^ b :=
      (dvd_pow_self (p : ℤ) two_ne_zero).trans (euler2 c (by omega) (by omega) hab)
    have := dvd_add h1 h
    rwa [sub_add_sub_cancel] at this
  have hXb : V p 0 (((c : ℚ) ^ b - 1) * bernoulli b / b) := by
    have h1 : V p 0 Yb := V.of_eq_int (∑ m ∈ range N, ((c * m / N : ℕ) : ℤ) * ((c : ℤ) * m) ^ (b - 1))
      (by rw [hYb]; push_cast; rfl)
    have := (hB.mono (by norm_num : (0 : ℤ) ≤ 2)).add h1
    simpa using this
  have hBb : V p 0 (bernoulli b / b) := by
    have hne : ((c : ℤ) ^ b - 1 : ℤ) ≠ 0 := fun h => hcb (h ▸ dvd_zero _)
    have hne' : (c : ℚ) ^ b - 1 ≠ 0 := by exact_mod_cast hne
    have e : bernoulli b / b = ((c : ℚ) ^ b - 1) * bernoulli b / b / (((c : ℤ) ^ b - 1 : ℤ) : ℚ) := by
      push_cast
      field_simp
    rw [e]
    exact V.div_unit hcb hXb
  have hmain : V p 2 (((c : ℚ) ^ a - 1) * (bernoulli a / a - bernoulli b / b)) := by
    have := ((hA.sub hB).add hY).sub (hcab.mul_int hBb)
    convert this using 1
    ring
  have hne : ((c : ℤ) ^ a - 1 : ℤ) ≠ 0 := fun h => hca (h ▸ dvd_zero _)
  have hne' : (c : ℚ) ^ a - 1 ≠ 0 := by exact_mod_cast hne
  have e : bernoulli a / a - bernoulli b / b
      = ((c : ℚ) ^ a - 1) * (bernoulli a / a - bernoulli b / b) / (((c : ℤ) ^ a - 1 : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [e]
  exact V.div_unit hca hmain

end OMA.Kummer

open OMA.Kummer in
theorem OMA.solution : OMA.R_oeis_a130654_R1.H1 := by
  intro p a b hp hp5 ha hb hpa hab hv
  have := Fact.mk hp
  rcases Nat.even_or_odd a with hev | hodd
  · have ha0 : bernoulli a / a ≠ 0 := by
      intro h
      rw [h, padicValRat.zero] at hv
      omega
    have hb0 : bernoulli b / b ≠ 0 :=
      div_ne_zero (bernoulli_ne_zero_of_even (by omega) (even_of_modEq hp5 hab hev))
        (Nat.cast_ne_zero.mpr (by omega))
    have hVb : V p 2 (bernoulli b / b) := by
      have := (V.of_le ha0 hv).sub (kummer hp5 ha hb hpa hab hev)
      rwa [sub_sub_cancel] at this
    exact hVb.le hb0
  · have h0 : bernoulli a = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
    rw [h0, zero_div, padicValRat.zero] at hv
    omega
