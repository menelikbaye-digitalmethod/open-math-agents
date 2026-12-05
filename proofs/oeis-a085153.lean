import OMAStatements.S_oeis_a085153
import Mathlib

-- Problem: A085153: there are only finitely many n such that n and n+1 are both 7-smooth.
-- Upstream: formal-conjectures statements/oeis-a085153.lean:0 (declaration OMA.S_oeis_a085153.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof (Stormer 1897). Let n and n + 1 be 7-smooth and put M = 4 n (n + 1) = (2 n + 1)^2 - 1.
Write M = D y^2, where every prime dividing M divides D exactly once or twice. Then D divides
210^2, every prime factor of y divides D, and (2 n + 1, y) is a solution of the Pell equation
x^2 - D y^2 = 1. Stormer's lemma says that a positive solution of a Pell equation in which every
prime factor of y divides D is the fundamental solution. So each of the finitely many D gives at
most one n.

Stormer's lemma: a positive solution is a power a1^n of the fundamental solution. If n > 1, take
a prime p dividing n and b = a1^(n/p) = (X, Y), so the solution is b^p with y-coordinate Y u_p,
where u_p = sum_j C(p, 2j+1) X^(p-1-2j) (D Y^2)^j.
* p = 2: u_2 = 2 X, and a prime factor of X cannot divide D.
* p = 3: u_3 = (2X - 1)(2X + 1), and a prime dividing u_3 and D divides 3, so 3 divides both
  factors, hence 3 divides 2.
* p >= 5: u_p = p X^(p-1) modulo D, so a prime dividing u_p and D equals p; as u_p > p this gives
  p^2 | u_p, but u_p = p X^(p-1) modulo p^2, and p does not divide X.
-/

namespace StormerProof

open Pell

/-- The pair `(x_n, u_n)` with `(X + Y √d) ^ n = x_n + Y u_n √d`, where `E = d Y ^ 2`. -/
def xu (X E : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (X * (xu X E n).1 + E * (xu X E n).2, X * (xu X E n).2 + (xu X E n).1)

theorem pow_xu {d : ℤ} (b : Solution₁ d) (n : ℕ) :
    (b ^ n).x = (xu b.x (d * b.y ^ 2) n).1 ∧
      (b ^ n).y = b.y * (xu b.x (d * b.y ^ 2) n).2 := by
  induction n with
  | zero => simp [xu]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul, h1, h2]
    simp only [xu]
    constructor <;> ring

theorem xu_mod (X E : ℤ) (n : ℕ) :
    E ∣ (xu X E n).1 - X ^ n ∧ E ∣ X * (xu X E n).2 - n * X ^ n := by
  induction n with
  | zero => simp [xu]
  | succ n ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    simp only [xu]
    refine ⟨⟨X * a + (xu X E n).2, ?_⟩, ⟨X * b + X * a, ?_⟩⟩
    · linear_combination X * ha
    · push_cast
      linear_combination X * hb + X * ha

theorem xu_mod_sq (X E p : ℤ) (hp : p ∣ E) (n : ℕ) :
    p ^ 2 ∣ X ^ 3 * (xu X E n).1 - (X ^ (n + 3) + (n.choose 2 : ℤ) * X ^ (n + 1) * E) ∧
      p ^ 2 ∣ X ^ 3 * (xu X E n).2 - ((n : ℤ) * X ^ (n + 2) + (n.choose 3 : ℤ) * X ^ n * E) := by
  obtain ⟨e, rfl⟩ := hp
  induction n with
  | zero => simp [xu]
  | succ n ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    have c2' : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
    have c3' : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
    have c2 : ((n + 1).choose 2 : ℤ) = n + n.choose 2 := by
      rw [c2', Nat.choose_one_right]
      push_cast
      ring
    have c3 : ((n + 1).choose 3 : ℤ) = n.choose 2 + n.choose 3 := by
      rw [c3']
      push_cast
      ring
    simp only [xu]
    rw [c2, c3]
    refine ⟨⟨X * a + p * e * b + (n.choose 3 : ℤ) * X ^ n * e ^ 2, ?_⟩, ⟨X * b + a, ?_⟩⟩
    · linear_combination X * ha + p * e * hb
    · push_cast
      linear_combination X * hb + ha

theorem xu_lb (X E : ℤ) (hX : 2 ≤ X) (hE : 0 ≤ E) (n : ℕ) :
    1 ≤ (xu X E n).1 ∧ (2 : ℤ) ^ n - 1 ≤ (xu X E n).2 := by
  induction n with
  | zero => simp [xu]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hu : 0 ≤ (xu X E n).2 := by linarith
    have hx : 0 ≤ (xu X E n).1 := by linarith
    simp only [xu]
    constructor
    · nlinarith [mul_nonneg hE hu, mul_le_mul_of_nonneg_right hX hx]
    · rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hX hu]

theorem prime_factor (w : ℤ) (hw : 1 < w) : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ w := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := w.natAbs) (by omega)
  exact ⟨q, hq, Int.natCast_dvd.2 hqd⟩

theorem cop {d : ℤ} (b : Solution₁ d) (q : ℕ) (hq : q.Prime) (hqd : (q : ℤ) ∣ d) :
    ¬ (q : ℤ) ∣ b.x := by
  intro hx
  have h1 : (q : ℤ) ∣ 1 := by
    rw [← b.prop]
    exact dvd_sub (Dvd.dvd.pow hx two_ne_zero) (Dvd.dvd.mul_right hqd _)
  have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
  have h3 : q = 1 := by exact_mod_cast h2
  exact hq.one_lt.ne' h3

theorem stormer_two {d : ℤ} (b : Solution₁ d) (hX : 1 < b.x)
    (hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (b ^ 2).y → (q : ℤ) ∣ d) : False := by
  obtain ⟨q, hq, hqx⟩ := prime_factor b.x hX
  have hy : (b ^ 2).y = b.x * (2 * b.y) := by
    rw [pow_two, Solution₁.y_mul]
    ring
  exact cop b q hq (hprimes q hq (by rw [hy]; exact Dvd.dvd.mul_right hqx _)) hqx

theorem stormer_three {d : ℤ} (b : Solution₁ d) (hX : 1 < b.x)
    (hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (b ^ 3).y → (q : ℤ) ∣ d) : False := by
  have hy : (b ^ 3).y = (4 * b.x ^ 2 - 1) * b.y := by
    have h := b.prop_y
    rw [pow_succ, pow_two, Solution₁.y_mul, Solution₁.x_mul, Solution₁.y_mul]
    linear_combination b.y * h
  have key : ∀ w : ℤ, 1 < w → w ∣ 4 * b.x ^ 2 - 1 → (3 : ℤ) ∣ w := by
    intro w hw hwd
    obtain ⟨q, hq, hqw⟩ := prime_factor w hw
    have hqd : (q : ℤ) ∣ d :=
      hprimes q hq (by rw [hy]; exact Dvd.dvd.mul_right (hqw.trans hwd) _)
    have h1 : (q : ℤ) ∣ b.x ^ 2 - 1 := by
      rw [← b.prop_y]
      exact Dvd.dvd.mul_right hqd _
    have h3 : (q : ℤ) ∣ 3 := by
      have h2 := dvd_sub (hqw.trans hwd) (Dvd.dvd.mul_left h1 4)
      have h4 : 4 * b.x ^ 2 - 1 - 4 * (b.x ^ 2 - 1) = 3 := by ring
      rwa [h4] at h2
    have h5 : q ∣ 3 := by exact_mod_cast h3
    have h6 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h5
    rw [h6] at hqw
    exact_mod_cast hqw
  have a1 := key (2 * b.x - 1) (by linarith) ⟨2 * b.x + 1, by ring⟩
  have a2 := key (2 * b.x + 1) (by linarith) ⟨2 * b.x - 1, by ring⟩
  have h := dvd_sub a2 a1
  have h4 : 2 * b.x + 1 - (2 * b.x - 1) = 2 := by ring
  rw [h4] at h
  omega

theorem stormer_big {d : ℤ} (b : Solution₁ d) (hX : 1 < b.x) (p : ℕ)
    (hp : p.Prime) (h5 : 5 ≤ p)
    (hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (b ^ p).y → (q : ℤ) ∣ d) : False := by
  have hd := Solution₁.d_pos_of_one_lt_x hX
  have hE : 0 ≤ d * b.y ^ 2 := mul_nonneg hd.le (sq_nonneg _)
  obtain ⟨-, hy⟩ := pow_xu b p
  obtain ⟨-, hlb⟩ := xu_lb b.x (d * b.y ^ 2) (by linarith) hE p
  obtain ⟨-, hm⟩ := xu_mod b.x (d * b.y ^ 2) p
  have hsq := fun hpE => (xu_mod_sq b.x (d * b.y ^ 2) (p : ℤ) hpE p).2
  generalize (xu b.x (d * b.y ^ 2) p).2 = u at hy hlb hm hsq
  have hup : (p : ℤ) + 2 ≤ 2 ^ p := by
    have h1 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : p + 2 ≤ 2 ^ p := by omega
    exact_mod_cast h3
  have hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ u → q = p ∧ (q : ℤ) ∣ d := by
    intro q hq hqu
    have hqd : (q : ℤ) ∣ d := hprimes q hq (by rw [hy]; exact Dvd.dvd.mul_left hqu _)
    have hqE : (q : ℤ) ∣ d * b.y ^ 2 := Dvd.dvd.mul_right hqd _
    have h1 : (q : ℤ) ∣ (p : ℤ) * b.x ^ p := by
      have h2 : (q : ℤ) ∣ b.x * u := Dvd.dvd.mul_left hqu _
      have h3 := dvd_sub h2 (hqE.trans hm)
      have h4 : b.x * u - (b.x * u - (p : ℤ) * b.x ^ p) = (p : ℤ) * b.x ^ p := by ring
      rwa [h4] at h3
    rcases Int.Prime.dvd_mul' hq h1 with h | h
    · exact ⟨(Nat.prime_dvd_prime_iff_eq hq hp).1 (Int.natCast_dvd_natCast.1 h), hqd⟩
    · exact (cop b q hq hqd (Int.Prime.dvd_pow' hq h)).elim
  obtain ⟨q, hq1, hq2⟩ := prime_factor u (by linarith)
  obtain ⟨hqp, hpd'⟩ := hq q hq1 hq2
  have hpu : (p : ℤ) ∣ u := by
    rw [hqp] at hq2
    exact hq2
  have hpd : (p : ℤ) ∣ d := by
    rw [hqp] at hpd'
    exact hpd'
  obtain ⟨t, ht⟩ := hpu
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have ht1 : 1 < t := by
    by_contra hle
    have h1 : t ≤ 1 := by omega
    have h2 : (p : ℤ) * t ≤ p * 1 := mul_le_mul_of_nonneg_left h1 hp0.le
    linarith
  obtain ⟨r, hr1, hr2⟩ := prime_factor t ht1
  obtain ⟨hrp, -⟩ := hq r hr1 (hr2.trans ⟨p, by rw [ht]; ring⟩)
  have hu2 : (p : ℤ) ^ 2 ∣ u := by
    rw [hrp] at hr2
    obtain ⟨s, hs⟩ := hr2
    exact ⟨s, by rw [ht, hs]; ring⟩
  have hpE : (p : ℤ) ∣ d * b.y ^ 2 := Dvd.dvd.mul_right hpd _
  have hsq' := hsq hpE
  have hC : (p : ℤ) ∣ (p.choose 3 : ℤ) :=
    Int.natCast_dvd_natCast.2 (hp.dvd_choose_self (by norm_num) (by omega))
  have h1 : (p : ℤ) ^ 2 ∣ (p.choose 3 : ℤ) * b.x ^ p * (d * b.y ^ 2) := by
    obtain ⟨c, hc⟩ := hC
    obtain ⟨e, he⟩ := hpE
    exact ⟨c * b.x ^ p * e, by rw [hc, he]; ring⟩
  have h2 : (p : ℤ) ^ 2 ∣ b.x ^ 3 * u := Dvd.dvd.mul_left hu2 _
  have h3 : (p : ℤ) ^ 2 ∣ (p : ℤ) * b.x ^ (p + 2) := by
    have h := dvd_sub (dvd_sub h2 hsq') h1
    have e : b.x ^ 3 * u - (b.x ^ 3 * u - ((p : ℤ) * b.x ^ (p + 2) +
        (p.choose 3 : ℤ) * b.x ^ p * (d * b.y ^ 2))) -
        (p.choose 3 : ℤ) * b.x ^ p * (d * b.y ^ 2) = (p : ℤ) * b.x ^ (p + 2) := by ring
    rwa [e] at h
  have h4 : (p : ℤ) ∣ b.x ^ (p + 2) := by
    rw [pow_two] at h3
    exact Int.dvd_of_mul_dvd_mul_left hp0.ne' h3
  exact cop b p hp hpd (Int.Prime.dvd_pow' hp h4)

theorem stormer_prime {d : ℤ} (b : Solution₁ d) (hX : 1 < b.x) (p : ℕ) (hp : p.Prime)
    (hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (b ^ p).y → (q : ℤ) ∣ d) : False := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hcase : p = 2 ∨ p = 3 ∨ 5 ≤ p := by omega
  rcases hcase with rfl | rfl | h5
  · exact stormer_two b hX hprimes
  · exact stormer_three b hX hprimes
  · exact stormer_big b hX p hp h5 hprimes

theorem stormer_pow {d : ℤ} (a₁ : Solution₁ d) (h1 : 1 < a₁.x) (h2 : 0 < a₁.y) (n : ℕ)
    (hn : 2 ≤ n) (hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (a₁ ^ n).y → (q : ℤ) ∣ d) :
    False := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · omega
    · exact h
  have hd := Solution₁.d_pos_of_one_lt_x h1
  have hbx0 : 0 < (a₁ ^ m).x := Solution₁.x_pow_pos (by linarith) m
  have hby : 0 < (a₁ ^ m).y := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact Solution₁.y_pow_succ_pos (by linarith) h2 k
  have hbx : 1 < (a₁ ^ m).x := by
    by_contra hle
    have hx1 : (a₁ ^ m).x = 1 := by omega
    have hprop := (a₁ ^ m).prop
    rw [hx1] at hprop
    have hpos := mul_pos hd (pow_pos hby 2)
    linarith
  refine stormer_prime (a₁ ^ m) hbx p hp ?_
  intro q hq hqd
  apply hprimes q hq
  rwa [mul_comm, pow_mul]

/-- Stormer's lemma: a positive solution of the Pell equation in which every prime factor of `y`
divides `d` is the fundamental solution. -/
theorem stormer {d : ℤ} (a₁ a : Solution₁ d) (hf : IsFundamental a₁) (hax : 0 < a.x)
    (hay : 0 < a.y) (hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ a.y → (q : ℤ) ∣ d) : a = a₁ := by
  obtain ⟨n, rfl⟩ := hf.eq_pow_of_nonneg hax hay.le
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hay
  by_cases hn : 2 ≤ n
  · exact (stormer_pow a₁ hf.1 hf.2.1 n hn hprimes).elim
  · have h1 : n = 1 := by omega
    rw [h1, pow_one]

def eps (v : ℕ) : ℕ := 2 - v % 2

def hlf (v : ℕ) : ℕ := (v - eps v) / 2

theorem eps_hlf (v : ℕ) (hv : 1 ≤ v) : eps v + hlf v * 2 = v := by
  unfold hlf eps
  omega

theorem eps_ne (v : ℕ) : eps v ≠ 0 := by
  unfold eps
  omega

theorem eps_le (v : ℕ) : eps v ≤ 2 := by
  unfold eps
  omega

/-- Every positive `M` is `D * y ^ 2` where the primes of `y` divide `D` and `D` divides the
square of the radical of `M`. -/
theorem decomp (M : ℕ) (hM : 0 < M) :
    ∃ D y : ℕ, M = D * y ^ 2 ∧ (∀ q : ℕ, q.Prime → q ∣ y → q ∣ D) ∧
      D ∣ (∏ p ∈ M.primeFactors, p) ^ 2 := by
  refine ⟨∏ p ∈ M.primeFactors, p ^ eps (M.factorization p),
    ∏ p ∈ M.primeFactors, p ^ hlf (M.factorization p), ?_, ?_, ?_⟩
  · have hprod : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
      have h := Nat.prod_factorization_pow_eq_self hM.ne'
      rwa [Finsupp.prod, Nat.support_factorization] at h
    refine hprod.symm.trans ?_
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hv : 1 ≤ M.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hM.ne'
        (Nat.dvd_of_mem_primeFactors hp)
    rw [← pow_mul, ← pow_add, eps_hlf _ hv]
  · intro q hq hqy
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hqy
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hqp)
    rw [hqp']
    exact (dvd_pow_self p (eps_ne _)).trans (Finset.dvd_prod_of_mem _ hp)
  · rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p (eps_le _))

/-- For each `D` at most one `n` has `(2 n + 1) ^ 2 = D y ^ 2 + 1` with the primes of `y`
dividing `D`. -/
theorem fiber (D : ℕ) : {n : ℕ | ∃ y : ℕ, 0 < y ∧ (2 * n + 1) ^ 2 = D * y ^ 2 + 1 ∧
    ∀ q : ℕ, q.Prime → q ∣ y → q ∣ D}.Subsingleton := by
  rintro n ⟨y, hy, he, hq⟩ n' ⟨y', hy', he', hq'⟩
  have key : ∀ m z : ℕ, 0 < z → (2 * m + 1) ^ 2 = D * z ^ 2 + 1 → 0 < D → 1 ≤ m := by
    intro m z hz h hD
    by_contra hm
    have h0 : m = 0 := by omega
    rw [h0] at h
    have h3 : 0 < D * z ^ 2 := by positivity
    have h4 : (2 * 0 + 1) ^ 2 = 1 := by norm_num
    omega
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have h1 : (2 * n + 1) ^ 2 = 1 := by simpa using he
    have h2 : (2 * n' + 1) ^ 2 = 1 := by simpa using he'
    have h3 : n = 0 := by
      by_contra h
      have : 1 ≤ n := by omega
      nlinarith
    have h4 : n' = 0 := by
      by_contra h
      have : 1 ≤ n' := by omega
      nlinarith
    rw [h3, h4]
  · have hn1 := key n y hy he hD
    have hn1' := key n' y' hy' he' hD
    have s1 : ((2 * n + 1 : ℕ) : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
      have h : ((2 * n + 1 : ℕ) : ℤ) ^ 2 = (D : ℤ) * (y : ℤ) ^ 2 + 1 := by exact_mod_cast he
      linarith
    have s2 : ((2 * n' + 1 : ℕ) : ℤ) ^ 2 - (D : ℤ) * (y' : ℤ) ^ 2 = 1 := by
      have h : ((2 * n' + 1 : ℕ) : ℤ) ^ 2 = (D : ℤ) * (y' : ℤ) ^ 2 + 1 := by exact_mod_cast he'
      linarith
    have hax : 1 < (Solution₁.mk _ _ s1).x := by
      rw [Solution₁.x_mk]
      exact_mod_cast (by omega : 1 < 2 * n + 1)
    obtain ⟨a₁, hf⟩ := IsFundamental.exists_of_not_isSquare
      (by exact_mod_cast hD : (0 : ℤ) < (D : ℤ)) (Solution₁.d_nonsquare_of_one_lt_x hax)
    have e1 : Solution₁.mk _ _ s1 = a₁ := stormer a₁ _ hf
      (by rw [Solution₁.x_mk]; positivity) (by rw [Solution₁.y_mk]; exact_mod_cast hy)
      (fun q hqp h => by
        rw [Solution₁.y_mk] at h
        exact_mod_cast hq q hqp (by exact_mod_cast h))
    have e2 : Solution₁.mk _ _ s2 = a₁ := stormer a₁ _ hf
      (by rw [Solution₁.x_mk]; positivity) (by rw [Solution₁.y_mk]; exact_mod_cast hy')
      (fun q hqp h => by
        rw [Solution₁.y_mk] at h
        exact_mod_cast hq' q hqp (by exact_mod_cast h))
    have h := congrArg Solution₁.x (e1.trans e2.symm)
    rw [Solution₁.x_mk, Solution₁.x_mk] at h
    have h' : 2 * n + 1 = 2 * n' + 1 := by exact_mod_cast h
    omega

end StormerProof

theorem OMA.solution : type_of% @OMA.S_oeis_a085153.main := by
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Nat.divisors 44100))
    (fun D _ => (StormerProof.fiber D).finite)) ?_
  rintro n ⟨hn, h1, h2⟩
  simp only [Set.mem_iUnion, Finset.mem_coe, Nat.mem_divisors, exists_prop]
  obtain ⟨D, y, hM, hprim, hD⟩ := StormerProof.decomp (4 * n * (n + 1)) (by positivity)
  refine ⟨D, ⟨?_, by norm_num⟩, y, ?_, ?_, hprim⟩
  · have hsub : (4 * n * (n + 1)).primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hle : p ≤ 7 := by
        rcases (Nat.Prime.dvd_mul hpp).1 hpd with h | h
        · rcases (Nat.Prime.dvd_mul hpp).1 h with h' | h'
          · have := Nat.le_of_dvd (by norm_num) h'
            omega
          · exact h1 p hpp h'
        · exact h2 p hpp h
      have h2le := hpp.two_le
      have h4 : p ≠ 4 := by
        rintro rfl
        norm_num at hpp
      have h6 : p ≠ 6 := by
        rintro rfl
        norm_num at hpp
      have hcase : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
      rcases hcase with rfl | rfl | rfl | rfl <;> decide
    have hprod : ∏ p ∈ (4 * n * (n + 1)).primeFactors, p ∣ 210 := by
      have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub
      have h210 : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p = 210 := by decide
      rwa [h210] at h
    have h44 : (210 : ℕ) ^ 2 = 44100 := by norm_num
    rw [← h44]
    exact hD.trans (pow_dvd_pow_of_dvd hprod 2)
  · rcases Nat.eq_zero_or_pos y with rfl | h
    · have : 0 < 4 * n * (n + 1) := by positivity
      rw [hM] at this
      simp at this
    · exact h
  · rw [← hM]
    ring
