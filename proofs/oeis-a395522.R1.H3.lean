import OMAReductions.R_oeis_a395522_R1
import Mathlib

/-! Rows four and five give the same half-shift test.

A residue modulo 24 * 5^a is read as (residue modulo 24, residue modulo 5^a). Fibonacci acts on the first
coordinate by a finite table, and on the second by a bijection K c depending only on the class c of the input
modulo 4. The two facts K 3 = -K 1 and K c (-z) = -(K c z) for c = 1, 2 turn both rows into the same symmetry:
h does not depend on the residue in {1, 5, 13, 17} and is even in the second coordinate. -/

namespace FibRows

open OMA.S_oeis_a395522

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F0 : F 0 = 0 := by simp [F]
lemma F1 : F 1 = 1 := by simp [F]

lemma rec2 (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  unfold F
  exact_mod_cast Nat.fib_add_two (n := n)

lemma add_formula (m n : ℕ) : F (m + n) = F m * (F (n + 1) - F n) + F (m + 1) * F n := by
  have key : ∀ n, F (m + n) = F m * (F (n + 1) - F n) + F (m + 1) * F n ∧
      F (m + (n + 1)) = F m * (F (n + 2) - F (n + 1)) + F (m + 1) * F (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h2 : F 2 = 1 := by rw [rec2 0, F0, F1]; ring
      constructor
      · simp [F0, F1]
      · simp [F1, h2]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : m + (n + 1 + 1) = (m + n) + 2 := by omega
      have e' : m + n + 1 = m + (n + 1) := by omega
      rw [e, rec2 (m + n), e', ih.1, ih.2, show n + 1 + 2 = (n + 1) + 2 from rfl, rec2 (n + 1),
        show n + 1 + 1 = n + 2 from rfl, rec2 n]
      ring
  exact (key n).1

lemma add_succ (m n : ℕ) : F (m + n + 1) = F m * F n + F (m + 1) * F (n + 1) := by
  have h := add_formula m (n + 1)
  rw [show m + (n + 1) = m + n + 1 by omega, show n + 1 + 1 = n + 2 from rfl, rec2 n] at h
  rw [h]
  ring

lemma cassini (n : ℕ) : F (n + 1) ^ 2 - F (n + 1) * F n - F n ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp [F0, F1]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, rec2 n, pow_succ]
    linear_combination (-1 : ℤ) * ih

lemma five_mul (n : ℕ) : F (5 * n) =
    F n * (5 * (5 * F n ^ 4 + 5 * (F (n + 1) ^ 2 - F (n + 1) * F n - F n ^ 2) * F n ^ 2
      + (F (n + 1) ^ 2 - F (n + 1) * F n - F n ^ 2) ^ 2)) := by
  have h2 := add_formula n n
  have h2' := add_succ n n
  have h3 := add_formula (n + n) n
  have h3' := add_succ (n + n) n
  have h5 := add_formula (n + n + n) (n + n)
  rw [show 5 * n = n + n + n + (n + n) by omega, h5, h3, h3', h2', h2]
  ring

lemma dvd5 (n : ℕ) : (5 : ℤ) ∣ F n ↔ 5 ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [F, Nat.fib_add_two]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h := add_formula m 5
      have v5 : F 5 = 5 := by norm_num [F, Nat.fib_add_two]
      have v6 : F (5 + 1) = 8 := by norm_num [F, Nat.fib_add_two]
      rw [v5, v6] at h
      have h1 : (5 : ℤ) ∣ F (m + 5) ↔ (5 : ℤ) ∣ F m := by
        rw [h]
        omega
      rw [h1, ih m (by omega)]
      omega

lemma val5 (a n : ℕ) : (5 : ℤ) ^ a ∣ F n ↔ 5 ^ a ∣ n := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    have key : ∀ m, (5 : ℤ) ^ (a + 1) ∣ F (5 * m) ↔ (5 : ℤ) ^ a ∣ F m := by
      intro m
      have he : (F (m + 1) ^ 2 - F (m + 1) * F m - F m ^ 2) ^ 2 = 1 := by
        rw [cassini, ← pow_mul, mul_comm, pow_mul]
        simp
      rw [five_mul, he]
      set u := 5 * F m ^ 4 + 5 * (F (m + 1) ^ 2 - F (m + 1) * F m - F m ^ 2) * F m ^ 2 + 1 with hu
      have cop : IsCoprime ((5 : ℤ) ^ a) u := by
        apply IsCoprime.pow_left
        refine ⟨-(F m ^ 4 + (F (m + 1) ^ 2 - F (m + 1) * F m - F m ^ 2) * F m ^ 2), 1, ?_⟩
        rw [hu]
        ring
      rw [show F m * (5 * u) = F m * u * 5 by ring, pow_succ,
        Int.mul_dvd_mul_iff_right (by norm_num : (5 : ℤ) ≠ 0)]
      exact ⟨fun h => cop.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h u⟩
    constructor
    · intro h
      have h5 : (5 : ℤ) ∣ F n := dvd_trans (dvd_pow_self 5 (by omega)) h
      obtain ⟨m, rfl⟩ := (dvd5 n).1 h5
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 5 ((ih m).1 ((key m).1 h))
    · intro h
      have h5 : 5 ∣ n := dvd_trans (dvd_pow_self 5 (by omega)) h
      obtain ⟨m, rfl⟩ := h5
      rw [pow_succ'] at h
      exact (key m).2 ((ih m).2 (Nat.dvd_of_mul_dvd_mul_left (by omega) h))

lemma lucas_coprime (k : ℕ) : IsCoprime (5 : ℤ) (2 * F (k + 1) - F k) := by
  have p : Prime (5 : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 5)
  rw [p.coprime_iff_not_dvd]
  intro h
  have sq : (2 * F (k + 1) - F k) ^ 2 = 5 * F k ^ 2 + 4 * (-1) ^ k := by
    linear_combination (4 : ℤ) * cassini k
  have h2 : (5 : ℤ) ∣ (2 * F (k + 1) - F k) ^ 2 := dvd_pow h (by omega)
  rw [sq] at h2
  rcases neg_one_pow_eq_or ℤ k with e | e <;> rw [e] at h2 <;> omega

lemma diff (n b : ℕ) (hb : Even b) :
    F (n + 2 * b) - F n = F b * (2 * F (n + b + 1) - F (n + b)) := by
  have he : F (b + 1) ^ 2 - F (b + 1) * F b - F b ^ 2 = 1 := by
    rw [cassini, hb.neg_one_pow]
  rw [show n + 2 * b = n + b + b by omega, add_formula (n + b) b, add_succ n b, add_formula n b]
  linear_combination (F n) * he

/- Modulo N = 5 ^ a. -/

def G (a n : ℕ) : ZMod (5 ^ a) := (Nat.fib n : ZMod (5 ^ a))

lemma G_F (a n : ℕ) : G a n = ((F n : ℤ) : ZMod (5 ^ a)) := by simp [G, F]

lemma G_rec (a n : ℕ) : G a (n + 2) = G a n + G a (n + 1) := by
  rw [G_F, G_F, G_F, rec2]
  push_cast
  ring

lemma odd_N (a : ℕ) : 5 ^ a % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

lemma G_N (a : ℕ) : G a (5 ^ a) = 0 := by
  have h : (5 : ℤ) ^ a ∣ F (5 ^ a) := (val5 a _).2 dvd_rfl
  rw [G_F, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast h

lemma G_sq (a : ℕ) : G a (5 ^ a + 1) ^ 2 = -1 := by
  have h := congrArg (fun t : ℤ => (t : ZMod (5 ^ a))) (cassini (5 ^ a))
  have o : Odd (5 ^ a) := Nat.odd_iff.2 (odd_N a)
  rw [o.neg_one_pow] at h
  push_cast at h
  have e : ∀ n, ((F n : ℤ) : ZMod (5 ^ a)) = G a n := fun n => (G_F a n).symm
  simp only [e] at h
  rw [G_N] at h
  linear_combination h

lemma G_shift (a x : ℕ) : G a (x + 5 ^ a) = G a (5 ^ a + 1) * G a x := by
  have key : ∀ x, G a (x + 5 ^ a) = G a (5 ^ a + 1) * G a x ∧
      G a (x + 1 + 5 ^ a) = G a (5 ^ a + 1) * G a (x + 1) := by
    intro x
    induction x with
    | zero =>
      have g0 : G a 0 = 0 := by simp [G]
      have g1 : G a 1 = 1 := by simp [G]
      constructor
      · rw [Nat.zero_add, G_N, g0, mul_zero]
      · rw [Nat.zero_add, Nat.add_comm 1, g1, mul_one]
    | succ x ih =>
      refine ⟨ih.2, ?_⟩
      rw [show x + 1 + 1 + 5 ^ a = (x + 5 ^ a) + 2 by omega, G_rec,
        show x + 5 ^ a + 1 = x + 1 + 5 ^ a by omega, ih.1, ih.2,
        show x + 1 + 1 = x + 2 from rfl, G_rec]
      ring
  exact (key x).1

lemma G_half (a x : ℕ) : G a (x + 2 * 5 ^ a) = -G a x := by
  rw [show x + 2 * 5 ^ a = x + 5 ^ a + 5 ^ a by omega, G_shift, G_shift, ← mul_assoc, ← pow_two, G_sq,
    neg_one_mul]

lemma G_per (a x : ℕ) : G a (x + 4 * 5 ^ a) = G a x := by
  rw [show x + 4 * 5 ^ a = x + 2 * 5 ^ a + 2 * 5 ^ a by omega, G_half, G_half, neg_neg]

lemma G_mod (a n : ℕ) : G a n = G a (n % (4 * 5 ^ a)) := by
  have many : ∀ t x, G a (x + 4 * 5 ^ a * t) = G a x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro x
      rw [Nat.mul_succ, ← Nat.add_assoc, G_per, ih]
  conv_lhs => rw [← Nat.mod_add_div n (4 * 5 ^ a)]
  rw [many]

lemma G_reflect (a n : ℕ) (hn : n ≤ 4 * 5 ^ a) : G a (4 * 5 ^ a - n) = (-1) ^ (n + 1) * G a n := by
  have g0 : G a 0 = 0 := by simp [G]
  have g1 : G a 1 = 1 := by simp [G]
  have top : G a (4 * 5 ^ a) = 0 := by
    have h := G_per a 0
    rwa [Nat.zero_add, g0] at h
  have pos : 0 < 5 ^ a := by positivity
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n, hn, ih with
    | 0, _, _ => simp [top, g0]
    | 1, _, _ =>
      have h := G_rec a (4 * 5 ^ a - 1)
      rw [show 4 * 5 ^ a - 1 + 2 = 1 + 4 * 5 ^ a by omega,
        show 4 * 5 ^ a - 1 + 1 = 4 * 5 ^ a by omega, G_per, top, add_zero, g1] at h
      rw [← h, g1]
      ring
    | k + 2, hk, ih =>
      have h := G_rec a (4 * 5 ^ a - (k + 2))
      rw [show 4 * 5 ^ a - (k + 2) + 2 = 4 * 5 ^ a - k by omega,
        show 4 * 5 ^ a - (k + 2) + 1 = 4 * 5 ^ a - (k + 1) by omega,
        ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega)] at h
      have h' : G a (4 * 5 ^ a - (k + 2)) =
          (-1) ^ (k + 1) * G a k - (-1) ^ (k + 1 + 1) * G a (k + 1) := by
        rw [h]
        ring
      rw [h', G_rec]
      ring

lemma cop4 (a : ℕ) : Nat.Coprime 4 (5 ^ a) := Nat.Coprime.pow_right a (by norm_num)
lemma cop24 (a : ℕ) : Nat.Coprime 24 (5 ^ a) := Nat.Coprime.pow_right a (by norm_num)

lemma realize (a m r : ℕ) (hm : Nat.Coprime m (5 ^ a)) (hr : r < m) (z : ZMod (5 ^ a)) :
    ∃ n, n % m = r ∧ (n : ZMod (5 ^ a)) = z := by
  have : NeZero (5 ^ a) := ⟨by positivity⟩
  obtain ⟨n, h1, h2⟩ := Nat.chineseRemainder hm r z.val
  refine ⟨n, ?_, ?_⟩
  · have e : n % m = r % m := h1
    rwa [Nat.mod_eq_of_lt hr] at e
  · have e := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
    rwa [ZMod.natCast_zmod_val] at e

lemma G_congr (a n m : ℕ) (h4 : n % 4 = m % 4) (hN : (n : ZMod (5 ^ a)) = (m : ZMod (5 ^ a))) :
    G a n = G a m := by
  have h : n ≡ m [MOD 4 * 5 ^ a] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (cop4 a)).1 ⟨h4, (ZMod.natCast_eq_natCast_iff _ _ _).1 hN⟩
  rw [G_mod a n, G_mod a m, h]

open scoped Classical in
noncomputable def K (a c : ℕ) (z : ZMod (5 ^ a)) : ZMod (5 ^ a) :=
  if h : ∃ n, n % 4 = c ∧ (n : ZMod (5 ^ a)) = z then G a h.choose else 0

lemma K_spec (a c n : ℕ) (z : ZMod (5 ^ a)) (h4 : n % 4 = c) (hz : (n : ZMod (5 ^ a)) = z) :
    K a c z = G a n := by
  have h : ∃ n, n % 4 = c ∧ (n : ZMod (5 ^ a)) = z := ⟨n, h4, hz⟩
  rw [K, dif_pos h]
  exact G_congr a _ _ (h.choose_spec.1.trans h4.symm) (h.choose_spec.2.trans hz.symm)

lemma K_inj_le (a n m : ℕ) (hle : n ≤ m) (h4 : n % 4 = m % 4) (hG : G a n = G a m) :
    (n : ZMod (5 ^ a)) = (m : ZMod (5 ^ a)) := by
  obtain ⟨d, hd⟩ : ∃ d, m = n + 2 * (2 * d) := ⟨(m - n) / 4, by omega⟩
  have e := diff n (2 * d) (even_two_mul d)
  rw [← hd] at e
  have z : ((F (2 * d) * (2 * F (n + 2 * d + 1) - F (n + 2 * d)) : ℤ) : ZMod (5 ^ a)) = 0 := by
    rw [← e]
    push_cast
    rw [← G_F, ← G_F, hG, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  have z' : (5 : ℤ) ^ a ∣ F (2 * d) * (2 * F (n + 2 * d + 1) - F (n + 2 * d)) := by exact_mod_cast z
  have h1 : (5 : ℤ) ^ a ∣ F (2 * d) :=
    (lucas_coprime (n + 2 * d)).pow_left.dvd_of_dvd_mul_right z'
  have h2 : 5 ^ a ∣ 2 * d := (val5 a _).1 h1
  have h3 : 5 ^ a ∣ d := (Nat.Coprime.pow_left a (by norm_num : Nat.Coprime 5 2)).dvd_of_dvd_mul_left h2
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hle, show m - n = 4 * d by omega]
  exact dvd_mul_of_dvd_right h3 4

lemma K_surj (a c : ℕ) (hc : c < 4) (w : ZMod (5 ^ a)) : ∃ z, K a c z = w := by
  have : NeZero (5 ^ a) := ⟨by positivity⟩
  have inj : Function.Injective (K a c) := by
    intro z z' h
    obtain ⟨n, hn4, hn⟩ := realize a 4 c (cop4 a) hc z
    obtain ⟨m, hm4, hm⟩ := realize a 4 c (cop4 a) hc z'
    rw [K_spec a c n z hn4 hn, K_spec a c m z' hm4 hm] at h
    rw [← hn, ← hm]
    rcases le_total n m with le | le
    · exact K_inj_le a n m le (hn4.trans hm4.symm) h
    · exact (K_inj_le a m n le (hm4.trans hn4.symm) h.symm).symm
  exact Finite.surjective_of_injective inj w

lemma cast_N (a : ℕ) : ((5 ^ a : ℕ) : ZMod (5 ^ a)) = 0 := ZMod.natCast_self _

lemma K3 (a : ℕ) (z : ZMod (5 ^ a)) : K a 3 z = -K a 1 z := by
  obtain ⟨n, hn4, hn⟩ := realize a 4 1 (cop4 a) (by omega) z
  have o := odd_N a
  have m4 : (n + 2 * 5 ^ a) % 4 = 3 := by omega
  have mz : ((n + 2 * 5 ^ a : ℕ) : ZMod (5 ^ a)) = z := by
    rw [Nat.cast_add, Nat.cast_mul, cast_N, mul_zero, add_zero, hn]
  rw [K_spec a 3 _ z m4 mz, K_spec a 1 n z hn4 hn, G_half]

lemma K_neg_aux (a c : ℕ) (hc : c < 4) (z : ZMod (5 ^ a)) :
    ∃ n, n % 4 = c ∧ (n : ZMod (5 ^ a)) = z ∧
      K a ((4 - c) % 4) (-z) = (-1) ^ (n + 1) * K a c z := by
  obtain ⟨n, hn4, hn⟩ := realize a 4 c (cop4 a) hc z
  have pos : 0 < 5 ^ a := by positivity
  set k := n % (4 * 5 ^ a) with hk
  have k4 : k % 4 = c := by rw [hk, Nat.mod_mul_right_mod, hn4]
  have kz : (k : ZMod (5 ^ a)) = z := by
    rw [← hn, ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd n (dvd_mul_left (5 ^ a) 4)
  have kle : k ≤ 4 * 5 ^ a := (Nat.mod_lt n (by omega)).le
  have m4 : (4 * 5 ^ a - k) % 4 = (4 - c) % 4 := by omega
  have mz : ((4 * 5 ^ a - k : ℕ) : ZMod (5 ^ a)) = -z := by
    rw [Nat.cast_sub kle, Nat.cast_mul, cast_N, mul_zero, zero_sub, kz]
  refine ⟨k, k4, kz, ?_⟩
  rw [K_spec a _ _ _ m4 mz, K_spec a c k z k4 kz, G_reflect a k kle]

lemma K1neg (a : ℕ) (z : ZMod (5 ^ a)) : K a 1 (-z) = -K a 1 z := by
  obtain ⟨n, hn4, _, h⟩ := K_neg_aux a 1 (by omega) z
  have e : Even (n + 1) := Nat.even_iff.2 (by omega)
  rw [e.neg_one_pow, one_mul, show (4 - 1) % 4 = 3 from rfl, K3] at h
  rw [← h, neg_neg]

lemma K2neg (a : ℕ) (z : ZMod (5 ^ a)) : K a 2 (-z) = -K a 2 z := by
  obtain ⟨n, hn4, _, h⟩ := K_neg_aux a 2 (by omega) z
  have o : Odd (n + 1) := Nat.odd_iff.2 (by omega)
  rwa [o.neg_one_pow, neg_one_mul, show (4 - 2) % 4 = 2 from rfl] at h

/- Modulo 24, and the joint step. -/

lemma fib24_per (x : ℕ) : Nat.fib (x + 24) % 24 = Nat.fib x % 24 := by
  have h := add_formula x 24
  have v24 : F 24 = 46368 := by norm_num [F, Nat.fib_add_two]
  have v25 : F (24 + 1) = 75025 := by norm_num [F, Nat.fib_add_two]
  rw [v24, v25] at h
  simp only [F] at h
  omega

lemma fib24 (x : ℕ) : Nat.fib x % 24 = Nat.fib (x % 24) % 24 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 24
    · rw [Nat.mod_eq_of_lt hx]
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 24 := ⟨x - 24, by omega⟩
      rw [fib24_per, ih y (by omega), Nat.add_mod_right]

noncomputable def step (a : ℕ) (p : ℕ × ZMod (5 ^ a)) : ℕ × ZMod (5 ^ a) :=
  (Nat.fib p.1 % 24, K a (p.1 % 4) p.2)

def st (a v : ℕ) : ℕ × ZMod (5 ^ a) := (v % 24, (v : ZMod (5 ^ a)))

lemma st_fib (a v : ℕ) : st a (Nat.fib v) = step a (st a v) := by
  unfold st step
  refine Prod.ext (fib24 v) ?_
  exact (K_spec a (v % 24 % 4) v _ (by omega) rfl).symm

lemma st_iter (a n x : ℕ) : st a (iterFib n x) = (step a)^[n] (st a x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact st_fib a _

lemma step_eval (a : ℕ) {r s c : ℕ} (hs : Nat.fib r % 24 = s) (hc : r % 4 = c) (z : ZMod (5 ^ a)) :
    step a (r, z) = (s, K a c z) := by
  simp [step, hs, hc]

lemma s0 (a : ℕ) (z : ZMod (5 ^ a)) : step a (0, z) = (0, K a 0 z) :=
  step_eval a (by decide) (by decide) z
lemma s1 (a : ℕ) (z : ZMod (5 ^ a)) : step a (1, z) = (1, K a 1 z) :=
  step_eval a (by decide) (by decide) z
lemma s2 (a : ℕ) (z : ZMod (5 ^ a)) : step a (2, z) = (1, K a 2 z) :=
  step_eval a (by decide) (by decide) z
lemma s3 (a : ℕ) (z : ZMod (5 ^ a)) : step a (3, z) = (2, K a 3 z) :=
  step_eval a (by decide) (by decide) z
lemma s4 (a : ℕ) (z : ZMod (5 ^ a)) : step a (4, z) = (3, K a 0 z) :=
  step_eval a (by decide) (by decide) z
lemma s5 (a : ℕ) (z : ZMod (5 ^ a)) : step a (5, z) = (5, K a 1 z) :=
  step_eval a (by decide) (by decide) z
lemma s6 (a : ℕ) (z : ZMod (5 ^ a)) : step a (6, z) = (8, K a 2 z) :=
  step_eval a (by decide) (by decide) z
lemma s7 (a : ℕ) (z : ZMod (5 ^ a)) : step a (7, z) = (13, K a 3 z) :=
  step_eval a (by decide) (by decide) z
lemma s8 (a : ℕ) (z : ZMod (5 ^ a)) : step a (8, z) = (21, K a 0 z) :=
  step_eval a (by decide) (by decide) z
lemma s9 (a : ℕ) (z : ZMod (5 ^ a)) : step a (9, z) = (10, K a 1 z) :=
  step_eval a (by decide) (by decide) z
lemma s10 (a : ℕ) (z : ZMod (5 ^ a)) : step a (10, z) = (7, K a 2 z) :=
  step_eval a (by decide) (by decide) z
lemma s11 (a : ℕ) (z : ZMod (5 ^ a)) : step a (11, z) = (17, K a 3 z) :=
  step_eval a (by decide) (by decide) z
lemma s12 (a : ℕ) (z : ZMod (5 ^ a)) : step a (12, z) = (0, K a 0 z) :=
  step_eval a (by decide) (by decide) z
lemma s13 (a : ℕ) (z : ZMod (5 ^ a)) : step a (13, z) = (17, K a 1 z) :=
  step_eval a (by decide) (by decide) z
lemma s14 (a : ℕ) (z : ZMod (5 ^ a)) : step a (14, z) = (17, K a 2 z) :=
  step_eval a (by decide) (by decide) z
lemma s15 (a : ℕ) (z : ZMod (5 ^ a)) : step a (15, z) = (10, K a 3 z) :=
  step_eval a (by decide) (by decide) z
lemma s16 (a : ℕ) (z : ZMod (5 ^ a)) : step a (16, z) = (3, K a 0 z) :=
  step_eval a (by decide) (by decide) z
lemma s17 (a : ℕ) (z : ZMod (5 ^ a)) : step a (17, z) = (13, K a 1 z) :=
  step_eval a (by decide) (by decide) z
lemma s18 (a : ℕ) (z : ZMod (5 ^ a)) : step a (18, z) = (16, K a 2 z) :=
  step_eval a (by decide) (by decide) z
lemma s19 (a : ℕ) (z : ZMod (5 ^ a)) : step a (19, z) = (5, K a 3 z) :=
  step_eval a (by decide) (by decide) z
lemma s20 (a : ℕ) (z : ZMod (5 ^ a)) : step a (20, z) = (21, K a 0 z) :=
  step_eval a (by decide) (by decide) z
lemma s21 (a : ℕ) (z : ZMod (5 ^ a)) : step a (21, z) = (2, K a 1 z) :=
  step_eval a (by decide) (by decide) z
lemma s22 (a : ℕ) (z : ZMod (5 ^ a)) : step a (22, z) = (23, K a 2 z) :=
  step_eval a (by decide) (by decide) z
lemma s23 (a : ℕ) (z : ZMod (5 ^ a)) : step a (23, z) = (1, K a 3 z) :=
  step_eval a (by decide) (by decide) z

end FibRows

open FibRows OMA.S_oeis_a395522 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a395522_R1.H3 := by
  intro a h hper
  have : NeZero (5 ^ a) := ⟨by positivity⟩
  have congr : ∀ v w, st a v = st a w → h v = h w := by
    intro v w e
    have e1 : v % 24 = w % 24 := congrArg Prod.fst e
    have e2 : (v : ZMod (5 ^ a)) = (w : ZMod (5 ^ a)) := congrArg Prod.snd e
    exact hper v w ((Nat.modEq_and_modEq_iff_modEq_mul (cop24 a)).1
      ⟨e1, (ZMod.natCast_eq_natCast_iff _ _ _).1 e2⟩)
  classical
  let H (p : ℕ × ZMod (5 ^ a)) : ℕ := if q : ∃ v, st a v = p then h q.choose else 0
  have Hst : ∀ v, h v = H (st a v) := by
    intro v
    have q : ∃ w, st a w = st a v := ⟨v, rfl⟩
    simp only [H, dif_pos q]
    exact congr _ _ q.choose_spec.symm
  have shift : ∀ x, st a (x + 12 * 5 ^ a) = ((x % 24 + 12) % 24, (x : ZMod (5 ^ a))) := by
    intro x
    have o := odd_N a
    unfold st
    refine Prod.ext (by simp only; omega) ?_
    simp only
    rw [Nat.cast_add, Nat.cast_mul, cast_N, mul_zero, add_zero]
  have level : ∀ n, (∀ x : ℕ, h (iterFib n (x + 12 * 5 ^ a)) = h (iterFib n x)) ↔
      ∀ r < 24, ∀ z : ZMod (5 ^ a),
        H ((step a)^[n] ((r + 12) % 24, z)) = H ((step a)^[n] (r, z)) := by
    intro n
    constructor
    · intro p r hr z
      obtain ⟨x, hx, hz⟩ := realize a 24 r (cop24 a) hr z
      have e := p x
      rw [Hst, Hst (iterFib n x), st_iter, st_iter, shift, hx, hz] at e
      have s : st a x = (r, z) := by unfold st; rw [hx, hz]
      rwa [s] at e
    · intro p x
      rw [Hst, Hst (iterFib n x), st_iter, st_iter, shift]
      exact p (x % 24) (Nat.mod_lt _ (by omega)) _
  rw [level 4, level 5]
  let Q : Prop := (∀ u : ZMod (5 ^ a), H (5, u) = H (1, u)) ∧ (∀ u : ZMod (5 ^ a), H (13, u) = H (1, u)) ∧
    (∀ u : ZMod (5 ^ a), H (17, u) = H (1, u)) ∧ (∀ u : ZMod (5 ^ a), H (1, -u) = H (1, u))
  have back : Q → ∀ n, n = 4 ∨ n = 5 → ∀ r < 24, ∀ z : ZMod (5 ^ a),
      H ((step a)^[n] ((r + 12) % 24, z)) = H ((step a)^[n] (r, z)) := by
    rintro ⟨q5, q13, q17, qn⟩ n hn r hr z
    rcases hn with rfl | rfl <;> interval_cases r <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, K3, K1neg, K2neg, q5, q13, q17, qn]
  have su : ∀ c < 4, ∀ w : ZMod (5 ^ a), ∃ z, K a c z = w := fun c hc w => K_surj a c hc w
  have neg1 : ∀ w : ZMod (5 ^ a), ∃ z, -K a 1 z = w := by
    intro w
    obtain ⟨z, hz⟩ := su 1 (by omega) (-w)
    exact ⟨z, by rw [hz, neg_neg]⟩
  have four : (∀ r < 24, ∀ z : ZMod (5 ^ a),
      H ((step a)^[4] ((r + 12) % 24, z)) = H ((step a)^[4] (r, z))) → Q := by
    intro p
    have e13 : ∀ u : ZMod (5 ^ a), H (13, u) = H (1, u) := by
      intro u
      obtain ⟨c, hc⟩ := su 1 (by omega) u
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 1 (by omega) d
      obtain ⟨z, hz⟩ := su 1 (by omega) e
      have q := p 1 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, hz, he, hd, hc] at q
      exact q
    have e17_5 : ∀ u : ZMod (5 ^ a), H (17, u) = H (5, u) := by
      intro u
      obtain ⟨c, hc⟩ := su 1 (by omega) u
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 1 (by omega) d
      obtain ⟨z, hz⟩ := su 1 (by omega) e
      have q := p 5 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, hz, he, hd, hc] at q
      exact q
    have cross : ∀ u : ZMod (5 ^ a), H (17, -u) = H (1, u) := by
      intro u
      obtain ⟨c, hc⟩ := su 1 (by omega) u
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 2 (by omega) d
      obtain ⟨z, hz⟩ := neg1 e
      have q := p 3 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, K3, hz, he, hd, K1neg, hc] at q
      exact q
    have even1 : ∀ u : ZMod (5 ^ a), H (1, -u) = H (1, u) := by
      intro u
      obtain ⟨c, hc⟩ := su 2 (by omega) u
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 0 (by omega) d
      obtain ⟨z, hz⟩ := su 2 (by omega) e
      have q := p 6 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, K3, hz, he, hd, K2neg, hc] at q
      exact q
    have e17 : ∀ u : ZMod (5 ^ a), H (17, u) = H (1, u) := by
      intro u
      have c := cross (-u)
      rw [neg_neg] at c
      rw [c, even1]
    exact ⟨fun u => (e17_5 u).symm.trans (e17 u), e13, e17, even1⟩
  have five : (∀ r < 24, ∀ z : ZMod (5 ^ a),
      H ((step a)^[5] ((r + 12) % 24, z)) = H ((step a)^[5] (r, z))) → Q := by
    intro p
    have e17 : ∀ u : ZMod (5 ^ a), H (17, u) = H (1, u) := by
      intro u
      obtain ⟨b, hb⟩ := su 1 (by omega) u
      obtain ⟨c, hc⟩ := su 1 (by omega) b
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 1 (by omega) d
      obtain ⟨z, hz⟩ := su 1 (by omega) e
      have q := p 1 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, hz, he, hd, hc, hb] at q
      exact q
    have e13_5 : ∀ u : ZMod (5 ^ a), H (13, u) = H (5, u) := by
      intro u
      obtain ⟨b, hb⟩ := su 1 (by omega) u
      obtain ⟨c, hc⟩ := su 1 (by omega) b
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 1 (by omega) d
      obtain ⟨z, hz⟩ := su 1 (by omega) e
      have q := p 5 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, hz, he, hd, hc, hb] at q
      exact q
    have cross : ∀ u : ZMod (5 ^ a), H (13, -u) = H (1, u) := by
      intro u
      obtain ⟨b, hb⟩ := su 1 (by omega) u
      obtain ⟨c, hc⟩ := su 1 (by omega) b
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 2 (by omega) d
      obtain ⟨z, hz⟩ := neg1 e
      have q := p 3 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, K3, hz, he, hd, K1neg, hc, hb] at q
      exact q
    have even1 : ∀ u : ZMod (5 ^ a), H (1, -u) = H (1, u) := by
      intro u
      obtain ⟨b, hb⟩ := su 1 (by omega) u
      obtain ⟨c, hc⟩ := su 2 (by omega) b
      obtain ⟨d, hd⟩ := su 1 (by omega) c
      obtain ⟨e, he⟩ := su 0 (by omega) d
      obtain ⟨z, hz⟩ := su 2 (by omega) e
      have q := p 6 (by omega) z
      simp only [Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ_apply, Function.iterate_zero_apply,
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, K3, hz, he, hd, K2neg, K1neg, hc, hb] at q
      exact q
    have e13 : ∀ u : ZMod (5 ^ a), H (13, u) = H (1, u) := by
      intro u
      have c := cross (-u)
      rw [neg_neg] at c
      rw [c, even1]
    exact ⟨fun u => (e13_5 u).symm.trans (e13 u), e13, e17, even1⟩
  exact ⟨fun p => back (four p) 5 (Or.inr rfl), fun p => back (five p) 4 (Or.inl rfl)⟩
