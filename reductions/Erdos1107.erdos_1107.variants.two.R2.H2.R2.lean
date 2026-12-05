import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
A squarefree-kernel reduction for the exceptional residue class in the
three-powerful-numbers theorem of D. R. Heath-Brown (1988).

Representations by three powerful numbers are closed under multiplication by
a square. For a large squarefree kernel it suffices to represent the kernel.
For each of the finitely many smaller kernels it suffices to handle large
prime-power multipliers, since every large integer has a large prime-power
divisor. Large prime bases need only exponent one, and each fixed prime base
needs one witness exponent. A fixed shift by 27 handles every kernel passing
the two-square test.

The parent reduction and its squarefull multiplication lemmas are by @mucoucah.
-/

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2

open Filter
open OMA.R_Erdos1107_erdos_1107_variants_two_R2 (full_sq full_mul full_cube_mul_sq)

/-- Large squarefree kernels left over after the two-square test on the shift. -/
def H1 : Prop :=
  ∀ᶠ s : ℕ in atTop, Squarefree s → s % 8 = 7 →
    (∃ p ∈ (s - 27).primeFactors, p % 4 = 3 ∧ ¬ Even (padicValNat p (s - 27))) →
    ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = s

/-- For each fixed kernel, test the square of each sufficiently large odd prime. -/
def H2 : Prop :=
  ∀ s : ℕ, Squarefree s → s % 8 = 7 → ∀ᶠ p : ℕ in atTop,
    p % 2 = 1 → p.Prime →
    ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = p ^ 2 * s

/-- For an individual odd prime and kernel, one exponent suffices. -/
def H3 : Prop :=
  ∀ s p : ℕ, Squarefree s → s % 8 = 7 → p % 2 = 1 → p.Prime →
    ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧
      a + b + c = (p ^ k) ^ 2 * s

section Proof

/-- If all the prime powers in the factorization of t are at most B, then t
divides B factorial. This gives a uniform bound for the complementary case. -/
theorem exists_large_prime_power_dvd (B t : ℕ) (ht : B.factorial < t) :
    ∃ d : ℕ, B < d ∧ IsPrimePow d ∧ d ∣ t := by
  by_contra h
  have hdiv : t ∣ B.factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd B.factorial t).mpr
    intro p k hp hpk
    rcases k with _ | k
    · simp
    · apply Nat.dvd_factorial (pow_pos hp.pos _)
      by_contra hbig
      exact h ⟨p ^ k.succ, lt_of_not_ge hbig, hp.prime.isPrimePow.pow (Nat.succ_ne_zero k), hpk⟩
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.factorial_pos _) hdiv)) ht

/-- A representation of three powerful summands scales by any square. -/
theorem square_scale (k n : ℕ)
    (h : ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = n) :
    ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = k ^ 2 * n := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := h
  exact ⟨k ^ 2 * a, k ^ 2 * b, k ^ 2 * c,
    full_mul (full_sq k) ha, full_mul (full_sq k) hb, full_mul (full_sq k) hc,
    by simp [Nat.mul_add]⟩

/-- A cube and two squares are three powerful numbers. -/
theorem cube_add_two_squares (t x y : ℕ) :
    ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = t ^ 3 + x ^ 2 + y ^ 2 := by
  exact ⟨_, _, _, by simpa using full_cube_mul_sq t 1, full_sq x, full_sq y, rfl⟩

/-- The two-square factorization criterion proves the shifted cases outright. -/
theorem of_shifted_valuations (s : ℕ) (hs : 27 ≤ s)
    (h : ∀ p ∈ (s - 27).primeFactors, p % 4 = 3 → Even (padicValNat p (s - 27))) :
    ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = s := by
  obtain ⟨x, y, he⟩ := Nat.eq_sq_add_sq_iff.mpr h
  have hs' : 3 ^ 3 + x ^ 2 + y ^ 2 = s := by omega
  exact hs' ▸ cube_add_two_squares 3 x y

/-- The exceptional class contains arbitrarily large proved cases of the form
27 + 4p, with p prime and p congruent to 1 modulo 4. -/
theorem arbitrarily_large_prime_examples (B : ℕ) :
    ∃ p n : ℕ, B < n ∧ p.Prime ∧ p % 4 = 1 ∧ n = 27 + 4 * p ∧ n % 8 = 7 ∧
      ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = n := by
  obtain ⟨p, hp, hB, hm⟩ := Nat.exists_prime_gt_modEq_one (k := 4) B (by decide)
  have hp4 : p % 4 = 1 := hm
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨p, 27 + 4 * p, by omega, hp, hp4, rfl, by omega, ?_⟩
  have he : 3 ^ 3 + (2 * x) ^ 2 + (2 * y) ^ 2 = 27 + 4 * p := by rw [← hxy]; ring
  exact he ▸ cube_add_two_squares 3 (2 * x) (2 * y)

/-- This descent applies to any property closed under multiplication by squares. -/
theorem eventually_of_square_scaling (P : ℕ → Prop)
    (scale : ∀ k n, P n → P (k ^ 2 * n))
    (kernels : ∀ᶠ s : ℕ in atTop, Squarefree s → s % 8 = 7 → P s)
    (powers : ∀ s : ℕ, Squarefree s → s % 8 = 7 → ∀ᶠ d : ℕ in atTop,
      d % 2 = 1 → IsPrimePow d → P (d ^ 2 * s)) :
    ∀ᶠ n : ℕ in atTop, n % 8 = 7 → P n := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp kernels
  have fixed (s : ℕ) (hs : Squarefree s) (hr : s % 8 = 7) :
      ∀ᶠ t : ℕ in atTop, t % 2 = 1 → P (t ^ 2 * s) := by
    obtain ⟨D, hD⟩ := eventually_atTop.mp (powers s hs hr)
    filter_upwards [eventually_gt_atTop D.factorial] with t ht htodd
    obtain ⟨d, hd, hpp, u, hu⟩ := exists_large_prime_power_dvd D t ht
    have hdodd : d % 2 = 1 := by
      by_contra h
      have h0 : d % 2 = 0 := by omega
      have ht0 : t % 2 = 0 := by rw [hu, Nat.mul_mod, h0]; simp
      omega
    have hm := scale u _ (hD d hd.le hdodd hpp)
    have he : u ^ 2 * (d ^ 2 * s) = t ^ 2 * s := by rw [hu]; ring
    exact he ▸ hm
  have small : ∀ᶠ t : ℕ in atTop, ∀ s ∈ Finset.range S,
      Squarefree s → s % 8 = 7 → t % 2 = 1 → P (t ^ 2 * s) := by
    apply (eventually_all_finset _).mpr
    intro s _
    by_cases h : Squarefree s ∧ s % 8 = 7
    · filter_upwards [fixed s h.1 h.2] with t ht _ _
      exact ht
    · exact Filter.Eventually.of_forall fun _ hs hr => (h ⟨hs, hr⟩).elim
  obtain ⟨T, hT⟩ := eventually_atTop.mp small
  filter_upwards [eventually_gt_atTop (T ^ 2 * S)] with n hn hn8
  obtain ⟨s, t, he, hs⟩ := Nat.sq_mul_squarefree n
  have htodd : t % 2 = 1 := by
    by_contra h
    have ht0 : t % 2 = 0 := by omega
    have hn0 : n % 2 = 0 := by rw [← he, Nat.mul_mod, Nat.pow_mod, ht0]; simp
    omega
  have ht8 : t ^ 2 % 8 = 1 := by
    have ht : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    rcases ht with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hr : s % 8 = 7 := by
    have hmod : n % 8 = s % 8 := by rw [← he, Nat.mul_mod, ht8, one_mul, Nat.mod_mod]
    omega
  rw [← he]
  by_cases h : S ≤ s
  · exact scale t _ (hS s h hs hr)
  · have ht : T ≤ t := by
      by_contra h'
      have hle : t ^ 2 * s ≤ T ^ 2 * S :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : t ≤ T) 2) (by omega)
      omega
    exact hT t ht s (Finset.mem_range.mpr (by omega)) hs hr htodd

/-- The eventual prime-power condition splits into large primes with exponent
one and a single witness exponent for each individual prime. -/
theorem prime_powers_of_prime_witnesses (P : ℕ → Prop) (s : ℕ)
    (scale : ∀ k n, P n → P (k ^ 2 * n))
    (large : ∀ᶠ p : ℕ in atTop, p % 2 = 1 → p.Prime → P (p ^ 2 * s))
    (single : ∀ p : ℕ, p % 2 = 1 → p.Prime → ∃ e : ℕ, P ((p ^ e) ^ 2 * s)) :
    ∀ᶠ d : ℕ in atTop, d % 2 = 1 → IsPrimePow d → P (d ^ 2 * s) := by
  classical
  obtain ⟨L, hL⟩ := eventually_atTop.mp large
  let e (p : ℕ) := if h : p % 2 = 1 ∧ p.Prime then (single p h.1 h.2).choose else 0
  have he (p : ℕ) (ho : p % 2 = 1) (hp : p.Prime) : P ((p ^ e p) ^ 2 * s) := by
    have h : p % 2 = 1 ∧ p.Prime := ⟨ho, hp⟩
    simpa [e, h] using (single p ho hp).choose_spec
  let b := (Finset.range L).sup (fun p => p ^ e p)
  filter_upwards [eventually_gt_atTop b] with d hd hdodd hpow
  obtain ⟨p, k, hp', hk, hdpk⟩ := hpow
  have hp : p.Prime := Nat.prime_iff.mpr hp'
  have hpd : p ∣ d := hdpk ▸ dvd_pow_self p (Nat.ne_of_gt hk)
  have hodd : p % 2 = 1 := by
    by_contra h
    have h0 : p % 2 = 0 := by omega
    obtain ⟨q, hq⟩ := hpd
    have : d % 2 = 0 := by rw [hq, Nat.mul_mod, h0]; simp
    omega
  have lift {a : ℕ} (ha : a ∣ d) (hr : P (a ^ 2 * s)) : P (d ^ 2 * s) := by
    obtain ⟨u, hu⟩ := ha
    have hmul : u ^ 2 * (a ^ 2 * s) = d ^ 2 * s := by rw [hu]; ring
    exact hmul ▸ scale u _ hr
  by_cases h : L ≤ p
  · exact lift hpd (hL p h hodd hp)
  · have hpb : p ^ e p ≤ b := Finset.le_sup (f := fun q : ℕ => q ^ e q)
        (Finset.mem_range.mpr (by omega : p < L))
    have hek : e p ≤ k := by
      by_contra h'
      have hle := Nat.pow_le_pow_right hp.pos (show k ≤ e p by omega)
      omega
    exact lift (hdpk ▸ pow_dvd_pow p hek) (he p hodd hp)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1107_erdos_1107_variants_two_R2.H2 := by
  intro h1 h2 h3
  apply eventually_of_square_scaling
    (fun n => ∃ a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧ a + b + c = n) square_scale
  · filter_upwards [h1, eventually_ge_atTop 27] with s h hs27 hs hr
    by_cases bad : ∃ p ∈ (s - 27).primeFactors, p % 4 = 3 ∧ ¬ Even (padicValNat p (s - 27))
    · exact h hs hr bad
    · exact of_shifted_valuations s hs27 (fun p hp hr' =>
        by_contra fun he => bad ⟨p, hp, hr', he⟩)
  · intro s hs hr
    apply prime_powers_of_prime_witnesses _ s square_scale (h2 s hs hr)
    intro p hodd hp
    exact h3 s p hs hr hodd hp

end Proof

end OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2
