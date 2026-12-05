import OMAStatements.S_mo_314392
import Mathlib

/-!
Choose prime powers supplying all but one prime factor at each position.
The remaining quotients form an admissible two-variable affine system.

For the first step take distinct primes p_j > k+1, set D_j=p_j^(a_j-1),
M=∏_{a_j>1} p_j^a_j. For just these j choose s+j ≡ D_j modulo
p_j^a_j by CRT. The terms with a_j=1 have D_j=1 and impose no residue.
Then c_j=(s+j)/D_j and m_j=M/D_j. For a prime dividing M the normalized
forms are already nonzero modulo it. For a prime away from M choose
s+Mu ≡ 1 and 1+Mv ≡ 0. The second step is the positive-quadrant case
of the finite-complexity theorem on linear equations in primes. The
coefficient vectors are m_j*(1,j), so no two are proportional.

Source: https://mathoverflow.net/questions/314392
Analytic input: Green and Tao, Linear equations in primes, Corollary 1.9,
with the inverse theorem of Green, Tao and Ziegler.
-/

namespace OMA.R_mo_314392_R1

/-- Chinese-remainder normalization with primitive constant coefficients. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ j, 0 < a j) →
    ∃ (s M : ℕ) (p c m : Fin (k + 1) → ℕ),
      (∀ j, (p j).Prime ∧ 0 < m j ∧
        p j ^ (a j - 1) * c j = s + j.val ∧
        p j ^ (a j - 1) * m j = M) ∧
      ∀ j, Nat.Coprime (c j) M

/-- Simultaneous primality for admissible forms with distinct slopes. -/
def H2 : Prop :=
  ∀ (k : ℕ) (c m : Fin (k + 1) → ℕ), (∀ j, 0 < m j) →
    (∀ q : ℕ, q.Prime → ∃ u v : ℕ, ∀ j,
      ¬ q ∣ c j + m j * (u + j.val * v)) →
    ∃ u v : ℕ, ∀ j, (c j + m j * (u + j.val * v)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_314392.main := by
  intro normalize primes k a ha
  obtain ⟨s, M, p, c, m, hcoeff, hcop⟩ := normalize k a ha
  have factor (j : Fin (k + 1)) (u v : ℕ) :
      p j ^ (a j - 1) * (c j + m j * (u + j.val * v)) =
        (s + M * u) + j.val * (1 + M * v) := by
    obtain ⟨_, _, hc, hm⟩ := hcoeff j
    rw [mul_add, ← mul_assoc, hc, hm]
    ring
  have hlocal (q : ℕ) (hq : q.Prime) : ∃ u v : ℕ, ∀ j,
      ¬ q ∣ c j + m j * (u + j.val * v) := by
    by_cases h : q ∣ M
    · refine ⟨0, 0, ?_⟩
      intro j hd
      have hd' : q ∣ c j := by simpa using hd
      exact hq.not_dvd_one (by simpa only [(hcop j).gcd_eq_one] using Nat.dvd_gcd hd' h)
    · letI : Fact q.Prime := ⟨hq⟩
      have hM : (M : ZMod q) ≠ 0 := fun hz => h ((ZMod.natCast_eq_zero_iff M q).1 hz)
      let u : ZMod q := (1 - (s : ZMod q)) / M
      let v : ZMod q := (-1 : ZMod q) / M
      have hu : (M : ZMod q) * u = 1 - s := by dsimp [u]; field_simp [hM] <;> ring
      have hv : (M : ZMod q) * v = -1 := by dsimp [v]; field_simp [hM] <;> ring
      refine ⟨u.val, v.val, ?_⟩
      intro j hdiv
      have hz := (ZMod.natCast_eq_zero_iff _ q).2 hdiv
      have hid := congrArg (fun n : ℕ => (n : ZMod q)) (factor j u.val v.val)
      change ((p j ^ (a j - 1) * (c j + m j * (u.val + j.val * v.val)) : ℕ) : ZMod q) =
        (((s + M * u.val) + j.val * (1 + M * v.val) : ℕ) : ZMod q) at hid
      rw [Nat.cast_mul, hz, mul_zero] at hid
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, hu, hv] at hid
      have hfalse : (0 : ZMod q) = 1 := by linear_combination hid
      exact zero_ne_one hfalse
  obtain ⟨u, v, hv⟩ := primes k c m (fun j => (hcoeff j).2.1) hlocal
  refine ⟨s + M * u, 1 + M * v, by omega, ?_⟩
  intro j
  have hp := (hcoeff j).1
  let q := c j + m j * (u + j.val * v)
  have hq : q.Prime := hv j
  have heq : p j ^ (a j - 1) * q = (s + M * u) + j.val * (1 + M * v) := factor j u v
  change ((s + M * u) + j.val * (1 + M * v)).primeFactorsList.length = a j
  rw [← heq, (Nat.perm_primeFactorsList_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero).length_eq,
    List.length_append, hp.primeFactorsList_pow, Nat.primeFactorsList_prime hq]
  simp only [List.length_replicate, List.length_cons, List.length_nil]
  have hj := ha j
  omega

end OMA.R_mo_314392_R1
