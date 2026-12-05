import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
# Removing denominators for sums of three cubes

Richmond's second construction in section 5 of his 1930 paper
On Rational Solutions of x³ + y³ + z³ = R yields a representation of
27n times the cube of D = 9n² - 3n + 1. Every prime divisor of D
is 1 modulo 3. In its residue field, -3n has multiplicative order 3.
The first hypothesis removes such primes while the target remains
divisible by 27. The second removes the factor 27 at admissible targets.
-/

namespace OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R2

open SumOfThreeCubes

def H1 : Prop := ∀ (p : ℕ) (m : ℤ), p.Prime → p % 3 = 1 →
    IsSumOfThreeCubes ((p : ℤ)^3 * (27*m)) → IsSumOfThreeCubes (27*m)

def H2 : Prop := ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
    IsSumOfThreeCubes (27*n) → IsSumOfThreeCubes n

theorem factor_prime {n : ℤ} {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ 9*n^2-3*n+1) :
    p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let w := -3*(n : ZMod p)
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  push_cast at h
  have hw : w^2+w+1 = 0 := by dsimp [w]; linear_combination h
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    have he : w=0 := by simp [w,hz]
    simp [he] at hw
  have hn : w ≠ 1 := by intro he; rw [he] at hw; apply h3; linear_combination hw
  have hz : w ≠ 0 := by intro he; simp [he] at hw
  have hcube : w^3=1 := by linear_combination (w-1)*hw
  have hdvd := ZMod.orderOf_dvd_card_sub_one hz
  rw [orderOf_eq_prime hcube hn] at hdvd
  have := hp.two_le
  omega

theorem clear_factors (h₁ : H1) (a : ℕ) (ha : 0<a)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → p % 3=1) (n : ℤ)
    (h : IsSumOfThreeCubes (27*((a : ℤ)^3*n))) : IsSumOfThreeCubes (27*n) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hu : a=1
    · simpa [hu] using h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hu
    have hp1 := hs p hp hpd
    obtain ⟨q,rfl⟩ := hpd
    have hq : 0<q := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ha
    have hlt : q<p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
    apply ih q hlt hq (fun r hr hd => hs r hr (dvd_mul_of_dvd_right hd p))
    apply h₁ p ((q : ℤ)^3*n) hp hp1
    convert h using 1
    push_cast
    ring

theorem main : H1 → H2 → type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9 := by
  intro h₁ h₂ n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun hn => h₂ n hn ?_⟩
  let D := 9*n^2-3*n+1
  have hpos : 0<D := by dsimp [D]; nlinarith [sq_nonneg (6*n-1)]
  have he : (D.toNat : ℤ)=D := Int.toNat_of_nonneg hpos.le
  apply clear_factors h₁ D.toNat (by omega) _ n
  · rw [he]
    refine ⟨(3*n+1)*D,9*n-1-(3*n)^3,9*n*(1-3*n),?_⟩
    dsimp [D]
    ring
  · intro p hp hd
    apply factor_prime (n:=n) hp
    change (p : ℤ) ∣ D
    rw [← he]
    exact_mod_cast hd

end OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R2
