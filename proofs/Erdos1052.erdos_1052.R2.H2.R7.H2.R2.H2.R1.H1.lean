import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1

/-! Any divisor of a product of primes congruent to one modulo three is itself
one modulo three. This removes the even exponents, and reduction modulo five
distinguishes the two odd classes. -/

namespace DivisorResidue

private def monoid : Submonoid ℕ where
  carrier := {n | ∀ d, d ∣ n → d % 3 = 1}
  one_mem' := by intro d hd; simp_all
  mul_mem' := by
    intro a b ha hb d hd
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rw [Nat.mul_mod, ha i hi, hb j hj]

private lemma prime_mem {p : ℕ} (hp : p.Prime) (e : p % 3 = 1) : p ∈ monoid := by
  intro d hd
  rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> simp_all

private lemma period (t : ℕ) : (2 : ℕ)^t ≡ 2^(t%4) [MOD 15] := by
  have one : (2:ℕ)^4 ≡ 1 [MOD 15] := by decide
  calc
    2^t = 2^(t%4) * (2^4)^(t/4) := by rw [←pow_mul, ←pow_add, Nat.mod_add_div]
    _ ≡ 2^(t%4) * 1^(t/4) [MOD 15] := (one.pow _).mul_left _
    _ = _ := by simp

private lemma residue_test (t : ℕ) (h₅ : 5 ∣ 1 + 2 * 2^t * (2^t-1))
    (h₃ : (1 + 2 * 2^t * (2^t+1)) % 3 = 1) : t%4 = 1 := by
  let x := 2^t
  change 5 ∣ 1 + 2*x*(x-1) at h₅
  change (1 + 2*x*(x+1)) % 3 = 1 at h₃
  have hpos : 0 < x := by dsimp [x]; positivity
  have hmod : x % 15 = 2^(t%4) % 15 := period t
  have zero := Nat.mod_eq_zero_of_dvd h₅
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2 x 5] at zero
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2 x 3, Nat.add_mod x 1] at h₃
  have cases : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases cases with e | e | e | e
  all_goals first | exact e | rw [e] at hmod
  all_goals norm_num at hmod
  all_goals first
    | have h : x%3=1 := by omega
      norm_num [h] at h₃
    | have h : x%5=3 := by omega
      have h' : (x-1)%5=2 := by omega
      norm_num [h,h'] at zero

end DivisorResidue

open DivisorResidue in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1.H1 := by
  intro t k h T hT h₅ hd
  apply residue_test t h₅
  have h19 := prime_mem (p := 19) (by decide) (by decide)
  have h181 := prime_mem (p := 181) (by norm_num) (by decide)
  exact (monoid.mul_mem (monoid.mul_mem (monoid.pow_mem h19 k) (monoid.pow_mem h181 h))
    (monoid.prod_mem fun p hp => prime_mem (hT p hp).1 (hT p hp).2) : _ ∈ monoid) _ hd
