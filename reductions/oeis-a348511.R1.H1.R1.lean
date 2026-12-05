import OMAReductions.R_oeis_a348511_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace OMA.R_oeis_a348511_R1_H1_R1
open OMA.S_oeis_a348511

/-- Bennett (Crelle 535, 2001, Thm 1.1) gives uniqueness for the absolute
Thue equation. At (1,1) the signed difference is −1, excluding the +1 branch. -/
def H1 : Prop :=
  ∀ e x y : ℕ, 3 ≤ e → 0 < x → 0 < y → 49*y^e ≠ 50*x^e+1

/-- A weak relative prime interval for primes in the large range. This follows
from Dusart, Limoges thesis (1998), Théorème 1.9, for x ≥ 3275. -/
def H2 : Prop :=
  ∀ p : ℕ, 3275 ≤ p → p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧ 49*q ≤ 50*p

/-- Residual composite inputs which are not perfect powers. -/
def H3 : Prop :=
  ∀ u : ℕ, 0 < u →
    (∀ p : ℕ, p.Prime → p ≤ 97 → ¬p ∣ 98*u-1) →
    ¬(98*u-1).Prime → (∀ b e : ℕ, 2 ≤ e → b^e ≠ 98*u-1) →
    primeShift (98*u-1) ≠ 100*u-1

lemma shift_pow (b e : ℕ) (hb : b ≠ 0) : primeShift (b^e)=(primeShift b)^e := by
  induction e with
  | zero => simp [primeShift]
  | succ e h => rw [pow_succ,primeShift_mul_of_ne_zero (pow_ne_zero e hb) hb,h,pow_succ]

lemma nonsquare (u b : ℕ) (hu : 0<u) : b^2 ≠ 98*u-1 := by
  intro h
  have eq : b^2+1=98*u := by omega
  have h7 := congrArg (fun a : ℕ => (a : ZMod 7)) eq
  push_cast at h7
  have h0 : ((98 : ℕ) : ZMod 7)=0 := by decide
  have hzero : (b : ZMod 7)^2+1=0 := by simpa only [show (98 : ZMod 7) = 0 by decide,zero_mul] using h7
  exact (by decide +kernel : ∀ a : ZMod 7, a^2+1≠0) b hzero


/-- Small part below the explicit prime-interval theorem. -/
lemma finite_prime (u : ℕ) (hu : u < 34) (hp : (98*u-1).Prime) :
    nextPrime (98*u-1) ≠ 100*u-1 := by
  intro he
  have htarget : (100*u-1).Prime := he ▸ (nextPrime_spec_bounds _).2
  interval_cases u
  · norm_num at hp
  · norm_num at htarget
  · norm_num at hp
  · norm_num at htarget
  · norm_num at hp
  · norm_num at hp
  · have h := nextPrime_le_of_prime (p:=587) (q:=593) (by decide) (by norm_num)
    norm_num1 at he
    omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at htarget
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at htarget
  · norm_num at hp
  · norm_num at hp
  · norm_num at htarget
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have h := nextPrime_le_of_prime (p:=2351) (q:=2357) (by decide) (by norm_num)
    norm_num1 at he
    omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have h := nextPrime_le_of_prime (p:=2939) (q:=2953) (by decide) (by norm_num)
    norm_num1 at he
    omega
  · norm_num at htarget
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a348511_R1.H1 := by
  intro thue short residual u hu rough hit
  let m:=98*u-1
  change primeShift m = 100*u-1 at hit
  have hm : 0 < m := by dsimp [m];omega
  have exactEq : 49*primeShift m=50*m+1 := by rw [hit];dsimp [m];omega
  by_cases hp : m.Prime
  · have hs := primeShift_prime hp
    by_cases large : 3275 ≤ m
    · obtain ⟨q,hq,hle,hsize⟩ := short m large hp
      have hmin := nextPrime_le_of_prime hle hq
      omega
    · have ub : u < 34 := by dsimp [m] at large;omega
      exact finite_prime u ub hp (hs.symm.trans hit)
  · apply residual u hu rough hp _ hit
    intro b e he hpow
    change b^e=m at hpow
    by_cases h2 : e=2
    · subst e;exact nonsquare u b hu hpow
    · have hb : b ≠ 0 := by rintro rfl; simp [zero_pow (by omega : e ≠ 0)] at hpow; omega
      rw [←hpow,shift_pow b e hb] at exactEq
      exact thue e b (primeShift b) (by omega) (Nat.pos_of_ne_zero hb)
        (Nat.pos_of_ne_zero (primeShift_ne_zero_of_ne_zero hb)) exactEq

end OMA.R_oeis_a348511_R1_H1_R1
