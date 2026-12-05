import OMAReductions.R_oeis_a216539_R1
import Mathlib

/-!
# Prime progressions ending at a prescribed prime

A three-term progression ending at an odd prime p has the form q, q+d, p.
When its first prime is at most sqrt(p), its midpoint is (p+q)/2. If its
first prime exceeds sqrt(p), every term exceeds 3 and d must be divisible
by 6. In that case sieving the two earlier terms by the primes up to
sqrt(p) is both necessary and sufficient.
-/

namespace OMA.R_oeis_a216539_R1_H2_R1
open OMA.S_oeis_a216539

/-- A bounded block for direct verification. -/
def H1 : Prop := ∀ p : ℕ, 37 < p → p ≤ 65536 → p.Prime → HasAP 3 p

/-- A single sieve problem remains after the short-endpoint cases are removed. -/
def H2 : Prop := ∀ p : ℕ, 65536 < p → p.Prime →
  (¬ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime) →
  ∃ t : ℕ, 0 < t ∧ p.sqrt < p-12*t ∧
    ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt → ¬ ell ∣ (p-6*t)*(p-12*t)

theorem make_ap {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : (q+d).Prime)
    (hd : 0 < d) (he : q+2*d = p) : HasAP 3 p := by
  refine ⟨d,hd,?_⟩
  intro i hi
  interval_cases i
  · simpa using hp
  · simpa only [mul_one,show p-d = q+d by omega] using hm
  · simpa only [show d*2 = 2*d by omega,show p-2*d = q by omega] using hq

private theorem mod_ne {n l : ℕ} (hp : n.Prime) (h₁ : 1 < l) (h₂ : l < n) :
    n % l ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

theorem prime_of_sift {v p : ℕ} (hv : 2 ≤ v) (hle : v ≤ p)
    (h : ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt → ¬ ell ∣ v) : v.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hv,?_⟩
  intro a ha has hd
  have hprime := Nat.minFac_prime (show a ≠ 1 by omega)
  have hbound := (Nat.minFac_le (show 0 < a by omega)).trans (has.trans (Nat.sqrt_le_sqrt hle))
  exact h a.minFac hprime hbound (dvd_trans (Nat.minFac_dvd a) hd)

/-- The two alternatives are an exact characterization, even below the
certificate cutoff. -/
theorem ap_iff {p : ℕ} (hbig : 37 < p) (hp : p.Prime) :
    HasAP 3 p ↔ (∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime) ∨
    (∃ t : ℕ, 0 < t ∧ p.sqrt < p-12*t ∧
      ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt → ¬ ell ∣ (p-6*t)*(p-12*t)) := by
  have hs : 6 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hp2 := mod_ne hp (l:=2) (by decide) (by omega)
  constructor
  · rintro ⟨d,hd,h⟩
    have hm : (p-d).Prime := by simpa only [mul_one] using h 1 (by decide)
    have hq : (p-2*d).Prime := by simpa only [Nat.mul_comm d 2] using h 2 (by decide)
    have hq₂ := hq.two_le
    have hmid : ((p+(p-2*d))/2).Prime := by rwa [show (p+(p-2*d))/2 = p-d by omega]
    by_cases small : p-2*d ≤ p.sqrt
    · exact Or.inl ⟨p-2*d,hq,by omega,small,hmid⟩
    · have h2m := mod_ne hm (l:=2) (by decide) (by omega)
      have h3p := mod_ne hp (l:=3) (by decide) (by omega)
      have h3m := mod_ne hm (l:=3) (by decide) (by omega)
      have h3q := mod_ne hq (l:=3) (by decide) (by omega)
      have hd2 : 2 ∣ d := by omega
      have hd3 : 3 ∣ d := by
        apply Nat.dvd_of_mod_eq_zero
        rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;>
          rcases (show d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 by omega) with h' | h' | h' <;>
          omega
      have hdiv : 6 ∣ d := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hd2 hd3
      obtain ⟨t,ht⟩ := hdiv
      right
      refine ⟨t,by omega,by omega,?_⟩
      intro ell hpr hle hprod
      have hell := hpr.two_le
      rcases hpr.dvd_mul.mp hprod with hmdiv | hqdiv
      · rw [show 6*t = d by omega] at hmdiv
        rcases (Nat.dvd_prime hm).mp hmdiv with he | he <;> omega
      · rw [show 12*t = 2*d by omega] at hqdiv
        rcases (Nat.dvd_prime hq).mp hqdiv with he | he <;> omega
  · rintro (⟨q,hq,hgt,hle,hm⟩ | ⟨t,ht,hlo,hclear⟩)
    · have hq2 := mod_ne hq (l:=2) (by decide) hgt
      have hlt := hle.trans_lt (Nat.sqrt_lt_self (by omega))
      let d := (p-q)/2
      have he : q+2*d = p := by dsimp [d]; omega
      exact make_ap hp hq (by rwa [show q+d = (p+q)/2 by dsimp [d]; omega])
        (by dsimp [d]; omega) he
    · have a : (p-12*t).Prime := prime_of_sift (by omega) (Nat.sub_le _ _) (by
        intro q hq hle hdvd
        exact hclear q hq hle (dvd_mul_of_dvd_right hdvd _))
      have b : (p-6*t).Prime := prime_of_sift (by omega) (Nat.sub_le _ _) (by
        intro q hq hle hdvd
        exact hclear q hq hle (dvd_mul_of_dvd_left hdvd _))
      exact make_ap hp a (d:=6*t) (by rwa [show p-12*t+6*t = p-6*t by omega])
        (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a216539_R1.H2 := by
  intro early tail p h
  obtain ⟨hp,hno⟩ := h
  by_contra! hbig
  apply hno
  by_cases low : p ≤ 65536
  · exact early p hbig low hp
  · apply (ap_iff hbig hp).mpr
    by_cases hsmall : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime
    · exact Or.inl hsmall
    · exact Or.inr (tail p (by omega) hp hsmall)

end OMA.R_oeis_a216539_R1_H2_R1
