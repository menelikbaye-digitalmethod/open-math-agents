import OMAReductions.R_oeis_a085044_R3

/-!
For an odd dyadic exponent e = 2v + 1, take odd primes p and r coprime
to the odd part m with 1 + r = 2^(v+1) p. If n = 2^e m, the choice
k = r n has twice as many divisors as n, and n+k has three times as
many. The two primes depend only on the exponent. For e = 1 one can
use any of (p,r) = (3,5), (7,13), (19,37), (31,61) that avoids m.
Thus all odd parts with at most three distinct prime divisors work at
that exponent. The first hypothesis treats the even exponents; at
e = 2 the two seeds (4,32) and (4,196) also remove all odd parts except
those divisible by 3 and by at least one of 5 and 7.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1

def H1 : Prop :=
  ∀ e m : ℕ, Even e → 0 < e → Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^e*m).divisors.card →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1+p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^e*u) →
    (e = 2 → ¬ (3 : ℕ).Coprime m ∧ ¬ (35 : ℕ).Coprime m) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card+k.divisors.card = (2^e*m+k).divisors.card

def H2 : Prop :=
  ∀ v m : ℕ, Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^(2*v+1)*m).divisors.card →
    (2*v+1 = 1 → ¬ 4 ∣ (2^(2*v+1)*m).divisors.card) →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1+p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^(2*v+1)*u) →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧
      p.Coprime m ∧ r.Coprime m ∧ 1+r = 2^(v+1)*p) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card+k.divisors.card =
      (2^(2*v+1)*m+k).divisors.card

lemma scale_seed (a b m : ℕ) (hb : 0 < b) (hm : 0 < m)
    (ca : a.Coprime m) (cb : b.Coprime m) (cab : (a+b).Coprime m)
    (seed : a.divisors.card+b.divisors.card = (a+b).divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (a*m).divisors.card+k.divisors.card = (a*m+k).divisors.card := by
  refine ⟨b*m, Nat.mul_pos hb hm, ?_⟩
  rw [← Nat.add_mul, ca.card_divisors_mul, cb.card_divisors_mul,
    cab.card_divisors_mul, ← Nat.add_mul, seed]

lemma prime_count {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  have h : (p^1).divisors.card = 1+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  simpa only [pow_one] using h

lemma odd_exponent_pair (v m p r : ℕ) (hm : Odd m) (hp : p.Prime) (hr : r.Prime)
    (op : Odd p) (orr : Odd r) (cp : p.Coprime m) (cr : r.Coprime m)
    (rel : 1+r = 2^(v+1)*p) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card+k.divisors.card =
      (2^(2*v+1)*m+k).divisors.card := by
  have mpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  refine ⟨2^(2*v+1)*(r*m), Nat.mul_pos (by positivity) (Nat.mul_pos hr.pos mpos), ?_⟩
  have sum : 2^(2*v+1)*m+2^(2*v+1)*(r*m) = 2^((2*v+1)+(v+1))*(p*m) := by
    calc
      _ = 2^(2*v+1)*((1+r)*m) := by ring
      _ = _ := by rw [rel, pow_add (2 : ℕ) (2*v+1) (v+1)]; ring
  rw [sum, OMA.R_oeis_a085044_R3.dyadic _ hm,
    OMA.R_oeis_a085044_R3.dyadic _ (orr.mul hm), OMA.R_oeis_a085044_R3.dyadic _ (op.mul hm),
    cp.card_divisors_mul, cr.card_divisors_mul, prime_count hp, prime_count hr]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3.H2 := by
  intro evenCase oddCase e m he hm h4 h8 h1 hmatched
  rcases Nat.even_or_odd e with hev | hod
  · by_cases he2 : e = 2
    · subst e
      have cm : (2 : ℕ).Coprime m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
      have mpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
      by_cases c3 : (3 : ℕ).Coprime m
      · exact scale_seed 4 32 m (by decide) mpos (cm.pow_left 2) (cm.pow_left 5)
          ((cm.pow_left 2).mul_left (c3.pow_left 2)) (by decide)
      by_cases c35 : (35 : ℕ).Coprime m
      · have cs : (5 : ℕ).Coprime m ∧ (7 : ℕ).Coprime m := Nat.coprime_mul_iff_left.mp
          (show (5*7 : ℕ).Coprime m from c35)
        exact scale_seed 4 196 m (by decide) mpos (cm.pow_left 2)
          ((cm.pow_left 2).mul_left (cs.2.pow_left 2))
          ((cm.pow_left 3).mul_left (cs.1.pow_left 2)) (by decide)
      exact evenCase 2 m hev he hm h4 h8 hmatched (fun _ => ⟨c3,c35⟩)
    · exact evenCase e m hev he hm h4 h8 hmatched (fun h => (he2 h).elim)
  · obtain ⟨v, hv⟩ := hod
    have ev : e = 2*v+1 := by omega
    rw [ev] at h8 h1 hmatched ⊢
    by_cases good : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧
        p.Coprime m ∧ r.Coprime m ∧ 1+r = 2^(v+1)*p
    · obtain ⟨p,r,hp,hr,op,orr,cp,cr,rel⟩ := good
      exact odd_exponent_pair v m p r hm hp hr op orr cp cr rel
    · exact oddCase v m hm h4 h8 h1 hmatched good

end OMA.R_oeis_a085044_R3_H2_R1
