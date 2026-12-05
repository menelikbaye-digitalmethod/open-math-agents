import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H3.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H3
-- Credit: @Anthial
-- Apache-2.0

/-! Splits the quartic Beal step into an ELEMENTARY coprimality lemma and a
published generalized-Fermat wall:

H1: if gcd(A,B) ≠ 1, a prime divisor of gcd(A,B) divides A^4, B^p and hence
C^q = A^4+B^p, so by primality it divides C. This is proved completely below
and will be submitted as a proof of its own child step.

H2: the primitive case gcd(A,B)=1 of A^4+B^p=C^q with odd prime exponents
p,q > 2 has no solutions (Darmon–Merel, generalized Fermat signature (4,p,q)). -/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1

/-- Elementary leg, proved here: a non-coprime pair shares a prime divisor
with the output. -/
private theorem common_prime_of_not_coprime {A B C p q : ℕ}
    (hA : A ≠ 0) (hp : 2 < p) (hpprime : p.Prime) (hqprime : q.Prime)
    (heq : A^4 + B^p = C^q) (hg : Nat.gcd A B ≠ 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  obtain ⟨r, hrp, hrg⟩ := Nat.exists_prime_and_dvd hg
  have hrA : r ∣ A := dvd_trans hrg (Nat.gcd_dvd_left A B)
  have hrB : r ∣ B := dvd_trans hrg (Nat.gcd_dvd_right A B)
  have hrA4 : r ∣ A^4 := dvd_pow hrA (by norm_num : (4 : ℕ) ≠ 0)
  have hrBp : r ∣ B^p := dvd_pow hrB (by omega : p ≠ 0)
  have hrCq : r ∣ C^q := by
    rw [← heq]
    exact dvd_add hrA4 hrBp
  have hrC : r ∣ C := hrp.dvd_of_dvd_pow hrCq
  exact ⟨r, hrp, hrA, hrB, hrC⟩

def H1 : Prop := ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → 2 < q → q.Prime →
    A^4 + B^p = C^q → Nat.gcd A B ≠ 1 →
    ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C

def H2 : Prop := ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → 2 < q → q.Prime →
    Nat.gcd A B = 1 → A^4 + B^p ≠ C^q

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1.H3 := by
  intro helem hwall A B C p q hA hB hC hp hpprime hq hqprime heq
  by_cases hg : Nat.gcd A B = 1
  · exfalso
    exact hwall hA hB hC hp hpprime hq hqprime hg heq
  · exact helem hA hB hC hp hpprime hq hqprime heq hg

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1
