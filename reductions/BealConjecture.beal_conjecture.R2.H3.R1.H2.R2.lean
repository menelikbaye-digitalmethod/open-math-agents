import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R2 of step BealConjecture.beal_conjecture.R2.H3.R1.H2
-- Credit: @Anthial
-- Apache-2.0

/-! The (3,5) case a^3 + b^5 = 2^k is split by the parity of k into two
DIFFERENT published Diophantine classifications:

H1: no positive odd coprime a,b with a+b ≡ 0 (mod 8) satisfy
    a^3 + b^5 = (2^m)^2. This is the power-of-two specialization of the
    complete primitive-solution classification of X^2 + Y^3 = Z^5
    (Poonen, Schaefer and Stoll, "Twists of X(7) and primitive solutions to
    x^2 + y^3 = z^5", Duke Math. J. 137 (2007), 115-158). The classification
    has primitive solutions such as (393, 7, 7792), but their third coordinate
    is never a power of two.

H2: no positive odd coprime a,b with a+b ≡ 0 (mod 8) satisfy
    a^3 + b^5 = 2*(2^m)^2. This is the 2-twisted signature X^2 + Y^3 = 2*Z^5,
    treated by the twists-of-X(7) method in the same paper.

Everything else in the step is proved here: the parity split of k, the
rewrites 2^(2m) = (2^m)^2 and 2^(2m+1) = 2*(2^m)^2, and the derivation that
the sieve premise of the step is automatic for any solution (the parent's
`fifth_residue` lemma proves it; the premise therefore carries no additional
information). No published statement is restated as the whole step. -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2

def H1 : Prop := ∀ {a b m : Nat}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → a^3 + b^5 ≠ (2^m)^2

def H2 : Prop := ∀ {a b m : Nat}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → a^3 + b^5 ≠ 2 * (2^m)^2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1.H2 := by
  intro heven hodd a b k ha hb hao hbo hg hab hk hpre heq
  rcases Nat.even_or_odd k with hke | hko
  · obtain ⟨m, hm⟩ := hke
    have hpow : (2 : Nat)^k = (2^m)^2 := by
      rw [hm]
      rw [pow_add]
      ring
    exact heven ha hb hao hbo hg hab (by simpa [hpow] using heq)
  · obtain ⟨m, hm⟩ := hko
    have hpow : (2 : Nat)^k = 2 * (2^m)^2 := by
      rw [hm]
      rw [pow_add]
      norm_num
      rw [show 2 * m = m * 2 by omega, pow_mul]
      ring
    exact hodd ha hb hao hbo hg hab (by simpa [hpow] using heq)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2
