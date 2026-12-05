import OMAReductions.R_OeisA191004_conjecture_3_R1

namespace OMA.R_OeisA191004_conjecture_3_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 100000 < m → m ≤ 2000000 → Even m →
    (¬∃ r k : ℕ, r.Prime ∧ m+1=r^(k+1)) → ¬(m/2).Prime →
    (∀ q s : ℕ, q.Prime → q ≤ m/2 → q+1=2*s^2 → ¬(m-q).Prime) →
    ¬((m-3).Prime ∧ ∃ x y : ℤ, IsCoprime x y ∧ (m : ℤ)+1=x^2-2*y^2) →
    ∃ z : (ZMod (m+1))ˣ,
      let p := (-(2*(z : ZMod (m+1))^2)).val
      p.Prime ∧ (m-p).Prime ∧ m ≤ 2*p

def H2 : Prop := ∀ m : ℕ, 2000000 < m → Even m →
    (¬∃ r k : ℕ, r.Prime ∧ m+1=r^(k+1)) → ¬(m/2).Prime →
    (∀ q s : ℕ, q.Prime → q ≤ m/2 → q+1=2*s^2 → ¬(m-q).Prime) →
    ¬((m-3).Prime ∧ ∃ x y : ℤ, IsCoprime x y ∧ (m : ℤ)+1=x^2-2*y^2) →
    ∃ z : (ZMod (m+1))ˣ,
      let p := (-(2*(z : ZMod (m+1))^2)).val
      p.Prime ∧ (m-p).Prime ∧ m ≤ 2*p

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_3_R1.H2 := by
  intro finite tail m hm he hpow hdiag hsmall hnorm
  by_cases hbound : m ≤ 2000000
  · exact finite m hm hbound he hpow hdiag hsmall hnorm
  · exact tail m (by omega) he hpow hdiag hsmall hnorm

end OMA.R_OeisA191004_conjecture_3_R1_H2_R1
