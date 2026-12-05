import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
The seed prime is 1 mod 3, hence 1 or 7 mod 12.
Each residue gets its own bound on the exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

private theorem mod12_of_mod3 {p : ℕ} (h3 : p % 3 = 1) (h2 : p % 2 = 1) :
    p % 12 = 1 ∨ p % 12 = 7 := by
  have hlt : p % 12 < 12 := Nat.mod_lt p (by decide)
  have h3d : 3 ∣ 12 := by decide
  have h2d : 2 ∣ 12 := by decide
  have hmod3 : (p % 12) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd p h3d, h3]
  have hmod2 : (p % 12) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p h2d, h2]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∈S ∧ T=0 ∧ 2≤c ∧ 65536≤r ∧ r^2∣2^m+1 ∧ m*r^(e-c)∣a) →
    p % 12 = 1 → m≤A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∈S ∧ T=0 ∧ 2≤c ∧ 65536≤r ∧ r^2∣2^m+1 ∧ m*r^(e-c)∣a) →
    p % 12 = 7 → m≤A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h7
  obtain ⟨A1, k1⟩ := h1
  obtain ⟨A7, k7⟩ := h7
  refine ⟨A1 + A7, ?_⟩
  intro n hn S hS hcard hnot h3 hv2 r hr p j hp hp3 hord a m e c T
    hma hmr hdiv he hk hordE hcond
  have hs := le_sum A1 A7
  have hpe : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | h
    · omega
    · exact h
  rcases mod12_of_mod3 hp3 hpe with h12 | h12
  · exact (k1 n hn S hS hcard hnot h3 hv2 r hr p j hp hp3 hord
      hma hmr hdiv he hk hordE hcond h12).trans hs.1
  · exact (k7 n hn S hS hcard hnot h3 hv2 r hr p j hp hp3 hord
      hma hmr hdiv he hk hordE hcond h12).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
