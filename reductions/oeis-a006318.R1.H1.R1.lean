import OMAReductions.R_oeis_a006318_R1

/-!
In prime degree, divisibility by the extension Frobenius polynomial has
two possibilities: the Schröder polynomial is irreducible or it already
divides the base Frobenius polynomial. The latter is impossible when the
modulus is at most the degree. At equality, the coefficient of the
second-highest term distinguishes the two monic polynomials.
-/

open Finset Polynomial OMA.S_oeis_a006318

namespace OMA.R_oeis_a006318_R1_H1_R1

/-- An odd prime in the specified range passes the extension divisibility test. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n * (n + 1) ∧
      schroderPoly p n ∣ (X ^ (p ^ n) - X : (ZMod p)[X])

/-- A modulus exceeding the degree cannot make all roots distinct and
defined over the base field in the specified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime → ∀ p : ℕ, p.Prime → n < p → p < n * (n + 1) →
    ¬ schroderPoly p n ∣ (X ^ p - X : (ZMod p)[X])

section Proof

private theorem schroder_coeff (p n j : ℕ) (hj : j ≤ n) :
    (schroderPoly p n).coeff j = (schroder (n - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (n - j)]
  · have h : j = n - (n - j) := by omega
    rw [coeff_C_mul, coeff_X_pow, if_pos h, mul_one]
  · intro k hk hkne
    have hkn := mem_range.mp hk
    have h : j ≠ n - k := by omega
    simp [coeff_X_pow, h]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private theorem schroder_degree (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold schroderPoly
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [schroder_coeff p n n le_rfl]
    simp [schroder]

/-- If a prime-degree polynomial divides the extension Frobenius polynomial,
it is irreducible or it divides the base Frobenius polynomial. -/
theorem prime_degree_dichotomy {p n : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hn : n.Prime) (hdeg : f.natDegree = n)
    (hdvd : f ∣ X ^ (p ^ n) - X) :
    Irreducible f ∨ f ∣ X ^ p - X := by
  classical
  by_cases hf : Irreducible f
  · exact Or.inl hf
  right
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (hdeg ▸ hn.pos)
  have hp : p.Prime := Fact.out
  have hr0 : (X ^ p - X : (ZMod p)[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt
  have hsep : (X ^ (p ^ n) - X : (ZMod p)[X]).Separable :=
    galois_poly_separable p _ (dvd_pow (dvd_refl p) hn.ne_zero)
  have hsf : Squarefree f := (hsep.of_dvd hdvd).squarefree
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hf0 hr0).mpr
  apply (Multiset.le_iff_subset ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf0).mp hsf)).mpr
  intro g hg
  obtain ⟨hirr, hnorm, hgf⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf0).mp hg
  refine (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hr0).mpr ⟨hirr, hnorm, ?_⟩
  have gdeg : g.natDegree ∣ n := by
    apply hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rw [hcard]
    exact hgf.trans hdvd
  have gOne : g.natDegree = 1 := by
    rcases (Nat.dvd_prime hn).mp gdeg with h | h
    · exact h
    · obtain ⟨r, hr⟩ := hgf
      have hrne : r ≠ 0 := by rintro rfl; simp [hr] at hf0
      have hd := hdeg
      rw [hr, natDegree_mul hirr.ne_zero hrne, h] at hd
      have hrZ : r.natDegree = 0 := by omega
      have hrU : IsUnit r := by
        rw [eq_C_of_natDegree_eq_zero hrZ]
        apply isUnit_C.mpr
        apply isUnit_iff_ne_zero.mpr
        intro hz
        exact hrne ((eq_C_of_natDegree_eq_zero hrZ).trans (by simp [hz]))
      exact (hf (hr.symm ▸ (irreducible_mul_isUnit hrU).mpr hirr)).elim
  simpa only [hcard, pow_one] using
    (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 1)).mp (gOne ▸ dvd_rfl)

/-- The base Frobenius polynomial cannot contain this Schröder polynomial
when the characteristic is at most its degree. -/
theorem no_base_split_of_le {p n : ℕ} [Fact p.Prime] (hn : 3 < n) (hp2 : p ≠ 2)
    (hpn : p ≤ n) : ¬ schroderPoly p n ∣ (X ^ p - X : (ZMod p)[X]) := by
  intro hdvd
  have hp : p.Prime := Fact.out
  have hdeg := schroder_degree p n
  have hxdeg := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt
  have hnle : n ≤ p := by
    simpa only [hdeg, hxdeg] using
      natDegree_le_of_dvd hdvd (FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) hp.one_lt)
  have hmono : (schroderPoly p n).Monic := by
    unfold Monic leadingCoeff
    rw [hdeg, schroder_coeff p n n le_rfl]
    simp [schroder]
  have hxmono : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp.one_lt
  have heq := eq_of_monic_of_dvd_of_natDegree_le hmono hxmono hdvd
    (by simpa only [hdeg, hxdeg] using hpn)
  have hcoeff := congrArg (fun f : (ZMod p)[X] => f.coeff (n-1)) heq
  have hnum : schroder 1 = 2 := by
    norm_num [schroder, Finset.sum_range_succ, catalan_zero, catalan_one, Nat.choose]
  rw [schroder_coeff p n (n-1) (by omega), show n-(n-1) = 1 by omega, hnum] at hcoeff
  have hne : n-1 ≠ p := by omega
  have hne₁ : n-1 ≠ 1 := by omega
  simp only [coeff_sub, coeff_X_pow, coeff_X, if_neg hne, if_neg hne₁.symm, sub_zero] at hcoeff
  have hzero : ((2 : ℕ) : ZMod p) = 0 := hcoeff.symm
  have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
  exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) hdiv) hp.two_le)

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1.H1 := by
  intro h₁ h₂ n hn hprime
  obtain ⟨p, hp, htwo, hpbound, hdvd⟩ := h₁ n hn hprime
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, htwo, hpbound, hdvd, ?_⟩
  have hirr : Irreducible (schroderPoly p n) := by
    rcases prime_degree_dichotomy hprime (schroder_degree p n) hdvd with hirr | hsplit
    · exact hirr
    · by_cases hle : p ≤ n
      · exact (no_base_split_of_le hn htwo hle hsplit).elim
      · exact (h₂ n hn hprime p hp (lt_of_not_ge hle) hpbound hsplit).elim
  intro a ha
  have hdegree : (schroderPoly p n).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hirr ha)
  rw [schroder_degree] at hdegree
  omega

end Proof

end OMA.R_oeis_a006318_R1_H1_R1
