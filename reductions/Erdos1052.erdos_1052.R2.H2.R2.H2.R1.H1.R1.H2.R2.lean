import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1

/-! For a fork q → p,r, factor p+1 into its 2-part and odd part.
The odd part divides the fixed core times the product of the *distinct*
support primes dividing p+1. Thus a bound L on these grandchildren
costs at most c times the primorial of L, regardless of the support size. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R2

open scoped BigOperators

/-- At least one child has bounded 2-adic valuation in its shift. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ M : ℕ, ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ s ∈ b.primeFactors, (1+s^b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬s ∣ b) →
      u*(∏ s ∈ S, (1+s)) = (2*b)*(∏ s ∈ S, s) →
      ∀ q ∈ S, q ∣ 2^a+1 →
      (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
        min ((1+p).factorization 2) ((1+r).factorization 2) ≤ K

/-- Across a fork, bound the smaller of the uncle and a grandchild
when the intermediate vertex has bounded shift valuation. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ M : ℕ, ∀ K : ℕ, ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ s ∈ b.primeFactors, (1+s^b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬s ∣ b) →
      u*(∏ s ∈ S, (1+s)) = (2*b)*(∏ s ∈ S, s) →
      ∀ q ∈ S, q ∣ 2^a+1 →
      (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
        (1+p).factorization 2 ≤ K →
        ∀ t ∈ S, t ∣ 1+p → min r t ≤ L

private theorem truncate_support {D c L : ℕ} {S : Finset ℕ}
    (prime : ∀ t ∈ S, t.Prime) (div : D ∣ c * ∏ t ∈ S, t)
    (small : ∀ t ∈ S, t ∣ D → t ≤ L) : D ∣ c * primorial L := by
  let T := S.filter (fun t => t ≤ L)
  have sub : T ⊆ S := Finset.filter_subset ..
  have cop : D.Coprime (∏ t ∈ S \ T, t) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    obtain ⟨hs, hT⟩ := Finset.mem_sdiff.mp ht
    exact ((prime t hs).coprime_iff_not_dvd.mpr (fun hd =>
      hT (Finset.mem_filter.mpr ⟨hs,small t hs hd⟩))).symm
  have split := Finset.prod_sdiff sub (f := fun t : ℕ => t)
  have keep : D ∣ c * ∏ t ∈ T, t := cop.dvd_of_dvd_mul_right (by
    rwa [mul_assoc, mul_comm (∏ t ∈ T, t), split])
  apply keep.trans (Nat.mul_dvd_mul_left c ?_)
  apply Finset.prod_dvd_prod_of_subset T ((Finset.range (L+1)).filter Nat.Prime)
  intro t ht
  obtain ⟨hs, le⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime t hs⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro dyadic across c hc powerful M
  obtain ⟨K, hK⟩ := dyadic c hc powerful M
  obtain ⟨L, hL⟩ := across c hc powerful M K
  refine ⟨max L (2^K * (c * primorial L)), ?_⟩
  intro a S b u ha card box prime bal q hq seed smooth p r pp rp ps rs ne pair
  have budget := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (by omega : 0<a) hc S bal
  have oriented : ∀ x y : ℕ, x ∈ S → y ∈ S → x ≠ y → x*y ∣ 1+q →
      (1+x).factorization 2 ≤ K → min x y ≤ max L (2^K * (c * primorial L)) := by
    intro x y xs ys distinct xy val
    by_cases yu : y ≤ L
    · exact (min_le_right ..).trans (yu.trans (le_max_left ..))
    have descendants := hL a S ha card box prime bal q hq seed smooth x y
      (prime x xs).1 (prime y ys).1 xs ys distinct xy val
    let D := ordCompl[2] (1+x)
    have d : D ∣ c * ∏ t ∈ S, t :=
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
        (fun t : ℕ => ordCompl[2] (1+t)) xs) _).trans budget
    have cap := truncate_support (fun t ht => (prime t ht).1) d (L := L) (by
      intro t ts td
      have := descendants t ts (td.trans (Nat.ordCompl_dvd (1+x) 2))
      omega)
    have bound := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) val)
      (Nat.le_of_dvd (Nat.mul_pos hc.pos (primorial_pos L)) cap)
    change ordProj[2] (1+x) * ordCompl[2] (1+x) ≤ _ at bound
    rw [Nat.ordProj_mul_ordCompl_eq_self] at bound
    omega
  have ex := hK a S ha card box prime bal q hq seed smooth p r pp rp ps rs ne pair
  rcases le_total ((1+p).factorization 2) ((1+r).factorization 2) with h | h
  · exact oriented p r ps rs ne pair (by omega)
  · simpa only [min_comm r p] using oriented r p rs ps ne.symm
      (by simpa only [mul_comm r p] using pair) (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R2
