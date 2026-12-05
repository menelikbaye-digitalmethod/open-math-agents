import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2

/-!
# Sources of the shifted-prime graph

Draw an edge from q to p when p divides 1+q. Above the fixed core, prime
factors of the seed are distinct support primes with no incoming edge.
Only a nonmaximum source matters for the smaller member of a pair.
If it has no outgoing edge either, its successor has odd part dividing c.
Thus the isolated case involves only numbers of the form d * 2^k - 1
with d drawn from the divisors of the fixed core.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1

/-- Bound nonmaximum sources with an outgoing edge. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p ∈ S, c < p → (∃ r ∈ S, p < r) → (∀ q ∈ S, ¬ p ∣ 1+q) →
      (∃ q ∈ S, q ∣ 1+p) → p ≤ B

/-- Bound nonmaximum sources on the finitely many dyadic families of the core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p ∈ S, c < p → (∃ r ∈ S, p < r) → (∀ q ∈ S, ¬ p ∣ 1+q) →
      ordCompl[2] (1+p) ∣ c → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2.H1 := by
  intro outgoing dyadic c hc powerful
  obtain ⟨A,hA⟩ := outgoing c hc powerful
  obtain ⟨D,hD⟩ := dyadic c hc powerful
  refine ⟨max A D, ?_⟩
  intro a S b u ha size interval support balance p r hp hr pair cp cr
  let P := ∏ q ∈ S, q
  let shifts := ∏ q ∈ S, ordCompl[2] (1+q)
  have budget : (2^a+1)*shifts ∣ c*P :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S balance
  have squarefree : Squarefree P :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q hq t ht hne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (support q hq).1 (support t ht).1).mpr hne))
      (fun q hq => (support q hq).1.squarefree)
  have coreCop {x : ℕ} (hx : x.Prime) (cx : c < x) : x.Coprime c :=
    hx.coprime_iff_not_dvd.mpr fun h => cx.not_ge (Nat.le_of_dvd hc.pos h)
  have noSquare {x : ℕ} (hx : x.Prime) (cx : c < x) : ¬ x*x ∣ c*P := by
    intro h
    have h' := ((coreCop hx cx).pow_left 2).dvd_of_dvd_mul_left (show x^2 ∣ c*P by
      simpa only [pow_two] using h)
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree x hx) (by simpa [pow_two] using h')
  have member {x : ℕ} (hx : x.Prime) (cx : c < x) (hd : x ∣ 2^a+1) : x ∈ S := by
    have hprod := (coreCop hx cx).dvd_of_dvd_mul_left
      ((dvd_mul_of_dvd_left hd shifts).trans budget)
    obtain ⟨q,hq,hxq⟩ := (hx.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    exact ((Nat.prime_dvd_prime_iff_eq hx (support q hq).1).mp hxq) ▸ hq
  have divisor (q : ℕ) (hq : q ∈ S) : ordCompl[2] (1+q) ∣ shifts :=
    Finset.dvd_prod_of_mem _ hq
  have bound {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (cx : c < x) (cy : c < y)
      (hxy : x ≤ y) (hpair : x*y ∣ 2^a+1) : x ≤ max A D := by
    have seed := (dvd_mul_right x y).trans hpair
    have xs := member hx cx seed
    have ys := member hy cy ((dvd_mul_left y x).trans hpair)
    have ne : x ≠ y := by
      rintro rfl
      exact noSquare hx cx ((dvd_mul_of_dvd_left hpair shifts).trans budget)
    have larger : ∃ z ∈ S, x < z := ⟨y,ys,lt_of_le_of_ne hxy ne⟩
    have oddx := hx.odd_of_ne_two (by have := (Finset.mem_Icc.mp (interval xs)).1; omega)
    have source (q : ℕ) (hq : q ∈ S) (h : x ∣ 1+q) : False := by
      have hodd := Nat.dvd_ordCompl_of_dvd_not_dvd h (show ¬ 2 ∣ x from by
        obtain ⟨k,hk⟩ := oddx
        omega)
      exact noSquare hx cx ((Nat.mul_dvd_mul seed (hodd.trans (divisor q hq))).trans budget)
    by_cases child : ∃ q ∈ S, q ∣ 1+x
    · exact (hA a S ha size interval support balance x xs cx larger source child).trans
        (Nat.le_max_left _ _)
    · have cop : (ordCompl[2] (1+x)).Coprime P := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact ((support q hq).1.coprime_iff_not_dvd.mpr
          (fun h => child ⟨q,hq,h.trans (Nat.ordCompl_dvd _ _)⟩)).symm
      have hd := cop.dvd_of_dvd_mul_right
        ((dvd_mul_of_dvd_right (divisor x xs) (2^a+1)).trans budget)
      exact (hD a S ha size interval support balance x xs cx larger source hd).trans
        (Nat.le_max_right _ _)
  rcases le_total p r with h | h
  · simpa only [min_eq_left h] using bound hp hr cp cr h pair
  · simpa only [min_eq_right h] using bound hr hp cr cp h (by simpa [Nat.mul_comm] using pair)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1
