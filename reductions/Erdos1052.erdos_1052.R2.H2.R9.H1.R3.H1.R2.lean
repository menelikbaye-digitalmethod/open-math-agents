import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2

/-- A divisor of a core times a squarefree product splits into a core
divisor and a subproduct of the given primes. -/
def H1 : Prop :=
  ∀ (r d : ℕ) (S : Finset ℕ), (∀ q ∈ S, q.Prime) →
    r ∣ d * (∏ q ∈ S, q) →
    ∃ u : ℕ, u ∣ d ∧ ∃ T ⊆ S, r = u * (∏ q ∈ T, q)

/-- After extracting the core divisor u, the two supports T and U
encode the seed and the remaining denominator respectively. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, 0 < k → (Nat.fermatNumber k).minFac ∣ c →
    ∀ u : ℕ, u ∣ c / (Nat.fermatNumber k).minFac →
    {t : ℕ | let a := 2^k*t
             let p := (Nat.fermatNumber k).minFac
             let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
             Odd t ∧ 5 ≤ a ∧ (c = 3^7*139^2 → 4 ∣ a) ∧
               ∃ T U : Finset ℕ, Disjoint T U ∧ 4 ≤ T.card + U.card ∧
                 (∀ q ∈ T ∪ U, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) ∧
                 2^a+1 = p*u*(∏ q ∈ T, q) ∧
                 u*C*(∏ q ∈ T, (1+q))*(∏ q ∈ U, (1+q)) =
                   2^(a+1)*(c/p)*(∏ q ∈ U, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3.H1 := by
  classical
  intro split bound c hc hex k hk hd
  let p := (Nat.fermatNumber k).minFac
  let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hc0 : c ≠ 0 := by obtain ⟨i,hi⟩ := hc; omega
  have hd0 : c / p ≠ 0 := by
    intro h
    have e := Nat.div_mul_cancel hd
    change c / p * p = c at e
    simp [h] at e
    exact hc0 e.symm
  have F := (c/p).divisors.finite_toSet.biUnion fun u hu =>
    bound c hc hex k hk hd u (Nat.mem_divisors.mp hu).1
  apply F.subset
  rintro t ⟨ht,ha,hsp,r,hr,S,hs,hq,he⟩
  let a := 2^k*t
  change 2^a+1 = p*r at hr
  change r*C*_ = 2^(a+1)*(c/p)*_ at he
  have ro : Odd r := by
    have ev : Even ((2:ℕ)^a) := Even.pow_of_ne_zero (by decide) (by change 2^k*t ≠ 0; omega)
    exact ev.add_one.of_dvd_nat (hr ▸ dvd_mul_left r p)
  have div : r ∣ 2^(a+1)*((c/p)*(∏ q ∈ S, q)) := by
    rw [← Nat.mul_assoc, ← he]
    exact dvd_mul_of_dvd_left (dvd_mul_right r C) _
  obtain ⟨u,hu,T,hT,hru⟩ := split r (c/p) S (fun q h => (hq q h).1)
    ((ro.coprime_two_right.pow_right _).dvd_of_dvd_mul_left div)
  apply Set.mem_iUnion₂.mpr ⟨u,Nat.mem_divisors.mpr ⟨hu,hd0⟩,?_⟩
  let U := S \ T
  have dis : Disjoint T U := Finset.disjoint_sdiff
  have un : T ∪ U = S := Finset.union_sdiff_of_subset hT
  refine ⟨ht,ha,hsp,T,U,dis,?_,?_,?_,?_⟩
  · rwa [← Finset.card_union_of_disjoint dis, un]
  · rwa [un]
  · rw [hr,hru,Nat.mul_assoc]
  · rw [← un, Finset.prod_union dis, Finset.prod_union dis, hru] at he
    have pos : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q h => (hq q (hT h)).1.pos
    apply Nat.eq_of_mul_eq_mul_left pos
    change (∏ q ∈ T, q) * (u*C*_ * _) = (∏ q ∈ T, q) * (2^(a+1)*(c/p)*_)
    linear_combination he

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2
