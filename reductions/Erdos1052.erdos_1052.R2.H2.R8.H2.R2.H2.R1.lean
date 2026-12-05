import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H2_R1

/-- Record a successful descending run by the squarefree product of the
processed primes. Each move replaces one factor p by p+1 in the balance. -/
def H1 : Prop :=
  let peel (s : ℕ × ℕ) : ℕ × ℕ :=
    let p := (s.1.primeFactors \ {2,3,139}).sup id
    if p = 0 then s else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    then (s.1 / p * (p+1), p) else (0,0)
  ∀ (x b t v : ℕ), 0 < v → ((peel^[t]) (x,b)).1 = v →
    ∃ n : ℕ, Squarefree n ∧ Nat.Coprime n (2*3*139*5*19*23*137*151*547*4831*9661) ∧
      x * (∑ d ∈ n.divisors, d) = v * n

/-- Write the divisor sum as a power of two times an odd part. The defect
above the scaled divisor sum must equal exactly that odd part. -/
def H2 : Prop :=
  {n : ℕ | Squarefree n ∧ Nat.Coprime n (2*3*139*5*19*23*137*151*547*4831*9661) ∧
    ∃ k u : ℕ, 4 ∣ k ∧ Odd u ∧ (∑ d ∈ n.divisors, d) = 2^k*u ∧
      1565001*n = 2^20*(∑ d ∈ n.divisors, d) + u}.Finite

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2.H2 := by
  intro encode finite
  classical
  apply ((Set.finite_Iic (20 : ℕ)).union
    (finite.image (fun n : ℕ => 20 + ((∑ d ∈ n.divisors, d).factorization 2)))).subset
  rintro a ⟨four, run⟩
  by_cases small : a ≤ 20
  · exact Or.inl small
  right
  obtain ⟨n, sq, cop, bal⟩ := encode _ _ _ _ (by positivity) run
  let s := ∑ d ∈ n.divisors, d
  let k := a-20
  have ak : a = 20+k := by dsimp [k]; omega
  change 2^20*(2^a+1)*s = 2^a*1565001*n at bal
  rw [ak, pow_add] at bal
  have eq : (2^20*2^k+1)*s = 2^k*(1565001*n) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2^20)
    linarith only [bal]
  have le : 2^20*s ≤ 1565001*n := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos k)
    nlinarith only [eq,this]
  let u := 1565001*n - 2^20*s
  have defect : 1565001*n = 2^20*s + u := by dsimp [u]; omega
  have fac : s = 2^k*u := by rw [defect] at eq; linarith only [eq]
  have oddn : Odd n := by
    apply Nat.odd_iff.mpr
    by_contra! h
    have dn : 2 ∣ n := by omega
    have := Nat.dvd_gcd dn (by decide : 2 ∣ 2*3*139*5*19*23*137*151*547*4831*9661)
    rw [cop.gcd_eq_one] at this
    omega
  have oddu : Odd u := by obtain ⟨j,hj⟩ := oddn; exact ⟨u/2, by omega⟩
  refine ⟨n, ⟨sq,cop,k,u,by omega,oddu,fac,defect⟩,?_⟩
  change 20 + s.factorization 2 = a
  have un : u ≠ 0 := by obtain ⟨j,hj⟩ := oddu; omega
  have nd : ¬ 2 ∣ u := by obtain ⟨j,hj⟩ := oddu; omega
  rw [fac, Nat.factorization_mul (by positivity) un, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd, Nat.Prime.factorization_pow Nat.prime_two]
  simp [ak]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H2_R1
