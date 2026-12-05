import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1

/-! A Fermat-to-Fermat path forces all large simple primes into the
one class modulo three and excludes the first four feasible exponents.
When the selected root is the only repeated prime of residue two modulo
three, every odd valuation contribution to it comes from a prime outside
the Fermat seed. That prime is three modulo four and has odd exponent in n. Inputs come from @proxical
(#65729) and the ordinary-prime balance of @adammcarter. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2

/-- A universal constraint on the ordinary primes, together with the exclusion
of the four smallest exponents for a path joining two Fermat divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n) →
    (∀ t ∈ S, 128 ≤ t ∧ S.card+3 ≤ t) →
    (∏ t ∈ S, (((t : ℚ)+1) / ((t : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let E := fun u v : ℕ => v∈P ∧ n.factorization v=1 ∧ u∣v+1 ∧ 2*u≤v+1
    64≤a → ordCompl[2] a=1 →
    (∀ t∈P, n.factorization t=1 → 59≤t → t%3=1) ∧
    (∀ z p q : ℕ, z.Prime → z%24=17 → z∣2^a+1 →
      p∈P → z∣p+1 → 4*z-1≤p → p≤q → q∈P → n.factorization q=1 →
      q∣2^a+1 → 4*a∣q-1 → Relation.ReflTransGen E p q →
      1024≤a ∧ 12*a∣q-1)

/-- Five has a bounded ordinary supplier outside the seed. In the
single-residue-two case, every odd valuation contribution to the selected
root comes from an odd exponent at a prime of residue three modulo four. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n) →
    (∀ t ∈ S, 128≤t ∧ S.card+3≤t) →
    (∏ t ∈ S, (((t : ℚ)+1) / ((t : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let F := 2^a+1
    let V := fun u : ℕ => 1+u^n.factorization u
    1024≤a → ordCompl[2] a=1 → n.factorization 3=1 →
    (n.factorization 5=1 ∧ ∃w∈P, n.factorization w=1 ∧ 5∣w+1 ∧
      w<47637 ∧ w%3=1 ∧ ¬w∣F) ∧
    (∀ z∈S, z.Prime → z%24=17 → z∣F →
      (∀ t∈S, t%3=2 → t=z) →
      (∀u∈P, Odd ((V u).factorization z) → Even ((V u).factorization 2) ∧
      u%4=3 ∧ Odd (n.factorization u) ∧ ¬u∣F))

/-- The remaining bound when there is a second repeated prime of residue two. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let F := 2 ^ a + 1
    let E := fun u v : ℕ => v ∈ P ∧ n.factorization v = 1 ∧ u ∣ v + 1 ∧ 2 * u ≤ v + 1
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → ordCompl[2] a = 1 → n.factorization 3 = 1 →
    a + 1 = ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 →
    1024 ≤ a →
    (∀ t∈P, n.factorization t=1 → 59≤t → t%3=1) →
    (n.factorization 5=1 ∧ ∃w∈P, n.factorization w=1 ∧ 5∣w+1 ∧
      w<47637 ∧ w%3=1 ∧ ¬w∣(2^a+1)) →
    (∀ z ∈ S, 6299 + 2101 * S.card ≤ 4 * z ∧ 2100 ≤ z) →
    let V := fun u : ℕ => 1+u^n.factorization u
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ F ∧
      2 * a ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * a + 1 ≤ z ∧
      n.factorization z = F.factorization z + ∑ p ∈ P, (1 + p ^ n.factorization p).factorization z ∧
      F.factorization z = 1 ∧
      ∃ p ∈ P, p ∉ S ∧ n.factorization p = 1 ∧ z ∣ p + 1 ∧ 4 * z - 1 ≤ p ∧
      ∃ q ∈ P, p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q ∧
        F.factorization q = 1 ∧ 4 * a ∣ q - 1 ∧ 12*a∣q-1 ∧
      (∃ u∈P, Odd ((V u).factorization z)) ∧
      (∃ t∈S, t≠z ∧ t%3=2)) → a ≤ A

/-- The remaining bound when all odd valuation contributions come from non-seed primes of residue three modulo four. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let F := 2 ^ a + 1
    let E := fun u v : ℕ => v ∈ P ∧ n.factorization v = 1 ∧ u ∣ v + 1 ∧ 2 * u ≤ v + 1
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → ordCompl[2] a = 1 → n.factorization 3 = 1 →
    a + 1 = ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 →
    1024 ≤ a →
    (∀ t∈P, n.factorization t=1 → 59≤t → t%3=1) →
    (n.factorization 5=1 ∧ ∃w∈P, n.factorization w=1 ∧ 5∣w+1 ∧
      w<47637 ∧ w%3=1 ∧ ¬w∣(2^a+1)) →
    (∀ z ∈ S, 6299 + 2101 * S.card ≤ 4 * z ∧ 2100 ≤ z) →
    let V := fun u : ℕ => 1+u^n.factorization u
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ F ∧
      2 * a ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * a + 1 ≤ z ∧
      n.factorization z = F.factorization z + ∑ p ∈ P, (1 + p ^ n.factorization p).factorization z ∧
      F.factorization z = 1 ∧
      ∃ p ∈ P, p ∉ S ∧ n.factorization p = 1 ∧ z ∣ p + 1 ∧ 4 * z - 1 ≤ p ∧
      ∃ q ∈ P, p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q ∧
        F.factorization q = 1 ∧ 4 * a ∣ q - 1 ∧ 12*a∣q-1 ∧
      (∃ u∈P, Odd ((V u).factorization z)) ∧
      (∀ t∈S, t%3=2 → t=z) ∧
      (∀u∈P, Odd ((V u).factorization z) → Even ((V u).factorization 2) ∧
      u%4=3 ∧ Odd (n.factorization u) ∧ ¬u∣F)) → a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1.H1 := by
  classical
  rintro window fork ⟨A, many⟩ ⟨B, single⟩
  refine ⟨max A B, ?_⟩
  dsimp only
  intro n hn nsq S hS hmin hprod ha4 h4a hord three sum ha floor witnesses
  obtain ⟨z,zm,zp,lo,z24,zd,zord,zeven,zv,zlo,budget,seed,
    p,pm,pS,pe,pd,plo,q,qm,pq,qe,path,qseed,qord⟩ := witnesses
  have qd : q∣2^padicValNat 2 n+1 := by
    by_contra no
    have zero : (2^padicValNat 2 n+1).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd no
    omega
  obtain ⟨allregular,win⟩ := window n hn S hS hmin hprod ha hord
  obtain ⟨large,modulus⟩ := win z p q zp z24 zd pm pd plo pq qm qe qd qord path
  obtain ⟨smallFive,sources⟩ := fork n hn S hS hmin hprod large hord three
  have oddsum : Odd (∑ u∈n.primeFactors.erase 2, (1+u^n.factorization u).factorization z) := by
    rw [seed] at budget
    obtain ⟨j,hj⟩ := zeven
    exact Nat.odd_iff.mpr (by omega)
  have parity := (Finset.odd_sum_iff_odd_card_odd _).mp oddsum
  obtain ⟨u,hu⟩ := Finset.card_pos.mp parity.pos
  obtain ⟨um,odd⟩ := Finset.mem_filter.mp hu
  by_cases multi : ∃ t∈S, t≠z ∧ t%3=2
  · exact (many n hn nsq S hS hmin hprod ha4 h4a hord three sum large allregular smallFive floor
      ⟨z,zm,zp,lo,z24,zd,zord,zeven,zv,zlo,budget,seed,p,pm,pS,pe,pd,plo,q,qm,pq,qe,
      path,qseed,qord,modulus,⟨u,um,odd⟩,multi⟩).trans (le_max_left _ _)
  · have only : ∀t∈S, t%3=2 → t=z := by
      intro t mt rem
      by_contra ne
      exact multi ⟨t,mt,ne,rem⟩
    have branches := sources z zm zp z24 zd only
    exact (single n hn nsq S hS hmin hprod ha4 h4a hord three sum large allregular smallFive floor
      ⟨z,zm,zp,lo,z24,zd,zord,zeven,zv,zlo,budget,seed,p,pm,pS,pe,pd,plo,q,qm,pq,qe,
      path,qseed,qord,modulus,⟨u,um,odd⟩,only,branches⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2
