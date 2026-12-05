import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1

/-! A long dyadic path can meet the shifted multiples of a repeated odd prime
only at its starting point. Pruning the path concentrates the remaining hits
on a disjoint path. The finite forest argument extends futurum-dev note 276180.
The path cover and valuation charge are from futurum-dev PRs 52476 and 46349. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ (P M : Finset ℕ) (f : ℕ → ℕ) (k W D : ℕ), M ⊆ P →
    (∀ c∈P, ∀ p∈P, c ∣ p+1 → c<p) →
    (∀ c∈P, ∀ p∈P, ∀ q∈P, c ∣ p+1 → c ∣ q+1 → p=q) →
    (P.filter (fun p => ∀ c∈P, ¬c ∣ p+1)).card ≤ W →
    (∀ i ≤ k, f i ∈ P) → (∀ i < k, f i ∣ f (i+1)+1) →
    (∀ i < k, f (i+1) ∉ M) →
    (∀ (g : ℕ → ℕ) (l : ℕ), (∀ j ≤ l, g j ∈ P) →
      (∀ j < l, g j ∣ g (j+1)+1) → (∀ i ≤ k, ∀ j ≤ l, f i ≠ g j) →
      (((range (l+1)).image g) ∩ M).card ≤ D) →
    M.card ≤ 1+(W+1)*D

def H2 : Prop :=
  ∀ q B W : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) → (∀ i < k, ∃ t : ℕ, f (i+1)+1 = f i * 2^t) →
    ∀ r∈S, D < n.factorization r → ∀ (g : ℕ → ℕ) (l : ℕ),
    (∀ j ≤ l, g j ∈ P) → (∀ j < l, g j ∣ g (j+1)+1) →
    (∀ i ≤ k, ∀ j ≤ l, f i ≠ g j) →
    min k (((range (l+1)).image g).filter (fun p => r ∣ p+1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1.H2 := by
  classical
  intro prune companion q B W
  obtain ⟨D,bound⟩ := companion q B W
  let A := 1+(W+1)*D
  have da : D ≤ A := by dsimp [A]; nlinarith
  refine ⟨A,?_⟩
  intro n hn S hS three qq diff table core
  let P := (n.primeFactors.erase 2).filter (fun z => z ∉ S)
  intro _ width f k pre dyadic long r hr
  let M := P.filter (fun p => r ∣ p+1)
  obtain ⟨rp,odd,_⟩ := (hS r).mp hr
  have elem (p : ℕ) (hp : p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨mem,notS⟩ := mem_filter.mp hp
    obtain ⟨off,pn⟩ := mem_erase.mp mem
    have prime := Nat.prime_of_mem_primeFactors pn
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
    have small : ¬ 2 ≤ n.factorization p := fun h => notS ((hS p).mpr
      ⟨prime,off,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact ⟨pn,prime,off,by omega⟩
  by_cases low : n.factorization r ≤ D
  · exact ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.simple_charge hn rp odd P (fun p h => ⟨(elem p h).1,(elem p h).2.2.2⟩)).trans low).trans da
  have rise (c : ℕ) (hc : c∈P) (p : ℕ) (hp : p∈P) (dvd : c ∣ p+1) : c<p := by
    have ec := elem c hc
    have ep := elem p hp
    have z := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le ec.2.1 ec.2.2.1 ep.2.1 ep.2.2.1 dvd
    have := ec.2.1.two_le
    omega
  apply prune P M f k W D (filter_subset _ _) rise
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.simple_unique hn hS) width pre
  · intro i hi
    obtain ⟨t,ht⟩ := dyadic i hi
    exact ⟨2^t,ht⟩
  · intro i hi marked
    obtain ⟨t,ht⟩ := dyadic i hi
    have d := (mem_filter.mp marked).2
    rw [ht] at d
    rcases rp.dvd_mul.mp d with d|d
    · have he := (Nat.prime_dvd_prime_iff_eq rp (elem _ (pre i hi.le)).2.1).mp d
      exact (mem_filter.mp (pre i hi.le)).2 (he ▸ hr)
    · exact odd ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  · intro g l hg eg sep
    have val := bound n hn S hS three qq diff table core width f k pre dyadic r hr
      (by omega) g l hg eg sep
    have sub : ((range (l+1)).image g) ∩ M ⊆ ((range (l+1)).image g).filter (fun p => r∣p+1) :=
      fun p hp => mem_filter.mpr ⟨(mem_inter.mp hp).1,(mem_filter.mp (mem_inter.mp hp).2).2⟩
    exact (card_le_card sub).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1_H2_R1
