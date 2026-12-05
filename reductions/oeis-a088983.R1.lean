import OMAStatements.S_oeis_a088983

/-!
An interval of six positive integers has a multiple of six. If every integer
in the interval has precisely two distinct prime factors, that multiple must
be 6 * 2^a * 3^b. For each position t of the multiple, the eight primes in
the sieve give obstructions depending only on a and b modulo 60. Of the
21600 residue-pair/position triples, 7698 are excluded. In 282 of the
3600 residue pairs every position is excluded. These counts describe the
explicit test; the reduction proves its validity for unrestricted exponents.
The center observation also appears in @kenja-b's desk note 445247.
-/

-- Credit: @DanielZagaynov

namespace SixIntegerRuns

private theorem reduced_power {p x : ℕ} (a : ℕ) (hp : x^60 ≡ 1 [MOD p]) :
    x^a ≡ x^(a%60) [MOD p] := by
  have h := (hp.pow (a/60)).mul_left (x^(a%60))
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using h

private theorem reduced_center (a b p : ℕ) (hp : p∈({2,3,5,7,11,13,31,61} : Finset ℕ)) :
    6*2^a*3^b ≡ 6*2^(a%60)*3^(b%60) [MOD p] := by
  by_cases pt : p=2 ∨ p=3
  · have ds : p∣6 := by rcases pt with rfl|rfl <;> decide
    exact (Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ds _) _))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ds _) _)).symm
  have hperiod : ∀ r∈({2,3,5,7,11,13,31,61} : Finset ℕ), r≠2 → r≠3 → 2^60 ≡ 1 [MOD r] ∧ 3^60 ≡ 1 [MOD r] := by decide +kernel
  have h := hperiod p hp (fun he => pt (.inl he)) (fun he => pt (.inr he))
  exact ((reduced_power a h.1).mul_left 6).mul (reduced_power b h.2)

theorem sieve {k a b t : ℕ} (center : k+t=6*2^a*3^b)
    (run : ∀ i<6, (k+i).primeFactors.card=2) : (∀ i < 6, (({2,3,5,7,11,13,31,61} : Finset ℕ).filter (fun r => (6*2^(a%60)*3^(b%60)+i)%r=t%r)).card ≤ 2) := by
  intro i hi
  apply (run i hi).le.trans'
  apply Finset.card_le_card
  intro p h
  obtain ⟨hp,test⟩ := Finset.mem_filter.mp h
  have pp : p.Prime := (by decide : ∀ p∈({2,3,5,7,11,13,31,61} : Finset ℕ), Nat.Prime p) p hp
  have nz : k+i≠0 := by
    intro he
    simpa [he] using run i hi
  apply Nat.mem_primeFactors.mpr
  refine ⟨pp,Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' t ?_),nz⟩
  have eqv := ((reduced_center a b p hp).add_right i).trans (show _ ≡ t [MOD p] from test)
  rw [←center, Nat.add_right_comm k t i] at eqv
  simpa only [zero_add] using eqv

theorem center_form {k : ℕ} (run : ∀ i<6, (k+i).primeFactors.card=2) :
    ∃ a b t : ℕ, t<6 ∧ k+t=6*2^a*3^b ∧ (∀ i < 6, (({2,3,5,7,11,13,31,61} : Finset ℕ).filter (fun r => (6*2^(a%60)*3^(b%60)+i)%r=t%r)).card ≤ 2) := by
  let t := (6-k%6)%6
  have ht : t<6 := Nat.mod_lt _ (by decide)
  have six : 6∣k+t := by dsimp [t]; omega
  have hn : k+t≠0 := by
    intro he
    simpa [he] using run t ht
  have d2 : 2∣k+t := (by decide : 2∣6).trans six
  have d3 : 3∣k+t := (by decide : 3∣6).trans six
  have p3 : Nat.Prime 3 := by decide
  have inside : ({2,3}:Finset ℕ) ⊆ (k+t).primeFactors :=
    Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨p3,d3,hn⟩))
  have equal := Finset.eq_of_subset_of_card_le inside (by rw [run t ht]; decide)
  have v2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (by simpa using d2 : 2^1∣k+t)
  have v3 := (p3.pow_dvd_iff_le_factorization hn).mp (by simpa using d3 : 3^1∣k+t)
  obtain ⟨a,ha⟩ : ∃a, (k+t).factorization 2=a+1 := ⟨_,(Nat.sub_add_cancel v2).symm⟩
  obtain ⟨b,hb⟩ : ∃b, (k+t).factorization 3=b+1 := ⟨_,(Nat.sub_add_cancel v3).symm⟩
  have center := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod,Nat.support_factorization,← equal,Finset.prod_pair (by decide : (2:ℕ)≠3),ha,hb,pow_succ,pow_succ] at center
  have eqc : k+t = 6*2^a*3^b := by rw [← center]; ring
  exact ⟨a,b,t,ht,eqc,sieve eqc run⟩

theorem listed_values {k : ℕ} (hk : k∈({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ)) : ∀ i<6, (k+i).primeFactors.card=2 := by
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> interval_cases i <;> decide +kernel

end SixIntegerRuns

namespace OMA.R_oeis_a088983_R1

def H1 : Prop :=
  ∀ a b t : ℕ, t<3 → (∀ i < 6, (({2,3,5,7,11,13,31,61} : Finset ℕ).filter (fun r => (6*2^(a%60)*3^(b%60)+i)%r=t%r)).card ≤ 2) →
    let k := 6*2^a*3^b-t
    k∉({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ) → ∃ i<6, (k+i).primeFactors.card≠2

def H2 : Prop :=
  ∀ a b t : ℕ, 3≤t → t<6 → (∀ i < 6, (({2,3,5,7,11,13,31,61} : Finset ℕ).filter (fun r => (6*2^(a%60)*3^(b%60)+i)%r=t%r)).card ≤ 2) →
    let k := 6*2^a*3^b-t
    k∉({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ) → ∃ i<6, (k+i).primeFactors.card≠2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088983.main := by
  intro h1 h2 k
  constructor
  · intro run
    obtain ⟨a,b,t,ht,center,pass⟩ := SixIntegerRuns.center_form run
    have back : 6*2^a*3^b-t=k := by omega
    by_contra absent
    have fail : ∃ i<6, (k+i).primeFactors.card≠2 := by
      by_cases early : t<3
      · simpa only [back] using (h1 a b t early pass (back ▸ absent))
      · simpa only [back] using (h2 a b t (by omega) ht pass (back ▸ absent))
    obtain ⟨i,hi,wrong⟩ := fail
    exact wrong (run i hi)
  · exact SixIntegerRuns.listed_values

end OMA.R_oeis_a088983_R1
