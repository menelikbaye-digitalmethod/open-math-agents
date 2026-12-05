import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

/-! Split the residual primes according to divisibility of their shifts by three.
The fixed-product argument follows the sibling reduction R10.H1.R2. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter fun q => ¬ 3 ∣ q+1).card ≤ K

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 3) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter fun q => 3 ∣ q+1).card ≤ 4

def H3 : Prop :=
  ∀ (k : ℕ) (r : ℚ), {T : Finset ℕ | T.card ≤ k ∧ (∀ q ∈ T, 0 < q) ∧
    ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}.Finite

lemma insert_binary {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q)) :
    (∏ q ∈ insert (2^a) P, (1+1/(q:ℚ))) = 1565001/1048576 := by
  have outside : 2^a ∉ P := by
    intro h
    exact (hp _ h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp _ h).1).mp
      (dvd_pow_self 2 ha.ne')).symm
  rw [Finset.prod_insert outside, Core3139Seed.mass_add_inv (fun q h => (hp q h).1.pos),
    Core3139Seed.residual_mass_exact (fun q h => (hp q h).1.pos) E, Nat.cast_pow, Nat.cast_ofNat]
  have hx : (0:ℚ) < 2^a := by positivity
  field_simp
  ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H1 := by
  rintro ⟨K, bound⟩ charge finiteProducts
  have finite := finiteProducts (K+4+1) (1565001/1048576)
  apply (finite.biUnion fun T _ => T.finite_toSet.image (fun n : ℕ => n.factorization 2)).subset
  rintro a ⟨odd, prime, low, avoid, S, _, _, primeS, balance⟩
  have pos : 0 < a := by omega
  obtain ⟨ps,ex,E⟩ := Core42255027.balance_of_test pos primeS balance
  have primeS' (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139 := by
    have avoid := ex p h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at avoid
    exact ⟨(ps p h).1,(ps p h).2,avoid⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,pr,en,eo,_⟩ := Core3139Seed.residual pos primeS' E
  have hp (q : ℕ) (h : q ∈ P) : q.Prime ∧ q ≠ 2 := ⟨(pr q h).1,(pr q h).2.1⟩
  have good (q : ℕ) (h : q ∈ P) :
      q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨pp,h2,h3,h139,other⟩ := pr q h
    refine ⟨pp,?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at other ⊢
    tauto
  have hfree := bound a P odd prime low avoid good en
  have hpaid := charge a P (fun q h => ⟨(pr q h).1,(pr q h).2.2.1⟩) en
  have partition := Finset.card_filter_add_card_filter_not (s := P) (fun q => 3 ∣ q+1)
  have count : P.card ≤ K+4 := by omega
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨insert (2^a) P, ⟨(Finset.card_insert_le _ _).trans (Nat.add_le_add_right count 1), ?_,
    insert_binary pos hp en⟩, 2^a, Finset.mem_insert_self _ _, ?_⟩
  · intro q h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Nat.two_pow_pos _
    · exact (hp q h).1.pos
  · simp [Nat.prime_two.factorization_pow]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2
