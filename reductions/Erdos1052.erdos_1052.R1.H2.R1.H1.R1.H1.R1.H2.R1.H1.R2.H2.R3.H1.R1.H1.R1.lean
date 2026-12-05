import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1

/-!
For every divisor t of k, the smaller binary seed divides the actual seed.
Its prime successors and those of the fixed component 3^11 must fit inside
one set of simple odd primes. In their combined product no prime above
three can occur twice, and the exponent at three is at most eleven.

For example t=11 forces 2796203 through the divisor 23 of 2^11-1.
The successor chain 2796203, 5419, 271 then contributes a factor 17.
The independent chain from 3^11+1 through 67 also contributes 17.
Thus this test can eliminate an entire family before considering m.

The first remaining question allows the bound to depend on a fixed small
prime divisor of the index. A finite supremum makes those bounds uniform.
The second question only concerns indices with no small prime divisor.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R3.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R3.H1.R1.H1
-- Credit: @djinyus

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H1_R1

theorem seed_transfer {h k s z a : ℕ} (hk : h ∣ k) (hs : s ∣ 2^h-1)
    (hz : z ∣ 2^s+1) (ha : a+1=2^k) (hpos : 0 < k) : z ∣ 2^a+1 := by
  have hd : s ∣ a := by
    have hd := hs.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hk)
    simpa only [← ha, Nat.add_sub_cancel] using hd
  have ho : Odd a := by
    have := dvd_pow_self 2 hpos.ne'
    rw [← ha] at this
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨l, hl⟩ := hd
  have hlodd : Odd l := Nat.Odd.of_mul_right (hl ▸ ho)
  rw [hl, pow_mul]
  exact hz.trans (by simpa using hlodd.nat_add_dvd_pow_add_pow (x := 2^s) (y := 1))

theorem simple_exp {m : ℕ} (hn : m ≠ 0)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p=3)
    {b : ℕ} (hb : b ∈ m.primeFactors) (hb2 : b ≠ 2) (hb3 : b ≠ 3) :
    m.factorization b = 1 := by
  have hp := Nat.prime_of_mem_primeFactors hb
  have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hb)
  by_contra h
  exact hb3 ((hs b).mp ⟨hp,hb2,(hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)

theorem seed_budget {m a k t : ℕ} (hn : m ≠ 0)
    (prodEq : (m.primeFactors.prod fun b => 1 + b ^ m.factorization b) = 2*m)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p=3)
    (ha : m.factorization 2 = a) (ha3 : m.factorization 3 = 11)
    (hk : a+1=2^k) (hkpos : 1 < k) (ht : t ∣ k) :
    ∃ P : Finset ℕ, (∀ b ∈ P, b.Prime ∧ 3 < b) ∧
      ∀ d : ℕ, d = (2^(2^t-1)+1) * (3^11+1) * (P.prod fun b => b+1) →
      ¬ 3^12 ∣ d ∧ ∀ r : ℕ, r.Prime → 3 < r → r ∣ d → r ∈ P ∧ ¬ r^2 ∣ d := by
  let P := m.primeFactors.filter (fun b => b ≠ 2 ∧ b ≠ 3)
  have memP {b : ℕ} (h : b ∈ P) := Finset.mem_filter.mp h
  have small {b : ℕ} (h : b ∈ P) : b.Prime ∧ 3 < b := by
    have p := Nat.prime_of_mem_primeFactors (memP h).1
    have := p.two_le
    have := (memP h).2
    exact ⟨p,by omega⟩
  refine ⟨P,fun b hb => small hb,?_⟩
  intro d hd
  have a_pos : 0 < a := by
    have : 2^1 < (2:ℕ)^k := Nat.pow_lt_pow_right (by decide) hkpos
    omega
  have bm (b : ℕ) (h : m.factorization b ≠ 0) : b ∈ m.primeFactors :=
    Finsupp.mem_support_iff.mpr h
  have two := bm 2 (by omega)
  have three := bm 3 (by omega)
  have sub : insert 2 (insert 3 P) ⊆ m.primeFactors := by
    simp only [Finset.insert_subset_iff]
    exact ⟨two,three,Finset.filter_subset _ _⟩
  let F := fun b => 1 + b ^ m.factorization b
  have dvd := Finset.prod_dvd_prod_of_subset _ _ F sub
  have not2 : 2 ∉ insert 3 P := by simp [P]
  have not3 : 3 ∉ P := by simp [P]
  rw [Finset.prod_insert not2,Finset.prod_insert not3] at dvd
  have pe : P.prod F = P.prod (fun b => b+1) := by
    apply Finset.prod_congr rfl
    intro b hb
    simp [F,simple_exp hn hs (memP hb).1 (memP hb).2.1 (memP hb).2.2,Nat.add_comm]
  rw [pe] at dvd
  change (1+2^m.factorization 2)*((1+3^m.factorization 3)*_) ∣
    m.primeFactors.prod (fun b => 1+b^m.factorization b) at dvd
  rw [ha,ha3,prodEq,Nat.add_comm 1 (2^a),← Nat.mul_assoc] at dvd
  have seed : 2^(2^t-1)+1 ∣ 2^a+1 :=
    seed_transfer ht (dvd_refl _) (dvd_refl _) hk (by omega)
  have ddiv : d ∣ 2*m := by
    rw [hd]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul seed (dvd_refl _)) (dvd_refl _)).trans dvd
  have threeBound : ¬ 3^12 ∣ 2*m := by
    intro h
    have hm := ((show Nat.Coprime 3 2 by decide).pow_left 12).dvd_of_dvd_mul_left h
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp hm
    omega
  refine ⟨fun h => threeBound (h.trans ddiv),?_⟩
  intro r rp rb rd
  have cop : r.Coprime 2 := (Nat.coprime_primes rp Nat.prime_two).mpr (by omega)
  have rm := cop.dvd_of_dvd_mul_left (rd.trans ddiv)
  exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rm,hn⟩,by omega,by omega⟩,
    fun sq => (by have := (hs r).mp ⟨rp,by omega,(cop.pow_left 2).dvd_of_dvd_mul_left (sq.trans ddiv)⟩; omega)⟩

def H1 : Prop := ∀ t : ℕ, ∃ K : ℕ, ∀ k m a : ℕ, t.Prime → t ≤ 2^55 → (∃ P : Finset ℕ, (∀ b ∈ P, b.Prime ∧ 3 < b) ∧
    ∀ d : ℕ, d = (2^(2^t-1)+1) * (3^11+1) * (P.prod fun b => b+1) →
    ¬ 3^12 ∣ d ∧ ∀ r : ℕ, r.Prime → 3 < r → r ∣ d → r ∈ P ∧ ¬ r^2 ∣ d) →
   a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (¬∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    t ∣ k → k≤K

def H2 : Prop := ∃ K : ℕ, ∀ k m a : ℕ, a=padicValNat 2 m → 59<k → (2^(2^k)+1 : ℕ).Prime →
    Erdos1052.IsUnitaryPerfect m → (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) →
    m.factorization 3=11 → m.factorization (2^(2^k)+1)=0 → a+1=2^k →
    (∀j∈({4,6,10,14,21,22,29,46,55,69,82,91,94,106,117,119,121,131,166,183,194,226,303,375,411,443}:Finset ℕ),¬j∣k) →
    (¬∃z w : ℕ,z.Prime ∧ w.Prime ∧ z≠w ∧ z∣2^a+1 ∧ w∣2^a+1 ∧ 3∣z+1 ∧ 3∣w+1 ∧ 2^55≤z ∧ 2^55≤w) →
    (¬∃t : ℕ,t.Prime ∧ t∣k ∧ t≤2^55) →
    (∃ P : Finset ℕ, (∀ b ∈ P, b.Prime ∧ 3 < b) ∧
    ∀ d : ℕ, d = (2^(2^k-1)+1) * (3^11+1) * (P.prod fun b => b+1) →
    ¬ 3^12 ∣ d ∧ ∀ r : ℕ, r.Prime → 3 < r → r ∣ d → r ∈ P ∧ ¬ r^2 ∣ d) →
    ((∀r : ℕ,r.Prime → r∣(2^a+1)/3 → r%3=1) ∧
        ∃r w : ℕ,r.Prime ∧ r∣(2^a+1)/3 ∧ r%24=19 ∧ 2^55<r ∧ w.Prime ∧
          w∣(r+1)/4 ∧ w%3=2 ∧ r∣m ∧ w∣m) → k≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1.H1 := by
  classical
  intro hsmall hrough
  unfold H1 at hsmall
  choose B hB using hsmall
  obtain ⟨C,hC⟩ := hrough
  refine ⟨max ((Finset.range (2^55+1)).sup B) C,?_⟩
  intro k m a ha hk hp hm hs h3 hf he hlist hpair hcases
  have fa : m.factorization 2 = a := by
    rw [ha,Nat.factorization_def _ Nat.prime_two]
  have budget := fun (t : ℕ) (ht : t ∣ k) =>
    seed_budget hm.2.ne' (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hm)
      hs fa h3 he (by omega) ht
  by_cases sm : ∃ t : ℕ, t.Prime ∧ t ∣ k ∧ t ≤ 2^55
  · obtain ⟨t,tp,td,tl⟩ := sm
    have bound := hB t k m a tp tl (budget t td) ha hk hp hm hs h3 hf he hlist hpair td
    have tm : t ∈ Finset.range (2^55+1) := Finset.mem_range.mpr (by omega)
    exact bound.trans ((Finset.le_sup tm).trans (le_max_left _ _))
  · exact (hC k m a ha hk hp hm hs h3 hf he hlist hpair sm (budget k (dvd_refl _))
      (hcases.resolve_left sm)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H1_R1_H1_R1
