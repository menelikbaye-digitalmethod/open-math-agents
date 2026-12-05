import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3

/-! Reduction of the odd eleventh-power-core exponent to a composite exclusion and two prime-seed cases. Credit: @ryansolves. The accompanying composite exclusion extends the divisor-stage proofs of @wtho704 and @CataP97. -/

/-! Every large prime divisor of a prime binary seed is 1 modulo twice the exponent. -/
namespace OddPrimeRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 three_dvd_two_pow_add_one)

theorem progression {p r : ℕ} (pp : p.Prime) (po : Odd p) (rp : r.Prime) (rl : 3<r)
    (dvd : r∣2^p+1) : 2*p∣r-1 ∧ 2*p+1≤r := by
  letI : Fact r.Prime := ⟨rp⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have minus : (2:ZMod r)^p = -1 := eq_neg_of_add_eq_zero_left zero
  have power : (4:ZMod r)^p=1 := by
    rw [show (4:ZMod r)=2*2 by norm_num,mul_pow,minus]
    ring
  have dv := orderOf_dvd_of_pow_eq_one power
  have ord : orderOf (4:ZMod r)=p := by
    rcases (Nat.dvd_prime pp).mp dv with one|eq
    · have h := orderOf_eq_one_iff.mp one
      have c : (3:ZMod r)=0 := by linear_combination h
      have dr : r∣3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using c)
      have := Nat.le_of_dvd (by decide : 0<3) dr
      omega
    · exact eq
  have nonzero : (4:ZMod r)≠0 := by
    intro h
    rw [h,zero_pow pp.ne_zero] at power
    exact zero_ne_one power
  have dp : p∣r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero
  have ro:=Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp po; omega)
  have both:=cop.mul_dvd_of_dvd_of_dvd (by omega : 2∣r-1) dp
  have lo:=Nat.le_of_dvd (by omega : 0<r-1) both
  exact ⟨both,by omega⟩

theorem payer {p : ℕ} (pp : p.Prime) (po : Odd p) (res : p%6=5) :
    ∃ r∈(2^p+1).primeFactors.filter (3<·), r%3=2 ∧ 2*p+1≤r := by
  have period : 2^p%9=5 := by
    conv_lhs => rw [←Nat.mod_add_div p 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6),res]
    norm_num
  obtain ⟨m,hm⟩:=three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
  have ss : (2^p+1)%9=6 := by rw [Nat.add_mod,period]
  have rd : m%3=2 := by omega
  obtain ⟨r,rp,rm,r3⟩:=exists_prime_mod3 _ rd
  have dr : r∣2^p+1 := hm ▸ dvd_mul_of_dvd_right rm 3
  have two : ¬2∣2^p+1 := by have h : 2∣2^p := dvd_pow_self 2 pp.ne_zero; omega
  have rl : 3<r := by
    have := rp.two_le
    by_contra! h
    have e : r=2 := by omega
    exact two (e ▸ dr)
  exact ⟨r,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,dr,by positivity⟩,rl⟩,
    r3,(progression pp po rp rl dr).2⟩

end OddPrimeRoots

/-! The remaining odd binary exponent is prime. Split its seed according to whether a large root pays a factor of three. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3 (primes_in_support)

/-- Composite exponents cannot pass the small-divisor sieve and the stripped product identity. -/
def H1 : Prop :=
  ∀ a : ℕ, 262≤a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q) →
    (∀ d : ℕ, 1≤d → d≤400 → d∉({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}:Finset ℕ) →
      a%(2*d)≠d) → a.Prime

/-- Uniformly bound prime exponents whose seed roots above three are all one modulo three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, 401≤p → p.Prime → p%6=1 →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    3≤roots.card → (∀r∈roots, 2*p∣r-1 ∧ r%3=1) → p≤B

/-- Uniformly bound prime exponents with a seed root at least twice the exponent plus one
whose successor supplies a factor of three. Every seed root lies in the same progression. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, 401≤p → p.Prime →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    3≤roots.card → (∀r∈roots,2*p∣r-1) → (∃r∈roots,2*p+1≤r ∧ 3∣r+1) → p≤B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.H2 := by
  rintro composite ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 400 (max B C),?_⟩
  intro a large ho roots Q dis eleven E sieve _count nr
  by_cases small : a≤400
  · exact small.trans (le_max_left _ _)
  have big : 401≤a := by omega
  have pp := composite a large ho dis E sieve
  have info (r : ℕ) (h : r∈roots) : r.Prime ∧ 3<r ∧ r∣2^a+1 := by
    obtain ⟨pf,gt⟩:=Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors pf,gt,Nat.dvd_of_mem_primeFactors pf⟩
  have progress (r : ℕ) (h : r∈roots) := OddPrimeRoots.progression pp ho (info r h).1 (info r h).2.1 (info r h).2.2
  by_cases has : ∃r∈roots,r%3=2
  · obtain ⟨r,mem,res⟩:=has
    have bound:=hC a big pp dis eleven E nr (fun r h => (progress r h).1)
      ⟨r,mem,(progress r mem).2,by omega⟩
    exact bound.trans ((le_max_right B C).trans (le_max_right _ _))
  · have good (r : ℕ) (h : r∈roots) : r%3=1 := by
      have data:=info r h
      have nd : ¬3∣r := fun d => by
        have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three data.1).mp d
        omega
      have ne : r%3≠2 := fun hr => has ⟨r,h,hr⟩
      omega
    have mod6 : a%6=1 := by
      have not5 (h:a%6=5) : False := by
        obtain ⟨r,hr,res,_⟩:=OddPrimeRoots.payer pp ho h
        exact has ⟨r,hr,res⟩
      have odd:=Nat.odd_iff.mp ho
      have nd : ¬3∣a := fun d => by have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d; omega
      have parity := (Nat.mod_mod_of_dvd a (by decide : 2∣6)).trans odd
      have third := Nat.mod_mod_of_dvd a (by decide : 3∣6)
      have nz : a%3≠0 := fun h => nd (Nat.dvd_of_mod_eq_zero h)
      have lim := Nat.mod_lt a (by decide : 0<6)
      have residues : ∀ x : Fin 6, x.val%2=1 → x.val%3≠0 → x.val≠5 → x.val=1 := by decide
      exact residues ⟨a%6,lim⟩ parity (fun z => nz (third.symm.trans z)) not5
    have bound:=hB a big pp mod6 dis eleven E nr (fun r h => ⟨(progress r h).1,good r h⟩)
    exact bound.trans ((le_max_left B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3
