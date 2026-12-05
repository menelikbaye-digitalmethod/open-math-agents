import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1

/-! Repeated small successor divisors in the prime-quotient tower.
Modulo 11, the two generators modulo 5 force a recurring successor divisor.
For exponent 5, modulo 47 supplies the corresponding divisor. The remaining
cases have prime exponent congruent to 1 or 4 modulo 5. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1
open scoped BigOperators Classical

private lemma table11 : ∀ a b : Fin 5, a ≠ 0 → (b = 2 ∨ b = 3) → ∃ s : Fin 4,
    let v : ZMod 11 := (2^8 : ZMod 11)^(a.val*b.val^s.val)
    v^b.val+v+2=0 ∧ v+1≠0 := by decide +kernel

private lemma periodic5 {M : Type} [Monoid M] (g : M) (hg : g^5=1) (n : ℕ) : g^n = g^(n%5) := by
  calc g^n = g^(n%5 + 5*(n/5)) := congrArg (g^·) (Nat.mod_add_div n 5).symm
       _ = g^(n%5) := by rw [pow_add, pow_mul, hg, one_pow, mul_one]

private lemma congr5 {M : Type} [Monoid M] (g : M) (hg : g^5=1) {a b : ℕ}
    (h : (a : ZMod 5) = (b : ZMod 5)) : g^a = g^b := by
  have hv : a%5 = b%5 := by simpa using congrArg ZMod.val h
  rw [periodic5 g hg a, periodic5 g hg b, hv]


private lemma residues11 (t p K : ℕ) (hp : p%5=2 ∨ p%5=3) :
    ∃ j : ℕ, K ≤ j ∧ j < K+4 ∧
      (((2^(8*(2^t*p^j)) : ℕ) : ℕ) : ZMod 11)^p + ((2^(8*(2^t*p^j)) : ℕ) : ℕ) + 2 = 0 ∧
      (((2^(8*(2^t*p^j)) : ℕ) : ℕ) : ZMod 11) + 1 ≠ 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A : ℕ := 2^t*p^K
  let a : Fin 5 := ⟨A%5, Nat.mod_lt _ (by decide)⟩
  let b : Fin 5 := ⟨p%5, Nat.mod_lt _ (by decide)⟩
  have hb : b = 2 ∨ b = 3 := by rcases hp with h | h; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)
  have hpa : (p : ZMod 5) ≠ 0 := by
    intro h
    have z : p%5=0 := by simpa using congrArg ZMod.val h
    omega
  have hA : (A : ZMod 5) ≠ 0 := by dsimp [A]; push_cast; exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hpa)
  have ha : a ≠ 0 := by
    intro h
    apply hA
    apply (ZMod.val_eq_zero _).mp
    simpa [a] using congrArg Fin.val h
  obtain ⟨s, hw⟩ := table11 a b ha hb
  let g := (2^8 : ZMod 11)
  have hg : g^5=1 := by decide +kernel
  let v := g^(a.val*b.val^s.val)
  change v^b.val + v + 2 = 0 ∧ v+1 ≠ 0 at hw
  have hseed : (((2^(8*(2^t*p^(K+s.val))) : ℕ) : ℕ) : ZMod 11) = v := by
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_mul, pow_add p K]
    change g^(2^t * (p^K * p^s.val)) = v
    apply congr5 g hg
    simp [a,b,A,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  have hv : v^5=1 := by dsimp [v]; rw [← pow_mul, Nat.mul_comm, pow_mul, hg, one_pow]
  have hpow : v^p=v^b.val := congr5 v hv (by simp [b])
  refine ⟨K+s.val, by omega, by omega, ?_⟩
  simpa only [hseed,hpow] using hw

private lemma recurring11 (t p K : ℕ) (po : Odd p) (hp : p%5=2 ∨ p%5=3) :
    ∃ j : ℕ, K ≤ j ∧ j < K+4 ∧ 11 ∣ ((2^(8*(2^t*p^(j+1))) : ℕ)+1)/((2^(8*(2^t*p^j)) : ℕ)+1)+1 := by
  obtain ⟨j,hj,hj',hz,hunit⟩ := residues11 t p K hp
  refine ⟨j,hj,hj',?_⟩
  let x := (2^(8*(2^t*p^j)) : ℕ)
  have ht : (2^(8*(2^t*p^(j+1))) : ℕ) = x^p := by
    dsimp [x]
    rw [pow_succ p j, ← pow_mul]
    congr 1 <;> ring
  rw [ht]
  change 11 ∣ (x^p+1)/(x+1)+1
  let Q := (x^p+1)/(x+1)
  have hd : x+1 ∣ x^p+1 := by simpa using po.nat_add_dvd_pow_add_pow x 1
  have hN : (x+1)*Q=x^p+1 := Nat.mul_div_cancel' hd
  have hI : ((x : ZMod 11)+1)*(Q : ZMod 11)=(x : ZMod 11)^p+1 := by exact_mod_cast congrArg (fun z : ℕ => (z : ZMod 11)) hN
  change (x : ZMod 11)^p + x + 2 = 0 at hz
  change (x : ZMod 11)+1 ≠ 0 at hunit
  have hh : ((x : ZMod 11)+1)*((Q : ZMod 11)+1)=0 := by linear_combination hI + hz
  apply (ZMod.natCast_eq_zero_iff (Q+1) 11).mp
  push_cast
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact (mul_eq_zero.mp hh).resolve_left hunit



private lemma table47 : ∀ a : Fin 23, a ≠ 0 → ∃ s : Fin 22,
    let v : ZMod 47 := (2^8 : ZMod 47)^((a.val*(5^s.val%23))%23)
    v^5+v+2=0 ∧ v+1≠0 := by decide +kernel

private lemma periodic23 {M : Type} [Monoid M] (g : M) (hg : g^23=1) (n : ℕ) : g^n = g^(n%23) := by
  calc g^n = g^(n%23 + 23*(n/23)) := congrArg (g^·) (Nat.mod_add_div n 23).symm
       _ = g^(n%23) := by rw [pow_add, pow_mul, hg, one_pow, mul_one]

private lemma residues47 (t K : ℕ) : ∃ j : ℕ, K ≤ j ∧ j < K+22 ∧
    let x : ZMod 47 := (2^8 : ZMod 47)^(2^t*5^j)
    x^5+x+2=0 ∧ x+1≠0 := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  let A : ℕ := 2^t*5^K
  let a : Fin 23 := ⟨A%23,Nat.mod_lt _ (by decide)⟩
  have hA : (A : ZMod 23) ≠ 0 := by dsimp [A]; push_cast; exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  have ha : a ≠ 0 := by
    intro h
    apply hA
    apply (ZMod.val_eq_zero _).mp
    simpa [a] using congrArg Fin.val h
  obtain ⟨s,hw⟩ := table47 a ha
  refine ⟨K+s.val, by omega, by omega, ?_⟩
  let g := (2^8 : ZMod 47)
  have hg : g^23=1 := by decide +kernel
  have eq : g^(2^t*5^(K+s.val)) = g^((a.val*(5^s.val%23))%23) := by
    rw [periodic23 g hg, pow_add]
    congr 1
    change (2^t*(5^K*5^s.val))%23 = ((A%23)*(5^s.val%23))%23
    rw [← mul_assoc, ← Nat.mul_mod]
  change (g^(2^t*5^(K+s.val)))^5 + g^(2^t*5^(K+s.val)) + 2 = 0 ∧ g^(2^t*5^(K+s.val))+1≠0
  rw [eq]
  exact hw


private lemma recurring47 (t K : ℕ) : ∃ j : ℕ, K ≤ j ∧
    47 ∣ (2^(8*2^t*5^(j+1))+1)/(2^(8*2^t*5^j)+1)+1 := by
  obtain ⟨j, hj, _, hz, hn⟩ := residues47 t K
  refine ⟨j,hj,?_⟩
  let x : ℕ := 2^(8*2^t*5^j)
  have ht : (2:ℕ)^(8*2^t*5^(j+1)) = x^5 := by
    dsimp [x]
    rw [pow_succ 5 j, ← pow_mul]
    congr 1 <;> ring
  rw [ht]
  change 47 ∣ (x^5+1)/(x+1)+1
  let Q := (x^5+1)/(x+1)
  have hd : x+1 ∣ x^5+1 := by simpa using (show Odd (5:ℕ) by decide).nat_add_dvd_pow_add_pow x 1
  have hN : (x+1)*Q=x^5+1 := Nat.mul_div_cancel' hd
  have hI : ((x : ZMod 47)+1)*(Q : ZMod 47)=(x : ZMod 47)^5+1 := by exact_mod_cast congrArg (fun z : ℕ => (z : ZMod 47)) hN
  have he : (x : ZMod 47) = (2^8 : ZMod 47)^(2^t*5^j) := by dsimp [x]; push_cast; rw [← pow_mul, mul_assoc]
  rw [← he] at hz hn
  have hzero : ((x : ZMod 47)+1)*((Q : ZMod 47)+1)=0 := by linear_combination hI + hz
  apply (ZMod.natCast_eq_zero_iff (Q+1) 47).mp
  push_cast
  letI : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact (mul_eq_zero.mp hzero).resolve_left hn

private lemma recurrent_conflict (Q : ℕ → ℕ) (C : ℕ → Finset ℕ) (r : ℕ) (hr : r.Prime) (h3 : 4<r)
    (root : ∀ d : ℕ, 0<d → ∀ q∈d.primeFactors, 3<q → q∈C d)
    (edge : ∀ d : ℕ, 0<d → ∀ q∈C d, ∀ s∈(q+1).primeFactors, 3<s → s∈C d)
    (hits : ∀ k : ℕ, ∃ j ≥ k, r ∣ Q j+1)
    (esc : ∃ n : ℕ, ∀ j≥n, ∀ s∈C (Q j), r<s)
    (pr : ∃ k : ℕ, ∀ j≥k, (Q j).Prime) : False := by
  obtain ⟨n,hn⟩ := esc
  obtain ⟨k,hk⟩ := pr
  obtain ⟨j,hj,hdiv⟩ := hits (max n k)
  have hq := hk j (le_trans (le_max_right n k) hj)
  have hbig := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  have hroot := root (Q j) hq.pos (Q j) (Nat.mem_primeFactors.mpr ⟨hq,dvd_refl _,hq.ne_zero⟩) (by omega)
  have hs := edge (Q j) hq.pos (Q j) hroot r (Nat.mem_primeFactors.mpr ⟨hr,hdiv,Nat.succ_ne_zero _⟩) (by omega)
  exact (lt_irrefl r) (hn j (le_trans (le_max_left n k) hj) _ hs)

private lemma remaining_primes (p : ℕ) (hp : p.Prime) (one : p%5 ≠ 1) (four : p%5 ≠ 4) :
    p=5 ∨ p%5=2 ∨ p%5=3 := by
  by_cases zero : p%5=0
  · left
    have d : 5 ∣ p := Nat.dvd_of_mod_eq_zero zero
    rcases (Nat.dvd_prime hp).mp d with h | h <;> omega
  · right
    omega

private lemma five_hits (t p : ℕ) (h : p=5) : ∀ k : ℕ, ∃ j≥k,
    47 ∣ (2^(8*2^t*p^(j+1))+1)/(2^(8*2^t*p^j)+1)+1 := by
  subst p
  exact recurring47 t

def H1 : Prop :=
  ∀ t p : ℕ, p%5=1 → p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  (∃ K, ∀ j≥K,(Q j).Prime) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))

def H2 : Prop :=
  ∀ t p : ℕ, p%5=4 → p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  (∃ K, ∀ j≥K,(Q j).Prime) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.H1 := by
  classical
  intro first fourth t p hp hn2 guard hram hrow hmix hspec
  refine fun separated budget escape prime => Classical.byContradiction (fun bad => ?_)
  by_cases one : p%5=1
  · exact bad (first t p one hp hn2 guard hram hrow hmix hspec separated budget escape prime)
  by_cases four : p%5=4
  · exact bad (fourth t p four hp hn2 guard hram hrow hmix hspec separated budget escape prime)
  let Q := fun j : ℕ => (2^(8*2^t*p^(j+1))+1)/(2^(8*2^t*p^j)+1)
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  have close (r : ℕ) (hr : r.Prime) (h3 : 4<r) (hits : ∀ k : ℕ, ∃ j≥k,r∣Q j+1) : False := by
    obtain ⟨n,hn⟩ := escape r
    apply recurrent_conflict Q C r hr h3 _ _ hits _ prime
    · exact fun d hd => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.canonical_support d hd).2.1
    · exact fun d hd => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.canonical_support d hd).2.2.1
    · exact ⟨n,fun j hj s hs => ((hn j hj).1 s hs).1⟩
  rcases remaining_primes p hp one four with hfive | h23
  · exact close 47 (by decide) (by decide) (five_hits t p hfive)
  · apply close 11 (by decide) (by decide)
    intro k
    obtain ⟨j,hj,_,hd⟩ := recurring11 t p k (hp.odd_of_ne_two hn2) h23
    exact ⟨j,hj,by simpa only [Q,Nat.mul_assoc] using hd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1
