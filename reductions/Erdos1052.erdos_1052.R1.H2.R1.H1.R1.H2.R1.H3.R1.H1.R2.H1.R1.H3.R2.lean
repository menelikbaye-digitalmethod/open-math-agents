import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
import Mathlib
/-! In the odd sole-repeated-five branch, exclude 11,19,29,53 from a,
raise the binary seed index to 83 and its prime floor to 997, and exclude
the classes 10 and 14 modulo 16. Two uniform-bound cases remain open.
The balance facts and hK5/setup helpers are from the registered ancestors
of PR51255. The Sophie-Germain factorization supplies the new block tests. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem hK5 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) := fun c hc h =>
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem setup {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ n.factorization 5) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 5 ^ n.factorization 5 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [← Nat.factorization_def n Nat.prime_two]
  exact ⟨hP, by simp, E⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma phase_seed {a c : ℕ} (h : a%(2*c)=c) : 2^c+1 ∣ 2^a+1 := by
  have he : a=c*(2*(a/(2*c))+1) := by
    calc
      a = a%(2*c)+(2*c)*(a/(2*c)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [h]; ring
  have ho : Odd (2*(a/(2*c))+1) := ⟨a/(2*c),by ring⟩
  rw [he]
  simpa only [pow_mul,one_pow] using ho.nat_add_dvd_pow_add_pow (2^c) 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma four_phases {a d : ℕ} (ha : a%4=2)
    (hd : d∈({11,19,29,53}:Finset ℕ)) (dv : d∣a) : a%(4*d)=2*d := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma bad_seed_block {a B : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q∣2^a+1 → q∈P)
    (no3 : ∀ q∈P, ¬3∣q+1)
    (B3 : B%3=2) (B2 : ¬2∣B) (B5 : ¬5∣B) (Bs : B∣2^a+1) : False := by
  obtain ⟨q,qp,qd,q3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 B B3
  have q2 : q≠2 := by intro e; exact B2 (e ▸ qd)
  have q5 : q≠5 := by intro e; exact B5 (e ▸ qd)
  have qP := seed q qp q2 q5 (qd.trans Bs)
  have div3 : 3∣q+1 := by omega
  exact no3 q qP div3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem extra_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (heodd : Odd (n.factorization 5)) (ha4 : padicValNat 2 n %4=2)
    (h13 : 13∣n) :
    ∀ d∈({11,19,29,53}:Finset ℕ), ¬d∣padicValNat 2 n := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({5}:Finset ℕ))
  obtain ⟨hP,h5P,E⟩ := setup hn hiff
  obtain ⟨closed,seed,unique,_,_,_,_,fromK⟩ := facts hP (hK5 e) E
  have h3K : 3∣1+5^e := (by decide : 3∣5+1).trans
    (by simpa only [Nat.add_comm,one_pow] using heodd.nat_add_dvd_pow_add_pow 5 1)
  have no3 : ∀ p∈P, ¬3∣p+1 := fromK 3 (by norm_num) (by norm_num) (by decide) h3K
  have seedP : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q∣2^a+1 → q∈P := by
    intro q qp q2 q5 hd
    exact seed q qp q2 (by simpa using q5) hd
  have mem (q : ℕ) (qp : q.Prime) (q2 : q≠2) (q5 : q≠5) (qn : q∣n) : q∈P := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩⟩,?_⟩
    simpa using q5
  have m13 := mem 13 (by norm_num) (by decide) (by decide) h13
  intro d hd dv
  have phase := four_phases ha4 hd dv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · have sd : 2113∣2^a+1 := (by decide : 2113∣2^22+1).trans (phase_seed phase)
    have qm := seedP 2113 (by norm_num) (by decide) (by decide) sd
    have clash := unique 7 (by norm_num) (by decide) (by decide)
      2113 qm 13 m13 (by decide) (by decide)
    norm_num at clash
  · have sd : 229∣2^a+1 := (by decide : 229∣2^38+1).trans (phase_seed phase)
    have qm := seedP 229 (by norm_num) (by decide) (by decide) sd
    have m23 := closed 23 (by norm_num) (by decide) (by decide) 229 qm (by decide)
    exact no3 23 m23 (by decide)
  · exact bad_seed_block seedP no3 (B:=536903681) (by decide) (by decide) (by decide)
      ((by decide : 536903681∣2^58+1).trans (phase_seed phase))
  · exact bad_seed_block seedP no3 (B:=9007199388958721) (by decide) (by decide) (by decide)
      ((by decide : 9007199388958721∣2^106+1).trans (phase_seed phase))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma sophie_identity (u : ℕ) (hu : Odd u) :
    (2^u+1-2^((u+1)/2))*(2^u+1+2^((u+1)/2))=2^(2*u)+1 := by
  let k := (u+1)/2
  let x := 2^u
  let y := 2^k
  obtain ⟨t,ht⟩ := hu
  have hk : k+k=u+1 := by dsimp [k]; omega
  have hku : k≤u := by dsimp [k]; omega
  have yle : y≤x := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hku
  have rel : (x+1-y)+y=x+1 := Nat.sub_add_cancel (by omega)
  have sq : y*y=2*x := by
    dsimp [y,x]
    rw [←pow_add,hk,pow_succ]
    ring
  have xx : x*x=2^(2*u) := by
    dsimp [x]
    rw [←pow_add]
    congr 1
    omega
  have mulrel := congrArg (fun z : ℕ => z*(x+1+y)) rel
  change (x+1-y)*(x+1+y)=2^(2*u)+1
  nlinarith [mulrel,sq,xx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma impossible_ten (j : ℕ) {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q∣2^(16*j+10)+1 → q∈P)
    (no3 : ∀ q∈P, ¬3∣q+1) : False := by
  let x := 2^(8*j+5)
  let y := 2^(4*j+3)
  let B := x+1+y
  have product : (x+1-y)*B=2^(16*j+10)+1 := by
    have h := sophie_identity (8*j+5) ⟨4*j+2,by omega⟩
    have hk : (8*j+5+1)/2=4*j+3 := by omega
    simpa only [hk,show 2*(8*j+5)=16*j+10 by omega] using h
  have Bs : B∣2^(16*j+10)+1 := ⟨x+1-y,by rw [←product]; ring⟩
  have X2 : x%2=0 := by
    dsimp [x]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have Y2 : y%2=0 := by
    dsimp [y]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have X3 : x%3=2 := by
    dsimp [x]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have Y3 : y%3=2 := by
    dsimp [y]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have X5 : x%5=2 := by
    dsimp [x]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have Y5 : y%5=3 := by
    dsimp [y]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have B2 : B%2=1 := by dsimp [B]; norm_num [Nat.add_mod,X2,Y2]
  have B3 : B%3=2 := by dsimp [B]; norm_num [Nat.add_mod,X3,Y3]
  have B5 : B%5=1 := by dsimp [B]; norm_num [Nat.add_mod,X5,Y5]
  exact bad_seed_block seed no3 B3 (by omega) (by omega) Bs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma impossible_fourteen (j : ℕ) {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q∣2^(16*j+14)+1 → q∈P)
    (no3 : ∀ q∈P, ¬3∣q+1) : False := by
  let x := 2^(8*j+7)
  let y := 2^(4*j+4)
  let B := x+1-y
  have product : B*(x+1+y)=2^(16*j+14)+1 := by
    have h := sophie_identity (8*j+7) ⟨4*j+3,by omega⟩
    have hk : (8*j+7+1)/2=4*j+4 := by omega
    simpa only [hk,show 2*(8*j+7)=16*j+14 by omega] using h
  have Bs : B∣2^(16*j+14)+1 := ⟨x+1+y,product.symm⟩
  have yle : y≤x := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (by omega)
  have rel : B+y=x+1 := Nat.sub_add_cancel (by omega)
  have X2 : x%2=0 := by
    dsimp [x]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have Y2 : y%2=0 := by
    dsimp [y]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have X3 : x%3=2 := by
    dsimp [x]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have Y3 : y%3=1 := by
    dsimp [y]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have X5 : x%5=3 := by
    dsimp [x]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have Y5 : y%5=1 := by
    dsimp [y]; rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have B2 : B%2=1 := by
    have h := congrArg (fun z : ℕ => z%2) rel
    norm_num [Nat.add_mod,X2,Y2] at h
    omega
  have B3 : B%3=2 := by
    have h := congrArg (fun z : ℕ => z%3) rel
    norm_num [Nat.add_mod,X3,Y3] at h
    omega
  have B5 : B%5=3 := by
    have h := congrArg (fun z : ℕ => z%5) rel
    norm_num [Nat.add_mod,X5,Y5] at h
    omega
  exact bad_seed_block seed no3 B3 (by omega) (by omega) Bs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma binary_classes {a : ℕ} {P : Finset ℕ}
    (seed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q∣2^a+1 → q∈P)
    (no3 : ∀ q∈P, ¬3∣q+1) (ha4 : a%4=2) : a%16=2 ∨ a%16=6 := by
  have cases : a%16=2 ∨ a%16=6 ∨ a%16=10 ∨ a%16=14 := by omega
  rcases cases with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · have e : a=16*(a/16)+10 := by omega
    exact False.elim (impossible_ten (a/16) (by simpa only [←e] using seed) no3)
  · have e : a=16*(a/16)+14 := by omega
    exact False.elim (impossible_fourteen (a/16) (by simpa only [←e] using seed) no3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exponent_mod16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (heodd : Odd (n.factorization 5)) (ha4 : padicValNat 2 n %4=2) :
    padicValNat 2 n %16=2 ∨ padicValNat 2 n %16=6 := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({5}:Finset ℕ))
  obtain ⟨hP,h5P,E⟩ := setup hn hiff
  obtain ⟨_,seed,_,_,_,_,_,fromK⟩ := facts hP (hK5 e) E
  have h3K : 3∣1+5^e := (by decide : 3∣5+1).trans
    (by simpa only [Nat.add_comm,one_pow] using heodd.nat_add_dvd_pow_add_pow 5 1)
  have no3 : ∀ p∈P, ¬3∣p+1 := fromK 3 (by norm_num) (by norm_num) (by decide) h3K
  have seedP : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q∣2^a+1 → q∈P := by
    intro q qp q2 q5 hd
    exact seed q qp q2 (by simpa using q5) hd
  exact binary_classes seedP no3 ha4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma combine_small_exclusions {a : ℕ}
    (old : ∀ d∈({3,5,7,13,17,23,31,37,41,43,47,59,61,67,71,73,79}:Finset ℕ), ¬d∣a)
    (extra : ∀ d∈({11,19,29,53}:Finset ℕ), ¬d∣a) :
    ∀ d∈({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ), ¬d∣a := by
  intro d hd
  have eq : ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ)=
      ({3,5,7,13,17,23,31,37,41,43,47,59,61,67,71,73,79}:Finset ℕ) ∪ {11,19,29,53} := by decide
  rw [eq] at hd
  rcases Finset.mem_union.mp hd with h|h
  · exact old d h
  · exact extra d h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma prime_floor83 {a r : ℕ} (rp : r.Prime) (rlow : 11≤r) (rdv : r∣a)
    (no : ∀ d∈({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ), ¬d∣a) :
    83≤r := by
  by_contra! small
  have table : ∀ t : Fin 83, t.val.Prime → 11≤t.val →
      t.val∈({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide
  exact no r (table ⟨r,small⟩ rp rlow) rdv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma seed_floor997 {a q : ℕ}
    (no : ∀ d∈({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ), ¬d∣a)
    (old : ∃ r : ℕ, r.Prime ∧ 11≤r ∧ r∣a ∧ 12*r∣q-1 ∧ 229≤q) :
    ∃ r : ℕ, r.Prime ∧ 83≤r ∧ r∣a ∧ 12*r∣q-1 ∧ 997≤q := by
  obtain ⟨r,rp,rlow,rdv,order,qlo⟩ := old
  have rb := prime_floor83 rp rlow rdv no
  have h := Nat.le_of_dvd (by omega : 0<q-1) order
  exact ⟨r,rp,rb,rdv,order,by omega⟩


/-- The remaining class a=2 modulo 16. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 83 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 997 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ 11329 ≤ p ∧ r=313) → padicValNat 2 n %16=2 → padicValNat 2 n ≤ A

/-- The remaining class a=6 modulo 16. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 83 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 997 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ 11329 ≤ p ∧ r=313) → padicValNat 2 n %16=6 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hiff he283 heodd he6 heSmall ha4 haNo core13 h103 h157 seed5 seed2
  dsimp only
  intro parents
  have h13 : 13∣n := core13 13 (by decide)
  have extra := extra_exclusions hn hiff heodd ha4 h13
  have strong := combine_small_exclusions haNo extra
  have improved : ∀ q : ℕ, q.Prime → q≠2 → q≠3 → q≠5 → q∣2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 83≤r ∧ r∣padicValNat 2 n ∧ 12*r∣q-1 ∧ 997≤q := by
    intro q qp q2 q3 q5 qs
    exact seed_floor997 strong (seed2 q qp q2 q3 q5 qs)
  rcases exponent_mod16 hn hiff heodd ha4 with h2|h6
  · exact (hA n hn hiff he283 heodd he6 heSmall ha4 strong core13 h103 h157 seed5 improved parents h2).trans (Nat.le_max_left A B)
  · exact (hB n hn hiff he283 heodd he6 heSmall ha4 strong core13 h103 h157 seed5 improved parents h6).trans (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R2
