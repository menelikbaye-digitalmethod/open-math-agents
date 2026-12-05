import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1

/-!
The shifted balance forces its odd index to be prime as soon as it is at least 10000.
For a pair of primes two apart, the lower index is five modulo six, so its binary
seed has a large prime factor t that is two modulo three. Removing t leaves at
most three factors of three among the successors, and its effect on abundance
is at most a factor of (t+1)/t. A finite search uses these two facts.

The component tables below are from LucasAdamyMartin's merged proof of the
component hypothesis in PR 56537's ancestry, which credits desk note 250904.
The scan and tail estimates adapt the merged three-charge search in PR 44930.
The binary-cofactor descent builds on MacChan1203's reduction in PR 56537.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1
-- Credit: @LucasAdamyMartin
-- H1 := ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →     (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →     (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →     F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False

/- The statement is the component input used in the merged proof of step
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2, where it is proved as
`SevenComponents.component_input`. That file sits under another reduction and cannot be imported
here, so the certificate checker and the two certificate tables (179 nodes for one copy of 3,
39 nodes for two) are ported from it unchanged. Only the declarations that the module of the
parent reduction does not already provide are repeated. -/
-- uses note #250904

namespace SevenFrontier
open Finset

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end SevenFrontier

namespace SevenFrontier
open Finset

def oddShift (y : ℕ) := (y+1)/2^((y+1).factorization 2)

theorem least_has_no_child {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

end SevenFrontier

namespace SevenFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end SevenFrontier

namespace SevenFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end SevenFrontier

namespace SevenSearch

private def componentBad (p m : ℕ) := decide (1 < p.gcd m ∧ p.gcd m < p)

private theorem componentBad_false {p : ℕ} (hp : p.Prime) (m : ℕ) : componentBad p m = false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd m) (Nat.gcd_dvd_left _ _) with h | h <;> simp [componentBad,h]

private def componentBank0 (i : ℕ) : ℕ :=
  (if i<15 then (if i<7 then (if i<3 then (if i<1 then 255 else (if i<2 then 230290035547 else 1139179395)) else (if i<5 then (if i<4 then 59095 else 265) else (if i<6 then 22605 else 23381169))) else (if i<11 then (if i<9 then (if i<8 then 3 else 105) else (if i<10 then 10403204119 else 87472597)) else (if i<13 then (if i<12 then 26341 else 83) else (if i<14 then 3317677 else 211)))) else (if i<23 then (if i<19 then (if i<17 then (if i<16 then 474107235 else 3) else (if i<18 then 1405 else 125096523)) else (if i<21 then (if i<20 then 55 else 127231633995) else (if i<22 then 9320754399 else 13))) else (if i<27 then (if i<25 then (if i<24 then 601281390975498295 else 27335) else (if i<26 then 3817833 else 1058047)) else (if i<29 then (if i<28 then 7011967019247152349 else 1615985907) else (if i<30 then 1 else 609765)))))

private def componentBank1 (i : ℕ) : ℕ :=
  (if i<15 then (if i<7 then (if i<3 then (if i<1 then 3 else (if i<2 then 5 else 1)) else (if i<5 then (if i<4 then 1 else 1) else (if i<6 then 1 else 1))) else (if i<11 then (if i<9 then (if i<8 then 1 else 1) else (if i<10 then 1 else 1)) else (if i<13 then (if i<12 then 1 else 1) else (if i<14 then 1 else 1)))) else (if i<23 then (if i<19 then (if i<17 then (if i<16 then 1 else 1) else (if i<18 then 1 else 1)) else (if i<21 then (if i<20 then 1 else 71) else (if i<22 then 1 else 1))) else (if i<27 then (if i<25 then (if i<24 then 1 else 1) else (if i<26 then 1 else 1)) else (if i<29 then (if i<28 then 1 else 1) else (if i<30 then 1 else 1)))))

def possiblePrime (p : ℕ) : Bool := !(p<2 || componentBad p 307444891294245705 || componentBad p (componentBank0 ((p/1)%31)) || componentBad p (componentBank1 ((p/32)%31)))

theorem prime_passes {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have ge : ¬p<2 := Nat.not_lt.mpr hp.two_le
  simp [possiblePrime,ge,componentBad_false hp]

end SevenSearch

namespace SevenFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : oddShift y ∣ 3^c*(∏f∈X,f)) :
    1≤(oddShift y).factorization 3 ∨ ∃f∈X,f∣oddShift y := by
  have nz : oddShift y≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣oddShift y; rw [eq]; exact dvd_zero _)
  have ne : oddShift y≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*oddShift y = y+1 at h
    simpa [eq] using h.symm
  let f := (oddShift y).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣oddShift y := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

end SevenFrontier

namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem comp_budget {F m c D : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P) (term : ∀y∈T,∀q∈P,¬q∣y+1) : (∏y∈T,oddShift y)∣3^c*(∏f∈X,f) := by
  let v := ∏y∈T,oddShift y
  have divshift (y : ℕ) : oddShift y ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd oddShift (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d := h.trans (dvd_mul_left (∏q∈P,(q+1)) (F*D))
  rw [E] at d
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq:q∈P) : v.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact (((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq (d.trans (divshift y)))).symm
  exact (cop2.pow_right m).dvd_of_dvd_mul_left ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)

theorem component_step {F m c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : F*D*(∏q∈P,(q+1)) = 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^c = 3^j*3^(c-j) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

theorem component_coordinates {F m c D y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (oddShift y).factorization 3
    let U := X.filter (fun f=>f∣oddShift y)
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have mass := comp_budget pr balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : oddShift y ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : oddShift y = 3^j*(∏f∈U,f) := by
    unfold oddShift
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (oddShift y).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣oddShift y) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

theorem component_price {F m c D lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣oddShift y),price f := by
  classical
  let U := X.filter (fun f=>f∣oddShift y)
  let j := (oddShift y).factorization 3
  have st : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have ledger := comp_budget pr balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := component_coordinates pr px x2 x3 balance hy terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

theorem component_gap {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith

end SevenComponents

/- A finite certificate for components with a prescribed supply of threes. -/
namespace SevenComponents
open Finset SevenFrontier

structure Key where
  b : ℕ
  c : ℕ
  D : ℕ
  X : Finset ℕ
  deriving DecidableEq

structure Realizes (t : Key) where
  F : ℕ
  m : ℕ
  P : Finset ℕ
  source_pos : 0<F
  lo : (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F
  hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m
  pr : ∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({23,137,547}:Finset ℕ)
  ends : ∀f∈t.X,f.Prime ∧ 3<f ∧ f≤t.b
  balance : F*t.D*(∏q∈P,(q+1))=2^m*(3^t.c*(∏f∈t.X,f))*(∏q∈P,q)

abbrev Impossible (t : Key) := Realizes t → False
def shape (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
def child (t : Key) (k j : ℕ) (U : Finset ℕ) : Key :=
  let y:=shape k j U
  ⟨y,t.c-j,t.D*2^k,insert y (t.X \ U)⟩

def sameKey (s t : Key) : Bool :=
  s.b == t.b && s.c == t.c && s.D == t.D && decide (s.X=t.X)

theorem sameKey_iff {s t : Key} : sameKey s t=true ↔ s=t := by
  cases s; cases t
  simp [sameKey,and_assoc]

theorem abundant (t : Key) (num : (1+1/(2:ℚ)^100)*(3^t.c*(∏f∈t.X,f):ℕ)<t.D) : Impossible t := by
  intro r
  let K:=3^t.c*(∏f∈t.X,f)
  have pp : 0<∏q∈r.P,q := prod_pos (fun q h=>(r.pr q h).1.pos)
  have lifts : (∏q∈r.P,q)≤∏q∈r.P,(q+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
  have h : r.F*t.D≤2^r.m*K := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lifts).trans_eq r.balance) pp
  have hq : (r.F:ℚ)*t.D≤(2:ℚ)^r.m*K := by exact_mod_cast h
  have upper := mul_le_mul_of_nonneg_right r.lo (show (0:ℚ)≤K by positivity)
  have pos : (0:ℚ)<r.F := by exact_mod_cast r.source_pos
  change (1+1/(2:ℚ)^100)*(K:ℚ)<t.D at num
  nlinarith only [hq,upper,mul_pos pos (sub_pos.mpr num)]

structure Data where
  z : ℕ
  H : ℕ
  e : ℕ
  rate : ℚ
  cost : ℕ→ℚ

def PriceOK (t : Key) (h : Data) : Prop :=
  2≤h.H ∧ 2≤h.e ∧ (t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)≤1 ∧
  2/((h.H:ℚ)-1)≤h.rate ∧ (∀f∈t.X,2/((h.H:ℚ)-1)≤h.cost f) ∧
  (∀k : Fin h.e,let q:=2^k.val-1; q<h.z ∨ q∈({23,137,547}:Finset ℕ) ∨ SevenSearch.possiblePrime q=false) ∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100

def Table (t : Key) (h : Data) : Prop :=
  ∀k : Fin ((h.H+1).log2+1), ∀j : Fin (t.c+1), ∀U∈t.X.powerset,
    let q:=shape k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1) ≤ (j.val:ℚ)*h.rate+∑f∈U,h.cost f) ∨ SevenSearch.possiblePrime q=false

def Edges (t : Key) (z : ℕ) (kids : List Key) : Prop :=
  ∀k : Fin ((z+1).log2+1),∀j : Fin (t.c+1),∀U∈t.X.powerset,
    let y:=shape k j U
    1≤k.val → t.b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    kids.any (sameKey (child t k j U))=true ∨ SevenSearch.possiblePrime y=false

set_option synthInstance.maxSize 1024 in
instance (t : Key) (h : Data) : Decidable (PriceOK t h) := by unfold PriceOK; infer_instance
instance (t : Key) (h : Data) : Decidable (Table t h) := by unfold Table; infer_instance
instance (t : Key) (z : ℕ) (xs : List Key) : Decidable (Edges t z xs) := by unfold Edges; infer_instance

theorem price_cut {t : Key} {h : Data} (ok : PriceOK t h) (table : Table t h)
    (r : Realizes t) (allBig : ∀q∈r.P,h.z≤q) : False := by
  classical
  obtain ⟨Hmin,he,below,cr,cp,mt,close⟩:=ok
  have pr (q) (hq:q∈r.P) := And.intro (r.pr q hq).1 (r.pr q hq).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  have apart (q) (hq:q∈r.P) (xin:q∈t.X) := (Nat.not_le_of_lt (r.pr q hq).2.2.1) (r.ends q xin).2.2
  obtain ⟨L,sub,term,gap⟩ := component_gap pr px apart r.balance r.hi below
  have pos : 0<(h.H:ℚ)-1 := by
    have : (2:ℚ)≤h.H := by exact_mod_cast Hmin
    linarith
  have cb : 0≤2/((h.H:ℚ)-1) := by positivity
  have cover (y) (hy:y∈r.P) (trm:∀q∈r.P,¬q∣y+1) (nm : ¬∃k:ℕ,y+1=2^k) :
      2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*h.rate+∑f∈t.X.filter (fun f=>f∣oddShift y),h.cost f := by
    apply component_price (H:=h.H) pr px x2 x3 r.balance cb cr cp _ _ hy trm nm (allBig y hy)
    · intro q hq
      have qt : (h.H:ℚ)<q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) pos]; linarith
    · intro k j U hu
      dsimp only
      intro kp lo hi prime used
      rcases table k j U hu kp lo hi used with good|bad
      · exact good
      · exact False.elim (Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes prime)))
  have expFloor (q) (hq:q∈r.P) (k:ℕ) (eq:q+1=2^k) : h.e≤k := by
    by_contra! less
    have test := mt ⟨k,less⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    rcases test with a|a|a
    · exact (Nat.not_lt_of_ge (allBig q hq)) a
    · exact (r.pr q hq).2.2.2 a
    · exact Bool.noConfusion (a.symm.trans (SevenSearch.prime_passes (pr q hq).1))
  let M := L.filter (fun q=>∃k:ℕ,q+1=2^k)
  let T := L.filter (fun q=>¬∃k:ℕ,q+1=2^k)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈L ∧ ¬∃ k:ℕ,q+1=2^k)
  have tsub : T⊆r.P := fun q hq=>sub (ot q hq).1
  have nz (q) (_:q∈T) : oddShift q≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣oddShift q; rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (comp_budget pr r.balance tsub (fun y hy=>term y (ot y hy).1))
  let W := fun q : ℕ=>2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (t.c:ℚ)*h.rate+∑f∈t.X,h.cost f := by
    apply price_bound (cb.trans cr) (fun f hf=>cb.trans (cp f hf)) (fun q _=>filter_subset _ t.X)
      (fun f hf q hq s hs dq ds=>one f hf q hq s hs (mem_filter.mp dq).2 (mem_filter.mp ds).2) charge
    intro q hq
    exact cover q (tsub hq) (term q (ot q hq).1) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^h.e-2)) := by
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := sub qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈L,W q := sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑q∈L,W q at gap
  linarith only [gap,close,split,tB,mB]

theorem certify {t : Key} {h : Data} {kids : List Key}
    (ok : PriceOK t h) (tab : Table t h) (edges : Edges t h.z kids)
    (children : ∀k∈kids, Impossible k) : Impossible t := by
  intro r
  by_cases big : ∀q∈r.P,h.z≤q
  · exact price_cut ok tab r big
  push_neg at big
  obtain ⟨q,hq,smallq⟩:=big
  let p:=r.P.min' ⟨q,hq⟩
  have pm : p∈r.P := r.P.min'_mem _
  have least (v) (hv:v∈r.P) : p≤v := r.P.min'_le v hv
  have small := (least q hq).trans_lt smallq
  have pr (v) (hv:v∈r.P) := And.intro (r.pr v hv).1 (r.pr v hv).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  obtain ⟨k,kp,kz,jc,us,sh⟩ := component_coordinates pr px x2 x3 r.balance pm
    (least_has_no_child pr pm least) (Nat.le_of_lt small)
  let U:=t.X.filter (fun f=>f∣oddShift p)
  let j:=(oddShift p).factorization 3
  have y : shape k j U=p := by unfold shape; change p+1=2^k*3^j*(∏f∈U,f) at sh; rw [←sh]; omega
  obtain good|bad := edges ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us kp
    (y ▸ (r.pr p pm).2.2.1) (y ▸ small) (y ▸ (r.pr p pm).2.2.2)
  · obtain ⟨v,hv,qv⟩:=List.any_eq_true.mp good
    have member : child t k j U∈kids := (sameKey_iff.mp qv) ▸ hv
    apply children _ member
    change Realizes ⟨shape k j U,t.c-j,t.D*2^k,insert (shape k j U) (t.X \ U)⟩
    rw [y]
    have gt := (r.pr p pm).2.2.1
    have fresh : p∉t.X := fun h => (Nat.not_le_of_lt gt) (r.ends p h).2.2
    refine ⟨r.F,r.m,r.P.erase p,r.source_pos,r.lo,r.hi,?_,?_,?_⟩
    · intro f hf
      have hh := r.pr f (mem_of_mem_erase hf)
      exact ⟨hh.1,hh.2.1,lt_of_le_of_ne (least f (mem_of_mem_erase hf)) (ne_of_mem_erase hf).symm,hh.2.2.2⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
      · have hh:=r.ends f (mem_sdiff.mp h).1
        exact ⟨hh.1,hh.2.1,hh.2.2.trans gt.le⟩
    · exact component_step pm fresh (mem_powerset.mp us) jc (fun f hf=>(px f hf).pos) sh r.balance
  · exact Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes (y ▸ (pr p pm).1)))

end SevenComponents

namespace SevenComponents
structure ComponentCell : Type where
  key : Key
  impossible : Impossible key

def fullCell (t : Key) (h : Data) (ks : List ComponentCell)
    (ok : PriceOK t h := by decide +kernel)
    (tab : Table t h := by decide +kernel)
    (edges : Edges t h.z (ks.map ComponentCell.key) := by decide +kernel) : ComponentCell :=
  ⟨t,certify ok tab edges (by
    intro k hk
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hk
    exact v.impossible)⟩

def abundantCell (t : Key)
    (ok : (1+1/(2:ℚ)^100)*(3^t.c*(∏ f ∈ t.X, f) : ℕ)<t.D := by decide +kernel) : ComponentCell :=
  ⟨t,abundant t ok⟩

private def k1_0 := abundantCell ⟨19,0,256,{13,19}⟩
private def k1_1 := abundantCell ⟨31,0,2048,{5,13,31}⟩
private def k1_2 := abundantCell ⟨103,0,8192,{79,103}⟩
private def k1_3 := abundantCell ⟨127,0,131072,{13,79,127}⟩
private def k1_4 := abundantCell ⟨157,0,2048,{13,157}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_5 := fullCell ⟨1663,0,1048576,{631,1663}⟩ ⟨8191,81032,13,2/81031,fun f=>if f=631 then 2/81031 else if f=1663 then 2/81031 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_6 := fullCell ⟨631,0,8192,{13,631}⟩ ⟨8191,44744,13,2/44743,fun f=>if f=13 then 2/44743 else if f=631 then 2/44743 else 0⟩ [k1_5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_7 := fullCell ⟨1663,0,131072,{79,1663}⟩ ⟨8191,25845,13,2/25844,fun f=>if f=79 then 2/10110 else if f=1663 then 2/25844 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_8 := fullCell ⟨79,0,1024,{13,79}⟩ ⟨2053,20541,13,2/20540,fun f=>if f=13 then 2/2052 else if f=79 then 2/2052 else 0⟩ [k1_2,k1_3,k1_4,k1_6,k1_7]
private def k1_9 := abundantCell ⟨127,0,65536,{5,103,127}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_10 := fullCell ⟨103,0,512,{5,103}⟩ ⟨823,10301,11,2/10300,fun f=>if f=5 then 2/1278 else if f=103 then 2/822 else 0⟩ [k1_9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_11 := fullCell ⟨127,0,8192,{5,13,127}⟩ ⟨1039,9173,11,2/9172,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else if f=127 then 2/2538 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_12 := fullCell ⟨13,0,64,{5,13}⟩ ⟨1039,3901,11,2/3900,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else 0⟩ [k1_0,k1_1,k1_8,k1_10,k1_11]
private def k1_13 := abundantCell ⟨37,0,8192,{7,31,37}⟩
private def k1_14 := abundantCell ⟨61,0,8192,{7,19,61}⟩
private def k1_15 := abundantCell ⟨127,0,524288,{7,19,31,127}⟩
private def k1_16 := abundantCell ⟨151,0,32768,{7,31,151}⟩
private def k1_17 := abundantCell ⟨991,0,134217728,{223,607,991}⟩
private def k1_18 := abundantCell ⟨1213,0,8388608,{31,223,1213}⟩
private def k1_19 := abundantCell ⟨1783,0,33554432,{31,607,1783}⟩
private def k1_20 := abundantCell ⟨8191,0,8796093022208,{223,607,7933,8191}⟩
private def k1_21 := abundantCell ⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩
private def k1_22 := abundantCell ⟨155383,0,2199023255552,{223,63463,155383}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_23 := fullCell ⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩ ⟨8662657,50097718,25,2/50097717,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/50097717 else if f=1048573 then 2/50097717 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_24 := fullCell ⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩ ⟨8662657,31365738,25,2/31365737,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/31365737 else if f=524287 then 2/16777182 else 0⟩ [k1_23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_25 := fullCell ⟨63463,0,274877906944,{223,19423,63463}⟩ ⟨8662657,15702470,25,2/15702469,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/15702469 else 0⟩ [k1_21,k1_22,k1_24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_26 := fullCell ⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩ ⟨4194271,39061783,23,2/39061782,fun f=>if f=223 then 2/39061782 else if f=131071 then 2/4194270 else if f=155383 then 2/39061782 else if f=1015423 then 2/8123382 else if f=1048573 then 2/39061782 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_27 := fullCell ⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩ ⟨4194271,27626716,23,2/27626715,fun f=>if f=223 then 2/27626715 else if f=131071 then 2/4194270 else if f=155383 then 2/27626715 else if f=524287 then 2/16777182 else if f=1015423 then 2/8123382 else 0⟩ [k1_26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_28 := fullCell ⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩ ⟨1048573,21213791,21,2/21213790,fun f=>if f=223 then 2/21213790 else if f=7933 then 2/21213790 else if f=131071 then 2/4194270 else if f=155383 then 2/21213790 else if f=524287 then 2/1048572 else 0⟩ [k1_27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_29 := fullCell ⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩ ⟨1015423,13008419,21,2/13008418,fun f=>if f=223 then 2/13008418 else if f=7933 then 2/1015422 else if f=131071 then 2/4194270 else if f=155383 then 2/13008418 else 0⟩ [k1_28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_30 := fullCell ⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩ ⟨524287,6356525,19,2/6356524,fun f=>if f=223 then 2/6356524 else if f=7933 then 2/1015422 else if f=19423 then 2/6356524 else if f=131071 then 2/4194270 else 0⟩ [k1_29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_31 := fullCell ⟨155383,0,274877906944,{223,7933,155383}⟩ ⟨524287,5080117,19,2/5080116,fun f=>if f=223 then 2/5080116 else if f=7933 then 2/1015422 else if f=155383 then 2/5080116 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_32 := fullCell ⟨19423,0,34359738368,{223,7933,19423}⟩ ⟨524287,3462811,19,2/3462810,fun f=>if f=223 then 2/3462810 else if f=7933 then 2/1015422 else if f=19423 then 2/3462810 else 0⟩ [k1_25,k1_30,k1_31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_33 := fullCell ⟨7933,0,1073741824,{223,607,7933}⟩ ⟨63463,976339,17,2/976338,fun f=>if f=223 then 2/976338 else if f=607 then 2/976338 else if f=7933 then 2/63462 else 0⟩ [k1_20,k1_32]
private def k1_34 := abundantCell ⟨19423,0,281474976710656,{223,3967,16381,19423}⟩
private def k1_35 := abundantCell ⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_36 := fullCell ⟨126943,0,281474976710656,{223,607,16381,126943}⟩ ⟨524287,11857091,19,2/11857090,fun f=>if f=223 then 2/11857090 else if f=607 then 2/11857090 else if f=16381 then 2/11857090 else if f=126943 then 2/11857090 else 0⟩ [k1_35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_37 := fullCell ⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩ ⟨4194271,25217836,23,2/25217835,fun f=>if f=607 then 2/19886532 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/25217835 else if f=1769281 then 2/14154246 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_38 := fullCell ⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩ ⟨2031103,24189052,21,2/24189051,fun f=>if f=223 then 2/7077126 else if f=607 then 2/17326206 else if f=3967 then 2/2031102 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/24189051 else 0⟩ [k1_37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_39 := fullCell ⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩ ⟨1769281,19654962,21,2/19654961,fun f=>if f=223 then 2/1769280 else if f=607 then 2/17326206 else if f=3967 then 2/1769280 else if f=16381 then 2/19654961 else if f=131071 then 2/4194270 else if f=524287 then 2/16777182 else 0⟩ [k1_38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_40 := fullCell ⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩ ⟨1769281,12866126,21,2/12866125,fun f=>if f=223 then 2/1769280 else if f=607 then 2/12866125 else if f=3967 then 2/1769280 else if f=16381 then 2/12866125 else if f=131071 then 2/4194270 else 0⟩ [k1_39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_41 := fullCell ⟨16381,0,8796093022208,{223,607,3967,16381}⟩ ⟨524287,5470290,19,2/5470289,fun f=>if f=223 then 2/1769280 else if f=607 then 2/5470289 else if f=3967 then 2/1769280 else if f=16381 then 2/5470289 else 0⟩ [k1_34,k1_36,k1_40]
private def k1_42 := abundantCell ⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩
private def k1_43 := abundantCell ⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩
private def k1_44 := abundantCell ⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩
private def k1_45 := abundantCell ⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩
private def k1_46 := abundantCell ⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩
private def k1_47 := abundantCell ⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩
private def k1_48 := abundantCell ⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩
private def k1_49 := abundantCell ⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_50 := fullCell ⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩ ⟨478830393343,1964303603412,39,2/1964303603411,fun f=>if f=155383 then 2/1964303603411 else if f=524287 then 2/1964303603411 else if f=16248703 then 2/1964303603411 else if f=233803903 then 2/478830393342 else if f=1073733343 then 2/1964303603411 else 0⟩ [k1_47,k1_48,k1_49]
private def k1_51 := abundantCell ⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_52 := fullCell ⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩ ⟨478830393343,3259579826996,39,2/3259579826995,fun f=>if f=155383 then 2/3259579826995 else if f=524287 then 2/3259579826995 else if f=33554167 then 2/3259579826995 else if f=233803903 then 2/478830393342 else if f=2079833983 then 2/3259579826995 else if f=2147483647 then 2/3259579826995 else 0⟩ [k1_51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_53 := fullCell ⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩ ⟨300062221880,300062221879,39,2/300062221878,fun f=>if f=524287 then 2/300062221878 else if f=33554167 then 2/300062221878 else if f=233803903 then 2/300062221878 else if f=2079833983 then 2/300062221878 else if f=5091590143 then 2/300062221878 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_54 := fullCell ⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩ ⟨181327283794,181327283793,39,2/181327283792,fun f=>if f=155383 then 2/181327283792 else if f=524287 then 2/181327283792 else if f=33554167 then 2/181327283792 else if f=233803903 then 2/181327283792 else if f=2079833983 then 2/181327283792 else 0⟩ [k1_52,k1_53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_55 := fullCell ⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩ ⟨317375572812,317375572811,39,2/317375572810,fun f=>if f=524287 then 2/317375572810 else if f=16248703 then 2/317375572810 else if f=33554167 then 2/317375572810 else if f=233803903 then 2/317375572810 else if f=2147483647 then 2/317375572810 else if f=5091590143 then 2/317375572810 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_56 := fullCell ⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩ ⟨195508616781,195508616780,39,2/195508616779,fun f=>if f=155383 then 2/195508616779 else if f=524287 then 2/195508616779 else if f=16248703 then 2/195508616779 else if f=33554167 then 2/195508616779 else if f=233803903 then 2/195508616779 else if f=2147483647 then 2/195508616779 else 0⟩ [k1_55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_57 := fullCell ⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩ ⟨5091590143,92104807201,33,2/92104807200,fun f=>if f=155383 then 2/5091590142 else if f=524287 then 2/92104807200 else if f=16248703 then 2/92104807200 else if f=33554167 then 2/92104807200 else if f=233803903 then 2/92104807200 else 0⟩ [k1_50,k1_54,k1_56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_58 := fullCell ⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩ ⟨2079833983,26307781310,31,2/26307781309,fun f=>if f=8191 then 2/26307781309 else if f=524287 then 2/26307781309 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/26307781309 else if f=1108813087 then 2/26307781309 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_59 := fullCell ⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩ ⟨2079833983,23132585535,31,2/23132585534,fun f=>if f=223 then 2/23132585534 else if f=8191 then 2/23132585534 else if f=155383 then 2/5091590142 else if f=524287 then 2/23132585534 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/23132585534 else 0⟩ [k1_58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_60 := fullCell ⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩ ⟨2079833983,20678384339,31,2/20678384338,fun f=>if f=8191 then 2/20678384338 else if f=524287 then 2/20678384338 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/20678384338 else if f=1108813087 then 2/20678384338 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_61 := fullCell ⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩ ⟨2079833983,19032261872,31,2/19032261871,fun f=>if f=223 then 2/19032261871 else if f=8191 then 2/19032261871 else if f=155383 then 2/5091590142 else if f=524287 then 2/19032261871 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/19032261871 else 0⟩ [k1_46,k1_57,k1_59,k1_60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_62 := fullCell ⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩ ⟨2079833983,3773063754,31,2/3773063753,fun f=>if f=8191 then 2/3773063753 else if f=155383 then 2/3773063753 else if f=524287 then 2/3773063753 else if f=4194271 then 2/3773063753 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/3773063753 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_63 := fullCell ⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩ ⟨233803903,2852514209,29,2/2852514208,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=155383 then 2/1108813086 else if f=524287 then 2/2852514208 else if f=4194271 then 2/2852514208 else if f=16248703 then 2/2079833982 else 0⟩ [k1_45,k1_61,k1_62]
private def k1_64 := abundantCell ⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩
private def k1_65 := abundantCell ⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_66 := fullCell ⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩ ⟨4159668223,65842841479,33,2/65842841478,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/65842841478 else if f=233803903 then 2/65842841478 else if f=1073733343 then 2/65842841478 else if f=2147483647 then 2/65842841478 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_67 := fullCell ⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩ ⟨4159668223,45353090215,33,2/45353090214,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/45353090214 else if f=233803903 then 2/45353090214 else if f=1073733343 then 2/45353090214 else 0⟩ [k1_66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_68 := fullCell ⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩ ⟨2147483647,30866746425,31,2/30866746424,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/30866746424 else if f=33554167 then 2/30866746424 else if f=233803903 then 2/30866746424 else 0⟩ [k1_65,k1_67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_69 := fullCell ⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩ ⟨2147483647,59476922167,31,2/59476922166,fun f=>if f=8191 then 2/59476922166 else if f=16777183 then 2/59476922166 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/59476922166 else if f=1108813087 then 2/59476922166 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_70 := fullCell ⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩ ⟨2147483647,41406886625,31,2/41406886624,fun f=>if f=223 then 2/41406886624 else if f=8191 then 2/41406886624 else if f=155383 then 2/5091590142 else if f=16777183 then 2/41406886624 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/41406886624 else 0⟩ [k1_69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_71 := fullCell ⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩ ⟨2147483647,36817015503,31,2/36817015502,fun f=>if f=8191 then 2/36817015502 else if f=16777183 then 2/36817015502 else if f=33554167 then 2/36817015502 else if f=259979263 then 2/33277345662 else if f=1108813087 then 2/36817015502 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_72 := fullCell ⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩ ⟨2147483647,29882974070,31,2/29882974069,fun f=>if f=223 then 2/29882974069 else if f=8191 then 2/29882974069 else if f=155383 then 2/5091590142 else if f=16777183 then 2/29882974069 else if f=33554167 then 2/29882974069 else if f=259979263 then 2/29882974069 else 0⟩ [k1_70,k1_71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_73 := fullCell ⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩ ⟨1108813087,15970568632,31,2/15970568631,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/15970568631 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/15970568631 else if f=1073733343 then 2/15970568631 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_74 := fullCell ⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩ ⟨1108813087,13902699408,31,2/13902699407,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/13902699407 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/13902699407 else if f=33554167 then 2/13902699407 else 0⟩ [k1_64,k1_68,k1_72,k1_73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_75 := fullCell ⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩ ⟨259979263,3515893557,29,2/3515893556,fun f=>if f=8191 then 2/3515893556 else if f=126943 then 2/259979262 else if f=155383 then 2/3515893556 else if f=4194271 then 2/3515893556 else if f=16777183 then 2/3515893556 else if f=116916223 then 2/3515893556 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_76 := fullCell ⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩ ⟨233803903,2703038436,29,2/2703038435,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=4194271 then 2/2703038435 else if f=16777183 then 2/2703038435 else 0⟩ [k1_74,k1_75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_77 := fullCell ⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩ ⟨116916223,1497059646,27,2/1497059645,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=524287 then 2/1497059645 else if f=33554167 then 2/1073733342 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_78 := fullCell ⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩ ⟨116916223,1035194966,27,2/1035194965,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1035194965 else if f=524287 then 2/1035194965 else if f=4194271 then 2/1035194965 else 0⟩ [k1_63,k1_76,k1_77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_79 := fullCell ⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩ ⟨16777183,365661220,25,2/365661219,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=131071 then 2/67108350 else if f=155383 then 2/365661219 else if f=524287 then 2/16777182 else if f=16248703 then 2/365661219 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_80 := fullCell ⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩ ⟨16777183,298489166,25,2/298489165,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=155383 then 2/298489165 else if f=524287 then 2/16777182 else 0⟩ [k1_43,k1_44,k1_78,k1_79]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_81 := fullCell ⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩ ⟨16248703,156995919,25,2/156995918,fun f=>if f=223 then 2/116916222 else if f=126943 then 2/16248702 else if f=155383 then 2/156995918 else if f=2096893 then 2/156995918 else if f=4194271 then 2/33554166 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_82 := fullCell ⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩ ⟨16248703,110880648,25,2/110880647,fun f=>if f=223 then 2/110880647 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=155383 then 2/110880647 else if f=2096893 then 2/110880647 else 0⟩ [k1_81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_83 := fullCell ⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩ ⟨4194271,69844379,23,2/69844378,fun f=>if f=223 then 2/69844378 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/69844378 else if f=1048447 then 2/69844378 else 0⟩ [k1_82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_84 := fullCell ⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩ ⟨4194271,40136133,23,2/40136132,fun f=>if f=223 then 2/40136132 else if f=8191 then 2/40136132 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/40136132 else 0⟩ [k1_42,k1_80,k1_83]
private def k1_85 := abundantCell ⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩
private def k1_86 := abundantCell ⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_87 := fullCell ⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩ ⟨636452863,13490773965,31,2/13490773964,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/13490773964 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/13490773964 else if f=536866807 then 2/13490773964 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_88 := fullCell ⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩ ⟨636452863,10781517091,31,2/10781517090,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/10781517090 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/10781517090 else if f=116916223 then 2/10781517090 else 0⟩ [k1_87]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_89 := fullCell ⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩ ⟨554410111,6263464105,31,2/6263464104,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/6263464104 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=536866807 then 2/6263464104 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_90 := fullCell ⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩ ⟨554410111,5609070657,31,2/5609070656,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/5609070656 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/5609070656 else 0⟩ [k1_88,k1_89]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_91 := fullCell ⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩ ⟨636452863,4136263872,31,2/4136263871,fun f=>if f=19423 then 2/636452862 else if f=131071 then 2/4136263871 else if f=524221 then 2/4136263871 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/4136263871 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_92 := fullCell ⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩ ⟨554410111,3055343892,31,2/3055343891,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=131071 then 2/3055343891 else if f=524221 then 2/3055343891 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else 0⟩ [k1_90,k1_91]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_93 := fullCell ⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩ ⟨67108351,1060750139,27,2/1060750138,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/554410110 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=524221 then 2/1060750138 else if f=1048573 then 2/1060750138 else 0⟩ [k1_85,k1_86,k1_92]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_94 := fullCell ⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩ ⟨16248703,129666029,25,2/129666028,fun f=>if f=126943 then 2/16248702 else if f=524221 then 2/129666028 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else if f=8662657 then 2/17325312 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_95 := fullCell ⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩ ⟨16248703,123528659,25,2/123528658,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/123528658 else if f=126943 then 2/16248702 else if f=524221 then 2/123528658 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else 0⟩ [k1_94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_96 := fullCell ⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩ ⟨8662657,95424496,25,2/95424495,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=524221 then 2/95424495 else if f=524287 then 2/16777182 else 0⟩ [k1_93,k1_95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_97 := fullCell ⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩ ⟨4194271,30453807,23,2/30453806,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=524221 then 2/30453806 else 0⟩ [k1_96]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_98 := fullCell ⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩ ⟨4194271,49953506,23,2/49953505,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/49953505 else if f=1048573 then 2/49953505 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_99 := fullCell ⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩ ⟨4194271,33834814,23,2/33834813,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/33834813 else if f=524287 then 2/16777182 else 0⟩ [k1_98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_100 := fullCell ⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩ ⟨4194271,18507556,23,2/18507555,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/18507555 else 0⟩ [k1_97,k1_99]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_101 := fullCell ⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩ ⟨524287,10371026,19,2/10371025,fun f=>if f=223 then 2/8662656 else if f=8191 then 2/1048446 else if f=19423 then 2/8662656 else if f=126943 then 2/10371025 else if f=131071 then 2/4194270 else 0⟩ [k1_84,k1_100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_102 := fullCell ⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩ ⟨16248703,69875454,25,2/69875453,fun f=>if f=223 then 2/69875453 else if f=126943 then 2/16248702 else if f=155383 then 2/69875453 else if f=524221 then 2/69875453 else if f=1048573 then 2/69875453 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_103 := fullCell ⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩ ⟨16248703,40148445,25,2/40148444,fun f=>if f=223 then 2/40148444 else if f=126943 then 2/16248702 else if f=155383 then 2/40148444 else if f=524221 then 2/40148444 else if f=524287 then 2/16777182 else 0⟩ [k1_102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_104 := fullCell ⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩ ⟨16248703,19281638,25,2/19281637,fun f=>if f=223 then 2/19281637 else if f=126943 then 2/16248702 else if f=155383 then 2/19281637 else if f=524221 then 2/19281637 else 0⟩ [k1_103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_105 := fullCell ⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩ ⟨524287,13208718,19,2/13208717,fun f=>if f=223 then 2/13208717 else if f=126943 then 2/13208717 else if f=155383 then 2/13208717 else if f=262111 then 2/13208717 else 0⟩ [k1_104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_106 := fullCell ⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩ ⟨524287,8103937,19,2/8103936,fun f=>if f=223 then 2/8103936 else if f=8191 then 2/1048446 else if f=126943 then 2/8103936 else if f=155383 then 2/8103936 else 0⟩ [k1_105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_107 := fullCell ⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩ ⟨262111,4905763,19,2/4905762,fun f=>if f=223 then 2/4905762 else if f=8191 then 2/262110 else if f=19423 then 2/4905762 else if f=126943 then 2/4905762 else 0⟩ [k1_101,k1_106]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_108 := fullCell ⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩ ⟨14154247,122869984,25,2/122869983,fun f=>if f=155383 then 2/122869983 else if f=524221 then 2/122869983 else if f=1048573 then 2/122869983 else if f=1769281 then 2/14154246 else if f=4194271 then 2/33554166 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_109 := fullCell ⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩ ⟨14154247,92697325,25,2/92697324,fun f=>if f=131071 then 2/67108350 else if f=155383 then 2/92697324 else if f=524221 then 2/92697324 else if f=1048573 then 2/92697324 else if f=1769281 then 2/14154246 else 0⟩ [k1_108]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_110 := fullCell ⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩ ⟨4194271,95807492,23,2/95807491,fun f=>if f=223 then 2/95807491 else if f=131071 then 2/4194270 else if f=155383 then 2/95807491 else if f=524221 then 2/95807491 else if f=1048573 then 2/95807491 else if f=2031103 then 2/16248822 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_111 := fullCell ⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩ ⟨4194271,65099832,23,2/65099831,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/65099831 else if f=524221 then 2/65099831 else if f=1048573 then 2/65099831 else 0⟩ [k1_109,k1_110]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_112 := fullCell ⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩ ⟨4194271,46763523,23,2/46763522,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/46763522 else if f=524221 then 2/46763522 else if f=524287 then 2/16777182 else if f=1769281 then 2/14154246 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_113 := fullCell ⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩ ⟨4194271,50064211,23,2/50064210,fun f=>if f=223 then 2/50064210 else if f=131071 then 2/4194270 else if f=155383 then 2/50064210 else if f=524221 then 2/50064210 else if f=524287 then 2/16777182 else if f=2031103 then 2/16248822 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_114 := fullCell ⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩ ⟨4194271,40164241,23,2/40164240,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/40164240 else if f=524221 then 2/40164240 else if f=524287 then 2/16777182 else 0⟩ [k1_111,k1_112,k1_113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_115 := fullCell ⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩ ⟨1769281,20467939,21,2/20467938,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/20467938 else if f=524221 then 2/20467938 else 0⟩ [k1_114]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_116 := fullCell ⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩ ⟨4194271,31266407,23,2/31266406,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/31266406 else if f=262111 then 2/31266406 else if f=1048573 then 2/31266406 else if f=1769281 then 2/14154246 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_117 := fullCell ⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩ ⟨2031103,29038635,21,2/29038634,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/2031102 else if f=131071 then 2/4194270 else if f=155383 then 2/29038634 else if f=262111 then 2/29038634 else if f=1048573 then 2/29038634 else 0⟩ [k1_116]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_118 := fullCell ⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩ ⟨1769281,22740913,21,2/22740912,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/22740912 else if f=262111 then 2/22740912 else if f=524287 then 2/16777182 else 0⟩ [k1_117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_119 := fullCell ⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩ ⟨1769281,14275062,21,2/14275061,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/14275061 else if f=262111 then 2/14275061 else 0⟩ [k1_115,k1_118]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_120 := fullCell ⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩ ⟨524287,8893422,19,2/8893421,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/1048446 else if f=131071 then 2/4194270 else if f=155383 then 2/8893421 else 0⟩ [k1_119]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_121 := fullCell ⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩ ⟨262111,5436279,19,2/5436278,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/5436278 else if f=131071 then 2/4194270 else 0⟩ [k1_120]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_122 := fullCell ⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩ ⟨262111,4507257,19,2/4507256,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=155383 then 2/4507256 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_123 := fullCell ⟨19423,0,140737488355328,{223,3967,8191,19423}⟩ ⟨262111,3307875,19,2/3307874,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/3307874 else 0⟩ [k1_107,k1_121,k1_122]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_124 := fullCell ⟨8191,0,4398046511104,{223,607,3967,8191}⟩ ⟨126943,1057276,17,2/1057275,fun f=>if f=223 then 2/1057275 else if f=607 then 2/1057275 else if f=3967 then 2/126942 else if f=8191 then 2/262110 else 0⟩ [k1_41,k1_123]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_125 := fullCell ⟨19423,0,17179869184,{223,3967,19423}⟩ ⟨126943,478626,17,2/478625,fun f=>if f=223 then 2/478625 else if f=3967 then 2/126942 else if f=19423 then 2/155382 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_126 := fullCell ⟨3967,0,536870912,{223,607,3967}⟩ ⟨126943,354024,17,2/354023,fun f=>if f=223 then 2/354023 else if f=607 then 2/354023 else if f=3967 then 2/126942 else 0⟩ [k1_33,k1_124,k1_125]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_127 := fullCell ⟨16381,0,68719476736,{31,223,607,16381}⟩ ⟨19423,300034,15,2/300033,fun f=>if f=31 then 2/37632 else if f=223 then 2/300033 else if f=607 then 2/19422 else if f=16381 then 2/300033 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_128 := fullCell ⟨8191,0,34359738368,{31,223,607,8191}⟩ ⟨19423,244154,15,2/244153,fun f=>if f=31 then 2/37632 else if f=223 then 2/244153 else if f=607 then 2/19422 else if f=8191 then 2/244153 else 0⟩ [k1_127]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_129 := fullCell ⟨607,0,4194304,{31,223,607}⟩ ⟨19423,155662,15,2/155661,fun f=>if f=31 then 2/37632 else if f=223 then 2/155661 else if f=607 then 2/19422 else 0⟩ [k1_17,k1_18,k1_19,k1_126,k1_128]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_130 := fullCell ⟨7927,0,268435456,{19,1783,7927}⟩ ⟨8191,174828,13,2/174827,fun f=>if f=19 then 2/174827 else if f=1783 then 2/174827 else if f=7927 then 2/174827 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_131 := fullCell ⟨1783,0,33554432,{19,991,1783}⟩ ⟨8191,132959,13,2/132958,fun f=>if f=19 then 2/37656 else if f=991 then 2/37656 else if f=1783 then 2/132958 else 0⟩ [k1_130]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_132 := fullCell ⟨991,0,4194304,{19,223,991}⟩ ⟨7927,64414,13,2/64413,fun f=>if f=19 then 2/37656 else if f=223 then 2/64413 else if f=991 then 2/7926 else 0⟩ [k1_131]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_133 := fullCell ⟨1783,0,1048576,{19,31,1783}⟩ ⟨3967,45632,13,2/45631,fun f=>if f=19 then 2/45631 else if f=31 then 2/3966 else if f=1783 then 2/45631 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_134 := fullCell ⟨223,0,131072,{19,31,223}⟩ ⟨3967,33434,13,2/33433,fun f=>if f=19 then 2/33433 else if f=31 then 2/3966 else if f=223 then 2/33433 else 0⟩ [k1_129,k1_132,k1_133]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_135 := fullCell ⟨1213,0,524288,{433,1213}⟩ ⟨3463,33490,13,2/33489,fun f=>if f=433 then 2/3462 else if f=1213 then 2/33489 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_136 := fullCell ⟨607,0,262144,{433,607}⟩ ⟨3463,22955,13,2/22954,fun f=>if f=433 then 2/3462 else if f=607 then 2/19422 else 0⟩ [k1_135]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_137 := fullCell ⟨433,0,8192,{19,433}⟩ ⟨3463,14104,13,2/14103,fun f=>if f=19 then 2/14103 else if f=433 then 2/3462 else 0⟩ [k1_136]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_138 := fullCell ⟨991,0,4194304,{7,607,991}⟩ ⟨1213,17913,11,2/17912,fun f=>if f=7 then 2/3582 else if f=607 then 2/1212 else if f=991 then 2/7926 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_139 := fullCell ⟨607,0,131072,{7,31,607}⟩ ⟨1213,14251,11,2/14250,fun f=>if f=7 then 2/3582 else if f=31 then 2/3966 else if f=607 then 2/1212 else 0⟩ [k1_138]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_140 := fullCell ⟨991,0,131072,{7,19,991}⟩ ⟨1063,12622,11,2/12621,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=991 then 2/7926 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_141 := fullCell ⟨31,0,4096,{7,19,31}⟩ ⟨1063,10690,11,2/10689,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=31 then 2/3966 else 0⟩ [k1_13,k1_14,k1_15,k1_16,k1_134,k1_137,k1_139,k1_140]
private def k1_142 := abundantCell ⟨73,0,512,{7,73}⟩
private def k1_143 := abundantCell ⟨223,0,1048576,{37,127,223}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_144 := fullCell ⟨127,0,32768,{7,37,127}⟩ ⟨1777,18421,11,2/18420,fun f=>if f=7 then 2/1776 else if f=37 then 2/8286 else if f=127 then 2/1776 else 0⟩ [k1_143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_145 := fullCell ⟨223,0,8192,{37,223}⟩ ⟨1783,8391,11,2/8390,fun f=>if f=37 then 2/8390 else if f=223 then 2/1782 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_146 := fullCell ⟨37,0,256,{7,37}⟩ ⟨3583,5181,13,2/5180,fun f=>if f=7 then 2/3582 else if f=37 then 2/5180 else 0⟩ [k1_142,k1_144,k1_145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_147 := fullCell ⟨127,0,16384,{7,19,127}⟩ ⟨151,2333,9,2/2332,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else if f=127 then 2/1776 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_148 := fullCell ⟨19,0,128,{7,19}⟩ ⟨151,1597,9,2/1596,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else 0⟩ [k1_141,k1_146,k1_147]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_149 := fullCell ⟨487,0,4294967296,{127,223,313,487}⟩ ⟨1783,15677,11,2/15676,fun f=>if f=127 then 2/15676 else if f=223 then 2/1782 else if f=313 then 2/2502 else if f=487 then 2/15582 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_150 := fullCell ⟨313,0,536870912,{61,127,223,313}⟩ ⟨1783,11202,11,2/11201,fun f=>if f=61 then 2/1950 else if f=127 then 2/11201 else if f=223 then 2/1782 else if f=313 then 2/2502 else 0⟩ [k1_149]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_151 := fullCell ⟨487,0,2147483648,{127,157,223,487}⟩ ⟨1783,9672,11,2/9671,fun f=>if f=127 then 2/9671 else if f=157 then 2/5022 else if f=223 then 2/1782 else if f=487 then 2/9671 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_152 := fullCell ⟨223,0,268435456,{61,127,157,223}⟩ ⟨1783,7764,11,2/7763,fun f=>if f=61 then 2/1950 else if f=127 then 2/7763 else if f=157 then 2/5022 else if f=223 then 2/1782 else 0⟩ [k1_150,k1_151]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_153 := fullCell ⟨487,0,134217728,{7,127,313,487}⟩ ⟨1777,8382,11,2/8381,fun f=>if f=7 then 2/1776 else if f=127 then 2/1776 else if f=313 then 2/2502 else if f=487 then 2/8381 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_154 := fullCell ⟨313,0,16777216,{7,61,127,313}⟩ ⟨853,6912,11,2/6911,fun f=>if f=7 then 2/852 else if f=61 then 2/852 else if f=127 then 2/1776 else if f=313 then 2/2502 else 0⟩ [k1_153]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_155 := fullCell ⟨157,0,8388608,{7,61,127,157}⟩ ⟨487,5434,9,2/5433,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=127 then 2/1776 else if f=157 then 2/5022 else 0⟩ [k1_152,k1_154]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_156 := fullCell ⟨223,0,134217728,{61,79,127,223}⟩ ⟨487,4829,9,2/4828,fun f=>if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/4828 else if f=223 then 2/1782 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_157 := fullCell ⟨127,0,4194304,{7,61,79,127}⟩ ⟨487,3818,9,2/3817,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/1776 else 0⟩ [k1_155,k1_156]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_158 := fullCell ⟨223,0,2097152,{61,157,223}⟩ ⟨313,3882,9,2/3881,fun f=>if f=61 then 2/486 else if f=157 then 2/312 else if f=223 then 2/1782 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_159 := fullCell ⟨157,0,65536,{7,61,157}⟩ ⟨313,3123,9,2/3122,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=157 then 2/312 else 0⟩ [k1_158]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_160 := fullCell ⟨79,0,32768,{7,61,79}⟩ ⟨223,2447,9,2/2446,fun f=>if f=7 then 2/222 else if f=61 then 2/486 else if f=79 then 2/630 else 0⟩ [k1_157,k1_159]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_161 := fullCell ⟨139,0,1048576,{61,127,139}⟩ ⟨277,2668,9,2/2667,fun f=>if f=61 then 2/486 else if f=127 then 2/2667 else if f=139 then 2/276 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_162 := fullCell ⟨127,0,262144,{5,7,61,127}⟩ ⟨223,2410,9,2/2409,fun f=>if f=5 then 2/1278 else if f=7 then 2/222 else if f=61 then 2/486 else if f=127 then 2/1776 else 0⟩ [k1_161]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_163 := fullCell ⟨61,0,2048,{5,7,61}⟩ ⟨139,1718,9,2/1717,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=61 then 2/486 else 0⟩ [k1_160,k1_162]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_164 := fullCell ⟨127,0,2097152,{7,31,79,127}⟩ ⟨157,2177,9,2/2176,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else if f=127 then 2/1776 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_165 := fullCell ⟨79,0,16384,{7,31,79}⟩ ⟨157,1582,9,2/1581,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else 0⟩ [k1_164]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_166 := fullCell ⟨31,0,1024,{5,7,31}⟩ ⟨127,1246,7,2/1245,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=31 then 2/432 else 0⟩ [k1_163,k1_165]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_167 := fullCell ⟨7,0,32,{5,7}⟩ ⟨79,701,7,2/700,fun f=>if f=5 then 2/78 else if f=7 then 2/138 else 0⟩ [k1_12,k1_148,k1_166]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_168 := fullCell ⟨19,0,16,{19}⟩ ⟨31,317,5,2/316,fun f=>if f=19 then 2/36 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_169 := fullCell ⟨5,0,4,{5}⟩ ⟨31,251,5,2/250,fun f=>if f=5 then 2/78 else 0⟩ [k1_167,k1_168]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_170 := fullCell ⟨103,0,262144,{43,61,103}⟩ ⟨127,2357,7,2/2356,fun f=>if f=43 then 2/2356 else if f=61 then 2/486 else if f=103 then 2/822 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_171 := fullCell ⟨61,0,32768,{13,43,61}⟩ ⟨127,1794,7,2/1793,fun f=>if f=13 then 2/1116 else if f=43 then 2/1116 else if f=61 then 2/486 else 0⟩ [k1_170]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_172 := fullCell ⟨43,0,16384,{13,31,43}⟩ ⟨103,1284,7,2/1283,fun f=>if f=13 then 2/102 else if f=31 then 2/990 else if f=43 then 2/1116 else 0⟩ [k1_171]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_173 := fullCell ⟨61,0,8192,{11,13,61}⟩ ⟨103,1150,7,2/1149,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=61 then 2/486 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_174 := fullCell ⟨31,0,4096,{11,13,31}⟩ ⟨103,921,7,2/920,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=31 then 2/920 else 0⟩ [k1_172,k1_173]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_175 := fullCell ⟨13,0,128,{11,13}⟩ ⟨43,573,7,2/572,fun f=>if f=11 then 2/42 else if f=13 then 2/102 else 0⟩ [k1_174]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_176 := fullCell ⟨11,0,64,{7,11}⟩ ⟨31,356,5,2/355,fun f=>if f=7 then 2/222 else if f=11 then 2/42 else 0⟩ [k1_175]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_177 := fullCell ⟨13,1,32,{13}⟩ ⟨31,335,5,2/46,fun f=>if f=13 then 2/102 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_178 := fullCell ⟨7,1,16,{7}⟩ ⟨23,253,5,2/22,fun f=>if f=7 then 2/40 else 0⟩ [k1_176,k1_177]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k1_179 := fullCell ⟨3,1,2,∅⟩ ⟨11,151,5,2/10,fun f=>0⟩ [k1_169,k1_178]
theorem charge1_impossible : Impossible ⟨3,1,2,∅⟩ := k1_179.impossible
end SevenComponents

/- Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace SevenComponents
private def k2_0 := abundantCell ⟨5,1,16,{5}⟩
private def k2_1 := abundantCell ⟨7,2,64,{7}⟩
private def k2_2 := abundantCell ⟨31,1,1024,{11,31}⟩
private def k2_3 := abundantCell ⟨47,0,2048,{43,47}⟩
private def k2_4 := abundantCell ⟨127,1,16384,{43,127}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_5 := fullCell ⟨191,0,8192,{43,191}⟩ ⟨5503,23466,13,2/23465,fun f=>if f=43 then 2/5502 else if f=191 then 2/23465 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_6 := fullCell ⟨257,0,256,{257}⟩ ⟨4111,12851,13,2/12850,fun f=>if f=257 then 2/4110 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_7 := fullCell ⟨383,0,16384,{43,383}⟩ ⟨1531,11626,11,2/11625,fun f=>if f=43 then 2/5502 else if f=383 then 2/1530 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_8 := fullCell ⟨43,1,128,{43}⟩ ⟨1031,7741,11,2/6142,fun f=>if f=43 then 2/1030 else 0⟩ [k2_3,k2_4,k2_5,k2_6,k2_7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_9 := fullCell ⟨6007,0,8388608,{11,127,6007}⟩ ⟨8191,185249,13,2/185248,fun f=>if f=11 then 2/185248 else if f=127 then 2/185248 else if f=6007 then 2/185248 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_10 := fullCell ⟨751,0,1048576,{11,127,751}⟩ ⟨8191,128617,13,2/128616,fun f=>if f=11 then 2/128616 else if f=127 then 2/128616 else if f=751 then 2/128616 else 0⟩ [k2_9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_11 := fullCell ⟨1033,0,131072,{127,1033}⟩ ⟨8191,66147,13,2/66146,fun f=>if f=127 then 2/66146 else if f=1033 then 2/8262 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_12 := fullCell ⟨127,0,65536,{11,47,127}⟩ ⟨8191,37367,13,2/37366,fun f=>if f=11 then 2/37366 else if f=47 then 2/37366 else if f=127 then 2/37366 else 0⟩ [k2_10,k2_11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_13 := fullCell ⟨47,0,512,{11,47}⟩ ⟨751,6205,11,2/6204,fun f=>if f=11 then 2/1032 else if f=47 then 2/750 else 0⟩ [k2_12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_14 := fullCell ⟨131,0,16384,{127,131}⟩ ⟨523,3946,11,2/3945,fun f=>if f=127 then 2/3945 else if f=131 then 2/522 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_15 := fullCell ⟨191,0,262144,{11,127,191}⟩ ⟨3990,3989,13,2/3988,fun f=>if f=11 then 2/3988 else if f=127 then 2/3988 else if f=191 then 2/3988 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_16 := fullCell ⟨127,1,4096,{11,127}⟩ ⟨263,3089,9,2/382,fun f=>if f=11 then 2/262 else if f=127 then 2/760 else 0⟩ [k2_14,k2_15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_17 := fullCell ⟨131,0,128,{131}⟩ ⟨523,2184,11,2/2183,fun f=>if f=131 then 2/522 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_18 := fullCell ⟨11,1,32,{11}⟩ ⟨191,1981,9,2/190,fun f=>if f=11 then 2/262 else 0⟩ [k2_2,k2_8,k2_13,k2_16,k2_17]
private def k2_19 := abundantCell ⟨67,0,4096,{61,67}⟩
private def k2_20 := abundantCell ⟨487,0,16777216,{127,271,487}⟩
private def k2_21 := abundantCell ⟨541,0,4194304,{61,127,541}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_22 := fullCell ⟨1951,0,67108864,{127,271,1951}⟩ ⟨8191,121447,13,2/121446,fun f=>if f=127 then 2/121446 else if f=271 then 2/34686 else if f=1951 then 2/15606 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_23 := fullCell ⟨271,0,2097152,{61,127,271}⟩ ⟨8191,64316,13,2/64315,fun f=>if f=61 then 2/15492 else if f=127 then 2/15492 else if f=271 then 2/34686 else 0⟩ [k2_20,k2_21,k2_22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_24 := fullCell ⟨1087,0,67108864,{127,487,1087}⟩ ⟨8191,38894,13,2/38893,fun f=>if f=127 then 2/38893 else if f=487 then 2/15582 else if f=1087 then 2/38893 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_25 := fullCell ⟨487,0,1048576,{17,127,487}⟩ ⟨8191,25762,13,2/25761,fun f=>if f=17 then 2/25761 else if f=127 then 2/25761 else if f=487 then 2/15582 else 0⟩ [k2_24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_26 := fullCell ⟨127,0,131072,{17,61,127}⟩ ⟨1087,14704,11,2/14703,fun f=>if f=17 then 2/1086 else if f=61 then 2/1950 else if f=127 then 2/14703 else 0⟩ [k2_23,k2_25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_27 := fullCell ⟨487,0,131072,{271,487}⟩ ⟨541,8750,11,2/8749,fun f=>if f=271 then 2/540 else if f=487 then 2/8749 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_28 := fullCell ⟨271,0,16384,{61,271}⟩ ⟨541,6748,11,2/6747,fun f=>if f=61 then 2/1950 else if f=271 then 2/540 else 0⟩ [k2_27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_29 := fullCell ⟨61,0,1024,{17,61}⟩ ⟨487,4787,9,2/4786,fun f=>if f=17 then 2/1086 else if f=61 then 2/486 else 0⟩ [k2_19,k2_26,k2_28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_30 := fullCell ⟨127,0,262144,{31,67,127}⟩ ⟨991,11294,11,2/11293,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else if f=127 then 2/7872 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_31 := fullCell ⟨67,0,2048,{31,67}⟩ ⟨991,4298,11,2/4297,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else 0⟩ [k2_30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_32 := fullCell ⟨127,0,65536,{17,31,127}⟩ ⟨271,3364,9,2/3363,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else if f=127 then 2/3363 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_33 := fullCell ⟨31,0,512,{17,31}⟩ ⟨271,2109,9,2/2108,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else 0⟩ [k2_29,k2_31,k2_32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_34 := fullCell ⟨17,0,16,{17}⟩ ⟨67,851,7,2/850,fun f=>if f=17 then 2/66 else 0⟩ [k2_33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_35 := fullCell ⟨61,1,8192,{47,61}⟩ ⟨127,1473,7,2/190,fun f=>if f=47 then 2/280 else if f=61 then 2/486 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_36 := fullCell ⟨47,1,4096,{31,47}⟩ ⟨127,1113,7,2/190,fun f=>if f=31 then 2/742 else if f=47 then 2/280 else 0⟩ [k2_35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_37 := fullCell ⟨61,2,512,{61}⟩ ⟨71,1039,7,2/140,fun f=>if f=61 then 2/486 else 0⟩ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_38 := fullCell ⟨31,2,256,{31}⟩ ⟨71,850,7,2/140,fun f=>if f=31 then 2/556 else 0⟩ [k2_36,k2_37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def k2_39 := fullCell ⟨3,2,8,∅⟩ ⟨47,541,7,2/46,fun f=>0⟩ [k2_0,k2_1,k2_18,k2_34,k2_38]
theorem charge2_impossible : Impossible ⟨3,2,8,∅⟩ := k2_39.impossible
end SevenComponents

namespace SevenComponents
open Finset

theorem component_input : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False := by
  intro h m F P choice pos lo hi pr eq
  have real : Realizes ⟨3,h,2^((3^h).log2),∅⟩ :=
    ⟨F,m,P,pos,lo,hi,fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩,by simp,by simpa using eq⟩
  rcases choice with rfl|rfl
  · exact charge1_impossible real
  · exact charge2_impossible real

end SevenComponents

/- The odd exponent in a stripped seven-three balance is prime above 9999.
The component partition and normalization proof is adapted from the merged
SevenComponents.multiplier_bound and SevenComponents.odd_prime_of_component_tables. -/

namespace OMA.ShiftedPrime

open Finset SevenComponents

private theorem raw_multiplier
    (unfeasible : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H1)
    {T a : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (raw : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P, p))
    (tbig : 100 ≤ T)
    (zero : ∀ (G Y : ℕ) (P : Finset ℕ), 2^T ≤ Y → (2^T+1)*G = 2^T*Y+1 →
      (∀ p ∈ P, p.Prime ∧ 3 < p) → (∃ v : ℕ, Y=2^v) → G*(∏ p ∈ P, (p+1))=Y*(∏ p ∈ P, p) → False)
    (res : a % (2*T) = T) : a ≤ T := by
  classical
  by_contra! greater
  let m:=a/(2*T)
  have hm : a=T*(2*m+1) := by
    have id:=Nat.mod_add_div a (2*T)
    rw [res] at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only [m0,mul_zero,zero_add,mul_one] at hm
    exact (Nat.ne_of_gt greater) hm
  have long : 3*T≤a := by nlinarith only [hm,Nat.mul_le_mul_left T posm]
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-7)*3^5 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh tbig greater.le fac.symm fl upper
  have compnorm : a-7-u + ((3^(5-h):ℕ).log2)=a-T := by have := (levels hh).2.2; omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors tbig greater.le fac.symm
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h=1 ∨ h=2) (norm : u+((3^h:ℕ).log2)=t)
      (pos : 0<F) (lo : (2:ℚ)^t≤(1+1/(2:ℚ)^100)*F) (hi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)) : False := by
    apply unfeasible h t F S choice pos lo hi sp
    rw [←norm,pow_add]
    change F*2^(((3^h:ℕ).log2))*(∏q∈S,(q+1))=2^u*2^(((3^h:ℕ).log2))*3^h*(∏q∈S,q)
    linear_combination 2^(((3^h:ℕ).log2))*e
  have lf := fun ch => ex h u T (2^T+1) L ch norm (by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu) (fun p hp=>pr p (lp hp)) left
  have rf := fun ch => ex (5-h) (a-7-u) (a-T) G R ch compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : ((3^0:ℕ).log2)=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=5) : False := by
    subst h
    have l0 : ((3^(5-5):ℕ).log2)=0 := by decide
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact zero G _ R (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · exact hfiv rfl

theorem stripped_odd_prime
    (unfeasible : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H1)
    {b : ℕ} {P : Finset ℕ} (large : 10000 ≤ b) (odd : Odd b)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (raw : (2^b+1)*(∏ p ∈ P, (p+1)) = 2^(b-7)*243*(∏ p ∈ P, p)) : b.Prime := by
  let a := b
  change a.Prime
  change 10000 ≤ a at large
  by_contra comp
  let p:=a.minFac
  let T:=a/p
  have pp : p.Prime := Nat.minFac_prime (by omega : a≠1)
  have fac : a=T*p := (Nat.div_mul_cancel (Nat.minFac_dvd a)).symm
  have pT : p≤T := by
    have small := Nat.minFac_sq_le_self (by omega : 0<a) comp
    change p^2≤a at small
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw [←fac,←pow_two]; exact small
  have t100 : 100≤T := by
    by_contra! low
    have lim := Nat.mul_le_mul (by omega : T≤99) (pT.trans (by omega : T≤99))
    omega
  have oa := Nat.odd_iff.mp odd
  change a%2=1 at oa
  rw [fac,Nat.mul_mod] at oa
  have tmod : T%2=1 := by
    by_contra! bad
    have e : T%2=0 := by omega
    simp [e] at oa
  have pmod : p%2=1 := by rw [tmod,one_mul,Nat.mod_mod] at oa; exact oa
  have com : ¬(T+1).Prime := by
    intro hp
    have d:2∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
    omega
  have upper := raw_multiplier unfeasible pr raw t100
    (fun _ _ _=>no_zero_complement (by omega) com) (multiple_residue (by omega) (Nat.odd_iff.mpr pmod) fac)
  change a≤T at upper
  have bigger := Nat.mul_le_mul_left T pp.two_le
  omega

end OMA.ShiftedPrime

/- The twin-prime seed has a large prime factor with ternary residue two. -/

namespace OMA.ShiftedSeed

theorem large_root {b : ℕ} {P : Finset ℕ}
    (large : 9 ≤ b) (pb : b.Prime) (pa : (b+2).Prime)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^b+1) * (∏ p ∈ P, (p+1)) = 2^(b-7)*243*(∏ p ∈ P, p)) :
    ∃ t ∈ P, t.Prime ∧ t ∣ (2^b+1)/3 ∧ t%3=2 ∧ 2*b ∣ t-1 ∧ 2*b+1 ≤ t := by
  have ob := pb.odd_of_ne_two (by omega)
  have b3 : b%3=2 := by
    have db : ¬3 ∣ b := fun h => (by omega : 3≠b) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pb).mp h)
    have da : ¬3 ∣ b+2 := fun h => (by omega : 3≠b+2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pa).mp h)
    omega
  obtain ⟨C, eq, hm⟩ := R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) ob
  rw [Nat.add_comm 1 (2^b)] at eq
  change 2^b+1=3*C at eq
  have cofactor : (2^b+1)/3=C := by omega
  have cm : C%3=2 := (show C%3=b%3 from hm).trans b3
  obtain ⟨t,pt,tc,tm⟩ := R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C cm
  have ts : t ∣ 2^b+1 := by rw [eq]; exact tc.trans (dvd_mul_left C 3)
  have t2 : t≠2 := by
    rintro rfl
    have h := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) pb.ne_zero
    obtain ⟨k,hk⟩ := h
    omega
  have tall : 3<t := by have := pt.two_le; omega
  have member : t∈P := by
    have dv := dvd_mul_of_dvd_left ts (∏ p ∈ P, (p+1))
    rw [balance] at dv
    rcases pt.dvd_mul.mp dv with d | d
    · rcases pt.dvd_mul.mp d with dd | dd
      · have := Nat.le_of_dvd (by decide : 0<2) (pt.dvd_of_dvd_pow dd)
        omega
      · change t ∣ 3^5 at dd
        have h := Nat.le_of_dvd (by decide : 0<3) (pt.dvd_of_dvd_pow dd)
        omega
    · obtain ⟨p,pm,dp⟩ := (pt.prime.dvd_finsetProd_iff _).mp d
      simpa only [(Nat.prime_dvd_prime_iff_eq pt (pr p pm).1).mp dp] using pm
  letI : Fact t.Prime := ⟨pt⟩
  have seed := (ZMod.natCast_eq_zero_iff _ _).2 ts
  push_cast at seed
  have orderb : orderOf (-2 : ZMod t) = b := by
    have hpow : (-2 : ZMod t)^b=1 := by rw [ob.neg_pow]; linear_combination -seed
    rcases pb.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with one | self
    · have h := pow_orderOf_eq_one (-2 : ZMod t)
      rw [one,pow_one] at h
      have d3 : t∣3 := (ZMod.natCast_eq_zero_iff 3 t).mp (by push_cast; linear_combination -h)
      exact False.elim ((Nat.not_le_of_gt tall) (Nat.le_of_dvd (by decide : 0<3) d3))
    · exact self
  have nz : (-2 : ZMod t)≠0 := by
    intro h
    have d2 : t∣2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by push_cast; linear_combination -h)
    have := Nat.le_of_dvd (by decide : 0<2) d2
    omega
  have bd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [orderb] at bd
  have te := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have double := ob.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega : 2∣t-1) bd
  exact ⟨t,member,pt,cofactor ▸ tc,tm,double,by have := Nat.le_of_dvd (by omega : 0<t-1) double; omega⟩

end OMA.ShiftedSeed

/- Removal of a seed prime and control of its remaining successors. -/

namespace OMA.ShiftedCofactor
open Finset

/-- Erasing a root from both sides of a normalized balance frees one factor
of three because its successor is divisible by three. -/
theorem terminal_removal_normalized {b C t : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (ht : t.Prime) (big : 3<t)
    (root : t ∣ C) (res : t%3=2)
    (bal : C*(∏s∈P,(s+1)) = 2^(b-7)*81*(∏s∈P,s)) :
    t ∈ P ∧
    (∏s∈P.erase t,(s+1)) ∣ 2^(b-7)*3^3*(∏s∈P.erase t,s) := by
  classical
  have hd : t ∣ 2^(b-7)*81*(∏s∈P,s) := bal ▸ root.trans (dvd_mul_right C _)
  have mem : t ∈ P := by
    rcases ht.dvd_mul.mp hd with h | h
    · rcases ht.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide : 0<2) (ht.dvd_of_dvd_pow h)
        omega
      · change t ∣ 3^4 at h
        have := Nat.le_of_dvd (by decide : 0<3) (ht.dvd_of_dvd_pow h)
        omega
    · obtain ⟨s,hs,div⟩ := (ht.prime.dvd_finsetProd_iff _).mp h
      have same := (Nat.prime_dvd_prime_iff_eq ht (pr s hs)).mp div
      exact same.symm ▸ hs
  refine ⟨mem,?_⟩
  obtain ⟨u,hu⟩ := root
  obtain ⟨v,hv⟩ : 3 ∣ t+1 := by omega
  rw [←mul_prod_erase P (fun s : ℕ => s+1) mem,
      ←mul_prod_erase P (fun s : ℕ => s) mem, hu,hv] at bal
  have rem : (u*v)*(∏s∈P.erase t,(s+1)) = 2^(b-7)*3^3*(∏s∈P.erase t,s) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3*t) (by positivity)
    linear_combination bal
  exact rem ▸ dvd_mul_left _ _

/-- With a root of the cofactor of the original binary shift, the remaining
successor product divides a number with only three factors of three available
outside its prime support. -/
theorem terminal_removal {b t : ℕ} {P : Finset ℕ} (ob : Odd b)
    (pr : ∀ p ∈ P, p.Prime) (ht : t.Prime) (big : 3<t)
    (root : t ∣ (2^b+1)/3) (res : t%3=2)
    (bal : (2^b+1)*(∏s∈P,(s+1))=2^(b-7)*243*(∏s∈P,s)) :
    t ∈ P ∧
    (∏s∈P.erase t,(s+1)) ∣ 2^(b-7)*3^3*(∏s∈P.erase t,s) := by
  have dv : 3 ∣ 2^b+1 := by simpa using ob.nat_add_dvd_pow_add_pow 2 1
  have eq : 2^b+1 = 3*((2^b+1)/3) := (Nat.mul_div_cancel' dv).symm
  apply terminal_removal_normalized pr ht big root res
  rw [eq] at bal
  apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
  linear_combination bal

end OMA.ShiftedCofactor


namespace OMA.ShiftedCofactor
open Finset

private theorem successor_coprime {N p : ℕ} (hp : p.Prime) (large : 3 < p) :
    p.Coprime (2^N*3^3) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro div
  rcases hp.dvd_mul.mp div with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
    omega

/-- A prime above three dividing a successor must appear in the remaining support. -/
theorem successor_prime_mem {R : Finset ℕ} {N p s : ℕ} (pr : ∀ z ∈ R, z.Prime)
    (hd : (∏ z ∈ R, (z+1)) ∣ 2^N*3^3*(∏ z ∈ R, z))
    (hp : p.Prime) (large : 3 < p) (hs : s ∈ R) (div : p ∣ s+1) : p ∈ R := by
  have whole := div.trans ((Finset.dvd_prod_of_mem (fun z : ℕ => z+1) hs).trans hd)
  have pure := (successor_coprime hp large).dvd_of_dvd_mul_left whole
  obtain ⟨z,hz,dp⟩ := (hp.prime.dvd_finsetProd_iff _).mp pure
  exact ((Nat.prime_dvd_prime_iff_eq hp (pr z hz)).mp dp).symm ▸ hz

/-- No prime above three can contribute two factors to the entire successor product. -/
theorem successor_prime_sq_not_dvd {R : Finset ℕ} {N p : ℕ} (pr : ∀ z ∈ R, z.Prime)
    (hd : (∏ z ∈ R, (z+1)) ∣ 2^N*3^3*(∏ z ∈ R, z))
    (hp : p.Prime) (large : 3 < p) : ¬p^2 ∣ ∏ z ∈ R, (z+1) := by
  have sf : Squarefree (∏ z ∈ R, z) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun z hz w hw ne => ?_)
      (fun z hz => (pr z hz).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr z hz) (pr w hw)).mpr ne)
  intro sq
  have dvd := ((successor_coprime hp large).pow_left 2).dvd_of_dvd_mul_left (sq.trans hd)
  exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (by simpa only [pow_two] using dvd)

/-- Two distinct successors cannot share a prime above three. -/
theorem successor_prime_unique {R : Finset ℕ} {N p s t : ℕ} (pr : ∀ z ∈ R, z.Prime)
    (hd : (∏ z ∈ R, (z+1)) ∣ 2^N*3^3*(∏ z ∈ R, z))
    (hp : p.Prime) (large : 3 < p) (hs : s ∈ R) (ht : t ∈ R)
    (ds : p ∣ s+1) (dt : p ∣ t+1) : s = t := by
  classical
  by_contra ne
  apply successor_prime_sq_not_dvd pr hd hp large
  rw [← Finset.mul_prod_erase R (fun z : ℕ => z+1) hs, pow_two]
  exact Nat.mul_dvd_mul ds
    (dt.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) (Finset.mem_erase.mpr ⟨Ne.symm ne, ht⟩)))

end OMA.ShiftedCofactor

/- Valuation budgets in the residual support after one seed is removed. -/

namespace OMA.ShiftedCofactor
open Finset

theorem residual_valuations {Q : Finset ℕ} {N : ℕ}
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (hd : (∏ s ∈ Q, (s+1)) ∣ 2^N*3^3*(∏ s ∈ Q, s)) :
    ((∑ p ∈ Q, (p+1).factorization 3) ≤ 3) ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  classical
  have nonzero (p : ℕ) (hp : p ∈ Q) := (pr p hp).1.ne_zero
  have ppos : 0 < ∏ p ∈ Q, p := prod_pos fun p hp => (pr p hp).1.pos
  have spos : 0 < ∏ p ∈ Q, (p+1) := prod_pos fun p _ => Nat.succ_pos p
  have raw := (Nat.factorization_le_iff_dvd spos.ne'
    (Nat.mul_ne_zero (by positivity) ppos.ne')).mpr hd
  have count (r : ℕ) : (∏ p ∈ Q, p).factorization r =
      if r ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply nonzero]
    calc
      _ = ∑ p ∈ Q, (if p = r then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(pr p hp).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  have bound (r : ℕ) := raw r
  have formula (r : ℕ) :
      (∑ p ∈ Q, (p+1).factorization r) ≤
        ((if 2=r then N else 0) + (if 3=r then 3 else 0)) + (if r ∈ Q then 1 else 0) := by
    have h := bound r
    rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
      Nat.factorization_mul (by positivity) ppos.ne', Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, count] at h
    exact h
  have h3 : 3 ∉ Q := fun hp => (Nat.lt_irrefl 3) (pr 3 hp).2
  constructor
  · simpa [h3] using formula 3
  · intro r _ hr
    have n2 : 2 ≠ r := by omega
    have n3 : 3 ≠ r := by omega
    simpa [n2,n3] using formula r

end OMA.ShiftedCofactor

/- Removing a prime from the support changes its abundancy by an explicit factor. -/

namespace OMA.ShiftedWeight

open Finset

theorem relative_gap {x t H : ℚ} (hH : 1 ≤ H) (hx : 2*H ≤ x) (ht : 2*H ≤ t) :
    1 - 1/H ≤ (x/(x+1))*(t/(t+1)) := by
  have hpos : 0 < H := by linarith
  have hxp : 0 < x+1 := by linarith
  have htp : 0 < t+1 := by linarith
  have h1 : 1/(x+1) ≤ 1/(2*H) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1/(t+1) ≤ 1/(2*H) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have xeq : x/(x+1) = 1 - 1/(x+1) := by field_simp; ring
  have teq : t/(t+1) = 1 - 1/(t+1) := by field_simp; ring
  have sum : 1/(2*H) + 1/(2*H) = 1/H := by field_simp; ring
  rw [xeq,teq]
  nlinarith only [h1,h2,sum,mul_nonneg (le_of_lt (one_div_pos.mpr hxp)) (le_of_lt (one_div_pos.mpr htp))]

theorem interval_after_erasing {b t H : ℕ} {P : Finset ℕ} (large : 7 ≤ b)
    (nonzero : ∀ p ∈ P, 0<p) (tm : t ∈ P) (hH : 1 ≤ H)
    (hx : 2*H ≤ 2^b) (ht : 2*H ≤ t)
    (bal : (2^b+1)*(∏ p ∈ P,(p+1))=2^(b-7)*243*(∏ p ∈ P,p)) :
    let w := ∏ p ∈ P.erase t, (((p:ℚ)+1)/p)
    (243/128 : ℚ)*(1-1/(H:ℚ)) ≤ w ∧ w < (243/128 : ℚ) := by
  classical
  dsimp only
  let D : ℚ := ∏ p ∈ P.erase t, (p:ℚ)
  let N : ℚ := ∏ p ∈ P.erase t, ((p:ℚ)+1)
  have dpos : 0 < D := Finset.prod_pos fun p h => (by exact_mod_cast nonzero p (Finset.mem_of_mem_erase h))
  have htp : 0 < (t:ℚ) := by exact_mod_cast nonzero t tm
  have x0 : 0 < (2:ℚ)^b := by positivity
  have double : (2:ℚ)^b = 128*(2:ℚ)^(b-7) := by
    conv_lhs => rw [show b=7+(b-7) by omega,pow_add]
    norm_num
  have eq : ((2:ℚ)^b+1)*(((t:ℚ)+1)*N) = (2:ℚ)^(b-7)*243*((t:ℚ)*D) := by
    rw [←Finset.mul_prod_erase P (fun p:ℕ => p+1) tm,
      ←Finset.mul_prod_erase P (fun p:ℕ => p) tm] at bal
    have cast := congrArg (fun z : ℕ => (z:ℚ)) bal
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_one,
      Nat.cast_ofNat,N,D] using cast
  have weight : N/D = (243/128 : ℚ)*(((2:ℚ)^b/((2:ℚ)^b+1))*((t:ℚ)/(t+1))) := by
    field_simp
    linear_combination 128*eq - 243*t*D*double
  rw [Finset.prod_div_distrib]
  change (243/128 : ℚ)*(1-1/(H:ℚ)) ≤ N/D ∧ N/D < (243/128 : ℚ)
  rw [weight]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply relative_gap <;> exact_mod_cast (by assumption)
  · have a : (2:ℚ)^b / ((2:ℚ)^b+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have z : 0 ≤ (2:ℚ)^b / ((2:ℚ)^b+1) := by positivity
    have c : (t:ℚ)/(t+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have v := (mul_le_of_le_one_right z c).trans_lt a
    nlinarith

end OMA.ShiftedWeight

namespace OMA.ShiftedCofactor

/-- For a sufficiently large prime exponent, deleting a large root produces a
support with three powers of 3 available and abundancy in a specified interval.
Any verified exclusion of that interval therefore bounds the input exponent. -/
theorem shifted_of_gap {H : ℕ} (hH : 0 < H)
    (table : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H1)
    (gap : ∀ (R : Finset ℕ) (N : ℕ),
      (∀ p ∈ R, p.Prime ∧ 3<p ∧ p ∉ ({23,137,547}:Finset ℕ)) →
      (∏ p ∈ R,(p+1)) ∣ 2^N*3^3*(∏ p ∈ R,p) →
      (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ R, (((p:ℚ)+1)/p)) →
      (∏ p ∈ R, (((p:ℚ)+1)/p)) < (243/128 : ℚ) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H1 := by
  refine ⟨10004+4*H, ?_⟩
  intro a P ha oa pa _ _ pr hbal
  by_contra! large
  let b := a-2
  have hb : 10000 ≤ b := by dsimp [b]; omega
  have size : 4*H ≤ b := by dsimp [b]; omega
  have ab : a = b+2 := by dsimp [b]; omega
  have odda := Nat.odd_iff.mp oa
  have ob : Odd b := Nat.odd_iff.mpr (by omega)
  have bal : (2^b+1)*(∏ p ∈ P,(p+1)) = 2^(b-7)*243*(∏ p ∈ P,p) := by
    simpa only [b,Nat.sub_sub] using hbal
  have pp := OMA.ShiftedPrime.stripped_odd_prime table hb ob pr bal
  obtain ⟨t,hm,prime,root,res,_,lower⟩ := OMA.ShiftedSeed.large_root (by omega) pp (ab ▸ pa)
    (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) bal
  obtain ⟨_,dvd⟩ := terminal_removal ob (fun p hp => (pr p hp).1) prime
    ((pr t hm).2.1) root res bal
  have expE : b < 2^b := Nat.lt_two_pow_self
  obtain ⟨lo,hi⟩ := OMA.ShiftedWeight.interval_after_erasing (by omega : 7 ≤ b)
    (fun p hp => (pr p hp).1.pos) hm (show 1 ≤ 2*H by omega)
    (by omega) (by omega) bal
  apply gap (P.erase t) (b-7) (fun p hp => pr p (Finset.mem_of_mem_erase hp)) dvd _ hi
  refine le_trans ?_ lo
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hp : 0 < (H:ℚ) := by exact_mod_cast hH
  have one : 1 ≤ (H:ℚ) := by exact_mod_cast hH
  push_cast
  have hden : 1/(2*(H:ℚ)) ≤ 1/(H+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have exact_ratio : (H:ℚ)/(H+1) = 1-1/(H+1) := by field_simp; ring
  linarith

end OMA.ShiftedCofactor

/- The merged Search243 prefix language with its two-special-root pruning leaf disabled. -/

open Finset

namespace Search243
def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let ds := products B qs
    ds ++ ((ds.map (q * ·)).filter (· ≤ B))

def firstDouble (N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | f+1,b => if N ≤ b then b else firstDouble N f (2*b)

def raw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => ((List.range (k+1)).map fun j =>
    firstDouble (N+1) (2*N).log2 (2*(3^j*z)) - 1)
def avail (X : List ℕ) := X.filter fun q => X.all fun p => (p+1)%q != 0
def cost (n : ℕ) : ℕ := if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
def budget (X : List ℕ) : ℕ := 3 - (X.map fun p => cost (p+1)).sum
def num (X : List ℕ) : ℕ := (X.map (·+1)).prod
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  243*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

end Search243

namespace Search243
open Finset

/-- Products of subsets of a list, restricted as they are generated. -/

theorem mem_products {B : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ p ∈ F, p ∈ O) (pos : ∀ p ∈ F, 0<p)
    (cap : ∏ p ∈ F,p ≤ B) : (∏ p ∈ F,p) ∈ products B O := by
  induction O generalizing F with
  | nil =>
    have nil : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using sub p hp
    simp [nil,products]
  | cons q qs ih =>
    by_cases hq : q ∈ F
    · have ss : ∀ p ∈ F.erase q, p ∈ qs := by
        intro p hp
        exact (List.mem_cons.mp (sub p (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
      have eq := Finset.mul_prod_erase F (fun p : ℕ => p) hq
      have hle : ∏ p ∈ F.erase q,p ≤ ∏ p ∈ F,p := by
        rw [← eq]
        exact Nat.le_mul_of_pos_left _ (pos q hq)
      have hm := ih (F.erase q) ss (fun p hp => pos p (mem_of_mem_erase hp)) (hle.trans cap)
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨?_,by simpa using cap⟩)
      exact List.mem_map.mpr ⟨_,hm,eq⟩
    · apply List.mem_append_left
      apply ih F _ pos cap
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => hq (eq ▸ hp))

/-- All doubles of b, in increasing order until the first one reaching N.
Only the first can occur in [N,2N). -/

theorem firstDouble_eq {b N i f : ℕ} (hf : i ≤ f)
    (lo : N ≤ 2^i*b) (hi : 2^i*b < 2*N) : firstDouble N f b = 2^i*b := by
  induction i generalizing f b with
  | zero =>
    simp only [pow_zero,one_mul] at *
    cases f <;> simp [firstDouble,lo]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hb : b < N := by
        have hp : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ] at hi
        nlinarith
      rw [firstDouble,if_neg (by omega : ¬ N ≤ b)]
      rw [show 2^(i+1)*b = 2^i*(2*b) from by ring] at *
      exact ih (by omega) lo hi


theorem mem_raw {N k j i z p : ℕ} {O : List ℕ}
    (hN : N ≤ p) (hhi : p < 2*N-1) (hj : j ≤ k) (hi : 0 < i)
    (hz : z ∈ products N O) (eq : p+1=2^i*(3^j*z)) : p ∈ raw N k O := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have pos : 0 < 3^j*z := by by_contra! h; rw [show 3^j*z=0 from by omega, mul_zero] at eq; omega
  have e : 2^i*(2*(3^j*z)) = p+1 := by rw [eq,pow_succ]; ring
  have hpow : 2^i ≤ 2*N := (Nat.le_mul_of_pos_right _ (by positivity : 0<2*(3^j*z))).trans (by omega)
  have hf : i ≤ (2*N).log2 := (Nat.le_log2 (by omega)).mpr hpow
  have hh := firstDouble_eq (b:=2*(3^j*z)) hf (by omega : N+1≤2^i*(2*(3^j*z)))
    (by omega : 2^i*(2*(3^j*z))<2*(N+1))
  apply List.mem_flatMap.mpr
  refine ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  omega

end Search243

namespace Search243
open Finset
theorem shape {O : List ℕ} {k N p : ℕ} (hp : p.Prime) (hl : N ≤ p) (hN : 4≤N)
    (hu : p<2*N-1) (hk : (p+1).factorization 3 ≤ k)
    (small : ∀ c, c.Prime → 5≤c → c ∣ p+1 → c∈O ∧ (p+1).factorization c=1) :
    p ∈ raw N k O := by
  classical
  let n := p+1
  let F := n.primeFactors.filter fun q => q≠2 ∧ q≠3
  have hn : n ≠ 0 := by dsimp [n]; omega
  have primeF {c} (hc : c ∈ F) : c.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1
  have hF {c} (hc : c ∈ F) : c ∈ O ∧ n.factorization c=1 := by
    obtain ⟨hpc,h2,h3⟩ := mem_filter.mp hc
    exact small c (primeF hc) (by have := (primeF hc).two_le; have := (primeF hc).eq_two_or_odd; omega)
      (Nat.dvd_of_mem_primeFactors hpc)
  have n2 : 2 ∉ F := by simp [F]
  have n3 : 3 ∉ F := by simp [F]
  have df := Nat.prod_primeFactors_pow_factorization hn
  have en : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    by_cases h3 : c=3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,h2,h3⟩))
  have pe := Finset.prod_subset (f:=fun c => c^n.factorization c) en (by
    intro c _ hn'
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using hn'
    simp [z])
  have split : n = 2^n.factorization 2*(3^n.factorization 3*(∏ c ∈ F,c)) := by
    calc
      n = _ := df.trans pe
      _ = _ := by
        rw [prod_insert (by simp [n2]),prod_insert n3]
        congr 2
        exact prod_congr rfl fun c hc => by simp [(hF hc).2]
  have even : 2 ∣ n := by
    obtain ⟨a,h⟩ := hp.odd_of_ne_two (by omega)
    dsimp [n]
    exact ⟨a+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn even
  have wz : (2:ℕ) ≤ 2^n.factorization 2 :=
    (show 2^1 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) pos)
  have w3 : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have bound : (∏ c ∈ F,c) ≤ N := by
    change p+1 = _ at split
    have le := Nat.mul_le_mul wz (Nat.mul_le_mul_right (∏ c ∈ F,c) w3)
    rw [one_mul, ← split] at le
    omega
  exact mem_raw hl hu hk pos (mem_products O F (fun c hc => (hF hc).1)
    (fun c hc => (primeF hc).pos) bound) split
end Search243

namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547

  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

end Search243


namespace Search243
open Finset
theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _


end Search243

/- A uniform upper bound for the unseen factors, adapted from the merged Search243 proof of the seven-three component step. -/

open Finset

namespace OMA.ShiftTreeTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem bound (Q O : Finset ℕ) (N k : ℕ) (hN : 4 ≤ N)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤
      (((N:ℚ)+1)/((N:ℚ)-1))^(O.card+k) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have props (q : ℕ) (h : g q ≠ 1) : (g q).Prime ∧ 5 ≤ g q := by
    obtain ⟨hp,h2,h3⟩ := (hg q).2.2.1 h
    have odd := hp.eq_two_or_odd.resolve_left h2
    have hz : g q ≠ 3 := fun hz => h3 (Finset.mem_singleton.mpr hz)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have memChild {q} (hq : q ∈ Q) (h : g q ≠ 1) :=
    child _ (props q h).1 (props q h).2 q hq (hg q).1
  have nontriv {q} (hm : g q ∈ Q) : g q ≠ 1 := (hQ _ hm).ne_one
  have small {q} (hq : q ∈ Q) (hm : g q ∈ Q) : 2*g q ≤ q+1 := by
    have hqr := hge q hq
    have hgr := hge _ hm
    exact two_mul_le (hQ _ hm) (by omega) (hQ q hq) (by omega) (hg q).1
  let L := Q.filter (fun q => g q ∉ Q)
  have lQ : L ⊆ Q := Finset.filter_subset _ _
  have hpath : (∏ q ∈ Q,(1+1/(q:ℚ))) ≤ ∏ q ∈ L,B q :=
    path_bound g B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun q hq hm => by have := small hq hm; have := (hQ _ hm).two_le; omega)
      (fun q hq r hr hm he => ((memChild hq (nontriv hm)).2 r hr (he ▸ (hg r).1)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq hm => B_step (hQ _ hm).two_le (small hq hm))
  let A := L.filter (fun q => g q ≠ 1)
  let C := L.filter (fun q => ¬g q ≠ 1)
  let D := C.filter (fun q => 3 ∣ q+1)
  let M := C.filter (fun q => ¬3 ∣ q+1)
  have aL : A ⊆ L := Finset.filter_subset _ _
  have cL : C ⊆ L := Finset.filter_subset _ _
  have dQ : D ⊆ Q := (Finset.filter_subset _ _).trans (cL.trans lQ)
  have mC : M ⊆ C := Finset.filter_subset _ _
  have haCard : A.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      have h := (memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).1
      exact h.resolve_left (Finset.mem_filter.mp (aL hq)).2
    · intro q hq r hr he
      exact ((memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).2 r (lQ (aL hr))
        (he ▸ (hg r).1)).symm
  have hdCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg dQ (by simp)
    _ ≤ k := hv
  have pow2 (q : ℕ) (hq : q ∈ M) : q+1 = 2^(q+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
    intro c hc hd
    by_contra h2
    have hg1 := not_not.mp (Finset.mem_filter.mp (mC hq)).2
    have e := Finset.mem_singleton.mp ((hg q).2.1 hg1 c hc h2 hd)
    exact (Finset.mem_filter.mp hq).2 (e ▸ hd)
  have hM : (∏ q ∈ M, B q) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ _ rfl hN (fun q hq => hge q (lQ (cL (mC hq))))
    intro q hq r hr hlt
    have eq := pow2 q hq
    have er := pow2 r hr
    have hlt' : (q+1).primeFactorsList.length < (r+1).primeFactorsList.length := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt')
    rw [pow_succ] at h
    omega
  have ratN : (4:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ B N := by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith
  have major (T : Finset ℕ) (hT : T ⊆ Q) (j : ℕ) (hj : T.card ≤ j) :
      (∏ q ∈ T, B q) ≤ B N ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ b1 hj)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (hT hq)).pos)
      (fun q hq => B_anti (by omega) (hge q (hT hq)))
  have hm0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (lQ (cL (mC hq)))).pos
  have hd0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (dQ hq)).pos
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) B]
  change (∏ q ∈ A,B q) * (∏ q ∈ C,B q) ≤ B N ^ (O.card+k) * _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  rw [pow_add,mul_assoc]
  exact mul_le_mul (major A (aL.trans lQ) _ haCard)
    (mul_le_mul (major D dQ _ hdCard) hM hm0 (pow_nonneg (by linarith : 0 ≤ B N) _))
    (mul_nonneg hd0 hm0) (pow_nonneg (by linarith : 0 ≤ B N) _)

end OMA.ShiftTreeTail

namespace OMA.ShiftTreeTail

/-- A unit-cost ordinary label in the global ledger can appear in at most one
successor; if it appears, it belongs to the finite support. -/
theorem ordinary_label {Q : Finset ℕ} {r : ℕ} (pr : r.Prime)
    (ledger : (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0) :
    (∀ p ∈ Q, r ∣ p+1 → r ∈ Q) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, r ∣ p+1 → r ∣ q+1 → p=q := by
  classical
  have positive {p : ℕ} (dv : r ∣ p+1) : 1 ≤ (p+1).factorization r :=
    pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  constructor
  · intro p hp dv
    by_contra miss
    rw [if_neg miss] at ledger
    have lower := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization r)
      (fun _ _ => Nat.zero_le _) hp
    have := positive dv
    omega
  · intro p hp q hq dp dq
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ Q :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ => (s+1).factorization r)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at pair
    have lp := positive dp
    have lq := positive dq
    split at ledger <;> omega

/-- Bound the full abundance from a processed set X. The open ordinary labels O
may overapproximate the labels of X not used by any successor in X.
The global ternary cost is bounded by K and the processed cost is deducted. -/
theorem prefix_bound {Q X O : Finset ℕ} {N K : ℕ} (hN : 4 ≤ N)
    (pr : ∀ p ∈ Q, p.Prime) (sub : X ⊆ Q) (floor : ∀ p ∈ Q \ X, N ≤ p)
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ K)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (unused : ∀ r ∈ X, (∀ p ∈ X, ¬r ∣ p+1) → r ∈ O) :
    (∏ p ∈ Q, (1 + 1/(p:ℚ))) ≤ (∏ p ∈ X, (1 + 1/(p:ℚ))) *
      ((((N:ℚ)+1)/((N:ℚ)-1))^(O.card + (K - ∑ p ∈ X, (p+1).factorization 3)) *
        (((N:ℚ)+1)/((N:ℚ)-3))) := by
  classical
  have budget : (∑ p ∈ Q \ X, (p+1).factorization 3) ≤ K - ∑ p ∈ X, (p+1).factorization 3 := by
    have split := Finset.sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) sub
    omega
  have cap := bound (Q \ X) O N _ hN (fun p hp => pr p (Finset.mem_sdiff.mp hp).1) floor budget
  have tail := cap (by
    intro c pc lo p hp dp
    obtain ⟨pq,px⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨inside,unique⟩ := ordinary_label pc (ledger c pc lo)
    constructor
    · by_cases inX : c ∈ X
      · right
        apply unused c inX
        intro s sx ds
        exact px ((unique s (sub sx) p pq ds dp) ▸ sx)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨inside p pq dp, inX⟩)
    · intro s hs ds
      exact unique s (Finset.mem_sdiff.mp hs).1 p pq ds dp)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1/(p:ℚ)) sub, mul_comm (∏ _ ∈ Q \ X, _)]
  exact mul_le_mul_of_nonneg_left tail (Finset.prod_nonneg fun _ _ => by positivity)

end OMA.ShiftTreeTail

namespace OMA.TailGap

/-- A necessary integer inequality for the prefix numerator A and denominator B. -/
theorem integer_tail {A B H N c : ℕ} {total : ℚ}
    (hB : 0 < B) (hH : 1 < H) (hN : 4 ≤ N)
    (lower : (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) ≤ total)
    (upper : total ≤ (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c *
      (((N : ℚ) + 1) / (N - 3))) :
    243 * (H-1) * B * (N-1)^c * (N-3) ≤ 128 * H * A * (N+1)^(c+1) := by
  have Hpos : 0 < (H : ℚ) := by exact_mod_cast (show 0 < H by omega)
  have Bpos : 0 < (B : ℚ) := by exact_mod_cast hB
  have Ng : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have N1pos : 0 < (N : ℚ) - 1 := by linarith
  have N3pos : 0 < (N : ℚ) - 3 := by linarith
  have low :
      (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) = 243 * (H - 1 : ℚ) / (128 * H) := by
    field_simp
  have high :
      (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c * (((N : ℚ) + 1) / (N - 3)) =
      ((A : ℚ) * (N + 1 : ℚ) ^ (c+1)) / ((B : ℚ) * (N - 1 : ℚ)^c * (N - 3 : ℚ)) := by
    simp only [div_pow, div_mul_div_comm, pow_succ, mul_assoc]
  have bound := lower.trans upper
  rw [low, high] at bound
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have Q : 243 * (H - 1 : ℚ) * B * (N - 1 : ℚ)^c * (N - 3 : ℚ) ≤
      128 * H * (A : ℚ) * (N+1 : ℚ)^(c+1) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using cross
  have H1 : 1 ≤ H := by omega
  have N1 : 1 ≤ N := by omega
  have N3 : 3 ≤ N := by omega
  exact_mod_cast Q

/-- A prefix of weight A/B cannot already reach the strict upper bound. -/
theorem integer_prefix {A B : ℕ} {total : ℚ} (hB : 0 < B)
    (weight_le : (A : ℚ) / B ≤ total) (upper : total < 243 / 128) :
    128 * A < 243 * B := by
  have pos : 0 < (B : ℚ) := by exact_mod_cast hB
  have cross := (div_lt_div_iff₀ pos (by norm_num : (0 : ℚ) < 128)).mp (weight_le.trans_lt upper)
  exact_mod_cast (show 128 * (A : ℚ) < 243 * B by linarith)

end OMA.TailGap

/- Search semantics for the residual ordinary-prime and ternary budgets. -/
namespace Search243
open Finset

/-- The clipped cost in the search equals the true ternary valuation on a
prefix because the entire residual support has at most three factors of 3. -/
theorem prefix_cost_sum {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    (X.map (fun q => cost (q+1))).sum = ∑ q ∈ X.toFinset, (q+1).factorization 3 := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro q hq
  have hv : (q+1).factorization 3 ≤ 3 :=
    (Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) (hX hq)).trans ternary
  have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ (q+1).factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  norm_num at d1 d2 d3
  unfold cost
  split_ifs <;> omega

theorem prefix_budget_le {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 ≤ budget X := by
  have total := Finset.sum_sdiff hX (f := fun q : ℕ => (q+1).factorization 3)
  rw [budget, prefix_cost_sum hn hX ternary]
  omega

theorem ledger_avail {X : List ℕ} {c : ℕ} (cx : c ∈ X.toFinset)
    (unused : ∀ r ∈ X.toFinset, ¬ c ∣ r+1) : c ∈ (avail X).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_toFinset.mp cx, List.all_eq_true.mpr ?_⟩
  intro r hr
  exact bne_iff_ne.mpr fun h => unused r (List.mem_toFinset.mpr hr) (Nat.dvd_iff_mod_eq_zero.mpr h)

theorem ledger_frontier_child {Q : Finset ℕ} {X : List ℕ} (hX : X.toFinset ⊆ Q)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ p ∈ Q, (p+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨closed, one⟩ := OMA.ShiftTreeTail.ordinary_label hc (ledger c hc hc5)
  have cq := closed p hpQ hd
  have unique (r : ℕ) (hr : r ∈ Q) (dv : c ∣ r+1) : r = p := one r hr p hpQ dv hd
  refine ⟨?_,fun r hr dv => unique r (mem_sdiff.mp hr).1 dv⟩
  by_cases cx : c ∈ X.toFinset
  · exact Or.inr (ledger_avail cx fun r hr dv => hpX (unique r (hX hr) dv ▸ hr))
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem ledger_shape_factors {N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => hl.not_gt ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := ledger_frontier_child hX ledger hc hc5 pn hd
  have nc : c < N := by
    have hodd := (pr p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · obtain ⟨cq,miss⟩ := mem_sdiff.mp outside
      exact False.elim (miss (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  have hbal := ledger c hc hc5
  have hv := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hs : (p+1).factorization c ≤ ∑ q ∈ Q, (q+1).factorization c :=
    Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  have cap : (∑ q ∈ Q, (q+1).factorization c) ≤ 1 := by split at hbal <;> omega
  exact ⟨ch, le_antisymm (hs.trans cap) hv⟩

theorem ledger_scan {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0) :
    ∀ X N, 4≤N → Prefix Q X N → ∀ p∈Q, N≤p → p<2*N-1 → p ∈ raw N (budget X) (avail X) := by
  intro X N hN pref p hp hl hu
  have sub : X.toFinset ⊆ Q := fun q hq => ((pref.2 q).mp (List.mem_toFinset.mp hq)).1
  apply shape (pr p hp) hl hN hu
  · apply le_trans _ (prefix_budget_le pref.1 sub ternary)
    apply Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _)
    exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hh)).2⟩
  · exact ledger_shape_factors pr pref.2 ledger hp hl hu hN

end Search243

/- Soundness hypotheses for the residual 243/128 search after erasing one large terminal. -/

namespace Search243
open Finset

private theorem weight_form (X : Finset ℕ) (pos : ∀ p ∈ X, 0 < p) :
    (∏ p ∈ X, (1 + 1/(p:ℚ))) = ∏ p ∈ X, (((p:ℚ)+1)/p) := by
  apply prod_congr rfl
  intro p hp
  have hp' : (0:ℚ) < p := by exact_mod_cast pos p hp
  field_simp

private theorem prefix_value {X : List ℕ} (nodup : X.Nodup)
    (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  rw [weight_form _ pos, Finset.prod_div_distrib]
  have numerator : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ nodup
  have denominator : (∏ p ∈ X.toFinset, p) = X.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) nodup
  have numQ := congrArg (Nat.cast : ℕ → ℚ) numerator
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at numQ
  have denQ := congrArg (Nat.cast : ℕ → ℚ) denominator
  simp only [Nat.cast_prod] at denQ
  rw [numQ, denQ]

/-- The checker requires only an ordinary-label ledger, at most three ternary
charges, the allowed-prime restrictions and a two-sided abundance interval. -/
theorem residual_rules {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < 243/128) : Rules Q := by
  classical
  have prime (p) (hp : p ∈ Q) := (allowed p hp).1
  have locus {X N} (pref : Prefix Q X N) : X.toFinset ⊆ Q :=
    fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have full := weight_form Q (fun p hp => (prime p hp).pos)
  have dpos {X N} (pref : Prefix Q X N) : 0 < X.prod := by
    apply List.prod_pos
    intro p hp
    exact (prime _ ((pref.2 p).mp hp).1).pos
  refine ⟨?_,prime,?_,?_,?_,ledger_scan prime ternary ledger⟩
  · refine ⟨List.nodup_nil,?_⟩
    intro p
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hp
    have lo := (allowed p hp).2.1
    have ne : p ≠ 4 := fun e => by subst p; exact (by decide : ¬Nat.Prime 4) (prime _ hp)
    omega
  · intro p hp
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using (allowed p hp).2.2
  · intro X N pref
    apply OMA.TailGap.integer_prefix (dpos pref) _ upper
    rw [← full, ← prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos)]
    exact Finset.prod_le_prod_of_subset_of_one_le (locus pref)
      (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  · intro X N n4 pref
    have lo : ∀ p ∈ Q \ X.toFinset, N ≤ p := by
      intro p hp
      obtain ⟨pq,px⟩ := mem_sdiff.mp hp
      by_contra! lt
      exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
    have cap := OMA.ShiftTreeTail.prefix_bound (O := (avail X).toFinset)
      n4 prime (locus pref) lo ternary ledger (fun _ cx free => ledger_avail cx free)
    rw [full, prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos),
      List.toFinset_card_of_nodup (avail_nodup pref.1), ← prefix_cost_sum pref.1 (locus pref) ternary] at cap
    have lo' : (243/128 : ℚ) * (1-1/((2^64+1 : ℕ):ℚ)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p) := by
      norm_num at lower ⊢
      exact lower
    have cross := OMA.TailGap.integer_tail (A := num X) (B := X.prod) (H := 2^64+1)
      (c := (avail X).length+budget X) (dpos pref) (by decide) n4 lo'
      (by simpa only [budget, mul_assoc] using cap)
    exact fun h => (Nat.not_lt_of_ge (by simpa using cross)) h

end Search243

namespace CombinedPrimeScreen

private def bank0 (i : ℕ) : ℕ :=
  if i < 63 then
    if i < 31 then
     if i < 15 then
      if i < 7 then
       if i < 3 then
        if i < 1 then
         1806296895999313
        else
         if i < 2 then
          1279742288295208047668814967342360593697587582446365923297180408515120465159158190793511033216868075616191523
         else
          21500475796516356094144048994162636901576425593027962419251664910458137928528714373535675621035691403850640491484053
       else
        if i < 5 then
         if i < 4 then
          78473314303016191070738556066913061000080924637419059277722348887892482476789756810967463890149193060499759517965683501
         else
          77057679809823938558553008842630149651618884674274761273458872244701256300479217382148414427875694659290194076726721
        else
         if i < 6 then
          12883634762044334403979841710981272992328683283574305666128621557969173811785509521357200562446447918869447113245273085283445600871515567249
         else
          143825952857394619260985238586303676785126177545418461494868872827126162311767168860581406168339200687027977
      else
       if i < 11 then
        if i < 9 then
         if i < 8 then
          122642342429789677170447870108059668784621486494403900598145103295376849725885628133784614079846054644709153648655281739976103437129023263571065
         else
          8591925544588709058989942809693110084122576581901300838206821792755857694006010979864849789705603509441
        else
         if i < 10 then
          200097230746172639134613548031667338835690382535667246780719479183641689
         else
          25063503415466212221238811106009079459341439758910412885988547498408421398435658973387
       else
        if i < 13 then
         if i < 12 then
          445385534325979394616130049750781183439831375646102717757262500884032878120961347373685579698999090029941779
         else
          1110272510908085295394324638210106626888569196760565022162447486273459066845395888963
        else
         if i < 14 then
          24736165850559253732243485453174812119119821334810505663589356407749250938281810954921037431
         else
          3093010148120972117287953930274437525480066237325486792083312647290726130730896514235320204251235000035031
     else
      if i < 23 then
       if i < 19 then
        if i < 17 then
         if i < 16 then
          530954596522566354537161342972382594744424415685985128251569033696653582079947673584353561525016789778969154645841635517
         else
          15209825424280592262797068169806158519749831555749499971011363903868566371447363097842296033407872047
        else
         if i < 18 then
          34701192169036161293704657420432694093383444592543318346081291039717352298994868896571180349454079113072069767999
         else
          1546135098341836576578154671601937896173323455608472407239441054275507240194246789759013564345582990767771235
       else
        if i < 21 then
         if i < 20 then
          31695104220158903664221711832187122104185125181413145173198142735380342917359217753903289421
         else
          318178041299106801376057515778628164313526929660582591911799522622210504653216148811950806508053
        else
         if i < 22 then
          4543781942970861274545690772480131093830560014791070850792631614001513698320554040652604061028355858601020060378641261411113759
         else
          8351502286880856851364575123302411725612793125678486992417388471370995972310555332161962212743219025786779
      else
       if i < 27 then
        if i < 25 then
         if i < 24 then
          16161092400006022957665233920948212320216575930502227782144579761862101903874703066348943794337659763188623163
         else
          650582070697222108676930334058244407638929866467448655021157759259237381399146986210055298290943347451914996065823145890876384191
        else
         if i < 26 then
          2883916739064393555628276374404375358832520474197626976334098796761595169643221953543918358997
         else
          4198786677029197831141109839708951404644425065473905159842165755345972907107506011673050875754061152490972499
       else
        if i < 29 then
         if i < 28 then
          43263335080916541741766730890942073616001581909550653290329527890167898368091728791804950878135419193638739357347089
         else
          28892667151382496892862738840511470738468882951229713356757226515
        else
         if i < 30 then
          4205132862550628417901862752652093052841083500016076541821845773510130448347492713562878002179752000005788129379519081273546203656993604943405
         else
          57067607037561086582173385531084306326253098625006414349551045798440727359602086471227444535053004406903493722205
    else
     if i < 47 then
      if i < 39 then
       if i < 35 then
        if i < 33 then
         if i < 32 then
          5607524792214777416789563039895274247561535186115815021573210331677790050900115097949455760292490217159205885
         else
          224823802999544397315833722652037007181551172444306985082156996270466303327497995740920444499764075308667
        else
         if i < 34 then
          31620511821275180711230873521880454421587738551858473677657364436719880505609447706768694065105087530606727
         else
          3511332312289499062348159292305345654095028851919510500652695236824419086093713784685201624002144934892070019
       else
        if i < 37 then
         if i < 36 then
          124270412454439845582515251813736711754344223265677749250092313976280494974097493650311680157865054508055
         else
          936950064161816044648371198973602620098883405349027653718615445032043699190567876875081552160089907932291591
        else
         if i < 38 then
          89305787820536385020924601536266642374864962491507142124766218756099129787051207697
         else
          7937786077567128843491363756865162074402139106601030403445251490326274597214414998882240316481838361644093274587707
      else
       if i < 43 then
        if i < 41 then
         if i < 40 then
          519396197595915545677276083341397466427447660596242718893984999802811680389448375568219221207426451811321
         else
          53984554799326811032199415719055031908818113054576364884315197941109717859861042121112982783687648182639009686950899
        else
         if i < 42 then
          15050274804799677636531215190077617466228215377693525974028167673201045953941
         else
          7110892095920561177322514492658819988901448208171561933773659922683182811109917226447565683236872661820907556190901349
       else
        if i < 45 then
         if i < 44 then
          10093601316376221920555691659995239116952770031223916277378255306839685694906106998306961108393209311503493893212917693350588404447709084155
         else
          670266564758163498754340016948474909614194712234105127441526185708699502168044680078564276755
        else
         if i < 46 then
          362001159504595824234258107330374830081427845960431191011452890174562411696659587895830468328783007
         else
          15879704949112542038854257627548278301387473592068378584961170679226611600519116268831759153616080964169623953310828897491204972029332117
     else
      if i < 55 then
       if i < 51 then
        if i < 49 then
         if i < 48 then
          515280301828384823525767127813845640706750359903833595131389295080495303936784066953124621250583
         else
          5206717104543598554835114996433030240051272093636303704844927632228157498046111265937258096974610777643367835287
        else
         if i < 50 then
          474139123515719613268479733066458197812428357607634153840481552108393536792270166528205423
         else
          21790485931471254781539363949175033196691429092797247430875785727156767605277808068761020465961799854615690602339564739018795545698293
       else
        if i < 53 then
         if i < 52 then
          76972502409328546779312720740334301169874735391272005286801248140309214713293
         else
          682250146539117380749762134603934527160283594489283689876733680368146534652705654476791660801560077316223361683300014296722994433
        else
         if i < 54 then
          2646009257292354710163658836177724880681203663572446249997603457993506577228105944673342766728590045580957903498603436270852917
         else
          441826302236296876061093836980819451154118045431281762503481325555513794420676410233046853921584930859
      else
       if i < 59 then
        if i < 57 then
         if i < 56 then
          1005935474335820185088573662315324963486113142550848013369194219722193741233177312766211225516022170054655428271840777580409829024128940732495
         else
          461907566202295208759102022345902043733066364254547675932620882693430237966153978530649421500847
        else
         if i < 58 then
          15928691155588257165323830916159379103753376228190730918738394527465509085154249018889171987
         else
          116917644347783532396731065340768841431786489406206970887513607141613237656017717913967831321712875179395602143171977166293676566905
       else
        if i < 61 then
         if i < 60 then
          13682479794962375848422909137947709128788223059530003715451649874707153171219917633544769014759443761398164740088400623436410812467217
         else
          690434383922573882057773813890916100576037930971643762555312665532406364688156081708662435592039
        else
         if i < 62 then
          5364239865470818373237473388925978846233902184323185587556632491441981551922991993752891676019219227414281509094320803095043072658876445638223
         else
          2188371871172282718272744677940875282477547029303240239565404817981976305180853065023617966600896907370077202563328613178661012262394417721268439
   else
    if i < 95 then
     if i < 79 then
      if i < 71 then
       if i < 67 then
        if i < 65 then
         if i < 64 then
          1925001928590870492397207989437043812925178280763883825475721513261783064719418662023648297825099306485899
         else
          6780961829342479821127001960589719800020629339134041346642478402473764724993257996762719011558173232638478367810410302226527175395877
        else
         if i < 66 then
          1049327726234793018061707391825225020652060647148777489011147994346140348970686679340265
         else
          20089352213062256773232897222522155647692663410059284031370655646316859013474196574247286341847389743
       else
        if i < 69 then
         if i < 68 then
          54460077381568275979580993182872587945676472580524501700737127103856153423245033073259552882273996600398742302404189551
         else
          646026622713120756239592038063912580678594658878090009176929568105120939137443567825022241394282719390037186347
        else
         if i < 70 then
          9437047202172746272527849409991474915555361173898513675343858510148196984328965
         else
          9969609497718731045113591066354156030165334424191873827958442992161435140334933925962545782394261909367711495011058530072236075019390499831
      else
       if i < 75 then
        if i < 73 then
         if i < 72 then
          75463461270087424423223199462644479522280484032594950147216926441712892216649241353006007755161521884438013139619013
         else
          366734847983641822570733216465459738059299010567981572888404959896196151115321771726336862388804057197921
        else
         if i < 74 then
          6624761586560834345895921729140109982901764953779391735625229748832226093701278124478510346558704519079518139
         else
          4929701258968649713711047716507958282319856181131305927909557095435948504225541714485911864661406417283627470496863495035
       else
        if i < 77 then
         if i < 76 then
          3080369731977835212902061869733237798274915443624497793251980165875468976053256245523
         else
          573234217206112684193127261087393820105149963715578624056722242361890741763722711828605918497685966128207
        else
         if i < 78 then
          39412892888128529760447547627402478416577900765709669711680215878481064244648207553253223367737
         else
          626008171110522637901861820510701209037334731759885787019597017004089299990764274722766862223993802292047935179320222053397197238021674263408757113555
     else
      if i < 87 then
       if i < 83 then
        if i < 81 then
         if i < 80 then
          11694828801415256363290818983117740544572110796435745170186850470411239794611349320295162803
         else
          113881447958928086806109456437903680905810654044617860249616743897889
        else
         if i < 82 then
          865570393778186394363529261559147987150637716115819180721043000900523059874458180827107287380356784256286523
         else
          5465131527267026993628958213533230657750296744536993873209851055554445666719325711024665833
       else
        if i < 85 then
         if i < 84 then
          11009207473394178307143719338986492711629028261576667814173591867045901768506693582995633847390597
         else
          184375785445428957875821243241630157882997033666881242381549098522768552220779188296971454152888173677
        else
         if i < 86 then
          1399391736373915468648093378668042166768646430876456198739945306928111443355554811682088072001701268681010197442136437205
         else
          3111179367612053312215251761084534276960559823738778939754644534480766064592526360327769701824470884925338428615489066161922566097
      else
       if i < 91 then
        if i < 89 then
         if i < 88 then
          13557503843294050983355650175166769989286200012561949066562202755233901652074502951967804783800899252881811973705065230863491175881377060786719173376569721259939727671
         else
          637020210402351459812357552460270981081169887421000043501507097006667562319660859396168704608904986379145158125987832933
        else
         if i < 90 then
          4273233163650314637489329591423225529950123913908844013836318227289254342550253890675177542760612663966279591748079
         else
          60631486155409082357441604476379237921910967425315067372008970541445408503291553485288297688275134929028387840366250091260346819
       else
        if i < 93 then
         if i < 92 then
          1129012727568857908654438151458211671088145339579818234655419644532122377371975442766442716550806105878879544791
         else
          69433595261895246742419087820655580204958025659621601222772204713549304593501132691136256674300505
        else
         if i < 94 then
          35831032436822856308224553247432362500281487851633216986520112137013570704794366701753880319911124624567
         else
          4519207155169988247617053324072143256680936745945561667075243321787698656090566889183778576023574026083589072637560041996704528778958296640559713002446909333569395970041
    else
     if i < 111 then
      if i < 103 then
       if i < 99 then
        if i < 97 then
         if i < 96 then
          1074256707301128633544261910768292073837119080862744703537322075077103333054619559869940652605024344588599858361447530251629685
         else
          419920956006642321786365878390860939359063745184737452315259476475742240310381167133515014777982185984276541562087353771651
        else
         if i < 98 then
          1056995469547577382917639698182770408225015502196275575652537581658744242854968219060512963
         else
          19617698248150904853489411737832892727491766457568841764330758812262294352984882274448715348662090314822808272322538229928136971
       else
        if i < 101 then
         if i < 100 then
          4337752619608759224868542035497266524140150045833844316443037935102750958175327367032062226993651204224655993513287
         else
          199835515027267178899517107621278079379203672389652466391374349384525855134625957237943296091018764407269297
        else
         if i < 102 then
          122191735084644437058861357431456194473560471348836217422273224194776919552516620798828210152864574861262258647491
         else
          35548505456644788912078334810373758068042799762984198234795564857577456349773673642071294169156233300257683363680641493452624639332914388725191741879492053787855481
      else
       if i < 107 then
        if i < 105 then
         if i < 104 then
          341418377911979760933967870510350398660032829966909966994050550031024824361
         else
          80751656452571834327772227195419350222580982126857219925160943050115139168115562604183841499116922541568963
        else
         if i < 106 then
          2065423361856663741231213457571773918417098071347209467130544182167374810551073329105222214407619415570881031036878941931
         else
          1356805898577616397258882059743998422682184800919141671439033920063421840702422250940942200085666089842229287971955148580059962045537
       else
        if i < 109 then
         if i < 108 then
          281348327340465860337549690733392401640677089827511917934142806917403186314637759214312543186103778180903192721843132175811499
         else
          16412597146420715524526952486556334960299652709476432984319264521109460236888924221464552244661563984998741776970549162955
        else
         if i < 110 then
          104747278526338509445068766214237993355285679220519055241044863773022936247620024645358473527062806181780168559129657717124357258443959
         else
          5933691803342966083365221425877270819018035570798800056893563133351468213978053372662620513514222669752214125236919846974033622044192681
     else
      if i < 119 then
       if i < 115 then
        if i < 113 then
         if i < 112 then
          21660828886406317149563132773648485930688400259526361381733623860286691679165803
         else
          497453191998026296187362263038053376847650660933235526492249998239637013162731882665506841297615742592326301576857245947942539
        else
         if i < 114 then
          4750067517267832446229392365919220535532435492567609465152844996385641226581689229949
         else
          139663605710463492685218717552671189830055349883662458915408825606213140534312850077398996050774512810109100690053564603932952222805554368897
       else
        if i < 117 then
         if i < 116 then
          6886660769830913059790320324391974108288918667411311757985419426374935704909592066848557235
         else
          4561474376727380065291508363204899491721212249776298444054463231792654722576943008383087302424398979294891
        else
         if i < 118 then
          9385773545671698547860939050146411418979561241994193925087966982311363779001159600529634822622175079951368575770833
         else
          7161649514172099397838295422620206523761311340225438343871327650592738366991789185768010949295001448919243662099992200343543036721511871522420264962460560753221837465409606233903871857024667607863606641
      else
       if i < 123 then
        if i < 121 then
         if i < 120 then
          6126583290187605375770222942787434065154227615989530315097641019970576937009537790858473562231934710979808998864697587059037
         else
          5737731029027838602747457444542961394382881370983032173708490806704021125782359098374848481126297580026354111868710762700214741082631301771999138175763043
        else
         if i < 122 then
          2751519138028988179544781598631178895739557722446898697471908909514537130982037878894248679982752994261358366802043651796965
         else
          6356698803240329183428290543378647738045543111482603153274660501773009939131823185641550526528961081220420503497489910629646025114893571416123637058181730145524557827863829
       else
        if i < 125 then
         if i < 124 then
          19639459631882296117407892361872767600120604327880525018699797682255964615182945843774053659881369856116930971696436591170842280240478564675032344250747354304806187134384101
         else
          357693531200696201679857177444111513932534046994806858065331653610096846446422895026730317675300717769919043114606038676711531262238392822555164604379149431378179497905126906159948620876241552146394516331554998370988573741161596106474839445976734834138124656360560754645780939
        else
         if i < 126 then
          4767735200921196084892911847772473812894063352442085768866731982503998854871675779513249296549391284463420540668617911361839897083813203168407483472805
         else
          17100441489201650041883299730061171945453786642830833363100552150570471225615351073202234524544680628755383520468123127798224051074746852046694394009165801035108544125165489960641374128498558975287435887606846640154037124774540008097113971485858918355607877424971486829818185971312253843267256560569965977293268836313871844180590134148899808735154379577375702985303624032673745371266254918365253803660990750415530017004153369834234729128612584343199723821098618738472660038345318037110256299061014024505737973262901483488637511945333907849042657563437231074337362948618259536642912457160782226979302380401237950573546752205311201293187907940203036112631907632337560504471930729146998670522651799863197596897325960703383756033315459176674722592310130740744150138080146040148304482109989048386137997897714789619702847417501916312499286313346389572824385875035950196823185614630195523839118534689507361023735928399564462195481026555901704914261214393369774543367828112133353655959025815053095685595793067336846385536068472363656723907678875685695151407186812083112164149086898963087521038571765034803217458301203109121444254390759545288414861162711191720818104314081055263721770418141955971585587939424028459015191437593634209523021019374275495

private def bank1 (i : ℕ) : ℕ :=
  if i < 63 then
    if i < 31 then
     if i < 15 then
      if i < 7 then
       if i < 3 then
        if i < 1 then
         1
        else
         if i < 2 then
          1
         else
          1
       else
        if i < 5 then
         if i < 4 then
          1
         else
          1
        else
         if i < 6 then
          1
         else
          1
      else
       if i < 11 then
        if i < 9 then
         if i < 8 then
          83
         else
          1
        else
         if i < 10 then
          1
         else
          1
       else
        if i < 13 then
         if i < 12 then
          1
         else
          1
        else
         if i < 14 then
          1
         else
          1
     else
      if i < 23 then
       if i < 19 then
        if i < 17 then
         if i < 16 then
          1
         else
          173
        else
         if i < 18 then
          1
         else
          1
       else
        if i < 21 then
         if i < 20 then
          1
         else
          1
        else
         if i < 22 then
          67
         else
          1
      else
       if i < 27 then
        if i < 25 then
         if i < 24 then
          1
         else
          1
        else
         if i < 26 then
          1
         else
          1
       else
        if i < 29 then
         if i < 28 then
          1
         else
          1
        else
         if i < 30 then
          1
         else
          1
    else
     if i < 47 then
      if i < 39 then
       if i < 35 then
        if i < 33 then
         if i < 32 then
          1
         else
          1
        else
         if i < 34 then
          1
         else
          1
       else
        if i < 37 then
         if i < 36 then
          73
         else
          1
        else
         if i < 38 then
          1
         else
          1
      else
       if i < 43 then
        if i < 41 then
         if i < 40 then
          216943
         else
          1
        else
         if i < 42 then
          773
         else
          1
       else
        if i < 45 then
         if i < 44 then
          1
         else
          277
        else
         if i < 46 then
          1
         else
          1
     else
      if i < 55 then
       if i < 51 then
        if i < 49 then
         if i < 48 then
          1
         else
          1
        else
         if i < 50 then
          71
         else
          1
       else
        if i < 53 then
         if i < 52 then
          1
         else
          1
        else
         if i < 54 then
          1
         else
          1
      else
       if i < 59 then
        if i < 57 then
         if i < 56 then
          29299
         else
          1
        else
         if i < 58 then
          1
         else
          1
       else
        if i < 61 then
         if i < 60 then
          1
         else
          1
        else
         if i < 62 then
          113
         else
          1
   else
    if i < 95 then
     if i < 79 then
      if i < 71 then
       if i < 67 then
        if i < 65 then
         if i < 64 then
          1291
         else
          1
        else
         if i < 66 then
          1
         else
          1
       else
        if i < 69 then
         if i < 68 then
          1
         else
          1
        else
         if i < 70 then
          1
         else
          1
      else
       if i < 75 then
        if i < 73 then
         if i < 72 then
          17359
         else
          1
        else
         if i < 74 then
          1
         else
          1
       else
        if i < 77 then
         if i < 76 then
          1
         else
          1
        else
         if i < 78 then
          1
         else
          1
     else
      if i < 87 then
       if i < 83 then
        if i < 81 then
         if i < 80 then
          1
         else
          1
        else
         if i < 82 then
          1
         else
          1
       else
        if i < 85 then
         if i < 84 then
          1
         else
          1
        else
         if i < 86 then
          1
         else
          1
      else
       if i < 91 then
        if i < 89 then
         if i < 88 then
          67
         else
          1
        else
         if i < 90 then
          1
         else
          1
       else
        if i < 93 then
         if i < 92 then
          1
         else
          1
        else
         if i < 94 then
          1
         else
          1
    else
     if i < 111 then
      if i < 103 then
       if i < 99 then
        if i < 97 then
         if i < 96 then
          22019
         else
          1
        else
         if i < 98 then
          1
         else
          1
       else
        if i < 101 then
         if i < 100 then
          1
         else
          1
        else
         if i < 102 then
          1
         else
          1
      else
       if i < 107 then
        if i < 105 then
         if i < 104 then
          1
         else
          1
        else
         if i < 106 then
          1
         else
          1
       else
        if i < 109 then
         if i < 108 then
          1
         else
          1
        else
         if i < 110 then
          1
         else
          53
     else
      if i < 119 then
       if i < 115 then
        if i < 113 then
         if i < 112 then
          109
         else
          1
        else
         if i < 114 then
          1
         else
          59
       else
        if i < 117 then
         if i < 116 then
          1
         else
          1
        else
         if i < 118 then
          1
         else
          1
      else
       if i < 123 then
        if i < 121 then
         if i < 120 then
          41273
         else
          1
        else
         if i < 122 then
          1
         else
          1
       else
        if i < 125 then
         if i < 124 then
          1
         else
          83
        else
         if i < 126 then
          1
         else
          398847964969

private def witnessed (p d : ℕ) : Bool := decide (1 < d ∧ d < p ∧ p % d = 0)

private theorem witnessed_false {p : ℕ} (hp : p.Prime) (d : ℕ) : witnessed p d = false := by
  simp only [witnessed, decide_eq_false_iff_not]
  rintro ⟨hd, hu, dv⟩
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero dv) with h | h <;> omega

private def bad (p m : ℕ) : Bool :=
  let g := Nat.gcd p m
  decide (1 < g ∧ g < p)

private theorem bad_false {p : ℕ} (hp : p.Prime) (m : ℕ) : bad p m = false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd m) (Nat.gcd_dvd_left _ _) with h | h <;> simp [bad, h]

private def smallBlock (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
     if i < 4 then
      if i < 2 then
       if i < 1 then
        294240295513978742184425713079719238212634892697423839232
       else
        7738470224632942734419630829167352078871647372722581509
      else
       if i < 3 then
        4862772553868067502982641461785008279856846211306516483
       else
        311097793688119071090131293771360587498208573156545790144
     else
      if i < 6 then
       if i < 5 then
        1078948696772207990119114320162666612965277912897945612736
       else
        4602368048124015378416612123705949788747168323390428227
      else
       if i < 7 then
        301902745723652529574356841890539081576864562796554354885
       else
        686631709032680880764668634362181486481955370812510057152
    else
     if i < 12 then
      if i < 10 then
       if i < 9 then
        494996077694492443225864273232634244473930821076224094531
       else
        305087462836940692459628443254524932628135047182408249536
      else
       if i < 11 then
        1863592803380879890272822732628713250200541728558995746816
       else
        1279801410868022230366547106341162833008670782345670558147
     else
      if i < 14 then
       if i < 13 then
        294240266284215346754470004726081661558669452116581679296
       else
        519590443366981111278334316397491301839803035558378221895
      else
       if i < 15 then
        691275233870210667810085338584680378636241179877147744067
       else
        294240295513829258957271467881401397132573620057113907423
   else
    if i < 24 then
     if i < 20 then
      if i < 18 then
       if i < 17 then
        7742995034348841756388287095689774025079614091424707397
       else
        5341678074058894752052969002615045056361952704497188867
      else
       if i < 19 then
        294407982822406530477109520435081763426526504487784075456
       else
        79125982780005788727534423479956466635177987271570880
     else
      if i < 22 then
       if i < 21 then
        1672266562637802949753962768697289813436605951683509112835
       else
        302453485578061025793483215903292153057210292195372642501
      else
       if i < 23 then
        19996189678600197972030319556650725881748305459765589056
       else
        495000193283101277813678510932366344556441123158789747011
    else
     if i < 28 then
      if i < 26 then
       if i < 25 then
        294360209439680832974190330751791349903631274027987857629
       else
        16929316201001577484757565626821238582878728899774132672
      else
       if i < 27 then
        1083474366490261806480693080859881556033155029892476960771
       else
        294240267471261713561098450013453666627164092777211625671
     else
      if i < 30 then
       if i < 29 then
        516538921511612846430147808624311353792925251742795051339
       else
        1868231810168647652980690172486532033779479815836045935299
      else
       if i < 31 then
        304967764300131607472839648238855056641412018775865446609
       else
        2263572613746437524553850285827414888653049051178479661061

private def screen (p : ℕ) : Bool :=
  if p < 2048 then witnessed p (((smallBlock (p/64)) >>> (6*((p/2)%32)))%64)
  else bad p 307444891294245705 || bad p (bank0 ((p/1)%127)) || bad p (bank1 ((p/32)%127))

def reject (p : Nat) : Bool := p == 23 || p == 137 || p == 547 || screen p

theorem reject_false {p : Nat} (hp : p.Prime) (h23 : p ≠ 23) (h137 : p ≠ 137)
    (h547 : p ≠ 547) : reject p = false := by
  simp only [reject, beq_eq_false_iff_ne.mpr h23, beq_eq_false_iff_ne.mpr h137,
    beq_eq_false_iff_ne.mpr h547, Bool.false_or, screen]
  split
  · exact witnessed_false hp _
  · simp [bad_false hp]

end CombinedPrimeScreen

/- The checker skips a gap only after inspecting every candidate supplied by the scan rule.
Fuel exhaustion leaves the branch unverified. -/

namespace Search243

def firstAllowed (reject : ℕ → Bool) (N : ℕ) : ℕ → List ℕ → ℕ
  | stop, [] => stop
  | stop, p :: ps =>
    if N ≤ p ∧ p < stop ∧ reject p = false then firstAllowed reject N p ps
    else firstAllowed reject N stop ps

theorem firstAllowed_le_stop (reject : ℕ → Bool) (N stop : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      exact (ih p).trans hp.2.1.le
    · exact ih stop

theorem firstAllowed_bounds (reject : ℕ → Bool) {N stop : ℕ} (h : N ≤ stop)
    (ps : List ℕ) : N ≤ firstAllowed reject N stop ps ∧ firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact ⟨h, le_rfl⟩
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      have b := ih hp.1
      exact ⟨b.1, b.2.trans hp.2.1.le⟩
    · exact ih h

theorem firstAllowed_le {reject : ℕ → Bool} {N stop p : ℕ} {ps : List ℕ}
    (hp : p ∈ ps) (hn : N ≤ p) (hr : reject p = false) : firstAllowed reject N stop ps ≤ p := by
  induction ps generalizing stop with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hq
    · simp only [firstAllowed]
      by_cases lt : p < stop
      · rw [if_pos ⟨hn, lt, hr⟩]
        exact (firstAllowed_bounds reject hn qs).2
      · rw [if_neg (fun e => lt e.2.1)]
        exact (firstAllowed_le_stop reject N stop qs).trans (by omega)
    · simp only [firstAllowed]
      split <;> exact ih hq

def nextAllowed (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (raw N (budget X) (avail X))

theorem prefix_jump {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {N : ℕ} {X : List ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) : Prefix Q X (nextAllowed reject X N) := by
  have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
    (raw N (budget X) (avail X))
  change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2]
  constructor
  · exact fun ⟨hq, hp⟩ => ⟨hq, hp.trans_le b.1⟩
  rintro ⟨hq, hp⟩
  refine ⟨hq, ?_⟩
  by_contra! hn
  have hm := R.scan X N hN h p hq hn (hp.trans_le b.2)
  exact (not_le_of_gt hp) (firstAllowed_le hm hn (hr p hq))

theorem prefix_include {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∈ Q) : Prefix Q (N::X) (N+1) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2, h.1⟩, ?_⟩
  intro q
  simp only [List.mem_cons, h.2]
  constructor
  · rintro (rfl | ⟨hq, lt⟩)
    · exact ⟨hn, by omega⟩
    · exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    by_cases he : q=N
    · exact Or.inl he
    · exact Or.inr ⟨hq, by omega⟩

theorem prefix_exclude {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∉ Q) : Prefix Q X (N+1) := by
  refine ⟨h.1, ?_⟩
  intro q
  rw [h.2]
  constructor
  · rintro ⟨hq, lt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    have : q ≠ N := fun e => hn (e ▸ hq)
    exact ⟨hq, by omega⟩

def autoCheck (reject : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, X, N =>
    if 243*X.prod ≤ 128*num X then true else
    if goodUpper X N then true else
    let M := nextAllowed reject X N
    if M=N then autoCheck reject f (N::X) (N+1) && autoCheck reject f X (N+1)
    else autoCheck reject f X M

theorem autoSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ)
    (hN : 4 ≤ N) (h : Prefix Q X N) (v : autoCheck reject fuel X N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [autoCheck] at v
  | succ f ih =>
    simp only [autoCheck] at v
    split at v
    · rename_i hh
      exact (Nat.not_le.mpr (R.excess X N h)) hh
    split at v
    · rename_i hh
      exact R.deficit X N hN h hh
    split at v
    · obtain ⟨ha, hb⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using v)
      by_cases hn : N ∈ Q
      · exact ih (N::X) (N+1) (by omega) (prefix_include h hn) ha
      · exact ih X (N+1) (by omega) (prefix_exclude h hn) hb
    · have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
          (raw N (budget X) (avail X))
      exact ih X _ (hN.trans b.1) (prefix_jump R hr hN h) v

def NoPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) → Prefix Q X N → False

theorem closeAuto {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : autoCheck reject fuel X N = true) : NoPrefix reject X N :=
  fun _ R hr h => autoSound R hr fuel X N hN h checked

theorem closeJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : nextAllowed reject X N = M) (child : NoPrefix reject X M) : NoPrefix reject X N := by
  intro Q R hr h
  apply child Q R hr
  rw [← step]
  exact prefix_jump R hr hN h

theorem closeSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : NoPrefix reject (N::X) (N+1)) (no : NoPrefix reject X (N+1)) : NoPrefix reject X N := by
  intro Q R hr h
  by_cases hn : N ∈ Q
  · exact yes Q R hr (prefix_include h hn)
  · exact no Q R hr (prefix_exclude h hn)

end Search243

/- Evaluate the first doubling above the bound with a quotient and one binary shift. -/

namespace Search243

def fastDouble (N b : ℕ) : ℕ :=
  if N < b then b else b <<< ((N / b).log2 + 1)

theorem firstDouble_fast (N b : ℕ) :
    firstDouble (N+1) (2*N).log2 b = fastDouble N b := by
  by_cases hb : N < b
  · rw [fastDouble, if_pos hb]
    cases (2*N).log2 <;> simp [firstDouble, show N+1 ≤ b by omega]
  rw [fastDouble, if_neg hb, Nat.shiftLeft_eq, Nat.mul_comm b]
  by_cases b0 : b = 0
  · subst b
    have zero (f : ℕ) : firstDouble (N+1) f 0 = 0 := by
      induction f with
      | zero => rfl
      | succ f ih => simpa [firstDouble] using ih
    simp [zero]
  have bp : 0 < b := Nat.pos_of_ne_zero b0
  have bn : b ≤ N := Nat.le_of_not_gt hb
  have n0 : N ≠ 0 := by omega
  have dv : 0 < N / b := Nat.div_pos bn bp
  have bound := Nat.log2_self_le dv.ne'
  have lower : 2^(N/b).log2 * b ≤ N := (Nat.le_div_iff_mul_le bp).mp bound
  have upper : N < 2^((N/b).log2+1)*b := (Nat.div_lt_iff_lt_mul bp).mp Nat.lt_log2_self
  apply firstDouble_eq
  · rw [Nat.log2_two_mul n0]
    exact Nat.add_le_add_right ((Nat.le_log2 n0).mpr (bound.trans (Nat.div_le_self _ _))) 1
  · omega
  · calc
      2 ^ ((N/b).log2 + 1) * b = 2 * (2 ^ (N/b).log2 * b) := by rw [pow_succ]; ac_rfl
      _ < 2 * (N + 1) := by omega

def fastRaw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => (List.range (k+1)).map fun j =>
    fastDouble N (2*(3^j*z)) - 1

theorem raw_eq_fastRaw (N k : ℕ) (O : List ℕ) : raw N k O = fastRaw N k O := by
  simp only [raw, fastRaw, firstDouble_fast]

theorem fastRaw_eq {N : ℕ} (_hN : 4 ≤ N) (k : ℕ) (O : List ℕ) : fastRaw N k O = raw N k O :=
  (raw_eq_fastRaw N k O).symm

end Search243

/- Carry the prefix products, remaining factors and ternary budget through the search.
The correctness proof identifies the carried values with the original scan rules. -/

namespace Search243

structure Cache where
  avail : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ

def cacheFrom (X : List ℕ) : Cache := ⟨avail X, budget X, 128*num X, 243*X.prod⟩

def cacheInsert (s : Cache) (p : ℕ) : Cache :=
  ⟨p :: s.avail.filter (fun q => (p+1)%q != 0), s.budget - cost (p+1),
   (p+1)*s.num, p*s.den⟩

theorem avail_prefix_cons {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    avail (N::X) = N :: (avail X).filter (fun q => (N+1)%q != 0) := by
  have hodd := (R.prime N hn).odd_of_ne_two (by omega)
  have all : X.all (fun p => (p+1)%N != 0) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have ⟨hq,lt⟩ := (h.2 p).mp hp
    have hne : p ≠ N-1 := by
      have pn := R.prime p hq
      by_cases hp2 : p = 2
      · omega
      obtain ⟨u,hu⟩ := pn.odd_of_ne_two hp2
      obtain ⟨v,hv⟩ := hodd
      omega
    rw [Nat.mod_eq_of_lt (show p+1<N by omega)]
    simp
  have one : (N+1)%N = 1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp [avail, List.all_cons, all, one, List.filter_filter]

theorem cacheInsert_eq {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    cacheInsert (cacheFrom X) N = cacheFrom (N::X) := by
  simp only [cacheInsert,cacheFrom,avail_prefix_cons R hN h hn,num,List.map_cons,List.prod_cons,
    budget,List.sum_cons]
  congr 1 <;> first | omega | ac_rfl

def upperTest (s : Cache) (N : ℕ) : Bool :=
  let m := s.avail.length+s.budget
  decide (s.num*(2^64+1)*(N+1)^(m+1) < s.den*2^64*(N-1)^m*(N-3))

set_option maxRecDepth 4000 in
theorem upperTest_eq (X : List ℕ) (N : ℕ) :
    upperTest (cacheFrom X) N = true ↔ goodUpper X N := by
  rw [upperTest, decide_eq_true_eq]
  unfold goodUpper
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_*(N-3) ↔ _
  rw [Nat.mul_right_comm 128, Nat.mul_right_comm 243]
  rfl

def cacheNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (fastRaw N s.budget s.avail)

theorem cacheNext_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheNext reject (cacheFrom X) N = nextAllowed reject X N := by
  simp only [cacheNext, nextAllowed, cacheFrom, raw_eq_fastRaw]

def cacheCheck (reject : ℕ → Bool) : ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | f+1, s, N =>
    if s.den ≤ s.num then true else
    if upperTest s N then true else
    let M := cacheNext reject s N
    if 2*N-1 ≤ M then cacheCheck reject f s M else
    if N<M && upperTest s M then true else
    cacheCheck reject f (cacheInsert s M) (M+1) && cacheCheck reject f s (M+1)

theorem cachedSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N)
    (h : Prefix Q X N) (checked : cacheCheck reject fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [cacheCheck] at checked
  | succ f ih =>
    have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
      (raw N (budget X) (avail X))
    change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
    let M := nextAllowed reject X N
    have hp : Prefix Q X M := prefix_jump R hr hN h
    have hl : 4 ≤ M := hN.trans b.1
    simp only [cacheCheck,cacheNext_eq] at checked
    split at checked
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at checked
    · rename_i hu
      exact R.deficit X N hN h ((upperTest_eq X N).mp hu)
    split at checked
    · exact ih X M hl hp checked
    split at checked
    · rename_i hu
      have t : upperTest (cacheFrom X) M = true := by
        exact (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
      exact R.deficit X M hl hp ((upperTest_eq X M).mp t)
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using checked)
      by_cases hm : M ∈ Q
      · change cacheCheck reject f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeCached {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : cacheCheck reject fuel (cacheFrom X) N = true) : NoPrefix reject X N :=
  fun _ R hr h => cachedSound R hr fuel X N hN h checked

end Search243

/- A common soundness theorem for a fast scanner and a sharper upper-bound test.
The context predicate can express additional information about the surviving support. -/

namespace Search243

def stateCheck (next floor : Cache → ℕ → ℕ) (upper : Cache → ℕ → Bool) :
    ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, N =>
    if s.den ≤ s.num then true else
    let L := floor s N
    if upper s L then true else
    let M := next s L
    if 2*L-1 ≤ M then stateCheck next floor upper fuel s M else
    if L<M && upper s M then true else
    stateCheck next floor upper fuel (cacheInsert s M) (M+1) &&
      stateCheck next floor upper fuel s (M+1)

theorem stateSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {floor : Cache → ℕ → ℕ}
    (hfloor : ∀ X N, Prefix Q X N → N ≤ floor (cacheFrom X) N ∧ Prefix Q X (floor (cacheFrom X) N))
    {upper : Cache → ℕ → Bool}
    (hupper : ∀ X N, 4 ≤ N → Prefix Q X N → upper (cacheFrom X) N = true → False)
    (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N) (h : Prefix Q X N)
    (ok : stateCheck next floor upper fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [stateCheck] at ok
  | succ f ih =>
    let L := floor (cacheFrom X) N
    have ⟨nl, hL⟩ := hfloor X N h
    have l4 : 4 ≤ L := hN.trans nl
    have b := firstAllowed_bounds reject (N := L) (stop := 2*L-1) (by omega)
      (raw L (budget X) (avail X))
    change L ≤ nextAllowed reject X L ∧ nextAllowed reject X L ≤ 2*L-1 at b
    let M := nextAllowed reject X L
    have hp : Prefix Q X M := prefix_jump R hr l4 hL
    have hl : 4 ≤ M := l4.trans b.1
    simp only [stateCheck,hnxt,cacheNext_eq] at ok
    split at ok
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at ok
    · rename_i hu
      exact hupper X L l4 hL hu
    split at ok
    · exact ih X M hl hp ok
    split at ok
    · rename_i hu
      exact hupper X M hl hp (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using ok)
      by_cases hm : M ∈ Q
      · change stateCheck next floor upper f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeStateCheck {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next (fun _ n => n) upperTest fuel (cacheFrom X) N = true) :
    NoPrefix reject X N := by
  intro Q R hr h
  apply stateSound R hr hnxt (fun _ _ hx => ⟨le_rfl,hx⟩) _ fuel X N hN h ok
  intro xs n hn hx hu
  exact R.deficit xs n hn hx ((upperTest_eq xs n).mp hu)

end Search243

/- Integer comparison for a product of separately bounded height-one chain tails. -/

namespace Search243
open Finset

def tailNumer (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·+1)).prod * (u+1)^k * (m+1)

def tailDenom (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·-1)).prod * (u-1)^k * (m-3)

def floorDeficit (X : List ℕ) (lo : ℕ → ℕ) : Bool :=
  let v := (avail X).map lo
  let u := lo 3
  let m := lo 0
  decide (128*(2^64+1)*num X*tailNumer v u m (budget X) <
    243*2^64*X.prod*tailDenom v u m (budget X))

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

theorem floorDeficit_false {Q : Finset ℕ} {X : List ℕ} {N : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N) (lo : ℕ → ℕ) (lc : ∀ t, 4 ≤ lo t)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤
      (∏ r ∈ (avail X).toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^(budget X) * (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3)) :
    floorDeficit X lo = false := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  rw [tailFraction (avail X) lo _ (avail_nodup pref.1) lc] at tail
  let v := (avail X).map lo
  let A := tailNumer v (lo 3) (lo 0) (budget X)
  let D := tailDenom v (lo 3) (lo 0) (budget X)
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3; have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ((A:ℚ)/D)*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  have lc' : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) = (243*2^64)/(128*(2^64+1)) := by norm_num
  rw [lc',div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have c := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have c' : 243*2^64*X.prod*D ≤ 128*(2^64+1)*num X*A := by
    exact_mod_cast (show 243*2^64*(X.prod:ℚ)*D ≤ 128*(2^64+1)*(num X:ℚ)*A by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using c)
  simpa [floorDeficit,A,D,v] using not_lt.mpr c'

end Search243

/- Distinct open labels supply separate lower bounds on the first prime in each chain. -/

open Finset

namespace OMA.HeteroTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def ordinary (p : ℕ) := (p+1).primeFactors.filter (fun t => 5 ≤ t)

def top (p : ℕ) : ℕ := if h : (ordinary p).Nonempty then (ordinary p).max' h else 0

theorem top_mem {p : ℕ} (ht : top p ≠ 0) : top p ∈ ordinary p := by
  by_cases h : (ordinary p).Nonempty
  · simpa [top,h] using (Finset.max'_mem (ordinary p) h)
  · simp [top,h] at ht

theorem le_top {p q : ℕ} (hq : q ∈ ordinary p) : q ≤ top p := by
  rw [top, dif_pos ⟨q,hq⟩]
  exact Finset.le_max' _ q hq

def B (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)-1)

private theorem one_le_B {n : ℕ} (hn : 2 ≤ n) : 1 ≤ B n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  dsimp [B]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The largest ordinary divisor defines one chosen edge per prime. Every external edge
has its own certified lower bound on its incident prime. A separate common lower bound
is permitted for the pure ternary and pure Mersenne heads. -/
theorem bound (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (h0 : 4 ≤ lo 0)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (heads : ∀ p ∈ Q, top p ∉ Q → lo (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) ≤ p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k *
      (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
  classical
  have props {p : ℕ} (ht : top p ≠ 0) : (top p).Prime ∧ 5 ≤ top p ∧ top p ∣ p+1 := by
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (top_mem ht)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hle,Nat.dvd_of_mem_primeFactors hm⟩
  have edge {q : ℕ} (hq : q ∈ Q) (ht : top q ≠ 0) :=
    child _ (props ht).1 (props ht).2.1 q hq (props ht).2.2
  have nz {p : ℕ} (h : top p ∈ Q) : top p ≠ 0 := (hQ _ h).ne_zero
  have twice {p : ℕ} (hp : p ∈ Q) (ht : top p ∈ Q) : 2*top p ≤ p+1 := by
    have hg := hge p hp
    have hg' := hge _ ht
    exact two_mul_le (hQ _ ht) (by omega) (hQ _ hp) (by omega) (props (nz ht)).2.2
  let L := Q.filter (fun q => top q ∉ Q)
  have LQ : L ⊆ Q := Finset.filter_subset _ _
  have path : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, B p :=
    path_bound top B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun p hp ht => by have := twice hp ht; have := (hQ _ ht).two_le; omega)
      (fun p hp q hq ht he => ((edge hp (nz ht)).2 q hq (he ▸ (props (nz (he ▸ ht))).2.2)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq ht => B_step (hQ _ ht).two_le (twice hq ht))
  let A := L.filter (fun p => top p ≠ 0)
  let C := L.filter (fun p => ¬top p ≠ 0)
  let D := C.filter (fun p => 3 ∣ p+1)
  let M := C.filter (fun p => ¬3 ∣ p+1)
  have AL : A ⊆ L := Finset.filter_subset _ _
  have CL : C ⊆ L := Finset.filter_subset _ _
  have DC : D ⊆ C := Finset.filter_subset _ _
  have MC : M ⊆ C := Finset.filter_subset _ _
  have outside {q} (hq : q ∈ A) : top q ∈ O :=
    ((edge (LQ (AL hq)) (mem_filter.mp hq).2).1).resolve_left (mem_filter.mp (AL hq)).2
  have headL {q} (hq : q ∈ L) := heads q (LQ hq) (mem_filter.mp hq).2
  have aBound : (∏ q ∈ A, B q) ≤ ∏ r ∈ O, B (lo r) := by
    calc
      _ ≤ ∏ q ∈ A, B (lo (top q)) := Finset.prod_le_prod
        (fun q hq => B_nonneg (hQ q (LQ (AL hq))).pos) (fun q hq => by
          apply B_anti (hlo _ (outside hq))
          simpa [(mem_filter.mp hq).2] using headL (AL hq))
      _ = ∏ r ∈ A.image top, B (lo r) := by
        symm
        apply Finset.prod_image
        intro x hx y hy he
        exact ((edge (LQ (AL hx)) (mem_filter.mp hx).2).2 y (LQ (AL hy))
          (he ▸ (props (mem_filter.mp hy).2).2.2)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (by
        intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact outside hq)
        (by intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (by norm_num : (0:ℚ) ≤ 1).trans (one_le_B (hlo _ (outside hq))))
        (fun r hr _ => one_le_B (hlo r hr))
  have dCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg
      (DC.trans (CL.trans LQ)) (by simp)
    _ ≤ k := budget
  have dBound : (∏ q ∈ D, B q) ≤ B (lo 3)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_B h3) dCard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos)
    intro q hq
    apply B_anti h3
    simpa [not_not.mp (mem_filter.mp (DC hq)).2, (mem_filter.mp hq).2]
      using headL (CL (DC hq))
  have mBound : (∏ q ∈ M, B q) ≤ (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
    have pure {p : ℕ} (hp : p ∈ M) : p+1 = 2^(p+1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      intro t ht hd
      by_contra hn
      have ht3 : t ≠ 3 := fun he => (mem_filter.mp hp).2 (he ▸ hd)
      have ht5 : 5 ≤ t := by have := ht.two_le; have := ht.eq_two_or_odd; omega
      have mem : t ∈ ordinary p := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,Nat.succ_ne_zero p⟩,ht5⟩
      have := le_top mem
      rw [not_not.mp (mem_filter.mp (MC hp)).2] at this
      omega
    apply tail_bound _ _ _ rfl h0 (fun q hq => by
      simpa [not_not.mp (mem_filter.mp (MC hq)).2,(mem_filter.mp hq).2] using headL (CL (MC hq)))
    intro p hp q hq hpq
    have ep := pure hp
    have eq := pure hq
    have ex : (p+1).primeFactorsList.length < (q+1).primeFactorsList.length := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ex)
    rw [pow_succ] at e
    omega
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => top q ≠ 0) B]
  change (∏ p ∈ A, B p) * (∏ p ∈ C, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  have ad0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos
  have am0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (MC hq)))).pos
  have a0 : 0 ≤ ∏ r ∈ O, B (lo r) := Finset.prod_nonneg fun r hr => by linarith [one_le_B (hlo r hr)]
  have pos := pow_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1) (one_le_B h3)) k
  rw [← mul_assoc, mul_div_assoc]
  exact mul_le_mul (mul_le_mul aBound dBound ad0 a0) mBound am0 (mul_nonneg a0 pos)

end OMA.HeteroTail

/- Factor a suffix root without an upper bound on its size. -/

namespace Search243
open Finset

/-- When the largest ordinary factor is in the processed prefix, every ordinary
factor is an available label. Each is used exactly once in this successor. -/
theorem suffix_root_shape {Q : Finset ℕ} {X : List ℕ} {N p : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let n := p+1
    let F := n.primeFactors.filter (fun r => 5 ≤ r)
    F ⊆ (avail X).toFinset ∧ (∀ r ∈ F, n.factorization r = 1) ∧
    0 < n.factorization 2 ∧ n.factorization 3 ≤ budget X ∧
    n = 2^n.factorization 2 * (3^n.factorization 3 * (∏ r ∈ F, r)) := by
  classical
  let n := p+1
  let F := n.primeFactors.filter (fun r => 5 ≤ r)
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp hp
  have members {r : ℕ} (hr : r ∈ F) :
      r ∈ (avail X).toFinset ∧ n.factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have prime := Nat.prime_of_mem_primeFactors rf
    have divides := Nat.dvd_of_mem_primeFactors rf
    have ne : F.Nonempty := ⟨r,hr⟩
    have max_in := (List.mem_filter.mp (List.mem_toFinset.mp (top ne))).1
    have rlt : r < N := (le_max' F r hr).trans_lt (((pref.2 _).mp max_in).2)
    have front := (ledger_frontier_child sub ledger prime r5 hp divides).1
    have available : r ∈ (avail X).toFinset := by
      rcases front with suffix | done
      · obtain ⟨rq,rx⟩ := mem_sdiff.mp suffix
        exact (rx (List.mem_toFinset.mpr ((pref.2 r).mpr ⟨rq,rlt⟩))).elim
      · exact done
    have htotal : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r prime r5).trans (by split <;> omega)
    have upper : n.factorization r ≤ 1 :=
      (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
        (fun _ _ => Nat.zero_le _) pq).trans htotal
    exact ⟨available, le_antisymm upper (prime.factorization_pos_of_dvd (Nat.succ_ne_zero p) divides)⟩
  have pN : N ≤ p := by
    by_contra! lo
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lo⟩))
  have even : 2 ∣ n := by
    obtain ⟨k,hk⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨k+1,by dsimp [n]; omega⟩
  have positive := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have budget_bound : n.factorization 3 ≤ budget X :=
    (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp).trans (prefix_budget_le pref.1 sub ternary)
  refine ⟨fun _ hr => (members hr).1, fun _ hr => (members hr).2, positive, budget_bound, ?_⟩
  have cover : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c = 2
    · simp [h2]
    by_cases h3 : c = 3
    · simp [h3]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have c5 : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,c5⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [F]), Finset.prod_insert (by simp [F])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [(members hr).2]

end Search243

/- Lower bounds for the least suffix root having each ordinary, ternary, or Mersenne label. -/

namespace Search243.RootFloor

open Finset

/-- Keep the largest selected factor with each truncated subset product. -/
def tagged (cap : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(1, 0)]
  | r :: rs =>
    let ps := tagged cap rs
    ps ++ ((ps.map fun s => (r * s.1, max r s.2)).filter fun s => s.1 ≤ cap)

theorem tagged_mem {cap : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r) (size : ∏ r ∈ F,r ≤ cap) :
    ((∏ r ∈ F,r), F.sup id) ∈ tagged cap O := by
  classical
  induction O generalizing F with
  | nil =>
    have h : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by simpa using sub r hr
    simp [h, tagged]
  | cons r rs ih =>
    by_cases hr : r ∈ F
    · let G := F.erase r
      have hprod := Finset.mul_prod_erase F (fun t : ℕ => t) hr
      have hsup : max r (G.sup id) = F.sup id := by
        rw [← Finset.insert_erase hr]; simp [G]
      have ss : ∀ t ∈ G, t ∈ rs := fun t ht =>
        (List.mem_cons.mp (sub _ (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
      have sg : ∏ t ∈ G,t ≤ cap := (Nat.le_mul_of_pos_left _ (pos r hr)).trans
        (show r * (∏ t ∈ G,t) ≤ cap from hprod ▸ size)
      have mem := ih G ss (fun t ht => pos t (mem_of_mem_erase ht)) sg
      apply List.mem_append_right
      apply List.mem_filter.mpr ⟨?_, by simpa using size⟩
      exact List.mem_map.mpr ⟨_,mem,Prod.ext hprod hsup⟩
    · apply List.mem_append_left
      apply ih F _ pos size
      intro t ht
      exact (List.mem_cons.mp (sub t ht)).resolve_left (fun e => hr (e ▸ ht))

/-- Examine at most `fuel` successive powers of two in one shape. -/
def series (reject : ℕ → Bool) (N cap : ℕ) : ℕ → ℕ → ℕ
  | 0, s => min cap (max N (s-1))
  | f+1, s =>
    if cap ≤ s-1 then cap else
    if N ≤ s-1 ∧ reject (s-1) = false then s-1 else series reject N cap f (2*s)

theorem series_lo (reject : ℕ → Bool) {N cap : ℕ} (h : N ≤ cap) (fuel s : ℕ) :
    N ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => simp [series,h]
  | succ f ih =>
    simp only [series]
    split
    · exact h
    · split
      · rename_i a; exact a.1
      · exact ih _

theorem series_sound {reject : ℕ → Bool} {N cap p : ℕ} (hp : N ≤ p) (ok : reject p = false)
    (fuel s d : ℕ) (he : p+1 = 2^d*s) : series reject N cap fuel s ≤ p := by
  have hs : s-1 ≤ p := by
    have t := Nat.le_mul_of_pos_left s (by positivity : 0 < 2^d)
    omega
  induction fuel generalizing s d with
  | zero => exact (min_le_right _ _).trans (max_le hp hs)
  | succ f ih =>
    simp only [series]
    split
    · omega
    split
    · exact hs
    · rename_i hn
      cases d with
      | zero => simp only [pow_zero, one_mul] at he; exact (hn (by simpa [←he] using And.intro hp ok)).elim
      | succ d =>
        have e : p+1 = 2^d*(2*s) := by rw [he,pow_succ]; ring
        have big := Nat.le_mul_of_pos_left (2*s) (by positivity : 0 < 2^d)
        exact ih (2*s) d e (by omega)

def baseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  let l := ((N+1)/v).log2
  series reject N cap fuel (2^l*v)

theorem baseFloor_sound {reject : ℕ → Bool} {N cap p a u : ℕ} (fuel : ℕ)
    (hp : N ≤ p) (ok : reject p = false) (ha : 0 < a) (he : p+1 = 2^a*u) :
    baseFloor reject N cap fuel u ≤ p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hu : 0 < 2*u := by
    by_contra! h
    have hu : u=0 := by omega
    simp [hu] at he
  have eq : p+1 = 2^d*(2*u) := by rw [he,pow_succ]; ring
  let l := ((N+1)/(2*u)).log2
  have divle : (N+1)/(2*u) ≤ 2^d := by
    have := Nat.div_le_div_right (c:=2*u) (show N+1 ≤ p+1 by omega)
    simpa [eq,Nat.mul_div_cancel _ hu] using this
  have hh : l ≤ d := by
    by_cases h : (N+1)/(2*u) = 0
    · simp [l,h]
    have hl := (Nat.log2_lt h).mpr (show (N+1)/(2*u) < 2^(d+1) by
      rw [pow_succ]
      have p2 : 0<2^d := by positivity
      omega)
    change ((N+1)/(2*u)).log2 ≤ d
    omega
  apply series_sound hp ok fuel _ (d-l)
  change p+1 = 2^(d-l)*(2^l*(2*u))
  calc p+1 = 2^d*(2*u) := eq
       _ = 2^(d-l)*(2^l*(2*u)) := by
         have e : (2:ℕ)^d = 2^(d-l)*2^l := by rw [← pow_add, Nat.sub_add_cancel hh]
         exact (congrArg (· * (2*u)) e).trans (mul_assoc ..)

def label (t j : ℕ) : ℕ := if t=0 ∧ j≠0 then 3 else t

/-- Each row gives a valid lower bound for its own shape, classified by its largest ordinary label. -/
def table (reject : ℕ → Bool) (N cap fuel : ℕ) (O : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (tagged cap O).flatMap fun zu => (List.range (k+1)).map fun j =>
    (label zu.2 j, baseFloor reject N cap fuel (3^j*zu.1))

def lookup (cap tag : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => cap
  | s :: ss => if s.1 = tag then min s.2 (lookup cap tag ss) else lookup cap tag ss

theorem lookup_le_cap (cap tag : ℕ) (rows : List (ℕ × ℕ)) : lookup cap tag rows ≤ cap := by
  induction rows with
  | nil => rfl
  | cons s ss ih => simp only [lookup]; split <;> [exact (min_le_right _ _).trans ih; exact ih]

theorem lookup_le_of_mem {cap tag b : ℕ} {rows : List (ℕ × ℕ)} (h : (tag,b) ∈ rows) : lookup cap tag rows ≤ b := by
  induction rows with
  | nil => simp at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with h|h
    · subst s; simp [lookup]
    · simp only [lookup]; split <;> [exact (min_le_right _ _).trans (ih h); exact ih h]

theorem root_floor {reject : ℕ → Bool} {N cap fuel p a j k : ℕ} {O : List ℕ} (F : Finset ℕ)
    (hp : N ≤ p) (ok : reject p = false) (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r)
    (ha : 0 < a) (hj : j ≤ k) (he : p+1 = 2^a*(3^j*(∏ r ∈ F,r))) :
    lookup cap (label (F.sup id) j) (table reject N cap fuel O k) ≤ p := by
  by_cases hcap : cap ≤ p
  · exact (lookup_le_cap ..).trans hcap
  have size : ∏ r ∈ F,r ≤ cap := by
    have h : (∏ r ∈ F,r) ≤ 2^a*(3^j*(∏ r ∈ F,r)) :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0<3^j)).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))
    omega
  have hm : (label (F.sup id) j, baseFloor reject N cap fuel (3^j*(∏ r ∈ F,r))) ∈
      table reject N cap fuel O k := by
    unfold table
    apply List.mem_flatMap.mpr
    refine ⟨_,tagged_mem O F sub pos size, ?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (show j < k+1 by omega), rfl⟩
  exact (lookup_le_of_mem hm).trans (baseFloor_sound fuel hp ok ha he)

theorem floor_lo {reject : ℕ → Bool} {N cap fuel k tag : ℕ} (O : List ℕ) (hc : N ≤ cap) :
    N ≤ lookup cap tag (table reject N cap fuel O k) := by
  have all : ∀ r ∈ table reject N cap fuel O k, N ≤ r.2 := by
    intro r hr
    obtain ⟨zu,_,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact series_lo _ hc _ _
  generalize table reject N cap fuel O k = rows at *
  induction rows with
  | nil => exact hc
  | cons r rs ih =>
    have it := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
    simp only [lookup]; split <;> [exact le_min (all r List.mem_cons_self) it; exact it]

theorem label_eq {F : Finset ℕ} (pos : ∀ r ∈ F, 0 < r) (j : ℕ) :
    label (F.sup id) j = if h : F.Nonempty then F.max' h else if j=0 then 0 else 3 := by
  classical
  by_cases h : F.Nonempty
  · have he : F.sup id = F.max' h := (Finset.sup'_eq_sup h id).symm
    have hn : F.max' h ≠ 0 := (pos _ (F.max'_mem h)).ne'
    simp [h,he,hn,label]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    by_cases hj : j=0 <;> simp [he,hj,label]

/-- The complete certificate interface for a suffix root whose largest ordinary factor is available. -/
theorem suffix_floor {Q : Finset ℕ} {X : List ℕ} {N cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset) (ok : reject p = false)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
    let t := if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3
    lookup cap t (table reject N cap fuel (avail X) (budget X)) ≤ p := by
  classical
  let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
  have pos : ∀ r ∈ F, 0 < r := fun r hr => Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have hpN : N ≤ p := by
    by_contra! lt
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    exact px (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨pq,lt⟩))
  obtain ⟨sub,_,ha,hj,he⟩ := suffix_root_shape pr n4 pref hp ternary ledger top
  change lookup cap (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3)
    (table reject N cap fuel (avail X) (budget X)) ≤ p
  rw [←label_eq pos]
  exact root_floor F hpN ok (fun r hr => List.mem_toFinset.mp (sub hr)) pos ha hj he

end Search243.RootFloor

/- A decidable heterogeneous deficit rule for the residual prime ledger. -/

namespace Search243
open Finset OMA.HeteroTail

def heteroUpper (reject : ℕ → Bool) (N cap fuel : ℕ) (X : List ℕ) : Bool :=
  let rows := RootFloor.table reject N cap fuel (avail X) (budget X)
  floorDeficit X (fun t => RootFloor.lookup cap t rows)

theorem heteroDeficit {Q : Finset ℕ} {reject : ℕ → Bool} {N cap fuel : ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (ok : ∀ p ∈ Q, reject p = false) (n4 : 4 ≤ N) (capLe : N ≤ cap) (pref : Prefix Q X N) :
    heteroUpper reject N cap fuel X = false := by
  classical
  let lo t := RootFloor.lookup cap t (RootFloor.table reject N cap fuel (avail X) (budget X))
  have lc t : 4 ≤ lo t := n4.trans (RootFloor.floor_lo (avail X) capLe)
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have ge {p : ℕ} (hp : p ∈ Q \ X.toFinset) : N ≤ p := by
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    by_contra! h
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,h⟩))
  apply floorDeficit_false pr pref lo lc lower
  apply OMA.HeteroTail.bound (Q \ X.toFinset) (avail X).toFinset N (budget X) lo n4
    (fun r _ => (by omega : 2 ≤ 4).trans (lc r)) ((by omega : 2 ≤ 4).trans (lc 3)) (lc 0)
    (fun _ hp => pr _ (mem_sdiff.mp hp).1) (fun _ hp => ge hp) (prefix_budget_le pref.1 sub ternary)
    (fun _ pc lc _ hp dv => ledger_frontier_child sub ledger pc lc hp dv)
  intro p hp htop
  let F := ordinary p
  have ha : ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset := by
    intro ne
    have ht : top p = F.max' ne := by simp [top,F,ne]
    obtain ⟨inF,lt⟩ := Finset.mem_filter.mp (Finset.max'_mem F ne)
    have c := (ledger_frontier_child sub ledger (Nat.prime_of_mem_primeFactors inF) lt hp
      (Nat.dvd_of_mem_primeFactors inF)).1
    exact c.resolve_left (ht ▸ htop)
  have floor := RootFloor.suffix_floor (cap:=cap) (fuel:=fuel) pr n4 pref hp
    (ok _ (mem_sdiff.mp hp).1) ternary ledger ha
  change lo (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3) ≤ p at floor
  by_cases ne : F.Nonempty
  · have ht : top p = F.max' ne := by simp [top,F,ne]
    have nz : F.max' ne ≠ 0 := by
      have hl : 5 ≤ F.max' ne := (mem_filter.mp (Finset.max'_mem F ne)).2
      omega
    simpa [ne,ht,nz] using floor
  · have ht : top p = 0 := by simp [top,F,ne]
    by_cases dv : 3 ∣ p+1
    · have pv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,pv.ne'] using floor
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using floor

end Search243

/- A necessary lower bound on every prime beyond a processed Search243 prefix. -/

open Finset

namespace Search243

/-- Any next prime must leave the new prefix below the strict abundance threshold. -/
def metricFloor (X : List ℕ) (N : ℕ) : ℕ :=
  max N (128*num X/(243*X.prod-128*num X)+1)

theorem prefix_metric {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (h : Prefix Q X N) : Prefix Q X (metricFloor X N) := by
  classical
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2 p]
  constructor
  · exact fun ⟨hp,lt⟩ => ⟨hp,lt.trans_le (Nat.le_max_left ..)⟩
  rintro ⟨hp,lt⟩
  refine ⟨hp,?_⟩
  by_contra! hn
  let S := Q.filter (N ≤ ·)
  have pm : p ∈ S := mem_filter.mpr ⟨hp,hn⟩
  let m := S.min' ⟨p,pm⟩
  have hm : m ∈ S := S.min'_mem _
  have mq := (mem_filter.mp hm).1
  have nm := (mem_filter.mp hm).2
  have mp : m ≤ p := S.min'_le p pm
  have hmin {q} (hq : q ∈ Q) (nq : N ≤ q) : m ≤ q :=
    S.min'_le q (mem_filter.mpr ⟨hq,nq⟩)
  have add : Prefix Q (m::X) (m+1) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (not_lt_of_ge nm) ((h.2 m).mp hx).2,h.1⟩,?_⟩
    intro q
    simp only [List.mem_cons,h.2]
    constructor
    · rintro (rfl|⟨hq,qn⟩)
      · exact ⟨mq,by omega⟩
      · exact ⟨hq,by omega⟩
    · rintro ⟨hq,qm⟩
      by_cases qn : q<N
      · exact Or.inr ⟨hq,qn⟩
      · exact Or.inl (by have := hmin hq (by omega); omega)
  have hit := R.excess _ _ add
  simp only [num,List.map_cons,List.prod_cons] at hit
  have gap := R.excess _ _ h
  have le := Nat.sub_add_cancel gap.le
  have ub : 128*num X < (243*X.prod - 128*num X)*m := by
    change 128*((m+1)*num X) < 243*(m*X.prod) at hit
    nlinarith only [hit,congrArg (fun t : ℕ => t*m) le]
  have div : 128*num X/(243*X.prod - 128*num X) < m :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gap)).mpr (by simpa [Nat.mul_comm] using ub)
  change p < max N _ at lt
  omega

end Search243

/- Semantic interface for a cached checker using the label-dependent tail estimate. -/

namespace Search243

def cacheMetric (s : Cache) (N : ℕ) : ℕ := max N (s.num/(s.den-s.num)+1)

def cacheHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  let cap := 16*N
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem cacheHetero_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheHetero reject (cacheFrom X) N = heteroUpper reject N (16*N) 6 X := by
  unfold cacheHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def cacheTight (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  upperTest s N || cacheHetero reject s N

def TightPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    (∀ xs n, 4 ≤ n → Prefix Q xs n → heteroUpper reject n (16*n) 6 xs = false) →
    Prefix Q X N → False

theorem tightClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next cacheMetric (cacheTight reject) fuel (cacheFrom X) N = true) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply stateSound R hr hnxt _ _ fuel X N hN h ok
  · intro xs n hx
    exact ⟨Nat.le_max_left .., prefix_metric R hx⟩
  · intro xs n hn hx hu
    have hh := ht xs n hn hx
    have hcoarse : upperTest (cacheFrom xs) n = false := by
      by_contra! hne
      exact R.deficit xs n hn hx ((upperTest_eq xs n).mp (by simpa using hne))
    simp [cacheTight,hcoarse,cacheHetero_eq,hh] at hu

theorem tightJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : TightPrefix reject X M) : TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem tightSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : TightPrefix reject (N::X) (N+1)) (no : TightPrefix reject X (N+1)) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem tightMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : TightPrefix reject X M) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

/- A certificate may use a different cutoff for the label floors at each leaf. -/

namespace Search243

def flexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem flexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (X : List ℕ) (N : ℕ) :
    flexHetero reject cap (cacheFrom X) N = heteroUpper reject N cap 6 X := by
  unfold flexHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def FlexibleOracle (Q : Finset ℕ) (reject : ℕ → Bool) : Prop :=
  ∀ xs n cap, 4 ≤ n → n ≤ cap → Prefix Q xs n → heteroUpper reject n cap 6 xs = false

def FlexiblePrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    FlexibleOracle Q reject → Prefix Q X N → False

theorem flexHetero_false {Q : Finset ℕ} {reject : ℕ → Bool} (ht : FlexibleOracle Q reject)
    {X : List ℕ} {N cap : ℕ} (hn : 4 ≤ N) (hl : N ≤ cap) (h : Prefix Q X N) :
    flexHetero reject cap (cacheFrom X) N = false :=
  (flexHetero_eq ..).trans (ht X N cap hn hl h)

theorem flexJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : FlexiblePrefix reject X M) : FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem flexSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : FlexiblePrefix reject (N::X) (N+1)) (no : FlexiblePrefix reject X (N+1)) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem flexMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : FlexiblePrefix reject X M) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

theorem OMA.ShiftedCofactor.target_of_flexible_prefix
    (eliminate : Search243.FlexiblePrefix CombinedPrimeScreen.reject [] 5) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H1 := by
  apply OMA.ShiftedCofactor.shifted_of_gap (H := 2^64) (by decide) SevenComponents.component_input
  intro R N allowed divides lower upper
  obtain ⟨ternary,ledger⟩ := OMA.ShiftedCofactor.residual_valuations
    (fun p hp => ⟨(allowed p hp).1,(allowed p hp).2.1⟩) divides
  have rules := Search243.residual_rules allowed ternary ledger (by exact_mod_cast lower) upper
  have ok : ∀ p ∈ R, CombinedPrimeScreen.reject p = false := by
    intro p hp
    obtain ⟨h23,h137,h547⟩ := rules.clean p hp
    exact CombinedPrimeScreen.reject_false (rules.prime p hp) h23 h137 h547
  apply eliminate R rules ok _ rules.start
  intro xs n cap hn hc pref
  exact Search243.heteroDeficit rules.prime ternary ledger (by exact_mod_cast lower) ok hn hc pref

/- Packed finite certificates can select a cutoff independently at each leaf. -/

namespace Search243

def flexCap (n tag : ℕ) : ℕ := n + match tag with
  | 0 => n/4 | 1 => n/2 | 2 => n | 3 => 3*n | 4 => 7*n | _ => 15*n

def flexTapeWith (next : Cache → ℕ → ℕ) (test : ℕ → Cache → ℕ → Bool) : ℕ → Cache → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel+1, s, n, tape =>
    let L := cacheMetric s n
    let rest := tape / 8
    let tag := tape%8
    if tag < 6 then
      if test (flexCap L tag) s L then rest else 0
    else if tag = 6 then flexTapeWith next test fuel s (next s L) rest
    else
      let a := flexTapeWith next test fuel (cacheInsert s L) (L+1) rest
      if a = 0 then 0 else flexTapeWith next test fuel s (L+1) a

theorem flexTapeWithClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s n, next s n = cacheNext reject s n) {test : ℕ → Cache → ℕ → Bool}
    (htest : ∀ cap s n, test cap s n = flexHetero reject cap s n) (fuel n tape : ℕ)
    (X : List ℕ) (hn : 4 ≤ n) (checked : flexTapeWith next test fuel (cacheFrom X) n tape ≠ 0) :
    FlexiblePrefix reject X n := by
  intro Q R hr ht hx
  induction fuel generalizing X n tape with
  | zero => exact checked rfl
  | succ f ih =>
    let L := cacheMetric (cacheFrom X) n
    have le : n ≤ L := Nat.le_max_left ..
    have hl := hn.trans le
    have hL : Prefix Q X L := prefix_metric R hx
    simp only [flexTapeWith] at checked
    split at checked
    · split at checked
      · rename_i hdeficit
        have hb : L ≤ flexCap L (tape%8) := Nat.le_add_right ..
        rw [htest, flexHetero_false ht hl hb hL] at hdeficit
        contradiction
      · exact checked rfl
    · split at checked
      · have b := firstAllowed_bounds reject (N:=L) (stop:=2*L-1) (by omega)
            (raw L (budget X) (avail X))
        change L ≤ nextAllowed reject X L ∧ nextAllowed reject X L ≤ 2*L-1 at b
        rw [hnxt, cacheNext_eq] at checked
        exact ih _ _ _ (hl.trans b.1) checked (prefix_jump R hr hl hL)
      · split at checked
        · exact checked rfl
        · rename_i yes
          by_cases hmem : L ∈ Q
          · change flexTapeWith next test f (cacheInsert (cacheFrom X) L) (L+1) (tape/8) ≠ 0 at yes
            rw [cacheInsert_eq R hl hL hmem] at yes
            exact ih _ _ _ (by omega) yes (prefix_include hL hmem)
          · exact ih _ _ _ (by omega) checked (prefix_exclude hL hmem)

abbrev flexTape (next : Cache → ℕ → ℕ) (reject : ℕ → Bool) := flexTapeWith next (flexHetero reject)

theorem flexTapeClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s n, next s n = cacheNext reject s n) (fuel n tape : ℕ) (X : List ℕ) (hn : 4 ≤ n)
    (checked : flexTape next reject fuel (cacheFrom X) n tape ≠ 0) : FlexiblePrefix reject X n :=
  flexTapeWithClose hnxt (fun _ _ _ => rfl) fuel n tape X hn checked

end Search243

/- Scan candidates in subset order and then increasing powers of three. -/

namespace Search243

def scanCandidate (reject : ℕ → Bool) (N stop p : ℕ) : ℕ :=
  if N ≤ p ∧ p < stop ∧ reject p = false then p else stop

theorem firstAllowed_cons_scan (reject : ℕ → Bool) (N stop p : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop (p :: ps) = firstAllowed reject N (scanCandidate reject N stop p) ps := by
  simp only [firstAllowed, scanCandidate]
  split <;> rfl

theorem firstAllowed_skip {reject : ℕ → Bool} {N stop : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, ¬ (N ≤ p ∧ p < stop)) : firstAllowed reject N stop ps = stop := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [firstAllowed, if_neg (fun hp => h p (by simp) ⟨hp.1, hp.2.1⟩)]
    exact ih (fun v hv => h v (by simp [hv]))

theorem fastDouble_ge (N b : ℕ) : b ≤ fastDouble N b := by
  rw [fastDouble]
  split
  · exact le_rfl
  · rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

def scanThrees (reject : ℕ → Bool) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | count+1, base, stop =>
    if stop ≤ N ∨ stop < base then stop else
      scanThrees reject N count (3*base) (scanCandidate reject N stop (fastDouble N base - 1))

theorem scanThrees_eq (reject : ℕ → Bool) (N count base stop : ℕ) :
    scanThrees reject N count base stop = firstAllowed reject N stop
      ((List.range count).map fun j => fastDouble N (3^j*base) - 1) := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [scanThrees]
    split
    · rename_i h
      symm
      apply firstAllowed_skip
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have hb : base ≤ 3^j*base := Nat.le_mul_of_pos_left _ (by positivity)
      have hg := fastDouble_ge N (3^j*base)
      omega
    · rw [ih, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, pow_zero, one_mul, firstAllowed_cons_scan]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [pow_succ, Nat.mul_assoc]

theorem firstAllowed_append_scan (reject : ℕ → Bool) (N stop : ℕ) (xs ys : List ℕ) :
    firstAllowed reject N stop (xs ++ ys) = firstAllowed reject N (firstAllowed reject N stop xs) ys := by
  induction xs generalizing stop with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append, firstAllowed_cons_scan, ih]

theorem threes_fold_eq (reject : ℕ → Bool) (N k : ℕ) (zs : List ℕ) (stop : ℕ) :
    zs.foldl (fun m z => scanThrees reject N (k+1) (2*z) m) stop = firstAllowed reject N stop
      (zs.flatMap fun z => (List.range (k+1)).map fun j => fastDouble N (2*(3^j*z)) - 1) := by
  induction zs generalizing stop with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons, List.flatMap_cons, firstAllowed_append_scan, ih, scanThrees_eq]
    simp only [Nat.mul_left_comm (3^_) 2]

def foldNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  (products N s.avail).foldl (fun stop z => scanThrees reject N (s.budget+1) (2*z) stop) (2*N-1)

theorem foldNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    foldNext reject s N = cacheNext reject s N :=
  threes_fold_eq reject N s.budget (products N s.avail) (2*N-1)

def subsetScan (f : ℕ → ℕ → ℕ) (N : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, s => f a s
  | q :: qs, a, s =>
      let after := subsetScan f N qs a s
      if a*q ≤ N then subsetScan f N qs (a*q) after else after

theorem scanProdBounds {N : ℕ} (hn : 0<N) {O : List ℕ} (hp : ∀ q ∈ O, 0<q) :
    ∀ z ∈ products N O, 0<z ∧ z≤N := by
  induction O with
  | nil => simp [products]; omega
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail := ih (fun u hu => hp u (List.mem_cons_of_mem q hu))
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact tail z hm
    · obtain ⟨hm,hz⟩ := List.mem_filter.mp hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.mul_pos hq (tail w hw).1, of_decide_eq_true hz⟩

theorem scanFoldCong (D : List ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ s z, z ∈ D → f s z = g s z) (s : ℕ) : D.foldl f s = D.foldl g s := by
  induction D generalizing s with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [h s z (List.mem_cons_self ..)]
    exact ih (fun a u hu => h a u (List.mem_cons_of_mem z hu)) _

theorem subsetScan_spec (f : ℕ → ℕ → ℕ) (N : ℕ) (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (a s : ℕ) (ha : 0<a) (ac : a≤N) :
    subsetScan f N O a s = (products N O).foldl (fun t z => if a*z≤N then f (a*z) t else t) s := by
  induction O generalizing a s with
  | nil => simp [subsetScan, products, ac]
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail : ∀ z ∈ qs, 0<z := fun z hz => hp z (List.mem_cons_of_mem q hz)
    simp only [subsetScan, products, List.foldl_append, List.foldl_filter, List.foldl_map,
      decide_eq_true_eq]
    rw [← ih tail a s ha ac]
    have norm (t z : ℕ) :
        (if q*z≤N then if a*(q*z)≤N then f (a*(q*z)) t else t else t) =
        (if (a*q)*z≤N then f ((a*q)*z) t else t) := by
      by_cases h : a*(q*z)≤N
      · have h' := (Nat.le_mul_of_pos_left (q*z) ha).trans h
        simp [Nat.mul_assoc,h,h']
      · simp [Nat.mul_assoc,h]
    simp only [norm]
    split
    · rename_i cap
      exact ih tail _ _ (Nat.mul_pos ha hq) cap
    · rename_i cap
      have keep (t z : ℕ) (hz : z ∈ products N qs) :
          (if a*q*z≤N then f (a*q*z) t else t) = t := by
        have pos := (scanProdBounds hn tail z hz).1
        have large := Nat.le_mul_of_pos_right (a*q) pos
        rw [if_neg (by omega)]
      rw [scanFoldCong (products N qs) keep]
      simp

theorem subsetScan_eq (f : ℕ → ℕ → ℕ) {N : ℕ} (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (s : ℕ) :
    subsetScan f N O 1 s = (products N O).foldl (fun t z => f z t) s := by
  rw [subsetScan_spec f N hn O hp 1 s (by decide) hn]
  apply scanFoldCong
  intro t z hz
  simp [(scanProdBounds hn hp z hz).2]

def fusedNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  if N = 0 ∨ 0 ∈ s.avail then foldNext reject s N else
    subsetScan (fun z stop => scanThrees reject N (s.budget+1) (2*z) stop) N s.avail 1 (2*N-1)

theorem fusedNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fusedNext reject s N = cacheNext reject s N := by
  rw [← foldNext_eq, fusedNext]
  split
  · rfl
  · rename_i h
    apply subsetScan_eq
    · omega
    · intro q hq
      by_contra! he
      exact h (Or.inr (show 0 ∈ s.avail by simpa [show q = 0 by omega] using hq))

end Search243

/- Bounds for scanning one power-of-two series with a decreasing cap. -/

namespace Search243.RootFloor

theorem series_ge_of_start (reject : ℕ → Bool) (N : ℕ) {lower cap : ℕ}
    (hc : lower ≤ cap) (fuel s : ℕ) (hs : lower ≤ s-1) :
    lower ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => exact le_min hc (hs.trans (le_max_right ..))
  | succ f ih =>
    rw [series]
    split
    · exact hc
    split
    · exact hs
    · exact ih (2*s) (by omega)

theorem series_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel s : ℕ) : series reject N c fuel s = min c (series reject N cap fuel s) := by
  induction fuel generalizing s with
  | zero => simp only [series, ← min_assoc, min_eq_left hc]
  | succ f ih =>
    by_cases early : c ≤ s-1
    · rw [min_eq_left (series_ge_of_start reject N hc (f+1) s early)]
      simp [series, early]
    · have later : ¬ cap ≤ s-1 := fun h => early (hc.trans h)
      simp only [series, if_neg early, if_neg later]
      split
      · exact (min_eq_right (by omega)).symm
      · exact ih _

theorem baseFloor_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel u : ℕ) : baseFloor reject N c fuel u = min c (baseFloor reject N cap fuel u) :=
  series_cap_min reject N hc fuel _

def shiftBaseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  series reject N cap fuel (v <<< ((N+1)/v).log2)

theorem shiftBaseFloor_eq (reject : ℕ → Bool) (N cap fuel u : ℕ) :
    shiftBaseFloor reject N cap fuel u = baseFloor reject N cap fuel u := by
  simp only [shiftBaseFloor, baseFloor, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2*u)]

end Search243.RootFloor

/- A new largest ordinary label contributes exactly its own rows to the floor table. -/

namespace Search243.RootFloor

def groupRows (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((tagged cap rs).filter (fun zu => r*zu.1 ≤ cap)).flatMap fun zu =>
    (List.range (k+1)).map fun j => (r, baseFloor reject N cap fuel (3^j*(r*zu.1)))

theorem tagged_lt_largest {r cap : ℕ} (hr : 0 < r) (rs : List ℕ)
    (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ tagged cap rs, u.2 < r := by
  induction rs with
  | nil => simpa [tagged] using hr
  | cons q qs ih =>
    have hq := hs q (List.mem_cons_self ..)
    have htail := ih (fun v hv => hs v (List.mem_cons_of_mem q hv))
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact htail u h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact max_lt hq (htail v hv)

theorem table_cons_group (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : table reject N cap fuel (r :: rs) k =
      table reject N cap fuel rs k ++ groupRows reject N cap fuel r rs k := by
  simp only [table, tagged, List.flatMap_append, groupRows, List.filter_map, List.flatMap_map,
    Function.comp_def]
  apply congrArg (List.append (table reject N cap fuel rs k))
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  have b := tagged_lt_largest (by omega : 0 < r) rs hs u (List.mem_filter.mp hu).1
  simp only [max_eq_left b.le, label, show r ≠ 0 by omega, false_and, if_false]

theorem groupRows_tag (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) :
    ∀ s ∈ groupRows reject N cap fuel r rs k, s.1 = r := by
  intro s hs
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  rfl

theorem table_lt_largest (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ table reject N cap fuel rs k, u.1 < r := by
  intro u hu
  obtain ⟨z, hz, hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  have b := tagged_lt_largest (by omega : 0 < r) rs hs z hz
  change label z.2 j < r
  unfold label
  split <;> assumption

theorem group_lookup_append (cap t : ℕ) (xs ys : List (ℕ × ℕ)) :
    lookup cap t (xs ++ ys) = min (lookup cap t xs) (lookup cap t ys) := by
  induction xs with
  | nil => simp [lookup, min_eq_right (lookup_le_cap cap t ys)]
  | cons x xs ih =>
    by_cases h : x.1 = t <;> simp [lookup, h, ih, min_assoc]

theorem group_lookup_missing (cap t : ℕ) (xs : List (ℕ × ℕ)) (h : ∀ x ∈ xs, x.1 ≠ t) :
    lookup cap t xs = cap := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, if_neg (h x (List.mem_cons_self ..))]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem lookup_cons_other (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) (t : ℕ) (hne : t ≠ r) :
    lookup cap t (table reject N cap fuel (r :: rs) k) = lookup cap t (table reject N cap fuel rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap t (groupRows reject N cap fuel r rs k)
      (fun u hu => (groupRows_tag reject N cap fuel r rs k u hu) ▸ Ne.symm hne)]
  exact min_eq_left (lookup_le_cap ..)

theorem lookup_cons_self (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    lookup cap r (table reject N cap fuel (r :: rs) k) = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap r (table reject N cap fuel rs k)
      (fun u hu => (table_lt_largest reject N cap fuel r rs k hr hs u hu).ne)]
  exact min_eq_right (lookup_le_cap ..)

end Search243.RootFloor

/- Compute the floor for subsets with a prescribed largest ordinary prime. -/

namespace Search243

open RootFloor

def floorStream (reject : ℕ → Bool) (N fuel : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | j+1, base, stop =>
    floorStream reject N fuel j (3*base) (shiftBaseFloor reject N stop fuel base)

theorem floorStream_eq (reject : ℕ → Bool) (N cap fuel count base stop : ℕ) (hc : stop ≤ cap) :
    floorStream reject N fuel count base stop =
      (List.range count).foldl (fun acc j => min acc (baseFloor reject N cap fuel (3^j * base))) stop := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N hc]
    rw [ih _ _ ((min_le_left ..).trans hc), List.range_succ_eq_map]
    simp only [List.foldl_cons, List.foldl_map, pow_zero, one_mul, pow_succ, Nat.mul_assoc]

theorem floorStream_le (reject : ℕ → Bool) (N fuel count base stop : ℕ) :
    floorStream reject N fuel count base stop ≤ stop := by
  induction count generalizing base stop with
  | zero => exact le_rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N (le_refl stop)]
    exact (ih _ _).trans (min_le_left ..)

theorem floor_lookup_min (c s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup (min c s) t rows = min c (lookup s t rows) := by
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [lookup, ih]; split <;> simp [min_left_comm]

theorem floor_lookup_fold (s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup s t rows = rows.foldl (fun c p => if p.1=t then min p.2 c else c) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [lookup, List.foldl_cons]
    split
    · rw [← ih, floor_lookup_min]
    · exact ih _

theorem tagged_products (cap : ℕ) (rs : List ℕ) :
    (tagged cap rs).map Prod.fst = products cap rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tagged, products, List.map_append, ← ih]
    congr 1
    generalize tagged cap rs = D
    induction D with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      split <;> simp_all

theorem group_scan_fold (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) :
    lookup cap r (groupRows reject N cap fuel r rs k) =
      (products cap rs).foldl (fun s z => if r*z ≤ cap then
          floorStream reject N fuel (k+1) (r*z) s else s) cap := by
  rw [floor_lookup_fold, groupRows, List.foldl_flatMap, List.foldl_filter, ← tagged_products, List.foldl_map]
  generalize tagged cap rs = D
  suffices hs : ∀ s ≤ cap,
    D.foldl (fun w z => if r*z.1 ≤ cap then (List.range (k+1)).foldl
      (fun a j => min a (baseFloor reject N cap fuel (3^j*(r*z.1)))) w else w) s =
    D.foldl (fun w z => if r*z.1 ≤ cap then floorStream reject N fuel (k+1) (r*z.1) w else w) s by
    simpa only [List.foldl_map, decide_eq_true_eq, if_true, min_comm] using hs cap le_rfl
  induction D with
  | nil => intros; rfl
  | cons z zs ih =>
    intro s hs
    simp only [List.foldl_cons]
    by_cases hz : r*z.1 ≤ cap
    · simp only [if_pos hz, ← floorStream_eq reject N cap fuel (k+1) (r*z.1) s hs]
      exact ih _ ((floorStream_le ..).trans hs)
    · simpa only [if_neg hz] using ih s hs

def ordinaryFloor (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if r ≤ cap then subsetScan (fun u s => floorStream reject N fuel (k+1) u s) cap rs r cap
  else cap

theorem ordinaryFloor_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (hr : 0 < r) (hs : ∀ q ∈ rs, 0 < q) :
    ordinaryFloor reject N cap fuel k r rs = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [group_scan_fold, ordinaryFloor]
  split
  · rename_i h
    exact subsetScan_spec _ _ (hr.trans_le h) _ hs _ _ hr h
  · rename_i h
    have pos : ∀ z ∈ products cap rs, 0 < z := by
      induction rs with
      | nil => simp [products]
      | cons q qs ih =>
        intro z hz
        rcases List.mem_append.mp hz with hm | hm
        · exact ih (fun y hy => hs y (by simp [hy])) z hm
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          exact Nat.mul_pos (hs _ (by simp)) (ih (fun y hy => hs y (by simp [hy])) _ hx)
    have skip (t z : ℕ) (hz : z ∈ products cap rs) :
        (if r*z ≤ cap then floorStream reject N fuel (k+1) (r*z) t else t) = t := by
      have := Nat.le_mul_of_pos_right r (pos z hz)
      rw [if_neg (by omega)]
    rw [scanFoldCong (products cap rs) skip]
    simp

end Search243

/- Evaluate each ordinary floor only on subsets whose largest label is the requested one. -/

namespace Search243

def groupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => ordinaryFloor reject N cap fuel k r rs :: groupedFloors reject N cap fuel k rs

theorem groupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (O : List ℕ)
    (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    groupedFloors reject N cap fuel k O =
      O.map (fun t => RootFloor.lookup cap t (RootFloor.table reject N cap fuel O k)) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    have ht : ∀ q ∈ rs, 3 < q := fun q hq => hp q (List.mem_cons_of_mem r hq)
    simp only [groupedFloors, List.map_cons]
    congr 1
    · rw [RootFloor.lookup_cons_self reject N cap fuel r rs k hr hhead]
      apply ordinaryFloor_eq
      · omega
      · intro q hq; exact lt_trans (by decide) (ht q hq)
    · rw [ih htail ht]
      apply List.map_congr_left
      intro t htr
      exact (RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead t (hhead t htr).ne).symm

theorem floor_small_label (reject : ℕ → Bool) (N cap fuel k tag : ℕ) (hsmall : tag ≤ 3)
    (O : List ℕ) (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    RootFloor.lookup cap tag (RootFloor.table reject N cap fuel O k) =
      RootFloor.lookup cap tag (RootFloor.table reject N cap fuel [] k) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    rw [RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead tag (by omega)]
    exact ih htail (fun q hq => hp q (List.mem_cons_of_mem r hq))

def fastFlexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let emptyRows := RootFloor.table reject N cap 6 [] s.budget
    let v := groupedFloors reject N cap 6 s.budget s.avail
    let u := RootFloor.lookup cap 3 emptyRows
    let m := RootFloor.lookup cap 0 emptyRows
    decide (s.num*(2^64+1)*tailNumer v u m s.budget < s.den*2^64*tailDenom v u m s.budget)
  else flexHetero reject cap s N

theorem fastFlexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) :
    fastFlexHetero reject cap s N = flexHetero reject cap s N := by
  rw [fastFlexHetero]
  split
  · rename_i h
    have hp : ∀ q ∈ s.avail, 3 < q := by simpa using List.all_eq_true.mp h.2
    simp only [flexHetero, groupedFloors_eq _ _ _ _ _ _ h.1 hp,
      floor_small_label reject N cap 6 s.budget 3 (by decide) s.avail h.1 hp,
      floor_small_label reject N cap 6 s.budget 0 (by decide) s.avail h.1 hp]
  · rfl

def fastHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  fastFlexHetero reject (16*N) s N

theorem fastHetero_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fastHetero reject s N = cacheHetero reject s N := fastFlexHetero_eq reject (16*N) s N

end Search243

/- Bounded numerical certificates for every surviving support prefix. -/


/-! Prune all supersets of a product whose first double already exceeds the current floor. -/

namespace Search243

open RootFloor

theorem floorStream_of_large (reject : ℕ → Bool) (N fuel count a stop : ℕ)
    (hs : stop ≤ 2*a-1) : floorStream reject N fuel count a stop = stop := by
  induction count generalizing a with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq]
    have big : stop ≤ baseFloor reject N stop fuel a := by
      unfold baseFloor
      apply series_ge_of_start reject N le_rfl
      have hmul := Nat.le_mul_of_pos_left (2*a) (Nat.two_pow_pos (((N+1)/(2*a)).log2))
      omega
    have bounded := baseFloor_cap_min reject N (le_refl stop) fuel a
    have hcut : baseFloor reject N stop fuel a = stop := by omega
    rw [hcut]
    exact ih (3*a) (by omega)

theorem floorSubset_le (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ) (a stop : ℕ) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop ≤ stop := by
  induction rs generalizing a stop with
  | nil => exact floorStream_le ..
  | cons r rs ih =>
    simp only [subsetScan]
    split
    · exact (ih _ _).trans (ih _ _)
    · exact ih _ _

theorem floorSubset_of_large (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ 2*a-1) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop = stop := by
  induction rs generalizing a with
  | nil => exact floorStream_of_large _ _ _ _ _ _ hs
  | cons q qs ih =>
    have hq := pos q (List.mem_cons_self ..)
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [subsetScan, ih tail a hs]
    split
    · apply ih tail
      have h := Nat.le_mul_of_pos_right a hq
      omega
    · rfl

def floorSubsetTight (reject : ℕ → Bool) (N fuel t : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, stop => floorStream reject N fuel t a stop
  | q::qs, a, stop =>
    let after := floorSubsetTight reject N fuel t qs a stop
    let next := a*q
    if 2*next ≤ after then floorSubsetTight reject N fuel t qs next after else after

theorem floorSubsetTight_eq (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ cap) :
    floorSubsetTight reject N fuel t rs a stop =
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop := by
  induction rs generalizing a stop with
  | nil => rfl
  | cons q qs ih =>
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [floorSubsetTight, subsetScan, ih tail a stop hs]
    generalize he : subsetScan (fun u s => floorStream reject N fuel t u s) cap qs a stop = d
    have hd : d ≤ cap := he ▸ (floorSubset_le reject N cap fuel t qs a stop).trans hs
    by_cases h : 2*(a*q) ≤ d
    · rw [if_pos h, if_pos (show a*q ≤ cap by omega)]
      exact ih tail _ _ hd
    · rw [if_neg h]
      split
      · exact (floorSubset_of_large _ _ _ _ _ _ tail _ _ (by omega)).symm
      · rfl

def tightOrdinary (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if 2*r ≤ cap then floorSubsetTight reject N fuel (k+1) rs r cap else cap

theorem tightOrdinary_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) : tightOrdinary reject N cap fuel k r rs = ordinaryFloor reject N cap fuel k r rs := by
  rw [tightOrdinary, ordinaryFloor]
  by_cases h : 2*r ≤ cap
  · rw [if_pos h, if_pos (show r ≤ cap by omega)]
    exact floorSubsetTight_eq _ _ _ _ _ _ pos _ _ le_rfl
  · rw [if_neg h]
    split
    · exact (floorSubset_of_large _ _ _ _ _ _ pos _ _ (by omega)).symm
    · rfl

def tightGroupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => tightOrdinary reject N cap fuel k r rs :: tightGroupedFloors reject N cap fuel k rs

theorem tightGroupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) :
    tightGroupedFloors reject N cap fuel k rs = groupedFloors reject N cap fuel k rs := by
  induction rs with
  | nil => rfl
  | cons q qs ih =>
    have ht : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [tightGroupedFloors, groupedFloors, ih ht, tightOrdinary_eq _ _ _ _ _ _ _ ht]

def tightFlexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let specialRows := RootFloor.table reject N cap 6 [] s.budget
    let v := tightGroupedFloors reject N cap 6 s.budget s.avail
    let u := RootFloor.lookup cap 3 specialRows
    let m := RootFloor.lookup cap 0 specialRows
    decide (s.num*(2^64+1)*tailNumer v u m s.budget < s.den*2^64*tailDenom v u m s.budget)
  else flexHetero reject cap s N

theorem tightFlexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) :
    tightFlexHetero reject cap s N = flexHetero reject cap s N := by
  rw [← fastFlexHetero_eq, tightFlexHetero, fastFlexHetero]
  split
  · rename_i h
    have hp : ∀ q ∈ s.avail, 3 < q := by simpa using List.all_eq_true.mp h.2
    rw [tightGroupedFloors_eq _ _ _ _ _ _ (fun q hq => lt_trans (by decide) (hp q hq))]
  · rfl

end Search243

section

/- Kernel-checked packed upper, jump and split instructions at explicit cache states. -/

namespace Search243.PricedTree

structure Verified (P : Prop) : Type where
  result : P

def State (reject : ℕ → Bool) (test : ℕ → Cache → ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    (∀ t xs n, 4 ≤ n → Prefix Q xs n → test t (cacheFrom xs) n = false) → Prefix Q X N → False

def tape (next : Cache → ℕ → ℕ) (test : ℕ → Cache → ℕ → Bool) : ℕ → Cache → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f+1, s, n, w =>
    let L := cacheMetric s n
    let k := w%8
    let rem := w/8
    if k<4 then if test k s L then rem else 0
    else if k=4 then tape next test f s (next s L) rem
    else
      let a := tape next test f (cacheInsert s L) (L+1) rem
      if a=0 then 0 else tape next test f s (L+1) a

theorem close {reject : ℕ → Bool} {next : Cache → ℕ → ℕ} {test : ℕ → Cache → ℕ → Bool}
    (hnxt : ∀ s n, next s n = cacheNext reject s n) (f n w : ℕ) (X : List ℕ)
    (hn : 4 ≤ n) (checked : tape next test f (cacheFrom X) n w ≠ 0) : State reject test X n := by
  intro Q R hr ht hx
  induction f generalizing X n w with
  | zero => exact checked rfl
  | succ f ih =>
    let L := cacheMetric (cacheFrom X) n
    have hl : 4 ≤ L := hn.trans (Nat.le_max_left ..)
    have hL : Prefix Q X L := prefix_metric R hx
    simp only [tape] at checked
    split at checked
    · split at checked
      · rename_i impossible
        rw [ht _ _ _ hl hL] at impossible
        contradiction
      · exact checked rfl
    · split at checked
      · have b := firstAllowed_bounds reject (N:=L) (stop:=2*L-1) (by omega)
            (raw L (budget X) (avail X))
        change L ≤ nextAllowed reject X L ∧ nextAllowed reject X L ≤ 2*L-1 at b
        rw [hnxt,cacheNext_eq] at checked
        exact ih _ _ _ (hl.trans b.1) checked (prefix_jump R hr hl hL)
      · split at checked
        · exact checked rfl
        · rename_i yes
          by_cases hmem : L ∈ Q
          · change tape next test f (cacheInsert (cacheFrom X) L) (L+1) (w/8) ≠ 0 at yes
            rw [cacheInsert_eq R hl hL hmem] at yes
            exact ih _ _ _ (by omega) yes (prefix_include hL hmem)
          · exact ih _ _ _ (by omega) checked (prefix_exclude hL hmem)

theorem jump {reject : ℕ → Bool} {test : ℕ → Cache → ℕ → Bool} {X : List ℕ} {N M : ℕ}
    (hn : 4 ≤ N) (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : State reject test X M) : State reject test X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [←step,cacheNext_eq]
  exact prefix_jump R hr (hn.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem branch {reject : ℕ → Bool} {test : ℕ → Cache → ℕ → Bool} {X : List ℕ} {N L : ℕ}
    (step : cacheMetric (cacheFrom X) N = L)
    (yes : State reject test (L::X) (L+1)) (no : State reject test X (L+1)) :
    State reject test X N := by
  intro Q R hr ht pref
  have p : Prefix Q X (cacheMetric (cacheFrom X) N) := prefix_metric R pref
  rw [step] at p
  by_cases h : L ∈ Q
  · exact yes Q R hr ht (prefix_include p h)
  · exact no Q R hr ht (prefix_exclude p h)

end Search243.PricedTree

end

section

/- A telescoping rational upper bound for finite sets with fourfold gaps between shifts. -/

namespace OMA

theorem fourfold_tail_step {x : ℚ} (hx : 4 ≤ x) :
    (x+1)/(x-1) * (3*((4*x+3)+1)/(3*(4*x+3)-5)) ≤ 3*(x+1)/(3*x-5) := by
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).2
  nlinarith

theorem fourfold_gap_product (M : Finset ℕ) (m : ℕ) (hm : 4 ≤ m)
    (floor : ∀ p ∈ M, m ≤ p)
    (gap : ∀ p ∈ M, ∀ q ∈ M, p < q → 4*(p+1) ≤ q+1) :
    (∏ p ∈ M, ((p : ℚ)+1)/((p : ℚ)-1)) ≤ 3*((m : ℚ)+1)/(3*(m : ℚ)-5) := by
  induction M using Finset.induction_on_min generalizing m with
  | empty =>
    have hm' : (4 : ℚ) ≤ m := by exact_mod_cast hm
    rw [Finset.prod_empty]
    apply (le_div_iff₀ (by linarith)).2
    linarith
  | insert p M smallest ih =>
    have hp := floor p (Finset.mem_insert_self p M)
    have hmp : (m : ℚ) ≤ p := by exact_mod_cast hp
    have hm' : (4 : ℚ) ≤ m := by exact_mod_cast hm
    have hp' : (4 : ℚ) ≤ p := hm'.trans hmp
    have rest := ih (4*p+3) (by omega) (fun q hq => by
      have := gap p (Finset.mem_insert_self p M) q (Finset.mem_insert_of_mem hq) (smallest q hq)
      omega) (fun s hs t ht => gap s (Finset.mem_insert_of_mem hs) t (Finset.mem_insert_of_mem ht))
    push_cast at rest
    have pnot : p ∉ M := fun hp => (lt_irrefl p) (smallest p hp)
    rw [Finset.prod_insert pnot]
    apply (mul_le_mul_of_nonneg_left rest (div_nonneg (by linarith) (by linarith))).trans
    apply (fourfold_tail_step hp').trans
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith

end OMA

end

section

namespace OMA

/-- Two distinct Mersenne primes above 3 have exponents separated by at least two. -/
theorem mersenne_prime_fourfold {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : 4 ≤ p) (hpq : p < q) (pe : p+1 = 2^e) (qe : q+1 = 2^f) :
    4 * (p+1) ≤ q+1 := by
  have ep := Nat.Prime.of_mersenne (show (2^e-1).Prime by simpa [← pe] using hp)
  have fp := Nat.Prime.of_mersenne (show (2^f-1).Prime by simpa [← qe] using hq)
  have en : e ≠ 2 := by rintro rfl; norm_num at pe; omega
  have fn_ : f ≠ 2 := by rintro rfl; norm_num at qe; omega
  obtain ⟨u, hu⟩ := ep.odd_of_ne_two en
  obtain ⟨v, hv⟩ := fp.odd_of_ne_two fn_
  have hef : e < f := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have h2 : e+2 ≤ f := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h2
  rw [pe, qe]
  simpa [pow_add, Nat.mul_comm] using hpow

/-- Upper bound for the combined abundancy tails rooted at pure Mersenne labels. -/
theorem mersenne_gap_product (M : Finset ℕ) (m : ℕ) (hm : 4 ≤ m)
    (floor : ∀ p ∈ M, m ≤ p)
    (pure : ∀ p ∈ M, p.Prime ∧ ∃ e : ℕ, p+1 = 2^e) :
    (∏ p ∈ M, ((p : ℚ)+1)/((p : ℚ)-1)) ≤ 3*((m : ℚ)+1)/(3*(m : ℚ)-5) := by
  apply fourfold_gap_product M m hm floor
  intro p hp q hq hpq
  obtain ⟨pp, e, pe⟩ := pure p hp
  obtain ⟨qp, f, qe⟩ := pure q hq
  exact mersenne_prime_fourfold pp qp (hm.trans (floor p hp)) hpq pe qe

end OMA

end

section

namespace OMA

/-- A certified list of possible Mersenne heads below a cutoff can be charged
individually. The remaining heads satisfy the fourfold product bound. -/
theorem mersenne_table_product (M S : Finset ℕ) (m t : ℕ) (hm : 4 ≤ m) (ht : 4 ≤ t)
    (floor : ∀ p ∈ M, m ≤ p) (pure : ∀ p ∈ M, p.Prime ∧ ∃ e : ℕ, p+1 = 2^e)
    (cover : ∀ p ∈ M, p < t → p ∈ S) :
    (∏ p ∈ M, ((p : ℚ)+1)/((p : ℚ)-1)) ≤
      (∏ p ∈ S.filter (m ≤ ·), ((p : ℚ)+1)/((p : ℚ)-1)) *
        (3*((t : ℚ)+1)/(3*(t : ℚ)-5)) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  have one {p} (hp : 4 ≤ p) : 1 ≤ B p := by
    have hp' : (4 : ℚ) ≤ p := by exact_mod_cast hp
    dsimp [B]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have high := mersenne_gap_product (M.filter fun p => ¬p < t) t ht
    (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
    (fun p hp => pure p (Finset.mem_filter.mp hp).1)
  have sub : M.filter (· < t) ⊆ S.filter (m ≤ ·) := by
    intro p hp
    obtain ⟨hM, ht'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨cover p hM ht', floor p hM⟩
  have low : (∏ p ∈ M.filter (· < t), B p) ≤ ∏ p ∈ S.filter (m ≤ ·), B p :=
    Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p hp => zero_le_one.trans (one (hm.trans (floor p (Finset.mem_filter.mp hp).1))))
      (fun p hp _ => one (hm.trans (Finset.mem_filter.mp hp).2))
  change (∏ p ∈ M, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not M (· < t) B]
  exact mul_le_mul low high
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (one (hm.trans (floor p (Finset.mem_filter.mp hp).1))))
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (one (hm.trans (Finset.mem_filter.mp hp).2)))

end OMA

end

section

/- Round the bit length of a lower bound to the next admissible odd exponent. -/

namespace OMA

def oddExponentFloor (m : ℕ) : ℕ :=
  max 3 (if (m.log2 + 1) % 2 = 1 then m.log2 + 1 else m.log2 + 2)

theorem oddExponentFloor_le {m p e : ℕ} (hp : p.Prime) (hpow : p+1 = 2^e)
    (hmp : m ≤ p) (hm : 4 ≤ m) : oddExponentFloor m ≤ e := by
  have ep := Nat.Prime.of_mersenne (show (2^e-1).Prime by simpa [← hpow] using hp)
  have ne : e ≠ 2 := by rintro rfl; norm_num at hpow; omega
  obtain ⟨a, ha⟩ := ep.odd_of_ne_two ne
  have e2 := ep.two_le
  have lt : m.log2 < e := (Nat.log2_lt (show m ≠ 0 by omega)).2 (by omega)
  rw [oddExponentFloor]
  split <;> omega

theorem oddExponentFloor_odd (m : ℕ) : oddExponentFloor m % 2 = 1 := by
  rw [oddExponentFloor]
  split <;> omega

theorem lt_pow_oddExponentFloor (m : ℕ) : m < 2^(oddExponentFloor m) := by
  have h : m.log2 + 1 ≤ oddExponentFloor m := by rw [oddExponentFloor]; split <;> omega
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)

end OMA

end

section

/- Explicit divisor certificates for the excluded prime Mersenne exponents through 127. -/

namespace OMA

def mersenneExponents127 : Finset ℕ := {3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127}

def mersenneDivisor127 : ℕ → ℕ
  | 11 => 23
  | 23 => 47
  | 29 => 233
  | 37 => 223
  | 41 => 13367
  | 43 => 431
  | 47 => 2351
  | 53 => 6361
  | 59 => 179951
  | 67 => 193707721
  | 71 => 228479
  | 73 => 439
  | 79 => 2687
  | 83 => 167
  | 97 => 11447
  | 101 => 7432339208719
  | 103 => 2550183799
  | 109 => 745988807
  | 113 => 3391
  | _ => 1

set_option maxRecDepth 4000 in
theorem mersenneDivisor127_spec : ∀ i : Fin 128, 3 ≤ i.val → i.val.Prime →
    i.val ∉ mersenneExponents127 →
    1 < mersenneDivisor127 i.val ∧ mersenneDivisor127 i.val < 2^i.val-1 ∧
      mersenneDivisor127 i.val ∣ 2^i.val-1 := by decide +kernel

theorem mersenne_exponent_mem127 {e : ℕ} (hlo : 3 ≤ e) (hhi : e ≤ 127)
    (hp : (2^e-1).Prime) : e ∈ mersenneExponents127 := by
  by_contra hn
  have ⟨ht, hl, hd⟩ := mersenneDivisor127_spec ⟨e, by omega⟩ hlo (Nat.Prime.of_mersenne hp) hn
  change 1 < mersenneDivisor127 e at ht
  change mersenneDivisor127 e < 2^e-1 at hl
  change mersenneDivisor127 e ∣ 2^e-1 at hd
  rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega

theorem mersenne_prime_exponent_mem127 {p e : ℕ} (hp : p.Prime) (he : p+1 = 2^e)
    (hlo : 3 ≤ e) (hhi : e ≤ 127) : e ∈ mersenneExponents127 := by
  apply mersenne_exponent_mem127 hlo hhi
  simpa [← he] using hp

end OMA

end

section

/- The exact finite Mersenne factor for exponents through 127, followed by a fourfold tail. -/

namespace OMA

def mersenneHeads127 (m : ℕ) : Finset ℕ :=
  (mersenneExponents127.filter (oddExponentFloor m ≤ ·)).image (fun e => 2^e-1)

def mersenneRemainder127 (m : ℕ) : ℕ := 2 ^ max 129 (oddExponentFloor m) - 1

def mersenneFactor127 (m : ℕ) : ℚ :=
  (∏ p ∈ mersenneHeads127 m, ((p : ℚ)+1)/((p : ℚ)-1)) *
    (3*((mersenneRemainder127 m : ℚ)+1)/(3*(mersenneRemainder127 m : ℚ)-5))

theorem mersenne_factor127_bound (M : Finset ℕ) (m : ℕ) (hm : 4 ≤ m)
    (floor : ∀ p ∈ M, m ≤ p) (pure : ∀ p ∈ M, p.Prime ∧ ∃ e : ℕ, p+1 = 2^e) :
    (∏ p ∈ M, ((p : ℚ)+1)/((p : ℚ)-1)) ≤ mersenneFactor127 m := by
  let t := mersenneRemainder127 m
  have ht : 4 ≤ t := by
    have p3 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 3 ≤ max 129 (oddExponentFloor m) by omega)
    change 4 ≤ 2 ^ max 129 (oddExponentFloor m) - 1
    omega
  have cover (p : ℕ) (hp : p ∈ M) (small : p < t) : p ∈ mersenneHeads127 m := by
    obtain ⟨pp, e, he⟩ := pure p hp
    have oe := oddExponentFloor_le pp he (floor p hp) hm
    have e3 : 3 ≤ e := (le_max_left .. : 3 ≤ oddExponentFloor m).trans oe
    have eMax : e < max 129 (oddExponentFloor m) := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      change p < 2 ^ max 129 (oddExponentFloor m) - 1 at small
      omega
    have en : e ≠ 128 := by
      rintro rfl
      have ep := Nat.Prime.of_mersenne (show (2^128-1).Prime by simpa [← he] using pp)
      norm_num at ep
    have ec : e ∈ mersenneExponents127 := mersenne_prime_exponent_mem127 pp he e3 (by omega)
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨ec,oe⟩, by omega⟩
  have hSet : (mersenneHeads127 m).filter (m ≤ ·) = mersenneHeads127 m := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    have := (lt_pow_oddExponentFloor m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.mem_filter.mp he).2)
    omega
  simpa [mersenneFactor127, hSet, t] using
    mersenne_table_product M (mersenneHeads127 m) m t hm ht floor pure cover

end OMA

end

section

/- Integer upper bounds for the Mersenne product, using just one denominator per cutoff. -/

namespace OMA

/-- For a finite head product `P/Q`, this table stores `⌊256Q/(P-Q)⌋`. -/
def mersenneCheapDen (e : ℕ) : ℕ :=
  if 127 < e then 32*(3*2^(max 129 e)-8) else
  if e ≤ 3 then 575 else
  if e ≤ 5 then 3051 else
  if e ≤ 7 then 15860 else
  if e ≤ 13 then 972350 else
  if e ≤ 17 then 13420902 else
  if e ≤ 19 then 67092228 else
  if e ≤ 31 then 274877906431 else
  if e ≤ 61 then 295147904079837007610 else
  if e ≤ 89 then 79227860283578046806641198620 else
  if e ≤ 107 then 20769161024785386989409118331408616 else
  16333553612205046246241981156724874149680

theorem mersenneCheapDen_pos (e : ℕ) : 0 < mersenneCheapDen e := by
  unfold mersenneCheapDen
  split
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ max 129 e by omega)
    norm_num at h
    omega
  · split_ifs <;> decide

def mersenneAtExponent127 (e : ℕ) : ℚ :=
  let heads : Finset ℕ := (mersenneExponents127.filter (e ≤ ·)).image (fun t => 2^t-1)
  let rem : ℕ := 2^(max 129 e)-1
  (∏ p ∈ heads, ((p : ℚ)+1)/((p : ℚ)-1)) * (3*((rem : ℚ)+1)/(3*(rem : ℚ)-5))

set_option maxRecDepth 8000 in
theorem mersenneCheapDen_small : ∀ i : Fin 128, i.val % 2 = 1 →
    mersenneAtExponent127 i.val ≤ ((mersenneCheapDen i.val : ℚ)+256)/(mersenneCheapDen i.val : ℚ) := by
  decide +kernel

theorem mersenneAtExponent127_large (e : ℕ) (h : 127 < e) :
    mersenneAtExponent127 e = ((mersenneCheapDen e : ℚ)+256)/(mersenneCheapDen e : ℚ) := by
  have emp : mersenneExponents127.filter (e ≤ ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp ht
    simp only [mersenneExponents127, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ max 129 e by omega)
  norm_num at hb
  have h1 : 1 ≤ 2 ^ max 129 e := by omega
  have h8 : 8 ≤ 3 * 2 ^ max 129 e := by omega
  have hq : (4 : ℚ) ≤ 2 ^ max 129 e := by exact_mod_cast hb
  simp only [mersenneAtExponent127,emp, Finset.image_empty, Finset.prod_empty, one_mul,
    mersenneCheapDen, if_pos h, Nat.cast_sub h1, Nat.cast_sub h8, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

theorem mersenneFactor127_le_cheap (m : ℕ) :
    mersenneFactor127 m ≤ ((mersenneCheapDen (oddExponentFloor m) : ℚ)+256)/
      (mersenneCheapDen (oddExponentFloor m) : ℚ) := by
  change mersenneAtExponent127 (oddExponentFloor m) ≤ _
  by_cases hs : oddExponentFloor m < 128
  · exact mersenneCheapDen_small ⟨_,hs⟩ (oddExponentFloor_odd m)
  · exact (mersenneAtExponent127_large _ (by omega)).le

end OMA

end

section

/- Exact integer inequalities for the product bounds of ordinary and reserved suffix primes. -/

namespace Search243.MarkedArithmetic
open Finset OMA.HeteroTail

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

/-- Clears all denominators in the locked suffix weight estimate. -/
theorem deficit_false {Q : Finset ℕ} {X : List ℕ} {H N k m : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N)
    (F : List ℕ) (hnF : F.Nodup) (lo : ℕ → ℕ) (lc : ∀ r, 4 ≤ lo r)
    (hN : 4 ≤ N)
    (lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^m *
      ((∏ r ∈ F.toFinset, B (lo r)) * B (lo 3)^k * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3))) :
    ¬ 128*(H+1)*num X*tailNumer (F.map lo) (lo 3) (lo 0) k*(N+1)^m <
      243*H*X.prod*tailDenom (F.map lo) (lo 3) (lo 0) k*N^m := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  simp only [B] at tail
  rw [tailFraction F lo k hnF lc] at tail
  let v := F.map lo
  let A := tailNumer v (lo 3) (lo 0) k
  let D := tailDenom v (lo 3) (lo 0) k
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3
    have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤
      ((((N:ℚ)+1)/N)^m * ((A:ℚ)/D))*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have np : (0:ℚ) < N := by exact_mod_cast (show 0<N by omega)
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  apply not_lt.mpr
  change 243*H*X.prod*D*N^m ≤ 128*(H+1)*num X*A*(N+1)^m
  exact_mod_cast (show 243*(H:ℚ)*X.prod*D*(N:ℚ)^m ≤
      128*((H:ℚ)+1)*num X*A*((N:ℚ)+1)^m by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using cross)

end Search243.MarkedArithmetic

end

section

/- Clear the denominators of a marked-tail estimate with an arbitrary pure-head fraction. -/

namespace Search243.MarkedPureFraction
open Finset OMA.HeteroTail

def tailNumer (floors : List ℕ) (ternary u k : ℕ) : ℕ :=
  (floors.map (·+1)).prod * (ternary+1)^k * u

def tailDenom (floors : List ℕ) (ternary v k : ℕ) : ℕ :=
  (floors.map (·-1)).prod * (ternary-1)^k * v

theorem tailFraction (F : List ℕ) (lo : ℕ → ℕ) (k u v : ℕ)
    (hn : F.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    (∏ r ∈ F.toFinset, B (lo r)) * B (lo 3)^k * ((u:ℚ)/v) =
      (tailNumer (F.map lo) (lo 3) u k : ℚ) / (tailDenom (F.map lo) (lo 3) v k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have pn : (∏ r ∈ F.toFinset, ((lo r:ℚ)+1)) = (((F.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ F.toFinset, ((lo r:ℚ)-1)) = (((F.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  simp only [B,Finset.prod_div_distrib,pn,pd,tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,Nat.cast_sub (one _),div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  calc
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
      apply prod_congr rfl
      intro p hp
      have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
      field_simp
    _ = _ := by
      rw [Finset.prod_div_distrib]
      have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
      have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
      have cn := congrArg (Nat.cast : ℕ → ℚ) pn
      have cd := congrArg (Nat.cast : ℕ → ℚ) pd
      simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
      rw [cn,cd]

/-- A positive pure denominator allows the semantic marked estimate to be tested in naturals. -/
theorem deficit_false {Q : Finset ℕ} {X : List ℕ} {H N k m u v : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N)
    (F : List ℕ) (hnF : F.Nodup) (lo : ℕ → ℕ) (lc : ∀ r, 4 ≤ lo r)
    (hN : 4 ≤ N) (hv : 0 < v)
    (lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^m *
      ((∏ r ∈ F.toFinset, B (lo r)) * B (lo 3)^k * ((u:ℚ)/v))) :
    ¬ 128*(H+1)*num X*tailNumer (F.map lo) (lo 3) u k*(N+1)^m <
      243*H*X.prod*tailDenom (F.map lo) (lo 3) v k*N^m := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  rw [tailFraction F lo k u v hnF lc] at tail
  let A := tailNumer (F.map lo) (lo 3) u k
  let D := tailDenom (F.map lo) (lo 3) v k
  have denPos : 0 < D := by
    have p : 0 < ((F.map lo).map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) hv
  have bound : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤
      ((((N:ℚ)+1)/N)^m * ((A:ℚ)/D))*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have np : (0:ℚ) < N := by exact_mod_cast (show 0<N by omega)
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  apply not_lt.mpr
  change 243*H*X.prod*D*N^m ≤ 128*(H+1)*num X*A*(N+1)^m
  exact_mod_cast (show 243*(H:ℚ)*X.prod*D*(N:ℚ)^m ≤
      128*((H:ℚ)+1)*num X*A*((N:ℚ)+1)^m by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using cross)

end Search243.MarkedPureFraction

end

section

/- Give each dyadic root shape its own one-successor bound before grouping labels. -/

namespace Search243.SuccessorTable
open Finset RootFloor

def scan (reject : ℕ → Bool) (lift : ℕ → ℕ) (n cap : ℕ) : ℕ → ℕ → ℕ
  | 0, s => min cap (max n (s-1))
  | f+1, s => if cap ≤ s-1 then cap else
    if n ≤ s-1 ∧ reject (s-1) = false then min cap (lift (s-1)) else
    scan reject lift n cap f (2*s)

theorem scan_le {reject : ℕ → Bool} {lift : ℕ → ℕ} {n cap p : ℕ}
    (lo : ∀ t, t ≤ lift t) (hi : ∀ t, lift t ≤ 2*t+1) (hp : n ≤ p)
    (allowed : reject p = false) (fuel s e : ℕ) (eq : p+1=2^e*s) :
    scan reject lift n cap fuel s ≤ lift p := by
  have small := Nat.le_mul_of_pos_left s (Nat.two_pow_pos e)
  induction fuel generalizing s e with
  | zero => exact (min_le_right ..).trans <| (max_le hp (by omega)).trans (lo p)
  | succ f ih =>
    rw [scan]
    split
    · exact le_trans (by omega) (lo p)
    · split
      · apply (min_le_right ..).trans
        cases e with
        | zero => simp only [pow_zero,one_mul] at eq; rw [show s-1=p by omega]
        | succ e =>
          rw [pow_succ,mul_assoc] at eq
          have spos : 0 < s := by by_contra! z; simp [show s=0 by omega] at eq
          have := Nat.le_mul_of_pos_left (2*s) (Nat.two_pow_pos e)
          have := hi (s-1)
          have := lo p
          omega
      · rename_i fail
        cases e with
        | zero =>
          simp only [pow_zero,one_mul] at eq
          exact (fail (by simpa [show s-1=p by omega] using And.intro hp allowed)).elim
        | succ e =>
          rw [pow_succ,mul_assoc] at eq
          exact ih (2*s) e eq (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e))

def base (reject : ℕ → Bool) (lift : ℕ → ℕ) (n cap fuel z : ℕ) : ℕ :=
  let v := 2*z
  scan reject lift n cap fuel (2^((n+1)/v).log2*v)

theorem base_le {reject : ℕ → Bool} {lift : ℕ → ℕ} {n cap p a z : ℕ}
    (lo : ∀ t, t ≤ lift t) (hi : ∀ t, lift t ≤ 2*t+1) (fuel : ℕ) (hp : n ≤ p)
    (allowed : reject p = false) (ha : 0 < a) (eq : p+1=2^a*z) :
    base reject lift n cap fuel z ≤ lift p := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have z0 : 0 < 2*z := by by_contra! h; simp [show z=0 by omega] at eq
  have eq' : p+1=2^a*(2*z) := by rw [eq,pow_succ,mul_assoc]
  let l := ((n+1)/(2*z)).log2
  have divle : (n+1)/(2*z) ≤ 2^a := by
    have := Nat.div_le_div_right (c:=2*z) (show n+1 ≤ p+1 by omega)
    simpa [eq',Nat.mul_div_cancel _ z0] using this
  have la : l ≤ a := by
    by_cases h : (n+1)/(2*z)=0
    · simp [l,h]
    · have := (Nat.log2_lt h).mpr (show (n+1)/(2*z)<2^(a+1) by
        rw [pow_succ]; have := Nat.two_pow_pos a; omega)
      change ((n+1)/(2*z)).log2 ≤ a
      omega
  apply scan_le lo hi hp allowed fuel _ (a-l)
  change p+1=2^(a-l)*(2^l*(2*z))
  rw [←mul_assoc, ←pow_add, Nat.sub_add_cancel la, ←eq']

def table (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel : ℕ) (free : List ℕ) (k : ℕ) :=
  (RootFloor.tagged cap free).flatMap fun s => (List.range (k+1)).map fun j =>
    let t := RootFloor.label s.2 j
    (t, base reject (lift t) n cap fuel (3^j*s.1))

theorem scan_lo {reject : ℕ → Bool} {lift : ℕ → ℕ} {n cap : ℕ} (hcap : n ≤ cap)
    (lo : ∀r, r ≤ lift r) (fuel s : ℕ) : n ≤ scan reject lift n cap fuel s := by
  induction fuel generalizing s with
  | zero => exact le_min hcap (Nat.le_max_left ..)
  | succ fuel ih =>
    rw [scan]
    split
    · exact hcap
    · split
      · rename_i good; exact le_min hcap (good.1.trans (lo _))
      · exact ih _

theorem floor_lo {reject : ℕ → Bool} {lift : ℕ → ℕ → ℕ} {n cap fuel k t : ℕ}
    (free : List ℕ) (hcap : n ≤ cap) (lo : ∀ t r, r ≤ lift t r) :
    n ≤ lookup cap t (table reject lift n cap fuel free k) := by
  have all : ∀r ∈ table reject lift n cap fuel free k, n ≤ r.2 := by
    intro r hr
    obtain ⟨s,_,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
    exact scan_lo hcap (lo _) _ _
  generalize table reject lift n cap fuel free k = rows at *
  induction rows with
  | nil => exact hcap
  | cons r rs ih =>
    have tail := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
    simp only [lookup]; split <;> [exact le_min (all r List.mem_cons_self) tail; exact tail]

theorem root_floor {reject : ℕ → Bool} {lift : ℕ → ℕ → ℕ} {n cap fuel p a j k : ℕ}
    {free : List ℕ} (lo : ∀ t r, r ≤ lift t r) (hi : ∀ t r, lift t r ≤ 2*r+1)
    (F : Finset ℕ) (hp : n ≤ p) (ok : reject p = false) (sub : ∀ r∈F,r∈free)
    (pos : ∀r∈F, 0<r) (ha : 0<a) (hj : j≤k) (eq : p+1 = 2^a*(3^j*(∏r∈F,r))) :
    lookup cap (label (F.sup id) j) (table reject lift n cap fuel free k) ≤ lift (label (F.sup id) j) p := by
  by_cases pc : cap ≤ p
  · exact (lookup_le_cap ..).trans (pc.trans (lo ..))
  have size : ∏r∈F,r ≤ cap := by
    have t := (Nat.le_mul_of_pos_left (∏r∈F,r) (by positivity : 0<3^j)).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))
    omega
  let t := label (F.sup id) j
  have member : (t, base reject (lift t) n cap fuel (3^j*(∏r∈F,r))) ∈
      table reject lift n cap fuel free k := by
    apply List.mem_flatMap.mpr
    refine ⟨_,tagged_mem free F sub pos size,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩
  exact (lookup_le_of_mem member).trans (base_le (lo _) (hi _) fuel hp ok ha eq)

end Search243.SuccessorTable

end

section

namespace OMA.SupplierSkip

/-- Excluding the first candidate upward primes forces the next supplier
to be at least `2*j*p-1`. -/
theorem successor_floor {p r j : ℕ} (po : Odd p) (ro : Odd r) (dv : p ∣ r+1)
    (possible : ℕ → Prop) (hr : possible r)
    (excluded : ∀ i, 0 < i → i<j → ¬ possible (2*i*p-1)) :
    2*j*p ≤ r+1 := by
  obtain ⟨s,hs⟩ := dv
  have hE : Even (p*s) := hs ▸ (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ro))
  have es : Even s := (Nat.even_mul.mp hE).resolve_left (Nat.not_even_iff_odd.mpr po)
  obtain ⟨i,hi⟩ := es
  have h : r+1=2*i*p := by rw [hs,hi]; ring
  have i0 : 0 < i := by
    by_contra! z
    have : i=0 := by omega
    simp [this] at h
  have ji : j ≤ i := by
    by_contra! b
    exact excluded i i0 b (show possible (2*i*p-1) by rwa [←h,Nat.add_sub_cancel])
  rw [h]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ji)

def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)

def weight (j p : ℕ) : ℚ := (j:ℚ)*(p+1)/(j*p-1)

theorem wheel_reject {q b : ℕ} (large : b<q)
    (fails : (Nat.gcd q (primorial b))≠1) : ¬ q.Prime := by
  intro prime
  exact fails (prime.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt large) (prime.dvd_primorial_iff.mp d)))

theorem weight_le_cap {j p : ℕ} (hj : 1≤j) (hp : 2≤p) : weight j p ≤ cap p := by
  have j1 : (1:ℚ)≤j := by exact_mod_cast hj
  have p2 : (2:ℚ)≤p := by exact_mod_cast hp
  have jp : (2:ℚ)≤j*p := by nlinarith [mul_nonneg (sub_nonneg.mpr j1) (show (0:ℚ)≤p by positivity)]
  unfold weight cap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr j1) (show (0:ℚ)≤p+1 by positivity)]

theorem one_factor_le_weight {j p : ℕ} (hj : 1≤j) (hp : 2≤p) :
    1+1/(p:ℚ) ≤ weight j p := by
  have j1 : (1:ℚ)≤j := by exact_mod_cast hj
  have p2 : (2:ℚ)≤p := by exact_mod_cast hp
  have jp : (2:ℚ)≤j*p := by nlinarith [mul_nonneg (sub_nonneg.mpr j1) (show (0:ℚ)≤p by positivity)]
  unfold weight
  rw [show 1+1/(p:ℚ)=(p+1)/p by field_simp, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Any sound weighting for the next vertex can be composed with the
one-step improved supplier weight of the previous vertex. -/
theorem chain_step {p r j : ℕ} (hp : 2≤p) (hj : 1≤j) (rise : 2*j*p≤r+1)
    {v : ℚ} (hv : v≤cap r) : (1+1/(p:ℚ))*v ≤ weight j p := by
  have j1 : (1:ℚ)≤j := by exact_mod_cast hj
  have p2 : (2:ℚ)≤p := by exact_mod_cast hp
  have b : 2*(j:ℚ)*p ≤ r+1 := by exact_mod_cast rise
  have jp : (2:ℚ)≤j*p := by nlinarith [mul_nonneg (sub_nonneg.mpr j1) (show (0:ℚ)≤p by positivity)]
  have hcap : cap r ≤ ((j:ℚ)*p)/(j*p-1) := by
    unfold cap
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc (1+1/(p:ℚ))*v ≤ (1+1/(p:ℚ))*((j*p)/(j*p-1)) :=
          mul_le_mul_of_nonneg_left (hv.trans hcap) (by positivity)
       _ = _ := by unfold weight; field_simp

theorem rounded_floor {p j e : ℕ} (hj : 1≤j) (hp : 2≤p) (he : 2≤e)
    (rounding : (j+1)*(e-1)≤2*(j*p-1)) : weight j p ≤ cap e := by
  have j1 : (1:ℚ)≤j := by exact_mod_cast hj
  have p2 : (2:ℚ)≤p := by exact_mod_cast hp
  have e2 : (2:ℚ)≤e := by exact_mod_cast he
  have jp : 1≤j*p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have j2 : (2:ℚ)≤j*p := by nlinarith [mul_nonneg (sub_nonneg.mpr j1) (show (0:ℚ)≤p by positivity)]
  have ro : (((j+1)*(e-1) : ℕ) : ℚ) ≤ (2*(j*p-1) : ℕ) := by exact_mod_cast rounding
  push_cast [Nat.cast_sub (show 1≤e by omega), Nat.cast_sub jp] at ro
  unfold weight cap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Effective floor for a chain head whose possible children have already
been bounded by a common floor. This form composes to arbitrary depth. -/
theorem rounded_parent {p f e : ℕ} (hp : 2≤p) (hf : 2≤f) (he : 2≤e)
    (rounding : (2*p+f+1)*(e-1)≤2*p*(f-1)) :
    (1+1/(p:ℚ))*cap f ≤ cap e := by
  have p2 : (2:ℚ)≤p := by exact_mod_cast hp
  have f2 : (2:ℚ)≤f := by exact_mod_cast hf
  have e2 : (2:ℚ)≤e := by exact_mod_cast he
  have ro : (((2*p+f+1)*(e-1) : ℕ) : ℚ) ≤ (2*p*(f-1) : ℕ) := by exact_mod_cast rounding
  push_cast [Nat.cast_sub (show 1≤e by omega), Nat.cast_sub (show 1≤f by omega)] at ro
  unfold cap
  rw [show 1+1/(p:ℚ)=(p+1)/p by field_simp, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

/-- At each fixed odd shape, every candidate after the first is at least
the double of the first plus one. Its full weight is therefore already
bounded by the bare first factor. -/
theorem later_shape {p r : ℕ} (hp : 2≤p) (later : 2*p+1≤r) :
    cap r ≤ 1+1/(p:ℚ) := by
  have p2 : (2:ℚ)≤p := by exact_mod_cast hp
  have g : 2*(p:ℚ)+1≤r := by exact_mod_cast later
  unfold cap
  rw [show 1+1/(p:ℚ)=(p+1)/p by field_simp, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end OMA.SupplierSkip

end

section

/- Charge each regular and ternary head its own proved path weight. -/

open Finset

namespace OMA.HeteroTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem one_le_B_heads {n : ℕ} (hn : 2 ≤ n) : 1 ≤ B n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  dsimp [B]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The largest ordinary divisor defines one chosen edge per prime. Every external edge
has its own certified lower bound on its incident prime. A separate common lower bound
is permitted for the pure ternary and pure Mersenne heads. -/
theorem bound_priced_heads (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (_h0 : 4 ≤ lo 0)
    (U : ℚ)
    (pureBound : ∀ M : Finset ℕ, (∀ p ∈ M, lo 0 ≤ p) →
      (∀ p ∈ M, p.Prime ∧ ∃ e : ℕ, p+1 = 2^e) → (∏ p ∈ M, B p) ≤ U)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (w : ℕ → ℚ)
    (leafWeight : ∀ p ∈ Q, 1+1/(p:ℚ) ≤ w p)
    (stepWeight : ∀ q ∈ Q, top q ∈ Q → 2*top q ≤ q+1 →
      (1+1/(top q:ℚ))*w q ≤ w (top q))
    (baseWeight : ∀ p ∈ Q, w p ≤ B p)
    (heads : ∀ p ∈ Q, top p ∉ Q → top p ≠ 0 ∨ 3 ∣ p+1 →
      w p ≤ B (lo (if top p=0 ∧ 3∣p+1 then 3 else top p)))
    (pureHeads : ∀ p ∈ Q, top p=0 → ¬3∣p+1 → lo 0 ≤ p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k *
      U := by
  classical
  have props {p : ℕ} (ht : top p ≠ 0) : (top p).Prime ∧ 5 ≤ top p ∧ top p ∣ p+1 := by
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (top_mem ht)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hle,Nat.dvd_of_mem_primeFactors hm⟩
  have edge {q : ℕ} (hq : q ∈ Q) (ht : top q ≠ 0) :=
    child _ (props ht).1 (props ht).2.1 q hq (props ht).2.2
  have nz {p : ℕ} (h : top p ∈ Q) : top p ≠ 0 := (hQ _ h).ne_zero
  have twice {p : ℕ} (hp : p ∈ Q) (ht : top p ∈ Q) : 2*top p ≤ p+1 := by
    have hg := hge p hp
    have hg' := hge _ ht
    exact two_mul_le (hQ _ ht) (by omega) (hQ _ hp) (by omega) (props (nz ht)).2.2
  let L := Q.filter (fun q => top q ∉ Q)
  have LQ : L ⊆ Q := Finset.filter_subset _ _
  have wn {q} (hq : q ∈ Q) : 0 ≤ w q := (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (leafWeight q hq)
  have path : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, w p :=
    path_bound top w Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun p hp ht => by have := twice hp ht; have := (hQ _ ht).two_le; omega)
      (fun p hp q hq ht he => ((edge hp (nz ht)).2 q hq (he ▸ (props (nz (he ▸ ht))).2.2)).symm)
      leafWeight
      (fun q hq ht => stepWeight q hq ht (twice hq ht))
  let A := L.filter (fun p => top p ≠ 0)
  let C := L.filter (fun p => ¬top p ≠ 0)
  let D := C.filter (fun p => 3 ∣ p+1)
  let M := C.filter (fun p => ¬3 ∣ p+1)
  have AL : A ⊆ L := Finset.filter_subset _ _
  have CL : C ⊆ L := Finset.filter_subset _ _
  have DC : D ⊆ C := Finset.filter_subset _ _
  have MC : M ⊆ C := Finset.filter_subset _ _
  have outside {q} (hq : q ∈ A) : top q ∈ O :=
    ((edge (LQ (AL hq)) (mem_filter.mp hq).2).1).resolve_left (mem_filter.mp (AL hq)).2
  have headL {q} (hq : q ∈ L) := heads q (LQ hq) (mem_filter.mp hq).2
  have aBound : (∏ q ∈ A, w q) ≤ ∏ r ∈ O, B (lo r) := by
    calc
      _ ≤ ∏ q ∈ A, B (lo (top q)) := Finset.prod_le_prod
        (fun q hq => wn (LQ (AL hq))) (fun q hq => by
          simpa [(mem_filter.mp hq).2] using headL (AL hq) (Or.inl (mem_filter.mp hq).2))
      _ = ∏ r ∈ A.image top, B (lo r) := by
        symm
        apply Finset.prod_image
        intro x hx y hy he
        exact ((edge (LQ (AL hx)) (mem_filter.mp hx).2).2 y (LQ (AL hy))
          (he ▸ (props (mem_filter.mp hy).2).2.2)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (by
        intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact outside hq)
        (by intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (by norm_num : (0:ℚ) ≤ 1).trans (one_le_B_heads (hlo _ (outside hq))))
        (fun r hr _ => one_le_B_heads (hlo r hr))
  have dCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg
      (DC.trans (CL.trans LQ)) (by simp)
    _ ≤ k := budget
  have dBound : (∏ q ∈ D, w q) ≤ B (lo 3)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_B_heads h3) dCard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q hq => wn (LQ (CL (DC hq))))
    intro q hq
    simpa [not_not.mp (mem_filter.mp (DC hq)).2, (mem_filter.mp hq).2]
      using headL (CL (DC hq)) (Or.inr (mem_filter.mp hq).2)
  have mBound : (∏ q ∈ M, w q) ≤ U := by
    have pure {p : ℕ} (hp : p ∈ M) : p+1 = 2^(p+1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      intro t ht hd
      by_contra hn
      have ht3 : t ≠ 3 := fun he => (mem_filter.mp hp).2 (he ▸ hd)
      have ht5 : 5 ≤ t := by have := ht.two_le; have := ht.eq_two_or_odd; omega
      have mem : t ∈ ordinary p := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,Nat.succ_ne_zero p⟩,ht5⟩
      have := le_top mem
      rw [not_not.mp (mem_filter.mp (MC hp)).2] at this
      omega
    apply (Finset.prod_le_prod (fun q hq => wn (LQ (CL (MC hq)))) (fun q hq => baseWeight q (LQ (CL (MC hq))))).trans
    apply pureBound
    · intro q hq
      exact pureHeads q (LQ (CL (MC hq))) (not_not.mp (mem_filter.mp (MC hq)).2) (mem_filter.mp hq).2
    · intro p hp
      exact ⟨hQ p (LQ (CL (MC hp))), _, pure hp⟩
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => top q ≠ 0) w]
  change (∏ p ∈ A, w p) * (∏ p ∈ C, w p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) w]
  have ad0 : 0 ≤ ∏ q ∈ D, w q := Finset.prod_nonneg fun q hq => wn (LQ (CL (DC hq)))
  have am0 : 0 ≤ ∏ q ∈ M, w q := Finset.prod_nonneg fun q hq => wn (LQ (CL (MC hq)))
  have a0 : 0 ≤ ∏ r ∈ O, B (lo r) := Finset.prod_nonneg fun r hr => by linarith [one_le_B_heads (hlo r hr)]
  have pos := pow_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1) (one_le_B_heads h3)) k
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul aBound dBound ad0 a0) mBound am0 (mul_nonneg a0 pos)

end OMA.HeteroTail

end

section

/- Two levels of certified supplier prices plug into the exact root assignment. -/

namespace OMA.HeteroTail
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem one_factor_floor {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e) (upper : e≤2*p+1) :
    1+1/(p:ℚ) ≤ B e := by
  have pr : (2:ℚ)≤p := by exact_mod_cast hp
  have er : (2:ℚ)≤e := by exact_mod_cast he
  have br : (e:ℚ)≤2*p+1 := by exact_mod_cast upper
  unfold B
  rw [show 1+1/(p:ℚ)=(p+1)/p by field_simp,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Each head with an ordinary or ternary label may be charged at its second
effective floor. The pure head retains its independent Mersenne product bound.
The two effective floors may come from different finite successor scans. -/
theorem bound_two_layer (Q O : Finset ℕ) (N k : ℕ) (lo e₁ e₂ : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (U : ℚ) (pureBound : ∀ M : Finset ℕ, (∀ p∈M, lo 0≤p) →
      (∀ p∈M, p.Prime ∧ ∃ e : ℕ, p+1=2^e) → (∏ p∈M, B p)≤U)
    (hQ : ∀ p∈Q, p.Prime) (hge : ∀ p∈Q, N≤p)
    (budget : (∑ p∈Q, (p+1).factorization 3)≤k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 →
      (c∈Q ∨ c∈O) ∧ ∀r∈Q, c∣r+1 → r=p)
    (ranges : ∀ p∈Q, (2≤e₁ p ∧ e₁ p≤2*p+1) ∧ (2≤e₂ p ∧ e₂ p≤2*p+1))
    (layer₁ : ∀ p∈Q, ∀ r∈Q, p∣r+1 → (1+1/(p:ℚ))*B r≤B (e₁ p))
    (layer₂ : ∀ p∈Q, ∀ r∈Q, p∣r+1 → (1+1/(p:ℚ))*B (e₁ r)≤B (e₂ p))
    (heads : ∀ p∈Q, top p∉Q →
      let label := if top p=0 ∧ 3∣p+1 then 3 else top p
      lo label ≤ if label=0 then p else e₂ p) :
    (∏ p∈Q, (1+1/(p:ℚ))) ≤ (∏ r∈O, B (lo r)) * B (lo 3)^k * U := by
  let w p := min (B p) (min (B (e₁ p)) (B (e₂ p)))
  have tdiv {r : ℕ} (ne : top r≠0) : top r ∣ r+1 :=
    Nat.dvd_of_mem_primeFactors (mem_filter.mp (top_mem ne)).1
  refine bound_priced_heads Q O N k lo hN hlo h3 h0 U pureBound hQ hge budget child w ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := ranges p hp
    exact le_min (one_add_le_B (hQ p hp).two_le) (le_min
      (one_factor_floor (hQ p hp).two_le a b) (one_factor_floor (hQ p hp).two_le c d))
  · intro r hr tr twice
    have f0 : (0:ℚ)≤1+1/(top r:ℚ) := by positivity
    have div := tdiv (hQ _ tr).ne_zero
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_left ..) f0).trans (B_step (hQ _ tr).two_le twice)
    · apply le_min
      · exact (mul_le_mul_of_nonneg_left (min_le_left ..) f0).trans (layer₁ _ tr r hr div)
      · exact (mul_le_mul_of_nonneg_left ((min_le_right ..).trans (min_le_left ..)) f0).trans
          (layer₂ _ tr r hr div)
  · intro p _; exact min_le_left ..
  · intro p hp outside charged
    let label := if top p=0 ∧ 3∣p+1 then 3 else top p
    have lh := heads p hp outside
    have labelPos : label≠0 ∧ 2≤lo label := by
      by_cases t : top p=0
      · have d := charged.resolve_left (not_not_intro t)
        simpa [label,t,d] using h3
      · have hmem := mem_filter.mp (top_mem t)
        have pp := Nat.prime_of_mem_primeFactors hmem.1
        have o := ((child _ pp hmem.2 p hp (tdiv t)).1).resolve_left outside
        simpa [label,t] using And.intro t (hlo _ o)
    change lo label ≤ if label=0 then p else e₂ p at lh
    rw [if_neg labelPos.1] at lh
    exact ((min_le_right ..).trans (min_le_right ..)).trans (B_anti labelPos.2 lh)
  · intro p hp t nd
    have outside : top p∉Q := by rw [t]; intro h; exact (hQ 0 h).ne_zero rfl
    simpa [t,nd] using heads p hp outside

end OMA.HeteroTail

end

section

/- Lower bounds on child prices obtained by scanning the possible odd successors. -/

namespace OMA.SuccessorScan

open OMA.SupplierSkip OMA.HeteroTail

def candidate (p i : ℕ) := 2*i*p-1

private lemma candidate_mono {p i k : ℕ} (h : i ≤ k) : candidate p i ≤ candidate p k :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 h)) 1

/-- Minimize the current bound over all surviving candidates. Later candidates
are at least the current candidate, so the scan can stop as soon as it reaches the bound. -/
def scanFrom (reject : ℕ → Bool) (price : ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, best => best
  | fuel+1, i, best =>
    let q := candidate p i
    if best ≤ q then best else
      scanFrom reject price p fuel (i+1) (if reject q then best else min best (price q))

/-- Candidates with index above `J` are accounted for by the initial bound. -/
def childFloor (reject : ℕ → Bool) (price : ℕ → ℕ) (J p : ℕ) :=
  scanFrom reject price p J 1 (candidate p (J+1))

private theorem scan_le_best {reject : ℕ → Bool} {price : ℕ → ℕ} {p fuel i best : ℕ} :
    scanFrom reject price p fuel i best ≤ best := by
  induction fuel generalizing i best with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [scanFrom]
    split
    · exact le_rfl
    · refine ih.trans ?_
      split
      · exact le_rfl
      · exact min_le_left ..

private theorem scan_le_price {reject : ℕ → Bool} {price : ℕ → ℕ} {p k : ℕ}
    (allowed : reject (candidate p k) = false) (valid : candidate p k ≤ price (candidate p k))
    {fuel i best : ℕ} (lo : i ≤ k) (hi : k < i+fuel) :
    scanFrom reject price p fuel i best ≤ price (candidate p k) := by
  induction fuel generalizing i best with
  | zero => omega
  | succ fuel ih =>
    rw [scanFrom]
    split
    · next h => exact h.trans ((candidate_mono lo).trans valid)
    · by_cases h : i = k
      · subst i
        simp only [allowed, Bool.false_eq_true, ↓reduceIte]
        exact scan_le_best.trans (min_le_right ..)
      · exact ih (by omega) (by omega)

theorem childFloor_le {reject : ℕ → Bool} {price : ℕ → ℕ} {p r J : ℕ} {Q : Finset ℕ}
    (po : Odd p) (ro : Odd r) (dv : p ∣ r+1) (hr : r ∈ Q)
    (allowed : ∀ q ∈ Q, reject q = false) (valid : r ≤ price r) :
    childFloor reject price J p ≤ price r := by
  by_cases hex : ∃ i, 0 < i ∧ i ≤ J ∧ candidate p i = r
  · obtain ⟨i,hi,hiJ,rfl⟩ := hex
    exact scan_le_price (allowed _ hr) valid hi (by omega)
  · have h := successor_floor (j:=J+1) po ro dv (·=r) rfl (by
      intro i hi hij eqn
      exact hex ⟨i,hi,by omega,eqn⟩)
    have d : candidate p (J+1) ≤ r := by unfold candidate; omega
    exact scan_le_best.trans (d.trans valid)

private lemma scan_lower {reject : ℕ → Bool} {price : ℕ → ℕ} {p fuel i best : ℕ}
    (hp : 2 ≤ p) (rise : ∀ q, 2 ≤ q → q ≤ price q)
    (hi : 1 ≤ i) (hb : candidate p 1 ≤ best) :
    candidate p 1 ≤ scanFrom reject price p fuel i best := by
  induction fuel generalizing i best with
  | zero => exact hb
  | succ fuel ih =>
    rw [scanFrom]
    split
    · exact hb
    · apply ih (by omega)
      split
      · exact hb
      · apply le_min hb
        have hm := candidate_mono (p:=p) hi
        have hmin : 2 ≤ candidate p 1 := by simp only [candidate, mul_one]; omega
        exact hm.trans (rise _ (hmin.trans hm))

theorem childFloor_lower {reject : ℕ → Bool} {price : ℕ → ℕ} {p J : ℕ}
    (hp : 2 ≤ p) (rise : ∀ q, 2 ≤ q → q ≤ price q) :
    2*p-1 ≤ childFloor reject price J p := by
  simpa only [childFloor, candidate, mul_one] using (scan_lower (reject:=reject) (fuel:=J) hp rise
    (le_refl 1) (candidate_mono (p:=p) (by omega : 1 ≤ J+1)))

/-- Convert the edge bound into the largest integral floor justified by the rounding inequality. -/
def rounded (p f : ℕ) := 1 + 2*p*(f-1)/(2*p+f+1)

theorem rounded_ge {p f : ℕ} (hp : 2 ≤ p) (hf : 2*p-1 ≤ f) : p ≤ rounded p f := by
  have hp1 : 1 ≤ p := by omega
  have hf1 : 1 ≤ f := by omega
  have prod : (p-1)*(2*p+f+1) ≤ 2*p*(f-1) := by
    have h : (p+1)*(2*p) ≤ (p+1)*(f+1) := Nat.mul_le_mul_left _ (by omega)
    zify [hp1,hf1] at h ⊢
    nlinarith
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < 2*p+f+1)).mpr prod
  unfold rounded
  omega

def nextFloor (reject : ℕ → Bool) (price : ℕ → ℕ) (J p : ℕ) : ℕ :=
  rounded p (childFloor reject price J p)

theorem nextFloor_ge {reject : ℕ → Bool} {price : ℕ → ℕ} {p J : ℕ}
    (hp : 2 ≤ p) (rise : ∀ q, 2 ≤ q → q ≤ price q) :
    p ≤ nextFloor reject price J p := rounded_ge hp (childFloor_lower hp rise)

private theorem rounded_price {p f : ℕ} (hp : 2 ≤ p) (hfb : 2*p-1 ≤ f) :
    (1+1/(p:ℚ))*B f ≤ B (rounded p f) := by
  apply rounded_parent hp (by omega) (hp.trans (rounded_ge hp hfb))
  unfold rounded
  rw [Nat.add_sub_cancel_left, Nat.mul_comm (2*p+f+1)]
  exact Nat.div_mul_le_self _ _

theorem terminal_price {reject : ℕ → Bool} {price : ℕ → ℕ} {p J : ℕ}
    (hp : 2 ≤ p) (rise : ∀ q, 2 ≤ q → q ≤ price q) :
    1+1/(p:ℚ) ≤ B (nextFloor reject price J p) := by
  let f := childFloor reject price J p
  have hfb : 2*p-1 ≤ f := childFloor_lower hp rise
  have hf : (2:ℚ) ≤ f := by exact_mod_cast (show 2 ≤ f by omega)
  have hb : 1 ≤ B f := by
    unfold B
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (le_mul_of_one_le_right (by positivity) hb).trans (rounded_price hp hfb)

theorem edge_price {reject : ℕ → Bool} {price : ℕ → ℕ} {p r J : ℕ} {Q : Finset ℕ}
    (hp : 2 ≤ p) (hr2 : 2 ≤ r) (po : Odd p) (ro : Odd r) (dv : p ∣ r+1) (hr : r ∈ Q)
    (allowed : ∀ q ∈ Q, reject q = false) (rise : ∀ q, 2 ≤ q → q ≤ price q) :
    (1+1/(p:ℚ))*B (price r) ≤ B (nextFloor reject price J p) := by
  let f := childFloor reject price J p
  have hfb : 2*p-1 ≤ f := childFloor_lower hp rise
  have hf : 2 ≤ f := by omega
  have hb : B (price r) ≤ B f :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti hf (childFloor_le po ro dv hr allowed (rise r hr2))
  exact (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ))).trans (rounded_price hp hfb)

end OMA.SuccessorScan

end

section

/- Per-label bounds with one or two actual finite successor scans. -/

namespace OMA.ScannedHeads
open Finset HeteroTail SuccessorScan OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def first (two : Bool) (reject : ℕ → Bool) (J p : ℕ) :=
  if two then nextFloor reject id J p else p

def price (two : Bool) (reject : ℕ → Bool) (J p : ℕ) :=
  nextFloor reject (first two reject J) J p

private theorem next_upper (reject : ℕ → Bool) (f : ℕ → ℕ) (J p : ℕ) :
    nextFloor reject f J p ≤ 2*p+1 := by
  let b := childFloor reject f J p
  change 1+2*p*(b-1)/(2*p+b+1) ≤ 2*p+1
  have m : 2*p*(b-1) ≤ (2*p+b+1)*(2*p) := by
    rw [Nat.mul_comm (2*p+b+1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have d := Nat.div_le_of_le_mul m
  omega

theorem first_ge (two : Bool) (reject : ℕ → Bool) (J : ℕ) {p : ℕ} (hp : 2≤p) :
    p≤first two reject J p := by
  cases two
  · exact le_rfl
  · exact nextFloor_ge hp (fun _ _ => le_rfl)

theorem price_range (two : Bool) (reject : ℕ → Bool) (J : ℕ) {p : ℕ} (hp : 2≤p) :
    p≤price two reject J p ∧ price two reject J p≤2*p+1 :=
  ⟨nextFloor_ge hp (fun _ h => first_ge two reject J h), next_upper ..⟩

/-- This lift supplies the global range conditions of SuccessorTable; the
small value guard is only needed for the table's universally quantified API. -/
def tableLift (two : Bool) (reject : ℕ → Bool) (J tag p : ℕ) :=
  if tag=0 ∨ p<2 then p else price two reject J p

theorem tableLift_range (two : Bool) (reject : ℕ → Bool) (J tag p : ℕ) :
    p≤tableLift two reject J tag p ∧ tableLift two reject J tag p≤2*p+1 := by
  unfold tableLift
  split
  · omega
  · next h => exact price_range two reject J (by omega)

theorem tableLift_eq {two : Bool} {reject : ℕ → Bool} {J tag p : ℕ} (hp : 2≤p) :
    tableLift two reject J tag p = if tag=0 then p else price two reject J p := by
  simp [tableLift,show ¬p<2 by omega]

/-- Set `two` to false to use one successor scan, or true for two nested scans.
Every numerical premise beyond the original ledger is discharged by the actual
per-label table lookup and the sound rejection predicate. -/
theorem bound (two : Bool) (reject : ℕ → Bool) (J : ℕ) (Q O : Finset ℕ)
    (N k : ℕ) (lo : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (U : ℚ) (pureBound : ∀ M : Finset ℕ, (∀ p∈M, lo 0≤p) →
      (∀ p∈M, p.Prime ∧ ∃ e : ℕ, p+1=2^e) → (∏ p∈M, B p)≤U)
    (hQ : ∀ p∈Q, p.Prime) (hge : ∀ p∈Q, N≤p)
    (allowed : ∀ p∈Q, reject p=false)
    (budget : (∑ p∈Q, (p+1).factorization 3)≤k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 →
      (c∈Q ∨ c∈O) ∧ ∀r∈Q, c∣r+1 → r=p)
    (heads : ∀ p∈Q, top p∉Q →
      let label := if top p=0 ∧ 3∣p+1 then 3 else top p
      lo label ≤ if label=0 then p else price two reject J p) :
    (∏ p∈Q, (1+1/(p:ℚ))) ≤ (∏ r∈O, B (lo r))*B (lo 3)^k*U := by
  have po (p : ℕ) (hp : p∈Q) : Odd p := (hQ p hp).odd_of_ne_two (by have := hge p hp; omega)
  apply bound_two_layer Q O N k lo (first two reject J) (price two reject J)
    hN hlo h3 h0 U pureBound hQ hge budget child _ _ _ heads
  · intro p hp
    have p2 := (hQ p hp).two_le
    have lo1 := first_ge two reject J p2
    have rg := price_range two reject J p2
    refine ⟨⟨p2.trans lo1,?_⟩,p2.trans rg.1,rg.2⟩
    cases two
    · change p≤2*p+1; omega
    · exact next_upper .. 
  · intro p hp r hr dv
    cases two
    · apply B_step (hQ p hp).two_le
      exact two_mul_le (hQ p hp) (by have := hge p hp; omega)
        (hQ r hr) (by have := hge r hr; omega) dv
    · exact edge_price (hQ p hp).two_le (hQ r hr).two_le (po p hp) (po r hr)
        dv hr allowed (fun _ _ => le_rfl)
  · intro p hp r hr dv
    exact edge_price (hQ p hp).two_le (hQ r hr).two_le (po p hp) (po r hr)
      dv hr allowed (fun _ h => first_ge two reject J h)

end OMA.ScannedHeads

end

section

/- The small-prime wheel used by the finite successor scan. -/

namespace OMA.SupplierWheel

def reject (p : ℕ) : Bool :=
  p==23 || p==137 || p==547 || (43<p && Nat.gcd p 6541380665835015 != 1)

private theorem wheel_dvd : 6541380665835015 ∣ primorial 43 := by
  exact ⟨2,by decide +kernel⟩

theorem allowed {p : ℕ} (prime : p.Prime) (exc : p∉({23,137,547} : Finset ℕ)) :
    reject p=false := by
  have e23 : p≠23 := by intro h; exact exc (by simp [h])
  have e137 : p≠137 := by intro h; exact exc (by simp [h])
  have e547 : p≠547 := by intro h; exact exc (by simp [h])
  by_cases big : 43<p
  · have cop := prime.coprime_iff_not_dvd.mpr (fun d : p∣6541380665835015 =>
      (not_le_of_gt big) (prime.dvd_primorial_iff.mp (d.trans wheel_dvd)))
    simp [reject,e23,e137,e547,big,cop.gcd_eq_one]
  · simp [reject,e23,e137,e547,big]

end OMA.SupplierWheel

end

section

/- Finite Mersenne and odd-successor bounds for the three-unit residual. -/

namespace Search243.OldPriced

open OMA

def lift (depth : ℕ) (tag p : ℕ) : ℕ :=
  if depth = 0 then p else
    ScannedHeads.tableLift (decide (1 < depth)) SupplierWheel.reject 16 tag p

def floorAt (depth : ℕ) (s : Cache) (n : ℕ) : ℕ → ℕ :=
  let rows := SuccessorTable.table CombinedPrimeScreen.reject (lift depth) n (16*n) 7 s.avail s.budget
  fun tag => RootFloor.lookup (16*n) tag rows

def fractionCut (s : Cache) (floors : List ℕ) (ternary pure : ℕ) : Bool :=
  let d := mersenneCheapDen (oddExponentFloor pure)
  decide (s.num*(2^64+1)*MarkedPureFraction.tailNumer floors ternary (d+256) s.budget <
    s.den*2^64*MarkedPureFraction.tailDenom floors ternary d s.budget)

def cut (depth : ℕ) (s : Cache) (n : ℕ) : Bool :=
  let lo := floorAt depth s n
  fractionCut s (s.avail.map lo) (lo 3) (lo 0)

end Search243.OldPriced

end

section

/- Candidate screening and successor floors for a prime support with reserved labels. -/

namespace Search243.MarkedShape
open Finset OMA.HeteroTail

theorem scan {Q D : Finset ℕ} {X F : List ℕ} {N k : ℕ}
    (pr : ∀ p ∈ Q, p.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ p ∈ Q, ¬r ∣ p+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ Q \ X.toFinset, (q+1).factorization 3) ≤ k)
    {p : ℕ} (hp : p ∈ Q) (lo : N ≤ p) (hi : p < 2*N-1) : p ∈ raw N k F := by
  have ps : p ∈ Q \ X.toFinset := mem_sdiff.mpr
    ⟨hp,fun hx => lo.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hx)).2⟩
  apply shape (pr p hp) lo n4 hi
  · exact (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) ps).trans ternary
  · intro r rp r5 dv
    obtain ⟨hr,one⟩ := ledger_shape_factors pr pref.2 ledger hp lo hi n4 r rp r5 dv
    exact ⟨free r hr (fun rd => reserved r rd p hp dv),one⟩

private theorem successor_form {p : ℕ}
    (simple : ∀ r ∈ ordinary p, (p+1).factorization r = 1) :
    p+1 = 2^(p+1).factorization 2 *
      (3^(p+1).factorization 3 * (∏ r ∈ ordinary p, r)) := by
  let n := p+1
  let S := ordinary p
  have cover : n.primeFactors ⊆ insert 2 (insert 3 S) := by
    intro c hc
    by_cases two : c = 2
    · simp [two]
    by_cases three : c = 3
    · simp [three]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have five : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,five⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [S,ordinary]), Finset.prod_insert (by simp [S,ordinary])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [show n.factorization r = 1 from simple r hr]

theorem floor {Q D : Finset ℕ} {X F : List ℕ} {N k cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ r ∈ Q, r.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ q ∈ Q, ¬r ∣ q+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ (Q \ X.toFinset) \ D, (q+1).factorization 3) ≤ k)
    (hp : p ∈ (Q \ X.toFinset) \ D) (ok : reject p = false)
    (head : top p ∉ (Q \ X.toFinset) \ D) :
    RootFloor.lookup cap (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p)
      (RootFloor.table reject N cap fuel F k) ≤ p := by
  classical
  have ps := (mem_sdiff.mp hp).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp ps
  have ge : N ≤ p := by
    by_contra! lt
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  have front {r : ℕ} (hr : r ∈ ordinary p) :
      (r ∈ Q \ X.toFinset ∨ r ∈ (avail X).toFinset) ∧ r ∉ D ∧ (p+1).factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have rp := Nat.prime_of_mem_primeFactors rf
    have div := Nat.dvd_of_mem_primeFactors rf
    have one : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r rp r5).trans (by split <;> omega)
    have low := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) div
    have high := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
      (fun _ _ => Nat.zero_le _) pq).trans one
    exact ⟨(ledger_frontier_child sub ledger rp r5 ps div).1,fun rd => reserved r rd p pq div,le_antisymm high low⟩
  have ordinary_free {r : ℕ} (hr : r ∈ ordinary p) : r ∈ F := by
    have nz : top p ≠ 0 := by
      have lower := le_top hr
      have five := (Finset.mem_filter.mp hr).2
      omega
    obtain ⟨whereTop,unmarked,_⟩ := front (top_mem nz)
    have a : top p ∈ (avail X).toFinset := whereTop.resolve_left (fun h => head (mem_sdiff.mpr ⟨h,unmarked⟩))
    have lt := (le_top hr).trans_lt ((pref.2 _).mp (List.mem_filter.mp (List.mem_toFinset.mp a)).1).2
    obtain ⟨w,rm,_⟩ := front hr
    apply free r _ rm
    apply List.mem_toFinset.mp
    apply w.resolve_left
    intro rs
    obtain ⟨rq,rx⟩ := mem_sdiff.mp rs
    exact rx (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨rq,lt⟩))
  have even : 2 ∣ p+1 := by
    obtain ⟨i,hi⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨i+1,by omega⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have hj := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
    (fun _ _ => Nat.zero_le _) hp).trans ternary
  have pos (r) (hr : r ∈ ordinary p) : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have bound := RootFloor.root_floor (cap:=cap) (fuel:=fuel) (ordinary p) ge ok
    (fun _ hr => ordinary_free hr) pos ha hj (successor_form fun _ hr => (front hr).2.2)
  rw [RootFloor.label_eq pos] at bound
  by_cases ne : (ordinary p).Nonempty
  · have ht : top p = (ordinary p).max' ne := by simp [top,ne]
    have nz := (pos _ ((ordinary p).max'_mem ne)).ne'
    simpa [ne,ht,nz] using bound
  · have ht : top p = 0 := by simp [top,ne]
    by_cases dv : 3 ∣ p+1
    · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,hv.ne'] using bound
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using bound

end Search243.MarkedShape

end

section

/- Specialize the successor-sensitive lower table to every ordinary marked-family head. -/

namespace Search243.SuccessorTable
open Finset OMA.HeteroTail

private theorem successor_form {p : ℕ}
    (simple : ∀ r ∈ ordinary p, (p+1).factorization r = 1) :
    p+1 = 2^(p+1).factorization 2 *
      (3^(p+1).factorization 3 * (∏ r ∈ ordinary p, r)) := by
  let n := p+1
  let S := ordinary p
  have cover : n.primeFactors ⊆ insert 2 (insert 3 S) := by
    intro c hc
    by_cases two : c = 2
    · simp [two]
    by_cases three : c = 3
    · simp [three]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have five : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,five⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [S,ordinary]), Finset.prod_insert (by simp [S,ordinary])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [show n.factorization r = 1 from simple r hr]

theorem marked_floor {Q D : Finset ℕ} {X F : List ℕ} {N k cap fuel p : ℕ} {reject : ℕ → Bool}
    {lift : ℕ → ℕ → ℕ} (lo : ∀ t r, r ≤ lift t r) (hi : ∀t r, lift t r ≤ 2*r+1)
    (pr : ∀ r ∈ Q, r.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ q ∈ Q, ¬r ∣ q+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ (Q \ X.toFinset) \ D, (q+1).factorization 3) ≤ k)
    (hp : p ∈ (Q \ X.toFinset) \ D) (ok : reject p = false)
    (head : top p ∉ (Q \ X.toFinset) \ D) :
    RootFloor.lookup cap (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p)
      (SuccessorTable.table reject lift N cap fuel F k) ≤ lift (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) p := by
  classical
  have ps := (mem_sdiff.mp hp).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp ps
  have ge : N ≤ p := by
    by_contra! lt
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  have front {r : ℕ} (hr : r ∈ ordinary p) :
      (r ∈ Q \ X.toFinset ∨ r ∈ (avail X).toFinset) ∧ r ∉ D ∧ (p+1).factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have rp := Nat.prime_of_mem_primeFactors rf
    have div := Nat.dvd_of_mem_primeFactors rf
    have one : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r rp r5).trans (by split <;> omega)
    have low := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) div
    have high := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
      (fun _ _ => Nat.zero_le _) pq).trans one
    exact ⟨(ledger_frontier_child sub ledger rp r5 ps div).1,fun rd => reserved r rd p pq div,le_antisymm high low⟩
  have ordinary_free {r : ℕ} (hr : r ∈ ordinary p) : r ∈ F := by
    have nz : top p ≠ 0 := by
      have lower := le_top hr
      have five := (Finset.mem_filter.mp hr).2
      omega
    obtain ⟨whereTop,unmarked,_⟩ := front (top_mem nz)
    have a : top p ∈ (avail X).toFinset := whereTop.resolve_left (fun h => head (mem_sdiff.mpr ⟨h,unmarked⟩))
    have lt := (le_top hr).trans_lt ((pref.2 _).mp (List.mem_filter.mp (List.mem_toFinset.mp a)).1).2
    obtain ⟨w,rm,_⟩ := front hr
    apply free r _ rm
    apply List.mem_toFinset.mp
    apply w.resolve_left
    intro rs
    obtain ⟨rq,rx⟩ := mem_sdiff.mp rs
    exact rx (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨rq,lt⟩))
  have even : 2 ∣ p+1 := by
    obtain ⟨i,hi⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨i+1,by omega⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have hj := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
    (fun _ _ => Nat.zero_le _) hp).trans ternary
  have pos (r) (hr : r ∈ ordinary p) : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have bound := SuccessorTable.root_floor (cap:=cap) (fuel:=fuel) lo hi (ordinary p) ge ok
    (fun _ hr => ordinary_free hr) pos ha hj (successor_form fun _ hr => (front hr).2.2)
  rw [RootFloor.label_eq pos] at bound
  by_cases ne : (ordinary p).Nonempty
  · have ht : top p = (ordinary p).max' ne := by simp [top,ne]
    have nz := (pos _ ((ordinary p).max'_mem ne)).ne'
    simpa [ne,ht,nz] using bound
  · have ht : top p = 0 := by simp [top,ne]
    by_cases dv : 3 ∣ p+1
    · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,hv.ne'] using bound
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using bound

end Search243.SuccessorTable

end

section

/- Inject a proved Mersenne product bound into the heterogeneous unseen-prime bound. -/

open Finset

namespace OMA.HeteroTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem one_le_B_pure {n : ℕ} (hn : 2 ≤ n) : 1 ≤ B n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  dsimp [B]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The largest ordinary divisor defines one chosen edge per prime. Every external edge
has its own certified lower bound on its incident prime. A separate common lower bound
is permitted for the pure ternary and pure Mersenne heads. -/
theorem bound_with_pure (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (_h0 : 4 ≤ lo 0)
    (U : ℚ)
    (pureBound : ∀ M : Finset ℕ, (∀ p ∈ M, lo 0 ≤ p) →
      (∀ p ∈ M, p.Prime ∧ ∃ e : ℕ, p+1 = 2^e) → (∏ p ∈ M, B p) ≤ U)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (heads : ∀ p ∈ Q, top p ∉ Q → lo (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) ≤ p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k *
      U := by
  classical
  have props {p : ℕ} (ht : top p ≠ 0) : (top p).Prime ∧ 5 ≤ top p ∧ top p ∣ p+1 := by
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (top_mem ht)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hle,Nat.dvd_of_mem_primeFactors hm⟩
  have edge {q : ℕ} (hq : q ∈ Q) (ht : top q ≠ 0) :=
    child _ (props ht).1 (props ht).2.1 q hq (props ht).2.2
  have nz {p : ℕ} (h : top p ∈ Q) : top p ≠ 0 := (hQ _ h).ne_zero
  have twice {p : ℕ} (hp : p ∈ Q) (ht : top p ∈ Q) : 2*top p ≤ p+1 := by
    have hg := hge p hp
    have hg' := hge _ ht
    exact two_mul_le (hQ _ ht) (by omega) (hQ _ hp) (by omega) (props (nz ht)).2.2
  let L := Q.filter (fun q => top q ∉ Q)
  have LQ : L ⊆ Q := Finset.filter_subset _ _
  have path : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, B p :=
    path_bound top B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun p hp ht => by have := twice hp ht; have := (hQ _ ht).two_le; omega)
      (fun p hp q hq ht he => ((edge hp (nz ht)).2 q hq (he ▸ (props (nz (he ▸ ht))).2.2)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq ht => B_step (hQ _ ht).two_le (twice hq ht))
  let A := L.filter (fun p => top p ≠ 0)
  let C := L.filter (fun p => ¬top p ≠ 0)
  let D := C.filter (fun p => 3 ∣ p+1)
  let M := C.filter (fun p => ¬3 ∣ p+1)
  have AL : A ⊆ L := Finset.filter_subset _ _
  have CL : C ⊆ L := Finset.filter_subset _ _
  have DC : D ⊆ C := Finset.filter_subset _ _
  have MC : M ⊆ C := Finset.filter_subset _ _
  have outside {q} (hq : q ∈ A) : top q ∈ O :=
    ((edge (LQ (AL hq)) (mem_filter.mp hq).2).1).resolve_left (mem_filter.mp (AL hq)).2
  have headL {q} (hq : q ∈ L) := heads q (LQ hq) (mem_filter.mp hq).2
  have aBound : (∏ q ∈ A, B q) ≤ ∏ r ∈ O, B (lo r) := by
    calc
      _ ≤ ∏ q ∈ A, B (lo (top q)) := Finset.prod_le_prod
        (fun q hq => B_nonneg (hQ q (LQ (AL hq))).pos) (fun q hq => by
          apply B_anti (hlo _ (outside hq))
          simpa [(mem_filter.mp hq).2] using headL (AL hq))
      _ = ∏ r ∈ A.image top, B (lo r) := by
        symm
        apply Finset.prod_image
        intro x hx y hy he
        exact ((edge (LQ (AL hx)) (mem_filter.mp hx).2).2 y (LQ (AL hy))
          (he ▸ (props (mem_filter.mp hy).2).2.2)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (by
        intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact outside hq)
        (by intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (by norm_num : (0:ℚ) ≤ 1).trans (one_le_B_pure (hlo _ (outside hq))))
        (fun r hr _ => one_le_B_pure (hlo r hr))
  have dCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg
      (DC.trans (CL.trans LQ)) (by simp)
    _ ≤ k := budget
  have dBound : (∏ q ∈ D, B q) ≤ B (lo 3)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_B_pure h3) dCard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos)
    intro q hq
    apply B_anti h3
    simpa [not_not.mp (mem_filter.mp (DC hq)).2, (mem_filter.mp hq).2]
      using headL (CL (DC hq))
  have mBound : (∏ q ∈ M, B q) ≤ U := by
    have pure {p : ℕ} (hp : p ∈ M) : p+1 = 2^(p+1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      intro t ht hd
      by_contra hn
      have ht3 : t ≠ 3 := fun he => (mem_filter.mp hp).2 (he ▸ hd)
      have ht5 : 5 ≤ t := by have := ht.two_le; have := ht.eq_two_or_odd; omega
      have mem : t ∈ ordinary p := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,Nat.succ_ne_zero p⟩,ht5⟩
      have := le_top mem
      rw [not_not.mp (mem_filter.mp (MC hp)).2] at this
      omega
    apply pureBound
    · intro q hq
      simpa [not_not.mp (mem_filter.mp (MC hq)).2,(mem_filter.mp hq).2] using headL (CL (MC hq))
    · intro p hp
      exact ⟨hQ p (LQ (CL (MC hp))), _, pure hp⟩
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => top q ≠ 0) B]
  change (∏ p ∈ A, B p) * (∏ p ∈ C, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  have ad0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos
  have am0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (MC hq)))).pos
  have a0 : 0 ≤ ∏ r ∈ O, B (lo r) := Finset.prod_nonneg fun r hr => by linarith [one_le_B_pure (hlo r hr)]
  have pos := pow_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1) (one_le_B_pure h3)) k
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul aBound dBound ad0 a0) mBound am0 (mul_nonneg a0 pos)

end OMA.HeteroTail

end

section

/- An integer-table Mersenne factor for the heterogeneous unseen-prime product. -/

open Finset

namespace OMA.HeteroTail

theorem boundCheap (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (h0 : 4 ≤ lo 0)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (heads : ∀ p ∈ Q, top p ∉ Q → lo (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) ≤ p) :
    let d : ℚ := mersenneCheapDen (oddExponentFloor (lo 0))
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k * ((d+256)/d) :=
  bound_with_pure Q O N k lo hN hlo h3 h0 _
    (fun M floor pure =>
      (mersenne_factor127_bound M (lo 0) h0 floor pure).trans (mersenneFactor127_le_cheap (lo 0)))
    hQ hge budget child heads

end OMA.HeteroTail

end

section

/- Soundness of the three-unit priced cut under the original unmarked ledger. -/

namespace Search243.OldPriced

open Finset OMA OMA.HeteroTail

theorem lift_range (depth tag p : ℕ) : p ≤ lift depth tag p ∧ lift depth tag p ≤ 2*p+1 := by
  by_cases h : depth=0
  · simp only [lift,if_pos h]
    omega
  · simpa only [lift,if_neg h] using
      ScannedHeads.tableLift_range (decide (1 < depth)) SupplierWheel.reject 16 tag p

theorem wheel_of_rules {Q : Finset ℕ} (R : Rules Q) (p : ℕ) (hp : p ∈ Q) :
    SupplierWheel.reject p = false := by
  apply SupplierWheel.allowed (R.prime p hp)
  obtain ⟨h23,h137,h547⟩ := R.clean p hp
  simp [h23,h137,h547]

theorem cut_false {Q : Finset ℕ} {X : List ℕ} {n : ℕ} (depth : ℕ)
    (pr : ∀ p ∈ Q, p.Prime)
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*(((2^64 : ℕ) : ℚ)/(((2^64 : ℕ) : ℚ)+1)) ≤
      ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (root_ok : ∀ p ∈ Q, CombinedPrimeScreen.reject p = false)
    (edge_ok : ∀ p ∈ Q, SupplierWheel.reject p = false)
    (hn : 4 ≤ n) (px : Prefix Q X n) : cut depth (cacheFrom X) n = false := by
  classical
  let V := Q \ X.toFinset
  let F := avail X
  let k := budget X
  let lo := floorAt depth (cacheFrom X) n
  let d := mersenneCheapDen (oddExponentFloor (lo 0))
  let tag := fun p : ℕ => if top p=0 ∧ 3∣p+1 then 3 else top p
  have sub : X.toFinset ⊆ Q := fun p hp => ((px.2 p).mp (List.mem_toFinset.mp hp)).1
  have node {p : ℕ} (hp : p ∈ V) : p ∈ Q := (mem_sdiff.mp hp).1
  have ge (p : ℕ) (hp : p ∈ V) : n ≤ p := by
    by_contra! lt
    exact (mem_sdiff.mp hp).2 (List.mem_toFinset.mpr ((px.2 p).mpr ⟨node hp,lt⟩))
  have budgetV : (∑ p ∈ V, (p+1).factorization 3) ≤ k := prefix_budget_le px.1 sub ternary
  have child (c : ℕ) (pc : c.Prime) (hc : 5≤c) (p : ℕ) (hp : p∈V) (dvd : c∣p+1) :
      (c ∈ V ∨ c ∈ F.toFinset) ∧ ∀ r∈V, c∣r+1 → r=p :=
    ledger_frontier_child sub ledger pc hc hp dvd
  have floor4 (t : ℕ) : 4 ≤ lo t := hn.trans <|
    SuccessorTable.floor_lo F (by omega : n ≤ 16*n) (fun a b => (lift_range depth a b).1)
  have head (p : ℕ) (hp : p∈V) (ht : top p ∉ V) : lo (tag p) ≤ lift depth (tag p) p := by
    apply SuccessorTable.marked_floor (D:=∅) (F:=F) (lift:=lift depth) (cap:=16*n) (fuel:=7)
      (fun a b => (lift_range depth a b).1) (fun a b => (lift_range depth a b).2) pr hn px ledger
      (by simp) (fun _ h _ => h) (by simpa [V,k,cacheFrom] using budgetV)
      (by simpa [V] using hp) (root_ok p (node hp))
    simpa [V] using ht
  have tail : (∏ p ∈ V, (1+1/(p:ℚ))) ≤
      (∏ r ∈ F.toFinset, B (lo r))*B (lo 3)^k*(((d:ℚ)+256)/d) := by
    by_cases zero : depth=0
    · apply boundCheap V F.toFinset n k lo hn (fun r _ => (by omega : 2≤4).trans (floor4 r))
        ((by omega : 2≤4).trans (floor4 3)) (floor4 0) (fun p hp => pr p (node hp)) ge budgetV child
      intro p hp ht
      simpa only [tag,lift,if_pos zero] using head p hp ht
    · apply ScannedHeads.bound (decide (1<depth)) SupplierWheel.reject 16 V F.toFinset n k lo hn
        (fun r _ => (by omega : 2≤4).trans (floor4 r))
        ((by omega : 2≤4).trans (floor4 3)) (floor4 0) (((d:ℚ)+256)/d)
        (fun M floors shape => (mersenne_factor127_bound M (lo 0) (floor4 0) floors shape).trans
          (mersenneFactor127_le_cheap (lo 0))) (fun p hp => pr p (node hp)) ge
        (fun p hp => edge_ok p (node hp)) budgetV child
      intro p hp ht
      simpa only [tag,lift,if_neg zero,ScannedHeads.tableLift_eq (pr p (node hp)).two_le] using head p hp ht
  have test := MarkedPureFraction.deficit_false (H:=2^64) (u:=d+256) (v:=d) (k:=k) (m:=0)
    pr px F (avail_nodup px.1) lo floor4 hn (mersenneCheapDen_pos _) lower
    (by simpa only [pow_zero,one_mul,Nat.cast_add,Nat.cast_ofNat] using tail)
  apply decide_eq_false
  change ¬ 128*num X*(2^64+1)*MarkedPureFraction.tailNumer (F.map lo) (lo 3) (d+256) k <
    243*X.prod*2^64*MarkedPureFraction.tailDenom (F.map lo) (lo 3) d k
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  simpa only [pow_zero,mul_one] using test

end Search243.OldPriced

end

section

/- Group the rows whose greatest ordinary label is the newly inserted prime. -/

namespace Search243.SuccessorTable

open RootFloor (tagged label lookup lookup_le_cap)

def groupRows (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (N cap fuel r : ℕ) (rs : List ℕ)
    (k : ℕ) : List (ℕ × ℕ) :=
  ((tagged cap rs).filter (fun zu => r*zu.1 ≤ cap)).flatMap fun zu =>
    (List.range (k+1)).map fun j => (r, base reject (lift r) N cap fuel (3^j*(r*zu.1)))

theorem table_cons_group (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (N cap fuel r : ℕ)
    (rs : List ℕ) (k : ℕ) (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    table reject lift N cap fuel (r::rs) k =
      table reject lift N cap fuel rs k ++ groupRows reject lift N cap fuel r rs k := by
  simp only [table, tagged, List.flatMap_append, groupRows, List.filter_map, List.flatMap_map,
    Function.comp_def]
  apply congrArg (List.append (table reject lift N cap fuel rs k))
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  have b := RootFloor.tagged_lt_largest (by omega : 0 < r) rs hs u (List.mem_filter.mp hu).1
  simp only [max_eq_left b.le, label, show r ≠ 0 by omega, false_and, if_false]

theorem groupRows_tag (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (N cap fuel r : ℕ)
    (rs : List ℕ) (k : ℕ) : ∀ u ∈ groupRows reject lift N cap fuel r rs k, u.1 = r := by
  intro u hu
  obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
  rfl

theorem table_lt_largest (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (N cap fuel r : ℕ)
    (rs : List ℕ) (k : ℕ) (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    ∀ u ∈ table reject lift N cap fuel rs k, u.1 < r := by
  intro u hu
  obtain ⟨z, hz, hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  have b := RootFloor.tagged_lt_largest (by omega : 0 < r) rs hs z hz
  change label z.2 j < r
  unfold label
  split <;> assumption

theorem lookup_cons_other (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (N cap fuel r : ℕ)
    (rs : List ℕ) (k : ℕ) (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) (t : ℕ) (hne : t ≠ r) :
    lookup cap t (table reject lift N cap fuel (r::rs) k) =
      lookup cap t (table reject lift N cap fuel rs k) := by
  rw [table_cons_group reject lift N cap fuel r rs k hr hs, RootFloor.group_lookup_append,
    RootFloor.group_lookup_missing cap t (groupRows reject lift N cap fuel r rs k)
      (fun u hu => (groupRows_tag reject lift N cap fuel r rs k u hu) ▸ Ne.symm hne)]
  exact min_eq_left (lookup_le_cap ..)

theorem lookup_cons_self (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (N cap fuel r : ℕ)
    (rs : List ℕ) (k : ℕ) (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    lookup cap r (table reject lift N cap fuel (r::rs) k) =
      lookup cap r (groupRows reject lift N cap fuel r rs k) := by
  rw [table_cons_group reject lift N cap fuel r rs k hr hs, RootFloor.group_lookup_append,
    RootFloor.group_lookup_missing cap r (table reject lift N cap fuel rs k)
      (fun u hu => (table_lt_largest reject lift N cap fuel r rs k hr hs u hu).ne)]
  exact min_eq_right (lookup_le_cap ..)

end Search243.SuccessorTable

end

section

/- Stream successive powers of three, using the current minimum as the scan cap. -/

namespace Search243.SuccessorTable

theorem scan_input_floor {reject : ℕ → Bool} {lift : ℕ → ℕ} {n cap floor : ℕ}
    (lo : ∀ p, p ≤ lift p) (hc : floor ≤ cap) (fuel s : ℕ) (hs : floor ≤ s-1) :
    floor ≤ scan reject lift n cap fuel s := by
  induction fuel generalizing s with
  | zero => exact le_min hc (hs.trans (le_max_right ..))
  | succ f ih =>
    rw [scan]
    split
    · exact hc
    split
    · exact le_min hc (hs.trans (lo _))
    · exact ih (2*s) (by omega)

theorem scan_at_most_cap (reject : ℕ → Bool) (lift : ℕ → ℕ) (n cap fuel s : ℕ) :
    scan reject lift n cap fuel s ≤ cap := by
  induction fuel generalizing s with
  | zero => exact min_le_left ..
  | succ f ih =>
    rw [scan]
    split
    · exact le_rfl
    split
    · exact min_le_left ..
    · exact ih _

theorem scan_shrink_cap {reject : ℕ → Bool} {lift : ℕ → ℕ} {n cap stop : ℕ}
    (lo : ∀ p, p ≤ lift p) (hs : stop ≤ cap) (fuel s : ℕ) :
    scan reject lift n stop fuel s = min stop (scan reject lift n cap fuel s) := by
  induction fuel generalizing s with
  | zero => simp [scan, ← min_assoc, min_eq_left hs]
  | succ f ih =>
    by_cases ht : stop ≤ s-1
    · rw [scan, if_pos ht]
      exact (min_eq_left (scan_input_floor lo hs (f+1) s ht)).symm
    · have hc : ¬ cap ≤ s-1 := by omega
      simp only [scan, if_neg ht, if_neg hc]
      split
      · rw [←min_assoc, min_eq_left hs]
      · exact ih _

theorem base_shrink_cap {reject : ℕ → Bool} {lift : ℕ → ℕ} {n cap stop : ℕ}
    (lo : ∀ p, p ≤ lift p) (hs : stop ≤ cap) (fuel z : ℕ) :
    base reject lift n stop fuel z = min stop (base reject lift n cap fuel z) :=
  scan_shrink_cap lo hs fuel _

theorem base_eq_cap_of_input {reject : ℕ → Bool} {lift : ℕ → ℕ} {n cap : ℕ}
    (lo : ∀ p, p ≤ lift p) (fuel z : ℕ) (h : cap ≤ 2*z-1) :
    base reject lift n cap fuel z = cap := by
  apply le_antisymm (scan_at_most_cap ..)
  apply scan_input_floor lo le_rfl
  have bigger := Nat.le_mul_of_pos_left (2*z) (Nat.two_pow_pos (((n+1)/(2*z)).log2))
  omega

def floorStream (reject : ℕ → Bool) (lift : ℕ → ℕ) (n fuel : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | count+1, z, stop => if stop ≤ 2*z-1 then stop else
      floorStream reject lift n fuel count (3*z) (base reject lift n stop fuel z)

theorem floorStream_stop_of_input (reject : ℕ → Bool) (lift : ℕ → ℕ) (n fuel count z stop : ℕ)
    (hs : stop ≤ 2*z-1) : floorStream reject lift n fuel count z stop = stop := by
  cases count <;> simp [floorStream, hs]

theorem floorStream_le (reject : ℕ → Bool) (lift : ℕ → ℕ) (n fuel count z stop : ℕ) :
    floorStream reject lift n fuel count z stop ≤ stop := by
  induction count generalizing z stop with
  | zero => exact le_rfl
  | succ c ih =>
    rw [floorStream]
    split
    · exact le_rfl
    · exact (ih _ _).trans (scan_at_most_cap ..)

theorem floorStream_eq (reject : ℕ → Bool) (lift : ℕ → ℕ) (n fuel count z stop cap : ℕ)
    (lo : ∀ p, p ≤ lift p) (hs : stop ≤ cap) :
    floorStream reject lift n fuel count z stop =
      (List.range count).foldl (fun acc j => min acc (base reject lift n cap fuel (3^j*z))) stop := by
  induction count generalizing z stop with
  | zero => rfl
  | succ c ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [pow_zero, one_mul, pow_succ, Nat.mul_assoc]
    rw [← base_shrink_cap lo hs]
    have hnext : base reject lift n stop fuel z ≤ cap := (scan_at_most_cap ..).trans hs
    rw [← ih (3*z) (base reject lift n stop fuel z) hnext]
    rw [floorStream]
    split
    · rename_i he
      rw [base_eq_cap_of_input lo fuel z he]
      exact (floorStream_stop_of_input reject lift n fuel c (3*z) stop (by omega)).symm
    · rfl

end Search243.SuccessorTable

end

section

/- Stream the effective successor prices of subsets with the same largest free label. -/

namespace Search243.SuccessorTable
open RootFloor

theorem group_scan_fold (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k r : ℕ) (rs : List ℕ)
    (rise : ∀ t p, p ≤ lift t p) :
    lookup cap r (groupRows reject lift n cap fuel r rs k) =
      (products cap rs).foldl (fun s z => if r*z ≤ cap then
          floorStream reject (lift r) n fuel (k+1) (r*z) s else s) cap := by
  rw [floor_lookup_fold, groupRows, List.foldl_flatMap, List.foldl_filter, ← tagged_products, List.foldl_map]
  generalize tagged cap rs = D
  suffices hs : ∀ s ≤ cap,
    D.foldl (fun w z => if r*z.1 ≤ cap then (List.range (k+1)).foldl
      (fun a j => min a (base reject (lift r) n cap fuel (3^j*(r*z.1)))) w else w) s =
    D.foldl (fun w z => if r*z.1 ≤ cap then floorStream reject (lift r) n fuel (k+1) (r*z.1) w else w) s by
    simpa only [List.foldl_map, decide_eq_true_eq, if_true, min_comm] using hs cap le_rfl
  induction D with
  | nil => intros; rfl
  | cons z zs ih =>
    intro s hs
    simp only [List.foldl_cons]
    by_cases hz : r*z.1 ≤ cap
    · simp only [if_pos hz, ← floorStream_eq reject (lift r) n fuel (k+1) (r*z.1) s cap (rise r) hs]
      exact ih _ ((floorStream_le ..).trans hs)
    · simpa only [if_neg hz] using ih s hs

def ordinaryFloor (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if r ≤ cap then subsetScan (fun u s => floorStream reject (lift r) n fuel (k+1) u s) cap rs r cap
  else cap

theorem ordinaryFloor_eq (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k r : ℕ) (rs : List ℕ)
    (rise : ∀ t p, p ≤ lift t p) (hr : 0 < r) (hs : ∀ q ∈ rs, 0 < q) :
    ordinaryFloor reject lift n cap fuel k r rs = lookup cap r (groupRows reject lift n cap fuel r rs k) := by
  rw [group_scan_fold _ _ _ _ _ _ _ _ rise, ordinaryFloor]
  split
  · rename_i h
    exact subsetScan_spec _ _ (hr.trans_le h) _ hs _ _ hr h
  · rename_i h
    have pos : ∀ z ∈ products cap rs, 0 < z := by
      induction rs with
      | nil => simp [products]
      | cons q qs ih =>
        intro z hz
        rcases List.mem_append.mp hz with hm | hm
        · exact ih (fun y hy => hs y (by simp [hy])) z hm
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          exact Nat.mul_pos (hs _ (by simp)) (ih (fun y hy => hs y (by simp [hy])) _ hx)
    have skip (t z : ℕ) (hz : z ∈ products cap rs) :
        (if r*z ≤ cap then floorStream reject (lift r) n fuel (k+1) (r*z) t else t) = t := by
      have := Nat.le_mul_of_pos_right r (pos z hz)
      rw [if_neg (by omega)]
    rw [scanFoldCong (products cap rs) skip]
    simp

def groupedFloors (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => ordinaryFloor reject lift n cap fuel k r rs :: groupedFloors reject lift n cap fuel k rs

theorem groupedFloors_eq (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k : ℕ) (F : List ℕ)
    (rise : ∀ t p, p ≤ lift t p) (hs : F.Pairwise (· > ·)) (hp : ∀ q ∈ F, 3 < q) :
    groupedFloors reject lift n cap fuel k F =
      F.map (fun t => lookup cap t (table reject lift n cap fuel F k)) := by
  induction F with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    have ht : ∀ q ∈ rs, 3 < q := fun q hq => hp q (List.mem_cons_of_mem r hq)
    simp only [groupedFloors, List.map_cons]
    congr 1
    · rw [lookup_cons_self reject lift n cap fuel r rs k hr hhead]
      exact ordinaryFloor_eq reject lift n cap fuel k r rs rise (by omega)
        (fun q hq => lt_trans (by decide) (ht q hq))
    · rw [ih htail ht]
      apply List.map_congr_left
      intro t htr
      exact (lookup_cons_other reject lift n cap fuel r rs k hr hhead t (hhead t htr).ne).symm

theorem grouped_small (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k tag : ℕ) (hsmall : tag ≤ 3)
    (F : List ℕ) (hs : F.Pairwise (· > ·)) (hp : ∀ q ∈ F, 3 < q) :
    lookup cap tag (table reject lift n cap fuel F k) = lookup cap tag (table reject lift n cap fuel [] k) := by
  induction F with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    rw [lookup_cons_other reject lift n cap fuel r rs k hr hhead tag (by omega)]
    exact ih htail (fun q hq => hp q (List.mem_cons_of_mem r hq))

end Search243.SuccessorTable

end

section

/- Prune positive subset products against the current minimum successor price. -/

namespace Search243.SuccessorTable

private theorem subset_floor_le (reject : ℕ → Bool) (lift : ℕ → ℕ) (n cap fuel count : ℕ)
    (rs : List ℕ) (a stop : ℕ) :
    subsetScan (fun u s => floorStream reject lift n fuel count u s) cap rs a stop ≤ stop := by
  induction rs generalizing a stop with
  | nil => exact floorStream_le ..
  | cons r rs ih =>
    rw [subsetScan]
    split
    · exact (ih _ _).trans (ih _ _)
    · exact ih _ _

private theorem subset_floor_of_large (reject : ℕ → Bool) (lift : ℕ → ℕ) (n cap fuel count : ℕ)
    (rs : List ℕ) (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ 2*a-1) :
    subsetScan (fun u s => floorStream reject lift n fuel count u s) cap rs a stop = stop := by
  induction rs generalizing a with
  | nil => exact floorStream_stop_of_input _ _ _ _ _ _ _ hs
  | cons q qs ih =>
    have hq := pos q (List.mem_cons_self ..)
    have tail : ∀ y ∈ qs, 0 < y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [subsetScan, ih tail a hs]
    split
    · apply ih tail
      have := Nat.le_mul_of_pos_right a hq
      omega
    · rfl

def tightSubset (reject : ℕ → Bool) (lift : ℕ → ℕ) (n fuel count : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, stop => floorStream reject lift n fuel count a stop
  | q::qs, a, stop =>
    let after := tightSubset reject lift n fuel count qs a stop
    let next := a*q
    if 2*next ≤ after then tightSubset reject lift n fuel count qs next after else after

theorem tightSubset_eq (reject : ℕ → Bool) (lift : ℕ → ℕ) (n cap fuel count : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ cap) :
    tightSubset reject lift n fuel count rs a stop =
      subsetScan (fun u s => floorStream reject lift n fuel count u s) cap rs a stop := by
  induction rs generalizing a stop with
  | nil => rfl
  | cons q qs ih =>
    have tail : ∀ y ∈ qs, 0 < y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [tightSubset, subsetScan, ih tail a stop hs]
    generalize he : subsetScan (fun u s => floorStream reject lift n fuel count u s) cap qs a stop = d
    have hd : d ≤ cap := he ▸ (subset_floor_le reject lift n cap fuel count qs a stop).trans hs
    by_cases h : 2*(a*q) ≤ d
    · rw [if_pos h, if_pos (show a*q ≤ cap by omega)]
      exact ih tail _ _ hd
    · rw [if_neg h]
      split
      · exact (subset_floor_of_large _ _ _ _ _ _ _ tail _ _ (by omega)).symm
      · rfl

def tightOrdinary (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if 2*r ≤ cap then tightSubset reject (lift r) n fuel (k+1) rs r cap else cap

theorem tightOrdinary_eq (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k r : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) :
    tightOrdinary reject lift n cap fuel k r rs = ordinaryFloor reject lift n cap fuel k r rs := by
  rw [tightOrdinary, ordinaryFloor]
  by_cases h : 2*r ≤ cap
  · rw [if_pos h, if_pos (show r ≤ cap by omega)]
    exact tightSubset_eq _ _ _ _ _ _ _ pos _ _ le_rfl
  · rw [if_neg h]
    split
    · exact (subset_floor_of_large _ _ _ _ _ _ _ pos _ _ (by omega)).symm
    · rfl

def tightGroupedFloors (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r::rs => tightOrdinary reject lift n cap fuel k r rs :: tightGroupedFloors reject lift n cap fuel k rs

theorem tightGroupedFloors_eq (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k : ℕ) (F : List ℕ)
    (_rise : ∀ t p, p ≤ lift t p) (pos : ∀ q ∈ F, 0 < q) :
    tightGroupedFloors reject lift n cap fuel k F = groupedFloors reject lift n cap fuel k F := by
  induction F with
  | nil => rfl
  | cons r rs ih =>
    have tail : ∀ y ∈ rs, 0 < y := fun y hy => pos y (List.mem_cons_of_mem r hy)
    simp only [tightGroupedFloors, groupedFloors, ih tail, tightOrdinary_eq _ _ _ _ _ _ _ _ tail]

end Search243.SuccessorTable

end

section

/- Direct formulas for the pure and ternary successor floors of an empty free list. -/

namespace Search243.SuccessorTable
open RootFloor

private theorem special_rows (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k : ℕ) :
    table reject lift n cap fuel [] k =
      (0, base reject (lift 0) n cap fuel 1) ::
        (List.range k).map (fun j => (3, base reject (lift 3) n cap fuel (3^j*3))) := by
  simp [table, tagged, List.range_succ_eq_map, List.map_map, Function.comp_def, label, pow_succ]

private theorem lookup_zero_threes (cap : ℕ) (w : ℕ → ℕ) (js : List ℕ) :
    lookup cap 0 (js.map (fun j => (3,w j))) = cap := by
  induction js with
  | nil => rfl
  | cons j js ih => simpa [lookup] using ih

theorem pureFloor_eq (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k : ℕ) :
    lookup cap 0 (table reject lift n cap fuel [] k) = base reject (lift 0) n cap fuel 1 := by
  rw [special_rows]
  simp only [lookup, lookup_zero_threes]
  exact min_eq_left (scan_at_most_cap ..)

private theorem lookup_threes_fold (cap : ℕ) (w : ℕ → ℕ) (js : List ℕ) :
    lookup cap 3 (js.map (fun j => (3,w j))) =
      js.foldl (fun acc j => min acc (w j)) cap := by
  have aux (xs : List ℕ) (stop : ℕ) (hs : stop ≤ cap) :
      min stop (lookup cap 3 (xs.map (fun j => (3,w j)))) =
        xs.foldl (fun acc j => min acc (w j)) stop := by
    induction xs generalizing stop with
    | nil => exact min_eq_left hs
    | cons j xs ih =>
      change min stop (min (w j) (lookup cap 3 (xs.map (fun i => (3,w i))))) = _
      rw [← min_assoc]
      exact ih _ ((min_le_left ..).trans hs)
  simpa only [min_eq_right (lookup_le_cap ..)] using aux js cap le_rfl

theorem ternaryFloor_eq (reject : ℕ → Bool) (lift : ℕ → ℕ → ℕ) (n cap fuel k : ℕ)
    (rise : ∀ p, p ≤ lift 3 p) :
    lookup cap 3 (table reject lift n cap fuel [] k) = floorStream reject (lift 3) n fuel k 3 cap := by
  rw [special_rows, floorStream_eq reject (lift 3) n fuel k 3 cap cap rise le_rfl]
  exact lookup_threes_fold cap _ _

alias lookup_zero_nil := pureFloor_eq
alias lookup_three_nil := ternaryFloor_eq

end Search243.SuccessorTable

end

section

/- Closed-form first-level supplier price with a small integer divisor. -/

namespace OMA.ScannedHeads
open SuccessorScan

def firstIndex (reject : ℕ → Bool) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k+1, i => if reject (candidate p i) then firstIndex reject p k (i+1) else i

def fastPrice (reject : ℕ → Bool) (J p : ℕ) :=
  let j := firstIndex reject p J 1
  1+(2*(j*p-1))/(j+1)

private lemma firstIndex_ge (reject : ℕ → Bool) (p k i : ℕ) :
    i ≤ firstIndex reject p k i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [firstIndex]
    split
    · exact (Nat.le_succ i).trans (ih _)
    · exact le_rfl

private theorem later {p i : ℕ} (hp : 0<p) (hi : 0 < i) (k : ℕ) :
    candidate p i < candidate p (i+(k+1)) := by
  have pos₁ : 0<2*i*p := by positivity
  have pos₂ : 0<2*(k+1)*p := by positivity
  unfold candidate
  rw [show 2*(i+(k+1))*p=2*i*p+2*(k+1)*p by ring]
  omega

private theorem stopped (reject : ℕ → Bool) (p k i best : ℕ) (le : best≤candidate p i) :
    scanFrom reject id p k i best=best := by
  cases k <;> simp [scanFrom,le]

private theorem id_scan (reject : ℕ → Bool) {p : ℕ} (hp : 0<p) (k i : ℕ) (hi : 0 < i) :
    scanFrom reject id p k i (candidate p (i+k))=candidate p (firstIndex reject p k i) := by
  induction k generalizing i with
  | zero => simp [scanFrom,firstIndex]
  | succ k ih =>
    have lt := later hp hi k
    rw [scanFrom,if_neg (Nat.not_le.mpr lt),firstIndex]
    cases hit : reject (candidate p i) with
    | true =>
      simp only [ite_true]
      simpa only [show i+1+k=i+(k+1) by omega] using ih (i+1) (by omega)
    | false =>
      simp only [Bool.false_eq_true,if_false,id_eq,min_eq_right lt.le]
      exact stopped reject p k (i+1) _ (later hp hi 0).le

private theorem rounded_candidate {p j : ℕ} (pp : 0<p) (pj : 0<j) :
    rounded p (candidate p j)=1+2*(j*p-1)/(j+1) := by
  have jj : 0<j*p := by positivity
  have hh : 1≤2*j*p := by rw [Nat.mul_assoc]; omega
  have num : 2*j*p-1-1=2*(j*p-1) := by rw [Nat.mul_assoc]; omega
  have den : 2*p+(2*j*p-1)+1=(2*p)*(j+1) := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hh]
    ring
  unfold rounded candidate
  rw [num,den,Nat.mul_div_mul_left _ _ (by positivity)]

theorem fastPrice_eq {p : ℕ} (hp : 0<p) (reject : ℕ → Bool) (J : ℕ) :
    fastPrice reject J p=price false reject J p := by
  change _ = rounded p (scanFrom reject (first false reject J) p J 1 (candidate p (J+1)))
  have eq : first false reject J = id := rfl
  rw [eq,show J+1=1+J by omega,id_scan reject hp J 1 (by decide)]
  exact (rounded_candidate hp (firstIndex_ge reject p J 1)).symm

def fastTableLift (reject : ℕ → Bool) (J tag p : ℕ) :=
  if tag=0 ∨ p<2 then p else fastPrice reject J p

theorem fastTableLift_eq (reject : ℕ → Bool) (J : ℕ) :
    fastTableLift reject J = tableLift false reject J := by
  funext tag p
  unfold fastTableLift tableLift
  split
  · rfl
  · next h => exact fastPrice_eq (by omega) reject J

end OMA.ScannedHeads

end

section

/- Equivalent streaming evaluation for the finite list of successor prices. -/

namespace Search243.OldPriced

open OMA

def fastLift (depth : ℕ) : ℕ → ℕ → ℕ :=
  if depth = 1 then ScannedHeads.fastTableLift SupplierWheel.reject 16 else lift depth

private theorem fastLift_eq (depth : ℕ) : fastLift depth = lift depth := by
  by_cases h : depth=1
  · subst depth
    exact ScannedHeads.fastTableLift_eq SupplierWheel.reject 16
  · simp only [fastLift,if_neg h]

def fastCut (depth : ℕ) (s : Cache) (n : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let g := fastLift depth
    let ordinary := SuccessorTable.tightGroupedFloors CombinedPrimeScreen.reject g n (16*n) 7 s.budget s.avail
    let three := SuccessorTable.floorStream CombinedPrimeScreen.reject (g 3) n 7 s.budget 3 (16*n)
    let pure := SuccessorTable.base CombinedPrimeScreen.reject (g 0) n (16*n) 7 1
    fractionCut s ordinary three pure
  else cut depth s n

theorem fastCut_eq (depth : ℕ) (s : Cache) (n : ℕ) : fastCut depth s n = cut depth s n := by
  rw [fastCut]
  split
  · rename_i hs
    have hp : ∀ q∈s.avail, 3<q := by simpa using List.all_eq_true.mp hs.2
    have rise := fun t p => (lift_range depth t p).1
    rw [fastLift_eq]
    dsimp only
    rw [SuccessorTable.tightGroupedFloors_eq _ _ _ _ _ _ _ rise
      (fun q hq => lt_trans (by decide) (hp q hq)),SuccessorTable.groupedFloors_eq _ _ _ _ _ _ _ rise hs.1 hp]
    unfold cut floorAt
    dsimp only
    rw [SuccessorTable.grouped_small _ _ _ _ _ _ 3 (by decide) _ hs.1 hp,
      SuccessorTable.grouped_small _ _ _ _ _ _ 0 (by decide) _ hs.1 hp,
      SuccessorTable.lookup_three_nil _ _ _ _ _ _ (rise 3),SuccessorTable.lookup_zero_nil]
  · rfl

end Search243.OldPriced

end

section

/- An explicit three-charge proof tree with separately priced terminal inequalities. -/

namespace Search243.PricedProof
open PricedTree

def test (tag : ℕ) (s : Cache) (n : ℕ) : Bool :=
  if tag=0 then tightFlexHetero CombinedPrimeScreen.reject (16*n) s n
  else OldPriced.fastCut (tag-1) s n

abbrev S := PricedTree.State CombinedPrimeScreen.reject test

theorem c {X : List ℕ} {N : ℕ} (f w : ℕ) (hn : 4 ≤ N := by decide)
    (ok : tape (fusedNext CombinedPrimeScreen.reject) test f (cacheFrom X) N w ≠ 0 := by decide +kernel) :
    S X N := close (fusedNext_eq _) f N w X hn ok

theorem cached {X : List ℕ} {N : ℕ} (s : Cache) (f w : ℕ) (eq : s = cacheFrom X := by rfl)
    (hn : 4 ≤ N := by decide)
    (ok : tape (fusedNext CombinedPrimeScreen.reject) test f s N w ≠ 0 := by decide +kernel) :
    S X N := c f w hn (eq ▸ ok)

theorem j {X : List ℕ} {N : ℕ} (M : ℕ) (child : S X M) (hn : 4 ≤ N := by decide)
    (eq : fusedNext CombinedPrimeScreen.reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M :=
      by decide +kernel) : S X N := jump hn ((fusedNext_eq ..).symm.trans eq) child

theorem b {X : List ℕ} {N : ℕ} (L : ℕ) (yes : S (L::X) (L+1)) (no : S X (L+1))
    (eq : cacheMetric (cacheFrom X) N = L := by decide +kernel) : S X N :=
  branch eq yes no

private def p0 : Verified (S [2293,103,47,43,37,31,19,13,11,7,5] 2294) :=
  ⟨cached ⟨[2293,103,47,43],0,0xaf8916bf00000000,0xaf926d5d5c7674c9⟩ 28 0x140b964b09b02565852963b2cb00725961b2cb12702b2cb0852cb2cb1cb11494b2c9658e2360961165963814b2c1629639258c0b2c51596596596596581592c⟩

private def p1 : Verified (S [3181,103,47,43,37,31,19,13,11,7,5] 3182) :=
  ⟨cached ⟨[3181,103,47,31],0,0xf37c174b00000000,0xf390a1c40e814621⟩ 34 0x524ecb180e4b2cb1381c964b0b09596596342c6a5899b2cb2c725964b2cb0cb2cb2c0e58058504acb1272c26cb2cb2cb21162b2cb2c20d92c802b2c8a052c20856592cb2cb001659658c0b2c52cb2cb2c001965963962b2c0e126c055964b2c26c0e592c71152592cb2cb2596272cb2c⟩

private def p2 : Verified (S [126943,13183,8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 126944) :=
  ⟨c 22 0x21d8dc08d962564b2cb0c48d9658e152c0ac96580d86cb2cb2c0a580d82cb2c08d961b2c085962b2c⟩

private def p3 : Verified (S [262111,131071,13183,8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 262112) :=
  ⟨c 19 0x5100d9659610e152c840b2c36596596585d92c⟩

private def p4 : Verified (S [131071,13183,8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 445184) :=
  ⟨cached ⟨[131071,13183,8191,5503,3967,47,37],0,0x148504bf2dc00000000000000000000,0x14850ac9da7f3639fcb38be8be6727b⟩ 32 0x145ab2cb13882b2cb2c6d2890725965902b2cb2c50d96596201592cb0a825965962441b2cb2c0e470ab230ac72cb21b2cb2cb2c12c52cb2c492441b2cb2596596052cb0102cb258ecb1302cb0876580196596345592c512204b2cb2c965964b2cb1052c21596472c7238e44acb2cb2cb2cb2cb2c⟩

private def p5 : Verified (S [13183,8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 131072) :=
  ⟨c 17 0xa76309d9658439659604acb1a415965814b2cb2cb2c⟩

private def p6 : Verified (S [8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 13184) :=
  ⟨cached ⟨[8191,5503,3967,103,47,37],0,0x33000bcc400000000000000,0x330131da2e8a9e9ee56f0fb⟩ 40 0x2158529658e136136581cb0296589c414b2296596596596581d840b1970296288836596036102596584096580d825965964b2c964b1cb2c71c06c56596596596592c⟩

private def p7 : Verified (S [8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 13183) :=
  ⟨b 13183 (j 126943 (b 126943 p2.result (j 131071 (b 131071 (j 262111 (b 262111 p3.result (j 407221 (b 407221 (c 13 0x2921658958159659624acb2c0e592c) (j 445183 (b 445183 (c 17 0x212285965965853415900b01b2cb2cb2cb2c) p4.result)))))) p5.result)))) p6.result⟩

private def p8 : Verified (S [524287,131071,8191,7933,7621,3967,103,47,43,37,31,19,13,11,7,5] 524288) :=
  ⟨cached ⟨[524287,131071,8191,7933,7621,47,43],0,0x88cd79c63f94e0000000000000000000000,0x88cd93a34b23a8f6f9577c2c66b32387af5⟩ 33 0x149596389052cb2cb132e596588d81416596588836592c52cb2cb1280196581596596389270902c964b2cb2cb1121420d92c325965964b2cb2c488365965888882b2596596596596241c96592c41306596592cb0b92c96585cb145019600a4b2c96596592cb13565814b14b2c454414b2c965964b2c⟩

private def p9 : Verified (S [8191,7933,7621,3967,103,47,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[8191,7933,7621,47,43],0,0x88cd79c63f94e0000000000000,0x88cde923f44d431503ffca7af5⟩ 25 0x2594ac0ecb2cb2c2c3b2cb1b49cb2cb0052cb1280d96596580296580581cb2cb2cb2c680b2c44016596596036392cb02b2cb1076582c0ac02cb2cb100acb2c16000cb2cb2c02cb2cb2c⟩

private def p10 : Verified (S [7933,7621,3967,103,47,43,37,31,19,13,11,7,5] 8191) :=
  ⟨b 8191 (j 131071 (b 131071 (j 243871 (b 243871 (c 10 0x51b1c40d964b2c) (j 262111 (b 262111 (c 12 0x148596144d964b03964b2c) (j 524223 (j 524287 (b 524287 p8.result (c 21 0x1442965961090203b25964b2cb2cb2c)))))))) p9.result)) (c 2 0x54)⟩

private def p11 : Verified (S [7621,3967,103,47,43,37,31,19,13,11,7,5] 7934) :=
  ⟨cached ⟨[7621,3967,47,43],0,0x235014136c8000000000,0x23526f20ce019167c6a7⟩ 36 0x200b09690b2c70d89242cb2cb02965842b2002c960164b2cb2cb2c415883965919b2cb258e288836596106cb2c614b2c9627258e4b2c41d960962b2cb2cb2cb258d382cb15964b2cb2c⟩

private def p12 : Verified (S [3967,103,47,43,37,31,19,13,11,7,5] 7622) :=
  ⟨c 30 0x82159658922a592cb128580e596168596052c52cb2cb2cb2592c4dd89cb2cb0a0e4b2c0a596596002c565964b2cb2c⟩

private def p13 : Verified (S [3967,103,47,43,37,31,19,13,11,7,5] 5503) :=
  ⟨b 5503 (j 7621 (b 7621 (c 13 0x801396592c015964b2c) (j 7933 (b 7933 (c 16 0x121592c8d585106cb2cb2c89456582cb2c) (j 8191 (b 8191 (j 13183 p7.result) (c 1 0xa))))))) (j 7621 (b 7621 (j 7933 (b 7933 (j 8191 p10.result) p11.result)) p12.result))⟩

private def p14 : Verified (S [103,47,43,37,31,19,13,11,7,5] 3968) :=
  ⟨c 15 0x504acb2c200165965962015889b2cb2cb0016032596589cb2cb2c⟩

private def p15 : Verified (S [8191,991,751,127,47,43,37,31,19,13,11,7,5] 8192) :=
  ⟨cached ⟨[8191,991,751,127,43,37,13],0,0x224de26200000000000000,0x224de51c486fc43861e1c3⟩ 34 0x50b0582c32c245961b1cb0582cb14b1c163b2581d8ac2e5892b2c760765909b25961b2c081b2cb2c1658a5892b2c163685962b2c76206c282b05964b2c0ac96596156430002cb2cb2cb2c02c164b00b259600059658a5963164b10b0592c⟩

private def p16 : Verified (S [991,751,127,47,43,37,31,19,13,11,7,5] 8192) :=
  ⟨cached ⟨[991,751,127,43,37,13],0,0x1126f13100000000000,0x11277bca0287f65be3d⟩ 30 0x524cb9659642ec215965814b01b2c3658882e592cb2208b96592cb2596306cb2cb1416596596146c96028052c96592c0a5960b2cb2c⟩

private def p17 : Verified (S [9397,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 9398) :=
  ⟨cached ⟨[9397,8191,1117,751,31],0,0x58b4c16c6eec0000000000000,0x58b4f2f4c57c5ea481bb6d95d⟩ 43 0x17138a1b2cb0ab1846cb2cb2cb1b41d963814b1440581496585136596226cb2cb2c605964b2cb1056592cb02b2cb2c52cb025658ac514b2cb1c0acb2cb08565800b2c01596596588856596386c72cb2c⟩

private def p18 : Verified (S [63487,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 63488) :=
  ⟨c 34 0x2526d102cb2596596269052cb0296364096596592cb2cb0a0a5964b1206596592c0659659610a59643658a596592c⟩

private def p19 : Verified (S [507901,253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 507902) :=
  ⟨c 18 0x906cb1388076596592c0a5802b2c96052c96596052c890165964b2c⟩

private def p20 : Verified (S [2405791,524287,253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 2405792) :=
  ⟨c 20 0x592a592cb087259600a592cb2c2a591102cb2580581072cb2cb0d9658a412cb2c⟩

private def p21 : Verified (S [4194271,524287,253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[4194271,524287,253951,75181,16381,1117,751],0,0x6291cce91823c83432f0b1930000000000000000000000000000,0x6291cea9b23411fcdc4927983970e1dbfe54cd81ffe855476df7⟩ 28 0x5a4159658158829659620e59600ac9639659659624acb1240cb2cb2c4c902cb03960965965963040b2c965965962065960562b2c32cb1441496592c20cb2c96032c32cb2cb110a5965842965814b0056592cb2c0a5814b2581592c0a592cb04b2c⟩

private def p22 : Verified (S [524287,253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[524287,253951,131071,75181,16381,1117,751],0,0x18a47f8c85cf34f4a736800000000000000000000000000,0x18a4805f3ebe20d940024ee73f0b74f8e7e58af2db9f4e9⟩ 30 0x149d96176345cb2cb13b1a4c8364b2cb2c40d961405804b2c965965962842b2c0a580cb22b2cb258a032cb2270cb2cb2c404b2c12c3659658920a59659626cc365964b1432cb2cb2cb2c⟩

private def p23 : Verified (S [253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 524288) :=
  ⟨cached ⟨[253951,131071,75181,16381,1117,751],0,0x3148ff190b9e69e94e6d0000000000000000000000,0x314906e79e59357da6b452a5086b8aff412afe0b17⟩ 31 0xa8e22ecb0b4ecb2589d91001596596001596580952c9658e596592c402b2596072588812c965962b2c7090a4b2cb2c963065964b2cb2cb0344296592c96589248c0acb2cb2cb2c493225965965814b1402c565961b2cb258894ac964b2c8e106cb258acb1471c36596596206584296592cb2cb2c⟩

private def p24 : Verified (S [131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 186247) :=
  ⟨b 186247 (c 13 0x208512965965964) (j 253951 (b 253951 (j 507901 (b 507901 p19.result (j 524287 (b 524287 (j 2405791 (b 2405791 p20.result (j 4194271 (b 4194271 p21.result p22.result)))) p23.result)))) (c 9 0x1283965964)))⟩

private def p25 : Verified (S [16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 16382) :=
  ⟨j 37113 (j 37591 (b 37591 (j 63487 (b 63487 p18.result (j 75181 (b 75181 (j 131071 (b 131071 (j 186247 p24.result) (c 4 0xb8ac))) (c 5 0x288b2c))))) (c 11 0x12e589106cb2cb2c)))⟩

private def p26 : Verified (S [1117,751,127,47,43,37,31,19,13,11,7,5] 6007) :=
  ⟨b 6007 (c 13 0x5972c202b25965964) (j 7873 (b 7873 (c 1 0x9) (j 8191 (b 8191 (j 9397 (b 9397 p17.result (j 16381 (b 16381 p25.result (c 4 0x8564))))) (c 3 0x10ec)))))⟩

private def p27 : Verified (S [3181,1663,751,127,47,43,37,31,19,13,11,7,5] 3182) :=
  ⟨cached ⟨[3181,1663,751,127,31],0,0x1659e42362800000000000,0x165b2129b8e6a252ac2259⟩ 35 0x20976176465cb1c0a452cb14b2cb2c965962205960b2c898764b2c964b2c08832cb2cb258a584d9090e596585c4a592c42c763881965960563165962042964b25964b0d962841965961965805814b2c96156056236592c06c4ac962164b2cb2cb2cb2c⟩

private def p28 : Verified (S [37591,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 37592) :=
  ⟨cached ⟨[37591,8191,7933,1663,751,43],0,0x3defd309277744400000000000000000,0x3defe30e374579a83d3abb14c3125b6f⟩ 28 0x24396581d9624a592c4a5883965803964b00164b2cb0c443b2cb2cb2c72cb1276589106592cb2c96472585446cb2cb2c44bb259627140a580cb00b25964b2cb0902cb2c16596596472c⟩

private def p29 : Verified (S [190753,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 190754) :=
  ⟨c 21 0x16d241cb2cb2cb197659620e5963902964b14161b2cb1482cb1d9658c4b11964b2c⟩

private def p30 : Verified (S [3405823,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 3405824) :=
  ⟨cached ⟨[3405823,1048573,262111,131071,63463,751,127,43,37],0,0x54e57b1132e82dbe731779f448000000000000000000000000000000,0x54e57c22c39cad6dbc21540b7a3c69690c7295c23d136d5952742763⟩ 27 0xa1638609658619659621620acb2c62c4ac76588c0658608e596592cb2c2a4b02b029659112acb2c12cb2c0ac204b2cb2588d965961361b2292cb2c46c888165964b2c⟩

private def p31 : Verified (S [18785047,6152191,4194271,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 18785048) :=
  ⟨cached ⟨[18785047,6152191,4194271,1048573,262111,1663,127,43],0,0x2aed332d68db3f786fc69159263e30f0daa000000000000000000000000000000000,0x2aed33441560872e6bd49c07e8d1376ed7f4ac95283f89d9122d64af3995188d987b⟩ 27 0x15147228a58a59659614a58d5825962361b12b21441b2cb2c965964b13b24b2c32c49d962562163844b2cb2cb201622acb2c49196596256452cb2c48ab2cb1452cb2cb2c⟩

private def p32 : Verified (S [6152191,4194271,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 18785048) :=
  ⟨cached ⟨[6152191,4194271,1048573,262111,63463,1663,127,43,37],0,0x26569fb63da028071a67e95cee459c00000000000000000000000000000000,0x26569fecbb533b654241a2458ab48009effff8df8169acb2ad8e2c5e2aa43d⟩ 25 0x2920a59659620a58058a1b2cb2cb122acb2c48596016252cb2c62c4ac84cb2588836592c965894b22840b2c96116112cb2cb2cb2c42c8858d5961441b2c964b2c96052c52c804b0d965965814b020acb24b2c28196581d96596249cb2c964b2c⟩

private def p33 : Verified (S [4194271,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 6152192) :=
  ⟨c 15 0x2e2441b2cb2c489b2cb2cb10365842764b2cb2c⟩

private def p34 : Verified (S [1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[1048573,262111,131071,63463,1663,751,127,43,37],0,0x1a233efb4a040eb303e06f70000000000000000000000000000,0x1a233fd044d76b8537d56812b943247aeb2269204b035eaf09d⟩ 23 0xa3624acb11b2596152c6e10e5965964b2c0ac48b92c32cb2cb0825cb2592c40581596012c36592c70d9659658dd8e000d965965912804b0d9658a585cb14b2cb1489589396592cb2cb2c⟩

private def p35 : Verified (S [1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 3405823) :=
  ⟨b 3405823 p30.result (j 4194271 (b 4194271 (j 4696261 (b 4696261 (c 14 0x542a4b2c12c721205964b2592c) (j 5457817 (b 5457817 (c 10 0x5288592cb01b2c) (j 6152191 (b 6152191 (j 18785047 (b 18785047 p31.result p32.result)) p33.result)))))) p34.result))⟩

private def p36 : Verified (S [524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨c 32 0xb49d965892b2cb1a0a596249a49102c965964b13301b2cb2596596596596592c⟩

private def p37 : Verified (S [262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 524221) :=
  ⟨b 524221 (c 14 0xb8e589072cb2c964449b2cb2c) (j 524287 (b 524287 (j 699007 (b 699007 (c 4 0x5432c) (j 1048573 (b 1048573 (j 2288287 (b 2288287 (c 4 0x5452c) (j 3405823 p35.result))) p36.result)))) (c 3 0x12ac)))⟩

private def p38 : Verified (S [8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 63463) :=
  ⟨b 63463 (j 131071 (b 131071 (j 190753 (b 190753 p29.result (j 262111 (b 262111 (j 404113 (b 404113 (c 7 0xa0a5964) (j 524221 p37.result))) (c 17 0x2da49d965965813403b2cb11962b2cb2cb2c))))) (c 15 0x25ab2c21580b8e592cb2cb2c))) (c 6 0x1495964)⟩

private def p39 : Verified (S [3967,1663,751,127,47,43,37,31,19,13,11,7,5] 5503) :=
  ⟨b 5503 (c 4 0x8564) (j 6007 (b 6007 (c 5 0x2a392c) (j 7933 (b 7933 (j 8191 (b 8191 (j 37591 (b 37591 p28.result (j 63463 p38.result))) (c 6 0x140d92c))) (c 10 0x2c0564b14b2c)))))⟩

private def p40 : Verified (S [63487,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 63488) :=
  ⟨c 21 0x924296596581056230096596006c961965965964260565964b2c⟩

private def p41 : Verified (S [507901,262111,253951,131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 507902) :=
  ⟨c 29 0x25052c0ec214b14414b2c12cb1056592cb2cb2cb228a03609619659639659624426829658acb2596596592c⟩

private def p42 : Verified (S [1048573,524287,524221,262111,253951,131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[1048573,524221,253951,131071,75181,6007,5503,1663],0,0x24241a5e7f6e7406b3c45e0111d6944600000000000000000000000000000000,0x24241b62a3c32c4ebdfccab9243f3bc164ca3dbbfb8251064c203a0bddd43bb1⟩ 34 0x495658930259658c09658158658a596592c4e58809659632659608a19658e3215960562025965965964b2c10856581585c12cb2cb0b82596312c52cb18962960965964b2cb224158890acb1056592c965964b2cb2cb1470906cb259609638258259658e4b2c52c⟩

private def p43 : Verified (S [524287,524221,262111,253951,131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[524287,524221,253951,131071,75181,6007,5503,1663],0,0x24241ee3034ad4700e525fcb5dd00000000000000000000000000000000,0x242422296a2af036cb0710ca776532245e310f652e6549b949f2f7e96c5⟩ 36 0xa21256596581252cb2c71a2a596288196582012c52cb2cb1012cb04b0ab10765964b2cb2c2ec45cb2c50381588096596592cb2c65496592cb1296052cb2c053b2c965965965964⟩

private def p44 : Verified (S [253951,131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 253952) :=
  ⟨j 262111 (b 262111 (j 507901 (b 507901 p41.result (j 524221 (b 524221 (j 524287 (b 524287 (j 1048573 (b 1048573 p42.result p43.result)) (c 1 0x9))) (c 4 0x872c))))) (c 5 0x243b2c))⟩

private def p45 : Verified (S [8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 37591) :=
  ⟨b 37591 (j 63487 (b 63487 p40.result (j 75181 (b 75181 (j 131071 (b 131071 (j 253951 (b 253951 p44.result (c 3 0x10ec))) (c 1 0xb))) (c 3 0x106c))))) (c 2 0x5c)⟩

private def p46 : Verified (S [6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 8192) :=
  ⟨c 26 0x21264229cb2596589c865965965964314b2cb2c⟩

private def p47 : Verified (S [5503,1663,751,127,47,43,37,31,19,13,11,7,5] 6008) :=
  ⟨cached ⟨[5503,1663,751,127,37,31],0,0x26a9534420000000000000,0x26acc7bc6348018dd00d63⟩ 45 0x4016072c70c2db8e17620acb1126592cb00b03965901b0d9659659658d20a5965962301b04b2cb1496596596260d96591cb2cb1472cb2c565965960241b2592cb2c⟩

private def p48 : Verified (S [3405823,1048573,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 3405824) :=
  ⟨c 26 0x1723895912564b1032c30a965964b2c96172592cb1c72cb19b24b2c⟩

private def p49 : Verified (S [4194271,1048573,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[4194271,1048573,253951,150343,16381,6007,1663,43],0,0x1ed9f56b5e6b099050fb62dcc14918e518000000000000000000000000000000,0x1ed9f5d3cc64501c80752a131f6ff48d58c2bced77221dbcc89cefefc2ba0baf⟩ 32 0x2d3b2c91172cb1812c088165964965965898164b2c60592c0ac40581cb2c8a006c96581cb2cb2cb259600a592c52c02c025964365965898164b2c6e4b00b0816072cb25964b2c00cb25825805804b2c9658c3965912415965964405804b2cb01962b15965851b2c46cb0ab2cb2c06c52c52cb2cb20164b2c⟩

private def p50 : Verified (S [2288287,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 2288288) :=
  ⟨c 18 0x145d96244096596588d825965814b02964b2c72c⟩

private def p51 : Verified (S [3405823,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 3405824) :=
  ⟨cached ⟨[3405823,1202743,524287,253951,131071,16381,6007,43],0,0x1cbc37c3f8f7442463f88a5d786d325800000000000000000000000000000000,0x1cbc38459044428ea6a30955fa8bd736f47f60117666b7d71b0227a1f645ca2d⟩ 32 0x14c2b120659659659634dc0a4b2cb2cb1052cb0392c52cb2c41cb2c6a136422c10096112cb2c020965965809b2cb2cb2c32cb01b25965804b1a48d965964509b01b01b2c365880b2c9659658d24a5965964514b2cb2c⟩

private def p52 : Verified (S [16252861,9621943,8126431,4194271,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 16252862) :=
  ⟨c 15 0x204b04b0d895888365960361b14b2cb2c02c21592cb2c⟩

private def p53 : Verified (S [16777183,9621943,8126431,4194271,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 16777184) :=
  ⟨cached ⟨[16777183,9621943,8126431,4194271,16381,6007,1663,43],0,0x9d494fc28650d7135f4d1413ebfd640bde92c796abad2740000000000000000000000000000000000,0x9d4950253fa710a8885e37c878d8f9f6acfa92fae5281ec412deef55f93edbcae9fab8009159e9f4b⟩ 21 0xb862840b2c96596085589096596036012cb2c9658e4b08b1246596596226cb21064b2592c21496596596306cb0992c102b1176592cb2cb2c⟩

private def p54 : Verified (S [9621943,8126431,4194271,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 16777184) :=
  ⟨cached ⟨[9621943,8126431,4194271,524287,16381,6007,1663,43],0,0x9d49636bb2be4d6b28fa79333b23cb705800d296c6000000000000000000000000000000000,0x9d49646bb598f3113fb370fe9a69cbde50423b536ecde00c9cc08f8acbbfc00ea1bc9ad9e15⟩ 24 0x5276589012cb2c415961241b2592cb14b2cb2c48096596206cb0832cb0cb2cb1c51c20596012c565965961890b2c22c06c12cb2c70d88a9658a596206cb0d96596580d92cb2c⟩

private def p55 : Verified (S [8126431,4194271,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 9621944) :=
  ⟨c 18 0x169d8dc4c296596596596348296596588296588096581584cb2596588096580d86596086032cb2cb2cb2c⟩

private def p56 : Verified (S [1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 3405823) :=
  ⟨b 3405823 p51.result (j 4194271 (b 4194271 (j 8126431 (b 8126431 (j 9621943 (b 9621943 (j 16252861 (b 16252861 p52.result (j 16777183 (b 16777183 p53.result p54.result)))) p55.result)) (c 17 0x14d3b1b682b2cb2cb2cb2c))) (c 2 0x5c)))⟩

private def p57 : Verified (S [524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 1048573) :=
  ⟨b 1048573 (j 2288287 (b 2288287 (c 2 0x54) (j 3405823 (b 3405823 p48.result (j 4194271 (b 4194271 p49.result (c 1 0xb))))))) (j 1202743 (b 1202743 (j 2288287 (b 2288287 p50.result (j 3405823 p56.result))) (c 3 0x14ac)))⟩

private def p58 : Verified (S [131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 131072) :=
  ⟨j 150343 (b 150343 (j 253951 (b 253951 (j 507901 (b 507901 (c 15 0x17094ec964b08564b2c485964b2c) (j 524287 (b 524287 (j 1048573 p57.result) (c 1 0xa))))) (c 2 0x5c))) (c 2 0x5c))⟩

private def p59 : Verified (S [9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 10664) :=
  ⟨j 16381 (b 16381 (j 18793 (b 18793 (j 63487 (b 63487 (c 3 0x2e4) (j 126975 (j 131071 (b 131071 p58.result (c 2 0x5c)))))) (c 1 0xa))) (c 1 0xb))⟩

private def p60 : Verified (S [1663,751,127,47,43,37,31,19,13,11,7,5] 6007) :=
  ⟨b 6007 (j 7873 (b 7873 (c 7 0x80a4b2c) (j 8191 (b 8191 (j 9397 (b 9397 (j 10663 (b 10663 (c 5 0x4b964) p59.result)) (c 10 0x8160015964b2c))) (c 3 0x10ec))))) (c 11 0x109056596586c)⟩

private def p61 : Verified (S [1663,751,127,47,43,37,31,19,13,11,7,5] 3967) :=
  ⟨b 3967 (j 5503 p39.result) (j 5503 (b 5503 (j 6007 (b 6007 (j 7873 (b 7873 (c 2 0x54) (j 8191 (b 8191 (j 33067 (j 37591 p45.result)) p46.result)))) p47.result)) (j 6007 p60.result)))⟩

private def p62 : Verified (S [2293,751,127,47,43,37,31,19,13,11,7,5] 2294) :=
  ⟨c 16 0xa204b2cb1870b92cb2cb0006596196584cb2cb2c⟩

private def p63 : Verified (S [7933,3967,3301,3181,751,127,47,43,37,31,19,13,11,7,5] 7934) :=
  ⟨cached ⟨[7933,3301,3181,751],0,0x533a43944d0843b6000000000000,0x533d2c79c7679639948094876129⟩ 30 0x128832cb019603643259659659187644a380d8a59628cd964b2c02c4a59642a589c9620ac0a5964b2c40580d965964b2cb2c4e056242c9620ac20d96592cb10160b2cb2cb2cb2cb2c⟩

private def p64 : Verified (S [3967,3301,3181,751,127,47,43,37,31,19,13,11,7,5] 7934) :=
  ⟨cached ⟨[3967,3301,3181,751],0,0x2af78db085ba5000000000000,0x2afa71418e4b7e21aabe3e09d⟩ 56 0x100a40d84a052491412440b2cb2cb25965964b2596592cb2cb2cb2596596040580cb2c965881b00564b2c961443b2c0ec0ac4e3b2c0e4b14b2cb2cb2592cb2cb2c⟩

private def p65 : Verified (S [3301,3181,751,127,47,43,37,31,19,13,11,7,5] 3968) :=
  ⟨cached ⟨[3301,3181,751,31],0,0x2c5a60b637760000000000,0x2c60390d8b8037e44b5de3⟩ 40 0x24384260592cb2cb2cb2c04052cb2cb0396206c84c05cb2c41cb0296592cb2cb258c8565814b0144bb258a03659659659600a59601659659604a2514b2c4a0560360b059659659659644dd964b0396045592cb0d96596596101d961480b2596232cb2cb2c492725964b2c005962b08b2cb2cb2cb2c⟩

private def p66 : Verified (S [3181,751,127,47,43,37,31,19,13,11,7,5] 3302) :=
  ⟨c 23 0x5240016596596588396006c449965902964b2cb2cb2c6105195259659659658419630ecb24b2c041b2592cb2cb2c⟩

private def p67 : Verified (S [751,127,47,43,37,31,19,13,11,7,5] 3182) :=
  ⟨cached ⟨[751,127,43,37,31,13],0,0x46d2578000000000,0x46e6dfdef9aba163⟩ 38 0x291005965961005965802b2c601b2c414b2cb2cb2cb2c70906596584016596002cb0072c8e03005659658629659619659659659658910422659659659658c200cb14314048725964b2cb25965965965803962854b02b2c8dc0a5894b2c0a589256592c482965964b2cb2c965965960200b2596592cb2cb2c⟩

private def p68 : Verified (S [751,127,47,43,37,31,19,13,11,7,5] 3181) :=
  ⟨b 3181 (j 3301 (b 3301 (j 3967 (b 3967 (j 6007 (b 6007 (c 19 0x43b1406c20392cb2cb22965964) (j 6361 (b 6361 (c 8 0x170836592c) (j 7933 (b 7933 p63.result p64.result)))))) p65.result)) p66.result)) p67.result⟩

private def p69 : Verified (S [751,127,47,43,37,31,19,13,11,7,5] 1117) :=
  ⟨b 1117 (j 6007 p26.result) (j 1663 (b 1663 (j 2293 (b 2293 (c 1 0x8) (j 3181 (b 3181 p27.result (j 3967 p61.result))))) (j 2293 (b 2293 p62.result (j 3181 p68.result)))))⟩

private def p70 : Verified (S [127,47,43,37,31,19,13,11,7,5] 752) :=
  ⟨c 19 0x142c62cb08b2588d85d96221cb2cb09b0032cb003619659659658c20acb2cb24b2c⟩

private def p71 : Verified (S [47,43,37,31,19,13,11,7,5] 103) :=
  ⟨b 103 (j 2293 (b 2293 p0.result (j 3181 (b 3181 p1.result (j 3967 (b 3967 (j 5503 p13.result) p14.result)))))) (j 127 (b 127 (j 751 (b 751 (j 991 (b 991 (j 8191 (b 8191 p15.result p16.result)) (j 1117 p69.result))) p70.result)) (c 1 0x9)))⟩

private def p72 : Verified (S [1031,73,61,43,37,31,19,13,11,7,5] 1032) :=
  ⟨c 29 0x28006cb2cb2221d96581d90d96128b96592c4c5962485962160160b0596590d96592cb00b2cb2c⟩

private def p73 : Verified (S [1117,73,61,43,37,31,19,13,11,7,5] 1118) :=
  ⟨cached ⟨[1117,73,61],1,0x4ea0123038000000,0x4eac1cf79d2355ad⟩ 32 0x956041d96596441cb01b21448725965965900b1582cb2cb2c9628d2b0bb12762450b2cb2c09052c765965965965912b15965964b2c⟩

private def p74 : Verified (S [131071,8191,4127,1951,1663,73,61,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[131071,8191,4127,1951,1663,73],0,0xe0d1b401e02000000000000000000,0xe0d220fd7a0b18e3a353022fe6caf⟩ 38 0x5c6cab1032cb2c0ac56592c414b2c684b2cb02962965881960065964b12b2116396396406cb2c40d9659658540a59658a596080d96596596581976236581d8acb259629658d205d96586cb192ecb2c52c41cb2c21cb2c0e596592cb2cb1206c365814b14b2cb10360b2cb2c0ac06c36592c⟩

private def p75 : Verified (S [8191,4127,1951,1663,73,61,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[8191,4127,1951,1663,73],0,0x7068da00f0100000000000000,0x706948b3615f3d21703a39351⟩ 21 0x24b96584cb1401c365961b2cb2c2400e5965965888005965965800165960b0d9658400a596596002c365805965800b2c160b2cb2c212841b2c02cb2cb2cb03b030a5964b2c005964b2c090360564b2cb2c52c52cb2c⟩

private def p76 : Verified (S [499423,131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 499424) :=
  ⟨cached ⟨[499423,131071,8191,5503,1663,73],1,0x220099a88ad9ecb91800000000000000000000,0x22009de30aee9f3e2c927f5b111cbe5ed95167⟩ 32 0x50b2276396204260d8a5965914965965963205964b2cb10b2c09592c42c96252c9622ac0ec36596589000592cb2cb25965882b2c082b2c96592c⟩

private def p77 : Verified (S [3145721,2096893,1048447,524287,131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 3145722) :=
  ⟨c 15 0x2e384d9640ac81216596596240d9658a072c96588cb2cb2c⟩

private def p78 : Verified (S [3405823,2096893,1048447,524287,131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 3405824) :=
  ⟨cached ⟨[3405823,2096893,524287,131071,15607,5503,73],1,0xe7d2822d737523c0770355cb00000000000000000000000000000,0xe7d28640b0c2a9a47f5f2662b1991daf3e4cbd7d7d0d6252619eb⟩ 30 0x29d81cb090ac20d964b2cb2cb2142c362b1a16586c32c06c96592c42c685961b2c56056581d96362cb1588582c0a58ac56584016592cb2c48d9658e296596261392cb2cb14b2cb09962b2c6ac160b10b10b2c162965894165961b18b20161b0d9611659621658a3b2cb2c⟩

private def p79 : Verified (S [1048447,524287,131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 2096894) :=
  ⟨c 15 0xa7624acb2c4ac294b2cb2c41026592cb2cb2c⟩

private def p80 : Verified (S [1048447,524287,131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 1048448) :=
  ⟨j 1048573 (b 1048573 (c 12 0x5396296381586cb1c365964) (j 2096893 (b 2096893 (j 2410313 (b 2410313 (c 2 0x5c) (j 3145721 (b 3145721 p77.result (j 3405823 (b 3405823 p78.result (c 14 0x292b190acb2cb2588591956586c52cb2c))))))) p79.result)))⟩

private def p81 : Verified (S [131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 262111) :=
  ⟨b 262111 (c 14 0x149016596588b96596350d963165964) (j 499423 (b 499423 p76.result (j 524287 (b 524287 (j 786431 (b 786431 (c 11 0x5052cb1272c515965964) (j 1048447 (b 1048447 p80.result (c 14 0xa1644ac1624acb1d96206596592c))))) (c 6 0x141cb2c)))))⟩

private def p82 : Verified (S [132071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 132072) :=
  ⟨c 17 0x434058a59620acb2cb2c000b059658e072cb1896096596589cb2c⟩

private def p83 : Verified (S [15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 132072) :=
  ⟨cached ⟨[15607,8191,5503,1663,73],1,0x23b1f639e1906a000000000000000,0x23b211326cb6752ba985341d3f987⟩ 28 0x2904acb2c09d96242c881b0cb2c52c960162b2596596581d89248596596246cb2cb2c2d316596585cb1202cb2c42c40596586cb14b2cb2c480b2586cb00b2c42cb00b2cb2c214b2c80036596056582cb2c4924a0b2cb2cb0296332cb2cb1c0a2b2cb1072cb25962b2c⟩

private def p84 : Verified (S [242797,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 242798) :=
  ⟨c 23 0x21586c0ac41056592cb2c4500a596581596596592c2ac96052c02cb2c⟩

private def p85 : Verified (S [33548287,1048573,524287,249727,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 33548288) :=
  ⟨cached ⟨[33548287,1048573,249727,131071,5503,1663,73],1,0x11d793f5111d8fb9b50d1b1d840000000000000000000000000000,0x11d793fea3422d757439291b2c1699966793d45da824e9066977f9⟩ 25 0x168d8ac6ac4e59639620ac96221cb2cb0852cb0a8a5965964b2cb2c42c8a272596391188296596592cb2cb12b14b12415965964b1c92cb1056581588852c9659658158800a5964b2cb11042b2cb2cb0001596596052cb2cb2c0e588d963360b2c960561b0d82cb2c⟩

private def p86 : Verified (S [1048573,524287,249727,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 33548288) :=
  ⟨cached ⟨[1048573,249727,131071,16381,5503,1663,73],1,0x8ec350d052b05e121141a80000000000000000000000000,0x8ec351644c6db2f63c2d961a80bde2da3dcaf58fa95e007⟩ 31 0xa49cb2cb134a5965888b25882b03b2cb2006cb1c12cb01b04b0d964b1430d96372cb14b08b212acb2cb2cb2cb1c46c4a589056596445052cb0296296592cb0076386cb25841b2c9658acb2cb2c06c52cb0cb2c⟩

private def p87 : Verified (S [524287,249727,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[524287,249727,131071,16381,5503,1663,73],1,0x8ec362a8bf0575f2c0000000000000000000000000,0x8ec36c28f0b560183e3221c3e7129e2dbb7388b553⟩ 26 0x5a0acb0396596228802c8a596596002c9659659624ec4819659658c0965805902b22025964b259608159259659638a0764b2cb1076580cb2cb2c⟩

private def p88 : Verified (S [131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 249727) :=
  ⟨b 249727 (j 393143 (b 393143 (c 8 0x10a582c52c) (j 524287 (b 524287 (j 1048573 (b 1048573 (j 32372443 (j 33548287 (b 33548287 p85.result p86.result))) p87.result)) (c 3 0x14ac))))) (c 8 0xa66cb0072cb2c)⟩

private def p89 : Verified (S [16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[16381,5503,1951,1663,73],1,0x25771ce8b5582a800000000000000,0x257740a683f352b6594d721c2c42d⟩ 21 0x14ec4ac0ec45cb01b2cb2c0a582cb2cb1c72c4e200d96596296586cb2c21a5649659606e20ecb2596586cb0216584d92cb2c⟩

private def p90 : Verified (S [8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 16381) :=
  ⟨b 16381 (j 79823 (b 79823 (c 15 0x21802cb0a32c50d96596592c) (j 131071 (b 131071 (j 149503 (b 149503 (c 1 0xb) (j 242797 (b 242797 p84.result (j 249727 p88.result))))) p89.result)))) (c 4 0xa52c)⟩

private def p91 : Verified (S [5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 6143) :=
  ⟨b 6143 (c 5 0x53b24) (j 8191 (b 8191 (j 15607 (b 15607 (j 131071 (b 131071 (j 262111 p81.result) (j 132071 (b 132071 p82.result p83.result)))) (j 16381 p90.result))) (c 15 0x28a2acb090ecb25964b2c)))⟩

private def p92 : Verified (S [6143,1951,1663,73,61,43,37,31,19,13,11,7,5] 6144) :=
  ⟨cached ⟨[6143,1951,1663,73,43],0,0x53a754d706000000000000,0x53abf87b8188f02d1fa68f⟩ 41 0x407658e10ac41596150596002cb2cb2c445962164b2c9659600e59638c80acb0a46cb2cb2cb0b49856205412cb2cb2cb2cb2cb2072c41c96580852cb25814b2cb25842b2c0ac36592cb03963365814b14b2cb2cb2c44d96056592c6dcb2c2510e5965965964b2c04841cb2cb25964b2c⟩

private def p93 : Verified (S [1048573,524287,262111,249727,131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[1048573,262111,249727,131071,12553,1663],1,0x1f3178b48d15b8755aca8e668440000000000000000000000000,0x1f3178c72001a81b95cbf0b27f8e54a9aa6ef1b795c116a60d77⟩ 21 0x142c694b2c2e40e4b1c06cb2c56596596242c961b1102cb2c02c0a596052c51596596036036580296586cb258e59658e1525882b2c965841b2c06c214b2cb2c02c0acb02962965964b2c⟩

private def p94 : Verified (S [524287,262111,249727,131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[524287,262111,249727,131071,12553,1663],1,0x1f317c9abca9100a7ccbde0000000000000000000000000,0x1f317ea067bfbb8f88f6da60c8807a41c15b45f8b2dfb83⟩ 32 0x2905659604e2562b12b08365801964b2cb1c52596384a96592cb2cb2c96348596036288cb2c52cb2c32c72cb2c49052cb0902c965841b2596596592cb0b22cb01b2cb1cb2c⟩

private def p95 : Verified (S [249727,131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 262112) :=
  ⟨c 18 0x50b124acb2c49246cb2cb2cb1241d965965964⟩

private def p96 : Verified (S [131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 249728) :=
  ⟨c 25 0x53b224ac5658858e24e592c71052cb2c86cb2c4e1b2cb1a361b2cb2cb2c⟩

private def p97 : Verified (S [131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 196583) :=
  ⟨b 196583 (c 12 0x856448836596592c) (j 249727 (b 249727 (j 262111 (b 262111 (j 524221 (b 524221 (c 12 0x283b15960645964b14b2c) (j 524287 (b 524287 (j 1048573 (b 1048573 p93.result p94.result)) (c 6 0x14a58ac))))) p95.result)) p96.result))⟩

private def p98 : Verified (S [6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 6278) :=
  ⟨j 8191 (b 8191 (j 12553 (b 12553 (j 79823 (b 79823 (c 11 0x82ecb2206cb0596162cb2c) (j 131071 (b 131071 (j 196583 p97.result) (c 11 0x14507659658ac))))) (c 12 0x1281b2c06cb258c396584956596592c))) (c 1 0xb))⟩

private def p99 : Verified (S [1951,1663,73,61,43,37,31,19,13,11,7,5] 6278) :=
  ⟨c 38 0x141589ab2cb039621642ac4105659624d326072c52cb2cb2c96596592cb0c21cb1cb2c0e58e4b2cb2cb2cb2c⟩

private def p100 : Verified (S [1951,1663,73,61,43,37,31,19,13,11,7,5] 4127) :=
  ⟨b 4127 (j 8191 (b 8191 (j 131071 (b 131071 p74.result p75.result)) (c 6 0x140d92c))) (j 5503 (b 5503 (j 6143 p91.result) (j 6143 (b 6143 p92.result (j 6277 (b 6277 p98.result p99.result))))))⟩

private def p101 : Verified (S [1663,73,61,43,37,31,19,13,11,7,5] 1952) :=
  ⟨c 15 0x25d8ac362000b2cb2c00196596596000d96592c⟩

private def p102 : Verified (S [5503,191,103,61,43,37,31,19,13,11,7,5] 5504) :=
  ⟨c 14 0x20d80596026c965841b2c36585022cb2c96586c⟩

private def p103 : Verified (S [194101,131071,13183,8191,191,103,61,43,37,31,19,13,11,7,5] 194102) :=
  ⟨c 30 0xa400564b2596052c010440b2cb2cb2c96452596072c9659640e592c⟩

private def p104 : Verified (S [335743,262111,131071,13183,8191,191,103,61,43,37,31,19,13,11,7,5] 335744) :=
  ⟨c 24 0x4a61cb0216596248d962164b2c06cb2cb25842965965803964b1cb2c⟩

private def p105 : Verified (S [499711,262111,131071,13183,8191,191,103,61,43,37,31,19,13,11,7,5] 499712) :=
  ⟨cached ⟨[499711,262111,131071,13183,191,43,37],0,0x1d1b0bffed435e0000000000000000000000,0x1d1b126e1e159a8b25736dca31df36541cbf⟩ 39 0x2193620e585b80802cb25800b2c8a596002cb22962b2c5659659659640e580589106cb2c96306c02cb08565801b2cb2cb2596596581c96036392cb2cb2c32c⟩

private def p106 : Verified (S [262111,131071,13183,8191,191,103,61,43,37,31,19,13,11,7,5] 499712) :=
  ⟨cached ⟨[262111,131071,13183,191,61,43,37],0,0x3d12fbcd7c5b0000000000000000000,0x3d13114e49ca7c21284eb0e927b8341⟩ 38 0x20b965893b110acb2cb141603658158e072c44ab1cb0852cb2cb2cb2cb158859140ec964b2cb0396171c501b0296592cb2cb2c0ec0ac0a152c96596592cb039640ac2e4b01b0596596586c01592cb2cb2c⟩

private def p107 : Verified (S [13183,8191,191,103,61,43,37,31,19,13,11,7,5] 72223) :=
  ⟨b 72223 (c 15 0x5972042c1659658d01659600a582cb2cb2c) (j 131071 (b 131071 (j 194101 (b 194101 p103.result (j 262111 (b 262111 (j 335743 (b 335743 p104.result (j 499711 (b 499711 p105.result p106.result)))) (c 5 0x4bb03b2c))))) (c 4 0xb72c)))⟩

private def p108 : Verified (S [8191,191,103,61,43,37,31,19,13,11,7,5] 13184) :=
  ⟨c 15 0xb7630acb2581580d9614a596585292cb0c96584056592cb2c⟩

private def p109 : Verified (S [487,383,103,61,43,37,31,19,13,11,7,5] 488) :=
  ⟨cached ⟨[487,383,103,43,37],0,0x48595e21c000000000,0x4867c7b1e5c07cbb07⟩ 23 0x12e58110ecb2cb1b0a596032580d9259602ac92c215964963802965964b2cb2cb2372584cb0ab08440b2cb2cb2c20592cb2cb024c196596596272cb1468d96596016032c82cb2cb2c⟩

private def p110 : Verified (S [8191,3181,1951,1531,823,383,103,61,43,37,31,19,13,11,7,5] 8192) :=
  ⟨cached ⟨[8191,3181,1951,1531,823],0,0x21d506b0ed4088c800000000000000,0x21d52390acfce7421954fef37bd629⟩ 36 0x2c85602e588d965965963088564b2cb1242cb0596596120cb2c714b0d96590596585a4ecb1b441965965962562454b2cb2c44052cb25960562965810082b2cb25964b2cb2cb2cb227122a596596592c48852cb2cb1000cb2cb2c3659610acb03b2c52cb2c⟩

private def p111 : Verified (S [3181,1951,1531,823,383,103,61,43,37,31,19,13,11,7,5] 8192) :=
  ⟨c 28 0x5a5090acb2581272cb2c48b92cb13041b2cb2cb2cb2c9658424a59658ecb2cb2c⟩

private def p112 : Verified (S [1951,1531,823,383,103,61,43,37,31,19,13,11,7,5] 3182) :=
  ⟨c 30 0x50040b2c96106cb2385590840cb2cb2c0ac0e0765965964b2c814b0396592c0e592cb2cb2c⟩

private def p113 : Verified (S [6121,3181,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 6122) :=
  ⟨cached ⟨[6121,3181,823,61],0,0x27a9163fef90529636580000000000,0x27aaafbbfa178e3ebb4da57c6634a5⟩ 54 0x29b85c0ac4c396344945596102cb00b01b2cb00b01b2c06c36596592c485964b2cb2cb2596596592c21d964b2c08836596584816596188016592cb2cb2cb0c01c9601659659658e441116596589d88816586cb2c2059659659600ecb20b2c⟩

private def p114 : Verified (S [3181,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 6122) :=
  ⟨cached ⟨[3181,3061,823,61],0,0x1a890c760beb23efc0000000000,0x1a8b3a9575f6155397a51733d5d⟩ 31 0x4072cb03b1941106cb2cb2cb1246cb01b0d96589591396442c42c3658a01659603658839658659658ac0e592cb2cb2cb2c⟩

private def p115 : Verified (S [4513,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 4514) :=
  ⟨c 27 0x900d841b2c9024d4b2cb2c441b0d9658a1960564b2cb1c0ac42cb25962965965960025960b2c⟩

private def p116 : Verified (S [16381,12241,8191,6121,5503,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 16382) :=
  ⟨cached ⟨[16381,12241,5503,823,61,37],0,0x668153513fe5a0b6da62bc390000000000000000,0x6681fd81876f336c8e74bca6b5f64d6c71e25045⟩ 35 0x1289b2c9639104029659659607610e58a5965964b2c50a0a59610a596052596596056452cb2c52cb1c0ac0806805658d4365815882965964b2cb2c96596596590072c964b2c⟩

private def p117 : Verified (S [262111,131071,31231,24481,12241,8191,6121,5503,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 262112) :=
  ⟨cached ⟨[262111,131071,31231,24481,5503,823,37],0,0x247f5974c99f1e2c240fcc484fed2800000000000000000000000,0x247f5e66c37cf0760684455daeabab23c2f423a61b1ce3a62c057⟩ 31 0x28052c294b2c28856586cb1196106cb05965815882b2c52cb01b2c40d9658059659659659621621629658a056585c26c8a296196596596592c4a592c⟩

private def p118 : Verified (S [131071,31231,24481,12241,8191,6121,5503,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 262112) :=
  ⟨cached ⟨[131071,31231,24481,8191,5503,823,37],0,0x9201f5e2d5932549ba8d05896c0000000000000000000000,0x92022e2d0ae75bcccf6ac4a79115197d1e18c6e4d5536e89⟩ 40 0x2124acb2c0ac2400a5965965840964b039614a5962692765962b2c440b2cb02b1106c96596052c52cb2cb02b1052cb2c4ec0e580d965814b1cb0d96581d884b2cb0296292c72c362b2c46cb2cb2cb0a2e596592cb2cb2cb1b804b2581496421cb2c12cb2cb2c⟩

private def p119 : Verified (S [12241,8191,6121,5503,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 12242) :=
  ⟨j 16381 (b 16381 p116.result (j 24481 (b 24481 (j 31231 (b 31231 (j 131071 (b 131071 (j 262111 (b 262111 p117.result p118.result)) (c 9 0x5c442b2cb2c))) (c 6 0x126580d92c))) (c 9 0x122c440b2cb2c))))⟩

private def p120 : Verified (S [3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 4513) :=
  ⟨b 4513 p115.result (j 5503 (b 5503 (j 6121 (b 6121 (j 8191 (b 8191 (j 12241 (b 12241 p119.result (c 4 0x852c))) (c 1 0xa))) (c 1 0x9))) (c 9 0x9002b2cb2c)))⟩

private def p121 : Verified (S [1531,823,383,103,61,43,37,31,19,13,11,7,5] 1951) :=
  ⟨b 1951 (j 3061 (b 3061 (c 12 0x40164b0816580d96470591072cb2cb2c) (j 3181 (b 3181 (j 8191 (b 8191 p110.result p111.result)) p112.result)))) (j 3061 (b 3061 (j 3181 (b 3181 (j 6121 (b 6121 p113.result p114.result)) (j 4513 p120.result))) (c 3 0x14ec)))⟩

private def p122 : Verified (S [103,61,43,37,31,19,13,11,7,5] 257) :=
  ⟨b 257 (c 16 0x25d90204cb2cb2c76102cb0906c965964b2c) (j 383 (b 383 (j 487 (b 487 p109.result (j 823 (b 823 (j 1531 (b 1531 (j 1951 p121.result) (c 4 0x952c))) (c 9 0x8413b2cb2c))))) (c 13 0x58b10b10b14b2c72cb19b2c)))⟩

private def p123 : Verified (S [103,61,43,37,31,19,13,11,7,5] 191) :=
  ⟨b 191 (j 5503 (b 5503 p102.result (j 7621 (b 7621 (c 7 0xa72c0a592c) (j 8191 (b 8191 (j 13183 (b 13183 (j 72223 p107.result) p108.result)) (c 1 0xb))))))) (j 257 p122.result)⟩

private def p124 : Verified (S [15583,9397,8221,8191,4111,1663,487,257,127,61,43,37,31,19,13,11,7,5] 15584) :=
  ⟨cached ⟨[15583,9397,8221,8191,1663],0,0x3571e8e19f1ddbc013fb80000000000000000,0x3572c200eae810220287b239e2075014e9771⟩ 31 0x12897634559658558e1b2c02586c0ecb2cb2cb2c09052cb2cb1202c001b2cb2cb1d86cb2c0ac705964b2c49052cb2cb1c42cb2c401b2cb0836582cb0b960b2c1658acb0802cb2c214b2c0a58acb2c361b2cb1076589586cb2c⟩

private def p125 : Verified (S [9397,8221,8191,4111,1663,487,257,127,61,43,37,31,19,13,11,7,5] 15584) :=
  ⟨cached ⟨[9397,8221,8191,1663,487],0,0xe0c110d9160af81dc4000000000000000,0xe0c853350fb9085449007280999ff65af⟩ 26 0x50412094b25965963643b2c962205960b2cb2cb2c0d449056592cb0cb2cb2c0ec28b96592c205964b2c2c0b1282cb2c964b2cb2cb2c⟩

private def p126 : Verified (S [1663,487,257,127,61,43,37,31,19,13,11,7,5] 4111) :=
  ⟨b 4111 (j 8191 (b 8191 (j 8221 (b 8221 (j 9397 (b 9397 (j 15583 (b 15583 p124.result p125.result)) (c 6 0x205804b2c))) (c 12 0x141588052cb2cb2c))) (c 1 0xb))) (c 1 0xa)⟩

private def p127 : Verified (S [1048573,524287,131071,24481,16381,15583,12241,8191,6361,6121,3181,3061,1663,1531,487,383,127,61,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[1048573,131071,24481,16381,15583,6361,1663,127],0,0x26bd32a2f3d40f0b188d3baea93d6934105e6360000000000000000000000000000,0x26bd344b7920b862e4b6758bb6b163371993fa17c518318ae02b794e74288940c13⟩ 32 0xb20d9658638a29629659658c3b2c414b2c80d8259658e2714204b2c06c12cb2596596096596289d89281586012c36596592cb2c514b2c96156280d801b2cb25964205961b0d9659610a592c9638a036052cb25961564b2c⟩

private def p128 : Verified (S [524287,131071,24481,16381,15583,12241,8191,6361,6121,3181,3061,1663,1531,487,383,127,61,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨c 20 0x52215962414b2c96596581d853964b120a596592cb2c70a482b2cb2c96368052c96596592cb2c⟩

private def p129 : Verified (S [15583,12241,8191,6361,6121,3181,3061,1663,1531,487,383,127,61,43,37,31,19,13,11,7,5] 16381) :=
  ⟨b 16381 (j 24481 (b 24481 (j 131071 (b 131071 (j 524287 (b 524287 (j 1048573 (b 1048573 p127.result p128.result)) (c 1 0xb))) (c 1 0x9))) (c 2 0x54))) (c 1 0xa)⟩

private def p130 : Verified (S [6361,6121,3181,3061,1663,1531,487,383,127,61,43,37,31,19,13,11,7,5] 6362) :=
  ⟨j 8191 (b 8191 (j 12241 (b 12241 (j 12721 (b 12721 (c 8 0xa8a4b1876592c) (j 15583 (b 15583 (j 16381 p129.result) (c 3 0x10ac))))) (c 8 0xa86012cb2c))) (c 1 0xb))⟩

private def p131 : Verified (S [1531,487,383,127,61,43,37,31,19,13,11,7,5] 1663) :=
  ⟨b 1663 (j 3061 (b 3061 (j 3181 (b 3181 (j 6121 (b 6121 (j 6361 (b 6361 p130.result (c 9 0x8042b2cb2c))) (c 1 0xb))) (c 10 0x4901cb2cb2c))) (c 1 0xa))) (c 7 0x532ecb2c)⟩

private def p132 : Verified (S [127,61,43,37,31,19,13,11,7,5] 383) :=
  ⟨b 383 (j 487 (b 487 (j 975 (j 1117 (b 1117 (c 24 0x402839620ac488564b2cb2cb2cb2cb2c) (j 1531 (b 1531 (j 1663 p131.result) (c 1 0xa)))))) (c 4 0xb164))) (c 7 0x29ab2c72c)⟩

private def p133 : Verified (S [127,61,43,37,31,19,13,11,7,5] 257) :=
  ⟨b 257 (j 487 (b 487 (j 1513 (j 1663 (b 1663 (j 3327 (j 4111 p126.result)) (c 3 0x166c)))) (c 1 0xa))) (j 311 (b 311 (c 2 0x5c) (j 383 p132.result)))⟩

private def p134 : Verified (S [61,43,37,31,19,13,11,7,5] 73) :=
  ⟨b 73 (j 1031 (b 1031 p72.result (j 1117 (b 1117 p73.result (j 1663 (b 1663 (j 1951 (b 1951 (j 4127 p100.result) p101.result)) (c 14 0x28d86c48d961b10005965964b2c))))))) (j 103 (b 103 (j 191 p123.result) (j 127 (b 127 (j 191 (b 191 (c 17 0x14ac6ecb08b11014b2cb2cb2c2e5964) (j 257 p133.result))) (c 5 0x28582c)))))⟩

private def p135 : Verified (S [4127,127,103,73,43,37,31,19,13,11,7,5] 4128) :=
  ⟨c 24 0x2d802cb2cb029658e0b1c965815891b10765884b2cb13b00b2c42cb2cb258acb02560b0596582c⟩

private def p136 : Verified (S [4943,127,103,73,43,37,31,19,13,11,7,5] 4944) :=
  ⟨c 27 0x2cbb01b2cb0872cb2c0ac02cb1180d88396352cb2c30d965965854b2cb01b03b2596591064596582cb2c⟩

private def p137 : Verified (S [131071,18541,5503,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[131071,18541,5503,103,31],1,0xb7b40fa845f000000000000000,0xb7b44d44392f29913773962a19⟩ 32 0x285885898b2c76581cb2c6d8560b2c64288d82cb2cb2cb02b1c72c963b2cb25965814b1072cb012ac964b1422c713b2596596029806cb25964b2cb2cb2c4ac4ec29352cb2cb1c414b2c84021cb2cb2c965965962162b2cb25882965800165965890b2c36402c162b1c0ac0acb2c52c96596052cb14b2c⟩

private def p138 : Verified (S [18541,5503,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨c 24 0x29cb0bb234ec4d596396581140d96596592cb1c0a5963814b2c42c72c3658059659659605600a59658ec2acb2c⟩

private def p139 : Verified (S [19157,5503,127,103,73,43,37,31,19,13,11,7,5] 19158) :=
  ⟨c 21 0x24801d965964b0c00172cb2c6e596596436582c⟩

private def p140 : Verified (S [26161,5503,127,103,73,43,37,31,19,13,11,7,5] 26162) :=
  ⟨cached ⟨[26161,5503,73,31],1,0x819954b093880000000000,0x819a4661167c32a5ac53b3⟩ 25 0xa76249cb2cb1c21cb159659658880ecb2cb2c41580596586581032cb2c3659610d4b2cb2c49052cb2c4858859638159617659620159659659658e2b1ab158ac4ac161b18b0582cb259658ac62c42c365882b259630acb10b20563962b2cb2cb2c⟩

private def p141 : Verified (S [5503,127,103,73,43,37,31,19,13,11,7,5] 26162) :=
  ⟨cached ⟨[5503,127,103,73,31],1,0x144a574640000000000,0x144aaff1ec2c10e4b23⟩ 28 0xb161b058cd82cb12b0d8ac2ac32cb2c1622ac9658c0b2c0ac01592cb2cb02b2251449a102b2cb2c96588812c9659607258a586cb2cb2cb2c⟩

private def p142 : Verified (S [5503,127,103,73,43,37,31,19,13,11,7,5] 18541) :=
  ⟨b 18541 (j 79103 (b 79103 (c 1 0xb) (j 95231 (b 95231 (c 9 0x86c0b2cb2c) (j 131071 (b 131071 p137.result p138.result)))))) (j 19157 (b 19157 p139.result (j 26161 (b 26161 p140.result p141.result))))⟩

private def p143 : Verified (S [6428671,524287,131071,13183,6143,127,103,73,43,37,31,19,13,11,7,5] 6428672) :=
  ⟨c 18 0x52b1036596206cb2c004b2c161b2c004b2c96246c52c961b2c4e580d9258a386cb11b2cb2c⟩

private def p144 : Verified (S [8126401,524287,131071,13183,6143,127,103,73,43,37,31,19,13,11,7,5] 8126402) :=
  ⟨c 24 0xa56380cb2cb10165901b2c51396352c3658acb2c32cb181659099658a58a4b2c488364b2cb258ac⟩

private def p145 : Verified (S [524287,131071,13183,6143,127,103,73,43,37,31,19,13,11,7,5] 8126402) :=
  ⟨cached ⟨[524287,131071,13183,6143,127,73,43,31],0,0x48e76340e0000000000000000000000,0x48e7644d76c79ec96ba6d6d256816dd⟩ 24 0x14ac6ecb10b11b2c6ac4acb2cb1396351056180d965804b2cb2cb2cb1bb1852cb13365965893b2c48032c9659658907259658958a5965882b2c4e012cb2c01d9659607658659658da44d96596585cb0296156102c960164b2cb2cb02961b0812cb2cb14722562562561b2cb25961b2cb2c⟩

private def p146 : Verified (S [131071,13183,6143,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨c 22 0x14e591a16581cb2c96341cb2c40d96581d8a5960764480b2c8a58acb2cb2cb01b14b2c⟩

private def p147 : Verified (S [13183,6143,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[13183,6143,127,73,43,31],0,0x48e76340e0000000000000,0x48e791de2d64020a0a16dd⟩ 21 0x218b2c361400b2cb2c02c4ac6e58dd8ac02592cb2c365965885860b2c685962362b0296382cb25962363405965964b2c6acb2c⟩

private def p148 : Verified (S [18541,6143,127,103,73,43,37,31,19,13,11,7,5] 18542) :=
  ⟨c 36 0x856441590a4890acb259659638542ec70902cb25841b2c96596596252c8a2361b2cb2cb1216592cb2cb2c964⟩

private def p149 : Verified (S [24571,6143,127,103,73,43,37,31,19,13,11,7,5] 24572) :=
  ⟨cached ⟨[24571,127,103,73,43,31],0,0x87e057829f000000000000,0x87e1e771b117e6ac1f1dd1⟩ 22 0x25580d96056589272cb2c243b2596588106cb2c805842b2c0a592cb2cb2cb2072c8058ec565960488b2cb2c02c36586c405964b2c⟩

private def p150 : Verified (S [6143,127,103,73,43,37,31,19,13,11,7,5] 24572) :=
  ⟨cached ⟨[6143,127,103,73,43,31],0,0x16a6558400000000000,0x16a6d498b0227d933a3⟩ 30 0x2d28059658885659612824ecb2cb2cb2c21d92c09152cb2cb2588a06596192cb01b2cb2cb2cb0a961615965908764b1b48cb2cb2cb2cb02b206439612dc360365965898b00b2cb2cb2cb2cb0cb2cb2c⟩

private def p151 : Verified (S [6143,127,103,73,43,37,31,19,13,11,7,5] 13183) :=
  ⟨b 13183 (j 131071 (b 131071 (j 524287 (b 524287 (j 6428671 (b 6428671 p143.result (j 8126401 (b 8126401 p144.result p145.result)))) p146.result)) p147.result)) (j 18541 (b 18541 p148.result (j 24571 (b 24571 p149.result p150.result))))⟩

private def p152 : Verified (S [12553,6277,127,103,73,43,37,31,19,13,11,7,5] 12554) :=
  ⟨cached ⟨[12553,127,103,31],1,0x46ef265c5ca4a000000000,0x46ef522c0a7e57a287dfd9⟩ 37 0x52165891b05965885883b2c72c52cb10b0589016589ab1450596592c562365965850b2cb0d965962160b058e252cb10165962165885960365964605962161160b00b2c1636559658ac02cb2c02cb2cb2cb03961b1cb2c094b2cb11b1c5658e23659630acb0002cb2c7659630acb258ec62cb2c⟩

private def p153 : Verified (S [6277,127,103,73,43,37,31,19,13,11,7,5] 12554) :=
  ⟨cached ⟨[6277,127,103,31],1,0x1724cb8c21000000000,0x172552ab9ac3af87c51⟩ 29 0x146c36236102cb2c605960042b2cb2cb0296006cb2cb2cb0d895883965842b2cb2c702b03b2cb2c49d8ac5658858d94a596596402c86cb2cb029658e388836592c40592c48d960b2cb2c56585276422cb2cb2cb1cb2c0acb2c⟩

private def p154 : Verified (S [210943,131071,9343,7873,127,103,73,43,37,31,19,13,11,7,5] 210944) :=
  ⟨cached ⟨[210943,131071,9343,7873,43],1,0x1aa4857ae7a1a800000000000000000,0x1aa488eef5fd707e6e958d788f1ca63⟩ 22 0x14ac68d964b158c006cb25965814b0596201d92cb2c4ac80196596116032cb1132cb2c52c06586580d96584d84d8059659624a002cb2cb2cb2c42c46596136036426cb2cb019658a0164b2cb2c⟩

private def p155 : Verified (S [131071,9343,7873,127,103,73,43,37,31,19,13,11,7,5] 210944) :=
  ⟨c 30 0x16ac1624acb1249336016036592cb2cb2cb1149c454b2c965840b2c80580d964b259659659620acb02b2cb15964⟩

private def p156 : Verified (S [7873,127,103,73,43,37,31,19,13,11,7,5] 9344) :=
  ⟨cached ⟨[7873,103,73,43],1,0x1d0700c2eb000000000,0x1d07e7ab79d89b5b01d⟩ 31 0x2c582c36256120592cb2cb1296256056588c16596585d81c96592c4e00e59659658515618159659638158ecb1296296588956102c964b2cb08b1592c2ac96596596056016580d96596221172cb2c965843b2cb03964b2c⟩

private def p157 : Verified (S [786431,524287,63487,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 786432) :=
  ⟨c 14 0x14ac441b2cb2c41496589012cb2cb2c0a592c⟩

private def p158 : Verified (S [524287,63487,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 896928) :=
  ⟨cached ⟨[524287,63487,9343,8191,127,103,43],1,0x215eba52fa000000000000000000000,0x215ebddde3762ce6588bc41823e89dd⟩ 32 0x162c362163b10b2c4acb158ac0e586cb0d8158059625659658858ec560b08b2c6a5962b1b961b2c51225592cb25960165962162160b14b2c76032cb1c02c405965805961b2596240cb2c96152c36596152c4acb2c4c592c495960b2c70cb2c0a596588832c365961b2c26c0ac2e596591496580592cb2c⟩

private def p159 : Verified (S [524287,63487,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699007) :=
  ⟨b 699007 (c 17 0x292160b2cb1d8e28c2b2596596046cb2c52c) (j 780287 (b 780287 (c 8 0x290565964) (j 786431 (b 786431 p157.result (j 803497 (b 803497 (c 12 0x142c16256052596591016592c) (j 896927 (b 896927 (c 17 0xb86c49106cb2cb2c514365961b2c) p158.result))))))))⟩

private def p160 : Verified (S [63487,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨c 20 0x2c29658e581cb0902cb259658e152cb2c090b2cb10165962b2c0e216432cb2c561b05960041964b2cb2c⟩

private def p161 : Verified (S [66047,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 66048) :=
  ⟨c 16 0x109446c96596002cb2c42c9604acb1d882b2cb2c⟩

private def p162 : Verified (S [79103,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 79104) :=
  ⟨c 24 0x169d81d9658439638d052cb2cb2cb2c46c4ac961564b2c61c8191643659659658024e59658e59658e4b14b2c⟩

private def p163 : Verified (S [95231,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 95232) :=
  ⟨cached ⟨[95231,9343,8191,127,103,43],0,0x641c2ef8ee0000000000000000,0x641c688fab6452364cad408223⟩ 27 0x5a161b2c8c589cb02b2c02cb2c42c16242c52c095908365841b2cb2592cb2cb2cb1bb138d592cb0d86cb22564b2c512b0b9658a1364b2cb2c⟩

private def p164 : Verified (S [131063,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 131064) :=
  ⟨cached ⟨[131063,9343,8191,103,31],0,0x89c70bbe347400000000000000,0x89c774ec201b59771806204f3b⟩ 35 0x291005965965843b2c0e58115658e432cb2cb0252c46cb01b2cb129640acb2cb2cb0c004b2c16584ab080e592cb2cb01b2cb2c01d890b19b2c963494b2036006cb2c96596282cb110920ac26cb25965965964b2cb2c0859658ca76406cb2cb10b2c402441b2cb2cb2cb259624422ec20d965965965964b2c⟩

private def p165 : Verified (S [156971,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 156972) :=
  ⟨c 20 0x14924ecb2cb1056202cb2cb2cb2240596596149106cb2cb2c480b2c960763b2c4e5965962b2c⟩

private def p166 : Verified (S [210943,195071,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 210944) :=
  ⟨c 21 0x290725962480b2cb2c402b0c06cb2cb2c4ac855860b2c02c80592cb2cb2cb2c72c⟩

private def p167 : Verified (S [253951,195071,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨cached ⟨[253951,195071,131071,9343,8191,103,43],0,0x6353f69afc2400000000000000000000000,0x6354076e8bc2b28dad0c621c58e61099023⟩ 38 0x17138829628acb2580d80cb2cb2cb2c52c4ec49d89396589cb1406c12cb2cb2cb1b489b2cb2c51036586032c10052c9659604a252cb2c96586cb2cb1c365965962482b11b2cb2cb0a962712964b2cb1c71cb01b2cb01b2cb1396152c40cb2c004b2596596150cb2cb1c965965964b1345c96596592c⟩

private def p168 : Verified (S [195071,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨cached ⟨[195071,131071,9343,8191,103,43,31],0,0x19a20e177ae00000000000000000000,0x19a2190c8da0d6c1ae66b9f046ecfdd⟩ 30 0xb68a96596245a9659659658d076202cb2392cb2c565960362b1a5658e22ecb122acb2c401964b2c52cb2c50d825965964b1c49052cb2c42cb2cb25880b2c8dd92cb2c⟩

private def p169 : Verified (S [7698631,4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 7698632) :=
  ⟨c 16 0x24bb109638d1b2c96596288836596589592cb2c⟩

private def p170 : Verified (S [205695487,33554167,8126431,4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 205695488) :=
  ⟨c 13 0x51b1c56584d81596056036588d9659605603658e1b0596032cb2c⟩

private def p171 : Verified (S [260045791,33554167,8126431,4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 260045792) :=
  ⟨cached ⟨[260045791,33554167,3145327,524287,9343,127,103,43],0,0x2338d58177d943c39e75d0625d792b972116be00000000000000000000000000000000,0x2338d583c54aa7bfe3caed77c58b14603d5adcccb5d710e1d8caf36a3356e1537f8393⟩ 23 0x16cd962b11b0d8c2b2c02cb2c2059659620acb0296112c0ac4ec904b2cb2cb2c02c064b2c5159658a072cb105658a0562b2c36596152c52c405962825964b2c52c2ec28592c52cb02b14b2c62592cb2c500b2580592c0ac52cb2c⟩

private def p172 : Verified (S [33554167,8126431,4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 260045792) :=
  ⟨c 20 0x2958e58da56596246cb19b1206cb2c06cb2cb2c96366cb22881b2c12cb14b01b2cb2c⟩

private def p173 : Verified (S [8126431,4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 33554168) :=
  ⟨c 16 0xb882b0596585d82c8a0160365814b0d96580cb0cb2cb2c⟩

private def p174 : Verified (S [4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 8126432) :=
  ⟨c 19 0xa48296596581d8a289d92596580cb2cb1136584d8e4301b2c3659658a392cb1cb2c⟩

private def p175 : Verified (S [3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[3145327,524287,253951,131071,9343,127,103,43],0,0x9620b1ea012f923cf8000000000000000000000000000,0x9620b5d706e169cc3c2748875aaa342430b64b139c89b⟩ 29 0x2958924acb2cb1396350b4a596280d86cb02961b2cb2c7259659659624e596052c60b964b2cb1472cb2cb1c612240b2c965964b14b2cb2c⟩

private def p176 : Verified (S [524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3145328) :=
  ⟨c 30 0x2d58924acb2cb1b4a284016592c02c86cb0872cb2cb2cb1036586cb2cb2c49a703b0d965965882b2c52cb2cb2c⟩

private def p177 : Verified (S [524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3145327) :=
  ⟨b 3145327 (j 4194271 (b 4194271 (j 7698631 (b 7698631 p169.result (j 8126431 (b 8126431 (j 33554167 (b 33554167 (j 205695487 (b 205695487 p170.result (j 260045791 (b 260045791 p171.result p172.result)))) p173.result)) p174.result)))) p175.result)) p176.result⟩

private def p178 : Verified (S [196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨cached ⟨[196583,131071,9343,127,103,43,31],0,0x19d4eadcc3ab8000000000000000000,0x19d4f5f8aae0dfe570f1c069a22ce95⟩ 36 0x142c4ac565885814b144e4b0d96588396592cb2c093091500b0392cb09b0d9639659659658a5965891b2c41cb2c96592cb2c⟩

private def p179 : Verified (S [196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 196584) :=
  ⟨j 210943 (b 210943 (c 14 0xa41d8a4b2cb1a96149d81d964b2cb2c) (j 253951 (b 253951 (j 507901 (b 507901 (c 14 0x29c3658c2b2c5628a292cb1c965964) (j 524287 (b 524287 (j 2789585 (j 3145327 p177.result)) (c 9 0x2558e588396592c))))) p178.result)))⟩

private def p180 : Verified (S [507901,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨cached ⟨[507901,210943,131071,9343,8191,127,43],1,0x3406c2d1810ddd6a000000000000000000000000,0x3406c63bda839e66dc50afdfa7dfb0c6a497fd97⟩ 29 0x521658ac0a592c4ac96268d882b2c965961562561b2596342cb220ec961404b2c962210365964b2c96296032c22cb2cb2cb129620ac32c36596292cb2c⟩

private def p181 : Verified (S [11184127,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 11184128) :=
  ⟨c 18 0x5296285596106596581590a504b2cb2c240965965884b03b0cb1586cb2cb2c⟩

private def p182 : Verified (S [12189647,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12189648) :=
  ⟨cached ⟨[12189647,1048447,524287,210943,131071,9343,127,43],0,0x2703d9f48fe15fbc4f840000000000000000000000000000000,0x2703da0681c65beace7789e996bcc23f0fae04fd931b42669cd⟩ 26 0x282964b107658ac2ec2e4b2c2159258e200d960361b2cb2c000b2cb2c014b25814b2582596596288906cb2cb0cb0806cb2582596596592c⟩

private def p183 : Verified (S [12855967,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12855968) :=
  ⟨cached ⟨[12855967,1048447,524287,253951,210943,131071,127],1,0x2925d0a899a34372b8c80000000000000000000000000000000,0x2925d0be76158c8e0230bdbc9ddf8fddd6111d0491bbb255c3d⟩ 32 0x29296586c48596452cb10b10b2c02cb14b13961b0036592cb058a056136596076136596052c2d12e592cb2c965865962361965898b0d8e5965814b03b2580d8e4b2cb19b2cb2c⟩

private def p184 : Verified (S [32505727,16777183,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 32505728) :=
  ⟨cached ⟨[32505727,16777183,1048447,210943,131071,9343,127,43],1,0x680a38358c5ccf55b4213ad4000000000000000000000000000000000,0x680a3856dbb3894d9dbf95e68ee40a43d29d5ee7a7d400a690e031d83⟩ 27 0xb56441cb2c12cb1b92c72c698b2cb0b96590296396596589586c49596402c962442b2c96592cb1488cb2cb12964b1420d92c36592c4e58ac0ac50812cb2cb01b2cb1a16580d96388d825962814b2c9658e406c9658858ac965962560b1272cb1292c2ec160b25964404b2596012cb2cb2c⟩

private def p185 : Verified (S [16777183,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 32505728) :=
  ⟨c 18 0x168596356252c72cb2c2ac62c8c812c96592cb2c51012cb0d92c40cb2c36580d8a1b2cb2c⟩

private def p186 : Verified (S [1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 11184127) :=
  ⟨b 11184127 p181.result (j 12189647 (b 12189647 p182.result (j 12855967 (b 12855967 p183.result (j 16776191 (b 16776191 (c 10 0x5106580cb2cb2c) (j 16777183 (b 16777183 (j 32505727 (b 32505727 p184.result p185.result)) (c 8 0x14ac71596116012cb2c)))))))))⟩

private def p187 : Verified (S [11184127,1048573,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 11184128) :=
  ⟨c 17 0x952c455962881b2c965840b01b2c965880b2c02c0e4b2cb009609658958ac46c72cb04b2cb2c⟩

private def p188 : Verified (S [12189647,1048573,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12189648) :=
  ⟨cached ⟨[12189647,1048573,210943,131071,9343,8191,127,43],0,0x27050d3c7e86c1f6333e1000000000000000000000000000000,0x27050d4e842e2d49ea5f74d4cad4994dbf45082983fa6ee49e7⟩ 30 0x5052c9624ecb158dd854965854b1056591202c36596052c96392cb2c0a5882b04b2c0a592cb10362b2c0a592cb2cb1470012cb0032cb2cb00365801965965965964b010acb24b00b1042cb2cb1cb1c0acb2c52cb2c⟩

private def p189 : Verified (S [12855967,1048573,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12855968) :=
  ⟨cached ⟨[12855967,1048573,253951,210943,131071,8191,127],1,0x292714bc85725bd12ee32000000000000000000000000000000,0x292714d276d2b46cc6831dd49ace52636358d5dd98957537937⟩ 29 0xa0a5961b02b0396581d849065965965964b10b10b2c760b0589582c162b158a29609609658058a5865961b0d962162b1588d8acb1456586c42c162b25960160b02b0d86cb02b05960b13b258a596052c28832cb14b2596586cb2c⟩

private def p190 : Verified (S [1048573,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12855968) :=
  ⟨cached ⟨[1048573,253951,210943,131071,9343,8191,127,43],1,0x35b46d26fbdc4eb500000000000000000000000000000,0x35b46d89b480bc56195ac040e977c62e585d7517f4269⟩ 35 0x2e3b12b02b2c46cb2c49b88102c0059659658e106cb01b0d960360365861b2c10d96596596592cb2596116012cb2c46c21d805814b2c96596588856280d86cb2c06c025964b2cb2c⟩

private def p191 : Verified (S [524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[524287,253951,210943,131071,9343,8191,127,43],1,0x35b473dd8a580000000000000000000000000000,0x35b4779b8aede662b48d421b65dce947c41ae9dd⟩ 25 0x2dc36585cb2c492b2cb2c72c6d10acb2c493b2402582596596072cb2cb2c96256272cb130acb2c4ac0e4b03964b2cb12b1cb0d9628e402c365814b158acb2c02c06cb0d96596052c6cb9659603610ecb2c960362514b2cb19844b2cb2cb01965963454b2c96180d965882b2c12cb2cb2c⟩

private def p192 : Verified (S [699007,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699008) :=
  ⟨cached ⟨[699007,253951,210943,131071,9343,8191],1,0x479a26ba4e827380000000000000000000000000,0x479a2df4477565ca69458bca3074f1187f9f395d⟩ 29 0x14a58e252c414b10525965841b25965965814b1036582cb2c2acb1241d964b2c44902c96580d9659658e585106596592cb2cb1a0a584cb2c32cb2c5140e592c36596585052cb2c21592cb2c⟩

private def p193 : Verified (S [780287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 780288) :=
  ⟨c 18 0x21c4e29658e40658c2b2c9659659612a2b2cb2c⟩

private def p194 : Verified (S [786431,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 786432) :=
  ⟨c 21 0x25272cb2256252c4a5914b2c50b964b2cb0ab2240592cb1452cb2cb2cb11510364460965960b2cb2cb2c⟩

private def p195 : Verified (S [803497,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 803498) :=
  ⟨c 21 0x53b125658e588586c682964325965895901b259658a2562b2c46cb2cb2c⟩

private def p196 : Verified (S [253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 803498) :=
  ⟨cached ⟨[253951,210943,131071,9343,8191,127,43],1,0x6b68e7bb14b000000000000000000000000,0x6b68fca4357053737388f2a7ea0ecfd1623⟩ 38 0x2858858e2b2c45cb2596585129052cb2cb2cb0396260d86cb2c4d260d841b2cb2c964b2cb20564815965965892241b2cb2cb009659624ac96052c892b2c70bb25960b2cb13841b2596580cb08214b1286c36596592cb2c48b26cb2cb2c96592c41d964b2cb2cb2c⟩

private def p197 : Verified (S [253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524287) :=
  ⟨b 524287 (j 1048447 (b 1048447 (j 11184127 p186.result) (j 1048573 (b 1048573 (j 11184127 (b 11184127 p187.result (j 12189647 (b 12189647 p188.result (j 12855967 (b 12855967 p189.result p190.result)))))) p191.result)))) (j 528383 (b 528383 (c 14 0x2dc8d2b05961215965964b2c) (j 699007 (b 699007 p192.result (j 780287 (b 780287 p193.result (j 786431 (b 786431 p194.result (j 803497 (b 803497 p195.result p196.result))))))))))⟩

private def p198 : Verified (S [524221,262111,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222) :=
  ⟨c 18 0xa5615658ac495962405964b1ab2cb0296596256106cb2592c⟩

private def p199 : Verified (S [524287,262111,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨cached ⟨[524287,262111,210943,131071,9343,127,43,31],1,0x376e37f9b9355800000000000000000000000000,0x376e3c4883578958afb2b20b0947e24da548857d⟩ 26 0xb562b1589cb1cb2c52c713b120acb2cb2c42c0ac0a5965880b2c06cb04b2c40392c9658658e180586cb2c96596052cb2c42c163160b2c4858acb2c4ac564b10b0d8c1b1d964b11b2c0a5965892b1596442c96216256396592c9639600a592cb2c4e4b18362b2c8a596306c56592c40d96472cb2c⟩

private def p200 : Verified (S [262111,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨c 18 0xa162b11b2c4a596252cb0296589588072cb183659659628a59658ac⟩

private def p201 : Verified (S [262127,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262128) :=
  ⟨c 14 0x929052cb2cb2c401b2cb10361b2cb10361b2cb2c⟩

private def p202 : Verified (S [338581,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 338582) :=
  ⟨cached ⟨[338581,210943,131071,9343,8191],1,0x8f344d749d04e7000000000000000000000,0x8f3472927217a3fa6da07c3d1e9f2f13fa1⟩ 29 0xb7639625634e59646a59658958ac614b2c06cb2c293b2c962841b2c3659618e596256448d964b2cb1c5090ecb259659638a05614ac96592cb2cb1a29c32cb2cb2c9620e5964b2c⟩

private def p203 : Verified (S [210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 338582) :=
  ⟨cached ⟨[210943,131071,9343,8191,127,43,31],1,0x1bb7f9bcaa800000000000000000000,0x1bb8064959bc4db9be42c24d13b49dd⟩ 33 0x2d58ac36316582c6858d596589396596346c48596052cb2cb2c49cb2c4a28e4b2cb2cb1252cb135159659658d251d9659658d2b1a16585452cb2cb2c4e2042b2cb1036581584a965964065965965842564b2cb2cb2c4a38a4b2cb2cb090acb2cb2c⟩

private def p204 : Verified (S [210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨j 262111 (b 262111 (j 338581 (b 338581 (c 8 0xa8e0564b2c) (j 524221 (b 524221 p198.result (j 524287 (b 524287 p199.result p200.result)))))) (j 262127 (b 262127 p201.result (j 338581 (b 338581 p202.result p203.result)))))⟩

private def p205 : Verified (S [54001663,524221,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001664) :=
  ⟨cached ⟨[54001663,524221,507901,131071,9343,127,43],1,0x6806eae219ff4c97ef312aa8000000000000000000000000000,0x6806eae3e865436e62eb08637a8521bc741440f0bfcc4ce4725⟩ 34 0x2d58ac1625658cd8e582c42c40bb2c9610ac16596596372c72cb08761b2cb1450d8acb2cb12964162160b058a596589ab2c06c76281cb2cb2c56581d92c02c3638e386cb2c0a592cb2c29592c06c9658ec⟩

private def p206 : Verified (S [306151423,67108351,524221,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 306151424) :=
  ⟨cached ⟨[306151423,67108351,524221,507901,127,103,43],1,0x937059f161d99cb29817cd254496300000000000000000000000000000,0x937059f4cf0c843f3a73fa24a42624b300ff3f130faed06d819e38eedb⟩ 32 0x5ab10b1cb14414b0b965965965814b10b2386cb2cb0b963904b1172cb1cb1588196592cb2cb140a580d965804b14b2c06cb0872596596372cb0096586c614b2cb0d86c⟩

private def p207 : Verified (S [67108351,524221,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 306151424) :=
  ⟨cached ⟨[67108351,524221,507901,9343,127,103,43],1,0x81467ade00b0c654dbd4c0b23a0000000000000000000000000,0x81467ae8176a055168e0137e135ea7ec3da1060639cfc749125⟩ 36 0xb42cb1582c360b18b0d962b1582c4ac5625658ac0ac0acb02b0296596056596136056056596586c41d96056596106cb2c0ac0a596036596056052cb00b2cb00b25962561b00b2580d92cb0ab0d90d960364b01b00b2c20d96592c⟩

private def p208 : Verified (S [799014911,54001663,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 799014912) :=
  ⟨c 15 0x5256272cb258d58ac70d8acb1b26cb2c8158a596592c⟩

private def p209 : Verified (S [805304831,54001663,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 805304832) :=
  ⟨cached ⟨[805304831,54001663,507901,262111,131071,9343,127,43],0,0x1381ea8a0a5166e011c63b07c0000000000000000000000000000000000,0x1381ea8a0d1ba2d486fc5501c2d000634c91c96ea5640b559da2f727d89⟩ 27 0x142c1639624e5961b0ab2c0ac962800b2c961b2cb1c719b2c8259619658e34ac681b2cb11b2cb2c4559632a5962b11b2cb2cb13b2c41cb259628acb0ab00965850b258a052cb25960561b2cb2c⟩

private def p210 : Verified (S [54001663,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 805304832) :=
  ⟨cached ⟨[54001663,524287,507901,262111,131071,9343,127,43],1,0x680a4536d503a9f629600000000000000000000000000000000,0x680a45390ec6a2214853f9c5654de2d81bae9a4483ac03ab877⟩ 31 0x14ac56256582c562162b058858acb1012cb2c42c20d96016596391cb2cb14b1c12cb2c490b2cb142149659658903659627658d4b0b9610ec96589032cb2c96585d92c025914b2cb2cb11962561b2cb12b10b058ec29d960b1d85592c40596386c26596596592cb1456586c⟩

private def p211 : Verified (S [205695487,67108351,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 205695488) :=
  ⟨c 19 0x1714b0d89589d9623658e59624acb23965888b2c82cb0072cb0396006cb2cb00365961221b2cb14b2cb11b2c⟩

private def p212 : Verified (S [306151423,67108351,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 306151424) :=
  ⟨cached ⟨[306151423,67108351,524287,507901,262111,127,103,43],1,0x93751a777c335d5a5a4135bf4000000000000000000000000000000000,0x93751a7b819847b90299889bfcfbf6ec70650c416e706b652affd0d989⟩ 39 0x169596376306cb11025964b2cb2c4ac510b0591872cb2596292cb2c4829659622a596012cb2c514b2cb0812cb2c51c4a136596036596586cb00965894b2c4a5960961b0d8ac50902cb2cb2c⟩

private def p213 : Verified (S [67108351,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 306151424) :=
  ⟨cached ⟨[67108351,524287,507901,262111,9343,127,103,43],1,0x814aa585d640edec86b41800000000000000000000000000000,0x814aa59072a6c298c5f56049175308d7d2b302ed51928b3a677⟩ 35 0x14ac360b0d82c70596382cb158ac562b05895855962b105658a5960560365961b085658059658559627622e596581d96052cb2c0ac0acb00b2cb02b02b2c02cb2c06c0acb00b2cb02b02b2c02cb2c325961361b00b2580592c4658c592cb2c70296592c⟩

private def p214 : Verified (S [90166183,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 90166184) :=
  ⟨cached ⟨[90166183,524287,507901,131071,9343,127,103],1,0xadb70bf5d6e875f642610420000000000000000000000000000,0xadb70c0f33c1f809db8a60de939cba7ceec2d2cad083646955f⟩ 24 0xb160b158c582c1638ec361b0d962b158c0b08365964b2cb190acb14b2591b06cb2596588d880b20160b0d92c9620e4b2cb2c702b2cb2c⟩

private def p215 : Verified (S [524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 90166184) :=
  ⟨cached ⟨[524287,507901,262111,131071,9343,127,103,43],1,0x2052b98ad255a4a5f4000000000000000000000000000,0x2052b9958e22dd1b28c2333d9000599a2190380bd4789⟩ 19 0xb562b1ab14b2c46c162160b2c42c161b2c06c26c9601610acb259658a1b2cb1c32c60d96056052cb2c02c06cb2c96242cb0296588d91306cb2c702b2cb2c261b2cb2cb2c⟩

private def p216 : Verified (S [524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001663) :=
  ⟨b 54001663 (j 798914327 (b 798914327 (c 8 0x41164b10b1d92c) (j 799013387 (b 799013387 (c 7 0x21c9638e592c) (j 799014911 (b 799014911 p208.result (j 805304831 (b 805304831 p209.result p210.result)))))))) (j 67108351 (b 67108351 (j 205695487 (b 205695487 p211.result (j 270532091 (b 270532091 (c 12 0x10e5841b2c3658cd964) (j 306151423 (b 306151423 p212.result p213.result)))))) (j 90166183 (b 90166183 p214.result p215.result))))⟩

private def p217 : Verified (S [507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨cached ⟨[507901,262111,131071,9343,127,103,43],1,0x40a57315a4ab494be80000000000000000000000,0x40a57b3fcbadb3ac07f9e77a5ceffed242fab877⟩ 29 0xa16449c401b2cb2596592c48592c962715964b14b125626059658ec42c20cb2c805888365964b2cb2cb2c5658958e4b2c21596052c0a592cb1c81581596342c525961b2cb2c20592cb2c⟩

private def p218 : Verified (S [12855967,524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12855968) :=
  ⟨c 22 0x16ac56236036592c361b02b0d92c32c70196032cb2c361b2c0acb02b2c⟩

private def p219 : Verified (S [54001663,16777183,524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001664) :=
  ⟨cached ⟨[54001663,16777183,524221,253951,131071,9343,127,43],1,0x6b620901cd4dec0bdf9e1554000000000000000000000000000000000,0x6b62090724f8f78f714ac394a32d0eca7a3a8ef03c296157b612a3169⟩ 29 0x29586c26c3658ac36292c2809658d9b2cb1c52c51416096586cb04b2cb2c2a588a961b2cb1b1658d07659658e3701b0cb2cb2cb19b1036580d9659620ecb2c20592c66596036596072c965885901b2cb2c52c⟩

private def p220 : Verified (S [205695487,67108351,16777183,524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 205695488) :=
  ⟨c 15 0x29d80d96052cb0396580d8a4b0d96148d92c9658ac⟩

private def p221 : Verified (S [67108351,16777183,524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 205695488) :=
  ⟨cached ⟨[67108351,16777183,524221,253951,9343,127,103,43],1,0x85721cf984b930f4b4eec8b91d0000000000000000000000000000000,0x85721d0841372beea0639608bc629cdd84010aaabfc49779b0b850369⟩ 36 0x52b0582c62c360b1586cb08b11b259622ac364b2c2e4b00b259628058059610ecb2c96588d86c72c3630acb01b2c96296196236352c0acb2c6a306cb1096116116096592cb2cb2c4921658ac20d96596596212cb03b1c36372cb2cb0a0a596596096580d825962b2c⟩

private def p222 : Verified (S [524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 16777184) :=
  ⟨cached ⟨[524287,524221,253951,131071,9343,127,103,43],1,0x215c9c1840a7aae474000000000000000000000000000,0x215c9c45a3951cf6ce4db9088ca5216020aee247d2849⟩ 32 0x52b12b2c162b1116582cb1a42c1621658ac42cb2596251240d964b2c02c96596292cb02b2c4d4b0196206cb259659628e5892b2c41596580d960765895882b2c40d961b2c965965963241b2cb2cb10525961b2c⟩

private def p223 : Verified (S [524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 16776191) :=
  ⟨b 16776191 (c 12 0x5c44c96592c32c) (j 16777183 (b 16777183 (j 49938431 (b 49938431 (c 10 0x972c204b2cb02b2c) (j 54001663 (b 54001663 p219.result (j 67108351 (b 67108351 (j 205695487 (b 205695487 p220.result p221.result)) (c 7 0xb72588d92c))))))) p222.result))⟩

private def p224 : Verified (S [528383,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 528384) :=
  ⟨c 24 0x500acb2c49136052c06cb2c88d90902c964b2cb2cb2c0ac24cb25965964⟩

private def p225 : Verified (S [524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 528384) :=
  ⟨cached ⟨[524221,253951,131071,9343,127,103,43],1,0x42b93830814f55c8e80000000000000000000000,0x42b940e26f4687d66d963fc3e142bee8993ad7b7⟩ 33 0xb164712b124e5815814b0d9659658a186596596592c4d1b2cb02b2c9631624acb12481b2cb2cb2c09076592cb2cb2585cb258db490b2cb02b25965883b2c0e58e3965841b08364b2c9658e132c965965961442b259658a1b0d965854b2cb10b1c49432c32cb2c68856596592cb022e5964b14b2cb2c⟩

private def p226 : Verified (S [528383,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 528384) :=
  ⟨c 25 0x539624259658e20e5960882b2c88d892964b14965965965884b1932c9659658d90a592cb2c65d92c96032cb0b92cb2c⟩

private def p227 : Verified (S [566911,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912) :=
  ⟨cached ⟨[566911,524287,262111,253951,131071,9343,127],1,0x24141d2eea2c586700000000000000000000000000000,0x24141db6f24524f210bfdd20b3651b00df52644974f03⟩ 36 0xa4e5960765895885893b2589d92cb12b1589a16596342cb10b0582c4a4b14b14b2cb2c882b2c9630a5960762514b2cb2c96596284196580cb0d96102c962b2cb01961965962400b2596590cb09b2596589296589430d96196596202cb00b1406cb2cb2102cb2cb2c08a96592c52cb2c⟩

private def p228 : Verified (S [3145721,699007,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3145722) :=
  ⟨c 17 0x292764b1396440cb2c9659620a5964b0856592c⟩

private def p229 : Verified (S [3587711,699007,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3587712) :=
  ⟨c 28 0x292404b020ac454b2cb25965964b2c494b2588996596596016020d92c965841b2cb2c⟩

private def p230 : Verified (S [7698631,4194271,699007,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 7698632) :=
  ⟨cached ⟨[7698631,4194271,699007,524287,262111,253951],1,0x51a6e13b0bd8b167a9c10ca990000000000000000000000000000000,0x51a6e23f0108d80803cfe9edb476c4e2235c6da4e68d69b6d7a2960b⟩ 20 0x1492164b1b160b2596596241596596052c0ec26c96596268596580d8e588592596246c26c02c96592cb0b20592cb25962561b2132c964b2c⟩

private def p231 : Verified (S [4194271,699007,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 7698632) :=
  ⟨cached ⟨[4194271,699007,524287,262111,253951,9343,103],1,0xb1f0867f1aac9cc7cf02000000000000000000000000000000,0xb1f08a3963f5e185d5eb703288e2129cd510b8315e96505c9d⟩ 28 0x52b1a72c62c685962160b10b0582cb2c5659658920a5965965890b1216582cb2c42c710b05960b2c42c16242cb2032596296252c96586c492b0592cb03b18b25961b10b03b2581592c56596596202cb04b2cb2c⟩

private def p232 : Verified (S [786431,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 786432) :=
  ⟨c 29 0x2d58d24a596596371b8e102592c02c86cb2596588808d92cb2cb0d9659658934e012c365965962065961965965964⟩

private def p233 : Verified (S [803497,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 803498) :=
  ⟨c 29 0x14858d59658d3894b03b02b00364b2cb2242cb08b129659622a0365965965965909b25965960525964⟩

private def p234 : Verified (S [524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 803498) :=
  ⟨cached ⟨[524287,262111,253951,131071,9343,127,103,43],1,0x42bb5eba4ed06000000000000000000000000000,0x42bb676cc95950399c7df0afd90afc7c43ee7d7d⟩ 34 0x50b0586c62c163763b058ecb130a5965963b1336596389396249496596452cb2c48396592c0a58a22a5880b0196592cb2596590cb2cb2c96589bb2c6e58d252cb1272cb122a59658e032c12cb01b2016436596596206cb129609658a0965965963414b2c00596012cb2cb2386596596592c⟩

private def p235 : Verified (S [524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699007) :=
  ⟨b 699007 (j 3047411 (b 3047411 (c 6 0xb714b2c) (j 3145721 (b 3145721 p228.result (j 3587711 (b 3587711 p229.result (j 4194271 (b 4194271 (j 7698631 (b 7698631 p230.result p231.result)) (c 3 0x14ec))))))))) (j 780287 (b 780287 (c 9 0x14cb965964) (j 786431 (b 786431 p232.result (j 803497 (b 803497 p233.result p234.result))))))⟩

private def p236 : Verified (S [262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524221) :=
  ⟨b 524221 (j 524287 (b 524287 (j 12855967 (b 12855967 p218.result (j 13605887 (b 13605887 (c 3 0x2e4) (j 16776191 p223.result))))) (j 528383 (b 528383 p224.result p225.result)))) (j 524287 (b 524287 (j 528383 (b 528383 p226.result (j 566911 (b 566911 p227.result (j 699007 p235.result))))) (c 13 0x585658ec2ac52cb1396296296586c)))⟩

private def p237 : Verified (S [262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507901) :=
  ⟨b 507901 (j 524221 (b 524221 (j 54001663 (b 54001663 p205.result (j 67108351 (b 67108351 (j 306151423 (b 306151423 p206.result p207.result)) (c 9 0x5ab10b10b2c42cb2c))))) (j 524287 (b 524287 (j 54001663 p216.result) p217.result)))) (j 524221 p236.result)⟩

private def p238 : Verified (S [507901,262127,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨c 23 0x212715964b2c41cb25843b1816252cb2596296580592cb2c45cb25889965865848365964b2c205964b2c⟩

private def p239 : Verified (S [262127,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨cached ⟨[262127,253951,131071,9343,8191,103],0,0x8578d36042d060000000000000000000000,0x8578f57521a62dab02d707e1bb5404da053⟩ 28 0x43b039634ac49052cb2cb140a581c965865965894b210acb1b86cb0d96596592c45cb2c96589a4839659658a052c0e4b1c965840b20365965965964b120e596592c49cb2c243b2c0a58a5964b08164b2cb2cb2c⟩

private def p240 : Verified (S [528383,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 528384) :=
  ⟨cached ⟨[528383,524287,507901,131071,9343,8191,127,103],0,0x4128c7420a04f00600000000000000000000000000000,0x4128cf8d7467e27b135804adb00a3cef0bf44b3336a69⟩ 41 0x852c492414b2cb25964b08765814b0b963894b0596592cb0bb2056242cb2c0ac414b2cb2c69582cb12b058158ac5142e072cb2cb01960565965962025841b2c06c56596582296596392c525965814b1472cb1432cb2cb2596220d964b2cb2c⟩

private def p241 : Verified (S [566911,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912) :=
  ⟨cached ⟨[566911,524287,507901,131071,9343,8191,127],1,0x45e915c9856aa18670000000000000000000000000000,0x45e91f46a12373459bbc74b23879afb1c5e99b97cafe9⟩ 30 0x29c962360b13164b090acb2596052cb2c4a58e4b0392c69d82cb25885892b2c083b2cb2c76592cb124acb11b10962b2cb258458458a59638a5854b0cb2cb2596596289d9258a4b2c52c52c⟩

private def p242 : Verified (S [896927,699007,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 896928) :=
  ⟨c 17 0xb7120a596592c4e590296596589a8a296596036096596272c80cb0cb2cb2c⟩

private def p243 : Verified (S [1048573,1048447,699007,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[1048573,1048447,699007,507901,131071,9343,103],1,0x56308b39b85ba4c58ffb5f87f000000000000000000000000000000,0x56308e083e0bed1239ba828d71cb263695ded1e4ef6f3709595013b⟩ 30 0x52b1589d890365962962360562414b2cb2c89450cb02b2cb2c31436396596596596244296390196296596596592c4892a592cb2cb2596196388d86c1634e5962b1106cb2cb0cb2c0ac2e596052c501b04b2cb2c0ac4e596581cb1cb2c104b0d961b2cb1216589412cb2c0e58a596012c365814b14b2cb2c⟩

private def p244 : Verified (S [524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699008) :=
  ⟨cached ⟨[524287,507901,131071,9343,8191,127,103,43],1,0x814ef0a2ce6d0600000000000000000000000000,0x814f112285e84528dd99f12c45aea54959de0597⟩ 29 0x1490b2c42c16262cb0d82c5659658dc49c402b2cb259658a2b1486cb12454b2cb2c46cb2cb2cb2c490b2c62c42c160b2c8958a58ac52c493b1032cb2596586cb2cb2cb1b8d3b1d9642a589072cb2596286cb2cb2c4a296589244592cb2c965965894503b14b2cb2c4a2965852214b2cb2cb2cb2c⟩

private def p245 : Verified (S [524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912) :=
  ⟨j 699007 (b 699007 (j 786431 (b 786431 (c 13 0x15198e4b2c06586596588296590c72cb2c) (j 896927 (b 896927 p242.result (j 1048447 (b 1048447 (j 1048573 (b 1048573 p243.result (c 7 0x2e2563b2c))) (c 3 0x14ec))))))) p244.result)⟩

private def p246 : Verified (S [253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨cached ⟨[253951,131071,9343,8191,127,103,43],1,0x215eba52fa000000000000000000000,0x215ecb3027f63541230a96e570241dd⟩ 38 0xb56316582c4ac76345cb2cb2c48b9659658d24807659659659624920ecb2c9659659624e59624c052cb0252cb14b2cb2cb2c49a8a389220d96592cb1302c02596592c0a596592cb2cb2cb2c4918a24481659259658e202586cb2c3049602a591c8a5965965964b2cb2cb2cb1cb2c⟩

private def p247 : Verified (S [253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262112) :=
  ⟨j 262127 (b 262127 (j 507901 (b 507901 p238.result p239.result)) (j 507901 (b 507901 (j 524287 (b 524287 (j 528383 (b 528383 p240.result (j 566911 (b 566911 p241.result p245.result)))) (c 11 0xa762b1ab2c6ec76586c))) p246.result)))⟩

private def p248 : Verified (S [262127,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262128) :=
  ⟨cached ⟨[262127,262111,131071,9343,103,31],0,0x89c2bd85d6825c600000000000000000000,0x89c2e1ce643519ecb641694e88e8a2b4ab3⟩ 26 0x869c46cb2580a06c06cb259658ac2ec96596581252c96589332cb1106cb2580d96596056372c86cb2c41cb2c96596042cb2c⟩

private def p249 : Verified (S [338581,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 338582) :=
  ⟨cached ⟨[338581,262111,131071,9343,103],1,0xb1f0df778a6861fc0000000000000000000,0xb1f11860f742bd8dc4977afc411dd6a6bc1⟩ 29 0x29268286cb2cb2596251286cb2c9659625625620e596240cb2596596445d92c69582c482b2cb1580592cb0836592c6e1b2c42c50d96582cb2c4e2b2c0acb1cb2cb2cb2c⟩

private def p250 : Verified (S [699007,524287,524221,408703,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699008) :=
  ⟨c 20 0xa2da96592cb0865d84cb00b22b2cb2c965964⟩

private def p251 : Verified (S [524287,524221,408703,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699008) :=
  ⟨cached ⟨[524287,524221,408703,131071,9343,127,43],1,0x35b10b37080dd707aab00000000000000000000000000,0x35b110bf2910c238fb9208b218f91fbbdd77524ecc7c9⟩ 32 0x28d89582c62c6a59629658a390d965892480b01b2c96596152c441b2cb20562b0d96586cb2cb2cb1348d96592c2e5814b087259659659628e202cb21b2cb01962564b1076592cb2c6ac80d8a380582586cb2cb12b2076012cb258d44a58a1b2cb2c3658acb2cb140ac52cb2c⟩

private def p252 : Verified (S [408703,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222) :=
  ⟨c 20 0xa163b0589d8ec70c2a586cb2cb1ab2c4a58a58a596052cb2c⟩

private def p253 : Verified (S [566911,524287,524221,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912) :=
  ⟨cached ⟨[566911,524287,524221,131071,9343,127,31],1,0x4a79b4b7b055430aa2700000000000000000000000000,0x4a79bfb92c21450ebddbae9f9748a4171c3de20ec8dc9⟩ 25 0x148592c51021596106cb2c9659658620acb12492b2596596402c06cb2596596189396590141596596202c0acb0d965841b2c96016012cb25804b0d9659658ac⟩

private def p254 : Verified (S [524287,524221,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912) :=
  ⟨cached ⟨[524287,524221,131071,9343,127,103,43,31],1,0x89c074010af65e86000000000000000000000000,0x89c09848fc48fac3948c2a9a0da84b44bb67f7b7⟩ 30 0xb62cb1d8d0b1596585d85c0ecb259658cb0acb2596588296596216316296589c25d92cb0b50296596589240d86c36596592cb1c92cb2cb13081564b2cb2c5620a5964b2cb2c⟩

private def p255 : Verified (S [262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 408703) :=
  ⟨b 408703 (j 524221 (b 524221 (j 524287 (b 524287 (j 699007 (b 699007 p250.result p251.result)) (c 11 0xa0acb02b2c0ec76586c))) p252.result)) (j 524221 (b 524221 (j 524287 (b 524287 (j 528383 (b 528383 (c 4 0x852c) (j 566911 (b 566911 p253.result p254.result)))) (c 11 0xb360b10b2c62c16582c))) (c 15 0x2dd82c6ac562b12b15963562b15961b2c)))⟩

private def p256 : Verified (S [131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262112) :=
  ⟨c 17 0x2d8b1d88582cb059636ac4acb0d96581d9607606d056588d86cb2cb2cb2c⟩

private def p257 : Verified (S [131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253951) :=
  ⟨b 253951 (j 262111 (b 262111 (j 262127 (b 262127 (c 9 0x1483965964) (j 507901 p237.result))) p247.result)) (j 262111 (b 262111 (j 262127 (b 262127 p248.result (j 338581 (b 338581 p249.result (j 408703 p255.result))))) p256.result))⟩

private def p258 : Verified (S [131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 195071) :=
  ⟨b 195071 (j 210943 (b 210943 p166.result (j 253951 (b 253951 p167.result p168.result)))) (j 196583 (b 196583 p179.result (j 210943 (b 210943 (j 253951 (b 253951 (j 507901 (b 507901 p180.result (j 524287 p197.result))) p204.result)) (j 253951 p257.result)))))⟩

private def p259 : Verified (S [156971,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 156972) :=
  ⟨c 24 0x2c876581cb1049016596592c205965965882960b2c02cb2cb2c⟩

private def p260 : Verified (S [195071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 195072) :=
  ⟨cached ⟨[195071,9343,8191,103,43,31],0,0xcd1070bbd70000000000000000,0xcd112eed047d384c0f5bd73023⟩ 26 0x1482b2c215965962495965892b2c02c41c9658acb2c02c415961b2c5058a59659658839620e4b1596596169396596581d81589016584bb2c36592cb1d96581cb2cb2c⟩

private def p261 : Verified (S [196583,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 196584) :=
  ⟨c 19 0x5176262cb2cb19b138e59621610e592c210b2cb2c52cb2cb2c⟩

private def p262 : Verified (S [507901,262111,253951,210943,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨cached ⟨[507901,262111,210943,9343,127,43],1,0x680a4536d503a9f6296000000000000000000000,0x680a660d213237eb1ef5bc06d7d87b8ea229b077⟩ 21 0x28d86c62cb058d0b2c0a5960162965804b15960361b2c46c66cb0856296596296585cb2cb10b1cb01b2c02cb00b039658acb0d8c58ac0ac41596592c45d96451cb14b00b0296580580d96592cb2cb2c⟩

private def p263 : Verified (S [262111,253951,210943,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨cached ⟨[262111,253951,210943,9343,127,43],1,0xd6cb18e7adaeb5000000000000000000000,0xd6cb7869de8024699855bf270fde919da83⟩ 28 0x16ac162162b1d8ec6ac7658acb11b0d8c5960b10b1c16581cb2c46c42c96581cb1cb2c0258a5963363814b2586cb1c48852596596470d965962414b2c06c565964b2c2a0360161b2c02c36580592c02cb2cb2cb2c⟩

private def p264 : Verified (S [253951,210943,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262112) :=
  ⟨c 17 0x2d8b1d82cb18b1ab158958acb1596581cb080a596052c44d961b2cb2cb2c⟩

private def p265 : Verified (S [210943,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨c 19 0x2d586c4c59636ac16216582cb2c2ec4958acb2cb08014b2cb2cb2c⟩

private def p266 : Verified (S [9343,8191,127,103,73,43,37,31,19,13,11,7,5] 210944) :=
  ⟨cached ⟨[9343,8191,127,103,43,31],1,0x44e4997180000000000000,0x44e4f07c4a3cfacdf4a1dd⟩ 23 0x146c49d9624ecb2c563b2c698b2cb15898b2c42c685960b2cb10b1a16582cb12b058d588d962562b2c165965843b2c0ec082b10361b2cb2cb2cb2cb2c⟩

private def p267 : Verified (S [9343,8191,127,103,73,43,37,31,19,13,11,7,5] 195072) :=
  ⟨j 196583 (b 196583 p261.result (j 210943 (b 210943 (j 253951 (b 253951 (j 262111 (b 262111 (j 262127 (b 262127 (c 13 0x1255842b2cb2c0acb00b2c) (j 507901 (b 507901 p262.result p263.result)))) p264.result)) p265.result)) p266.result)))⟩

private def p268 : Verified (S [9343,8191,127,103,73,43,37,31,19,13,11,7,5] 79104) :=
  ⟨j 95231 (b 95231 p163.result (j 131063 (b 131063 p164.result (j 131071 (b 131071 (j 156971 (b 156971 p165.result (j 195071 p258.result))) (j 156971 (b 156971 p259.result (j 195071 (b 195071 p260.result p267.result)))))))))⟩

private def p269 : Verified (S [9343,8191,127,103,73,43,37,31,19,13,11,7,5] 53147) :=
  ⟨b 53147 (c 1 0x8) (j 63487 (b 63487 (j 524287 (b 524287 (j 699007 p159.result) p160.result)) (j 66047 (b 66047 p161.result (j 76631 (b 76631 (c 13 0xb41d9600a596596442c762b2c) (j 79103 (b 79103 p162.result p268.result))))))))⟩

private def p270 : Verified (S [63487,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 63488) :=
  ⟨cached ⟨[63487,9887,8191,127,73,43],0,0x46a02826d90000000000000000,0x46a053bb9aa9ecd46a9babbbc3⟩ 24 0x2e04acb1c4cd96392cb2cb0396052cb0ab2cb1a72c882b2c0a5963910364365960162961965965842b2cb2c69036596442cb2cb2c⟩

private def p271 : Verified (S [74167,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 74168) :=
  ⟨cached ⟨[74167,9887,8191,43,31],0,0x52819d5b938100000000000000,0x5281dc88c779fb274dc77bcc9b⟩ 34 0x4a9610e596021d965882961b2cb12b059659624d4b2c6dc0a580d8e5961b2cb2c695914b2cb01b1436589cb12b13165915965895898b2c86cb10b0588582cb11b0d86c42c86cb2c882b2c5620ecb2c965964b2cb2c8e281d965889b2c7224a582cb2cb2cb1921592c0ac9624ecb2cb2cb2c⟩

private def p272 : Verified (S [100447,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 100448) :=
  ⟨cached ⟨[100447,9887,8191,127,31],0,0x6fbda6c08f5400000000000000,0x6fbe16259a6b8e94576150a2a3⟩ 46 0x494403659659658600e5961b2c21c96072c89d8d206cb2cb129614ac40cb2c4a400cb2c8e596596592c7258e2162561b2c965960455964b0a92cb2cb2c2a58158d220592cb2cb25962564b2cb2cb030ac8d102c965964b2cb2cb2c⟩

private def p273 : Verified (S [253951,149503,131071,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨cached ⟨[253951,149503,131071,9887,8191,127,43],0,0x508eadcc4f8400000000000000000000000,0x508ed24892b310c79d10ba24738b7a22bc3⟩ 38 0x14c3b2cb00b1388392c96288592cb2cb0392c0e5903b0396156596596596580d8c852cb25814b1444812cb01b2cb2c20d964b2cb1a0ecb2276596151102cb2581589072c9659645659658a596306596052596142cb1b86cb2c06c00d96596440d962b2cb2cb2cb1392c96252cb2c⟩

private def p274 : Verified (S [149503,131071,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨c 21 0x166c0459637029659658029658439620e586cb2c82cb2cb2c⟩

private def p275 : Verified (S [9887,8191,127,103,73,43,37,31,19,13,11,7,5] 63487) :=
  ⟨b 63487 p270.result (j 74167 (b 74167 p271.result (j 100447 (b 100447 p272.result (j 131071 (b 131071 (j 149503 (b 149503 (j 253951 (b 253951 p273.result p274.result)) (c 13 0x168876581d852b2cb2cb2c))) (c 14 0x169241cb2cb2cb2c)))))))⟩

private def p276 : Verified (S [48767,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 48768) :=
  ⟨cached ⟨[48767,10663,8191,103,73],0,0x3a821d88e1ac00000000000000,0x3a824ba12fcf8fd8ab2b291e2b⟩ 24 0x2487659610a58005659659658600a5961b2cb0176590d8a59634e22acb1cb2cb1c66cb1c52c36596591156596396580d92c⟩

private def p277 : Verified (S [131071,63977,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[131071,63977,8191,127,103,73],0,0x998320030d16600000000000000000,0x99837d3e20efa1199d6f861c9b13a3⟩ 38 0x2c07658429638a064d90036582cb2c96226cb02b00b2c44d960b2cb2256596581480d82cb2c44d86cb01b2c26c1659659659659610ec6887659628e596596590296596025cb2cb21b0b82cb2cb024c2b2596596452c52cb1c49d964b2c⟩

private def p278 : Verified (S [63977,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨c 18 0x976324052cb2cb2cb190ac06cb2cb2c242b2cb02b20360b2cb0396416002cb2cb2c⟩

private def p279 : Verified (S [85303,74167,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 85304) :=
  ⟨cached ⟨[85303,74167,8191,103],1,0x73d23e41a2a51c4e00000000000000,0x73d275d380065b10865e33bcf519e5⟩ 24 0x14959604907659659658e216216442cb2c56396588d8acb159624ac52cb0001596596580596216296582cb036c836580d86cb2c06c00cb2cb1236582cb2cb2cb2c⟩

private def p280 : Verified (S [74167,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 85304) :=
  ⟨cached ⟨[74167,10663,8191,103],1,0x58fb379581e040000000000000,0x58fba6a38425a47fc1ab1f7fc3⟩ 32 0x1492b2cb158c2b135659605604a14a152c52cb2cb0cb2cb2cb2cb1a6859658ec72cb0b414b2c4ac765965963161b1c56072cb14b2c501b2c1658959659618acb2c⟩

private def p281 : Verified (S [79103,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 79104) :=
  ⟨c 18 0x876381272cb2c8acb2c21d814b2cb0205596456596589202cb25964b2c⟩

private def p282 : Verified (S [149503,131071,85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 149504) :=
  ⟨cached ⟨[149503,131071,85303,8191,127,103],1,0x1d2eed6b3f2796400000000000000000000,0x1d2ef9d2c52363750bc3b3762fcca8e1943⟩ 33 0xa44a9659610a596596466c6ec09592cb2589592cb02b12b1448d96002c96592c6ec965890b2c4a582c40196592c42c96316032c160b2c9659659639629658ac292b0bb01b2c0658acb2c965960614b2cb2c⟩

private def p283 : Verified (S [195071,131071,85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 195072) :=
  ⟨cached ⟨[195071,131071,85303,8191,103,73],0,0x26140670c1bf0cd00000000000000000000,0x26141a865af501b119f93ca9c96a6cd8343⟩ 31 0x170250a52cb2cb2c0ec69cb12565882965815880b21b2cb2cb2c4ac4ac4acb2c06c32c365884b0192cb14b0392cb2cb25965960692492965965964b1596590d96225b164b25962485963160160160564b2c2a2965965964b2cb2c⟩

private def p284 : Verified (S [131071,85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 196584) :=
  ⟨cached ⟨[131071,85303,8191,127,103,73],1,0xccaed55966c8800000000000000000,0xccaf8613383c3eed2473e21f110ebd⟩ 44 0x141d89bb2cb2c0ec8905658e596216289d89a4ec164b143659628acb258158e40ac02cb13801b2cb2c66cb2c60a9658a59600a5964b0d96000d96596596596141d960160b2c965962715965814b2cb2cb2c4cd96442c4959610a592cb0852cb2cb11b0d8e076591176592cb2cb2c⟩

private def p285 : Verified (S [85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[85303,8191,127,103,73],1,0x66576aacb36440000000000000,0x6657f6359738eb1307c374f143⟩ 31 0x2cbb0a965961b0a96142cb224ac5658858458a2361b059658ac3659659610a592cb0901d96596048d96590d965842960514b2cb2cb2c⟩

private def p286 : Verified (S [85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 90227) :=
  ⟨b 90227 (c 13 0x24d842965802b2c16596072c215964b2c) (j 131071 (b 131071 (j 149503 (b 149503 p282.result (j 156971 (b 156971 (c 21 0x1502602964b058a5965962b2c) (j 195071 (b 195071 p283.result (j 196583 (b 196583 (c 13 0x160296592c083b10b24b2cb2c) p284.result)))))))) p285.result))⟩

private def p287 : Verified (S [10663,8191,127,103,73,43,37,31,19,13,11,7,5] 85304) :=
  ⟨c 23 0x298b2c7058924859659658ec643b02965965963965961254b2cb2c⟩

private def p288 : Verified (S [10663,8191,127,103,73,43,37,31,19,13,11,7,5] 63977) :=
  ⟨b 63977 (j 74167 (b 74167 (c 14 0x40561705815960b2cb2c) (j 131071 (b 131071 p277.result p278.result)))) (j 74167 (b 74167 (j 79103 (b 79103 (c 7 0x2e0561b2c) (j 85303 (b 85303 p279.result p280.result)))) (j 79103 (b 79103 p281.result (j 85303 (b 85303 (j 90227 p286.result) p287.result))))))⟩

private def p289 : Verified (S [11903,8191,127,103,73,43,37,31,19,13,11,7,5] 11904) :=
  ⟨c 21 0x12ac0acb03b2c81a49592cb138a59601659659644e58059659638894a036016592cb2cb2cb2c⟩

private def p290 : Verified (S [1048447,524287,131071,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 9642624) :=
  ⟨cached ⟨[1048447,524287,131071,25111,13183,127,31],1,0x253e0d9bc86fd720000000000000000000000000,0x253e0df2d39e93897f325884119145ebb42c42a5⟩ 26 0x5ab158ec162b0d88596376256582c4acb121658c5960b2c485964b1396006c96586596280cb2cb02960b059658958ac6c832cb085658acb2cb25853b0d92cb0a254b2588196592cb2cb18b19b229619658a40a59658a4365880b2c960364b12b158829658ac32cb2cb2c50a0ec52cb2cb2c⟩

private def p291 : Verified (S [524287,131071,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 1048448) :=
  ⟨cached ⟨[524287,131071,25111,13183,8191,127,31],1,0x253f3795851c00000000000000000000000,0x253f3a409947675930716f16a137b9bcfdb⟩ 30 0x14ac40585d9659620ecb2c490b2c488b2cb2c963960565963560b0d88d961b1589581cb2c29220596592c20596016052cb2c96596596285402c025960b2cb2cb18215964b2c46c960525962b2c514b2c6a1b2cb2c⟩

private def p292 : Verified (S [131071,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨cached ⟨[131071,25111,13183,8191,127,31],1,0x4a7e6f2b0a38000000000000000000,0x4a7e7dd10248eefb7ec24e058c3025⟩ 27 0x1491b2c72cb1440585d96588816596056589052c96586c365960565965890560b1a44d965901b2cb14b2cb0596580805d92cb2cb2c⟩

private def p293 : Verified (S [131071,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨j 524287 (b 524287 (j 1048447 (b 1048447 (j 8126401 (b 8126401 (c 8 0xb8a132cb2c) (j 9341291 (b 9341291 (c 4 0x5432c) (j 9642623 (b 9642623 (c 16 0x5052cb00564b2c42c96032cb0d86c) p290.result)))))) p291.result)) p292.result)⟩

private def p294 : Verified (S [262111,253951,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 262112) :=
  ⟨cached ⟨[262111,253951,25111,13183,127],1,0x24141d2eea2c58670000000000000000000,0x241423fc536b96cc96492fffe316c732b3b⟩ 35 0x142c41d962b2244396581d85472cb2cb08242b2cb2cb03b2c06cb2c51c8e1b2cb1452cb2cb2c241b2c06cb0d9658a596589592c52c⟩

private def p295 : Verified (S [253951,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 262112) :=
  ⟨cached ⟨[253951,25111,13183,8191,127],1,0x9054f76363cc800000000000000000,0x905536b050dcf65149435c6b46d025⟩ 36 0x2900ecb2c76588589242cb18b0d8858ec0a596596596152c702b0d96596016006cb2cb2cb00361482b110acb21405805965805965965964b0952c965965965800b2cb2c2590ec1659658d8762960b2cb02965965802b2cb2c⟩

private def p296 : Verified (S [25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 253952) :=
  ⟨c 23 0xb763b12560b2c42c16272c4a0165965888b2cb1cb2cb0222cb2c56580296586cb2c⟩

private def p297 : Verified (S [25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 95231) :=
  ⟨b 95231 (c 2 0x5c) (j 131071 (b 131071 p293.result (j 195071 (b 195071 (c 14 0x424e596591580852c015964b2cb2c) (j 196583 (b 196583 (c 6 0x10ac8ac) (j 253951 (b 253951 (j 262111 (b 262111 p294.result p295.result)) p296.result))))))))⟩

private def p298 : Verified (S [507901,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨c 15 0x16058d4b2c043b2592cb2c4ac8a296581582c0a590d965815894b2132c965814b2cb2c⟩

private def p299 : Verified (S [3348481,1048447,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 3348482) :=
  ⟨c 21 0x510658a0562862965964b2c26c86596596102c0a5964b2c⟩

private def p300 : Verified (S [4194271,1048447,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨c 25 0x5002596588196596056330196456596586196582596052c52cb0a254b2596202c8ecb2c96221592cb0996596196586c⟩

private def p301 : Verified (S [4534951,1048447,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 4534952) :=
  ⟨c 23 0x5c505880b14b2c32cb1436296596072cb1c6059640ac7258e5892284b2cb2cb2206cb2cb2cb2c⟩

private def p302 : Verified (S [1048447,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 4534952) :=
  ⟨cached ⟨[1048447,524287,253951,131071,28031,13183,127,43],0,0xa11852adc24307c00000000000000000000000000000,0xa118565f24b7681396af2d4d96d008fd306d5a4f0a23⟩ 34 0x2d58939658829659622a5962814b2596588296589012cb25814b0a76428196592c20d964b0296596241cb2c960365965964b2c0a58e5882b0836596596596589276596052c4a59658e172591c4ac683b2cb01b1d96596000d9659628dcb0461d92cb0d960364361b2cb2cb2c32cb2c⟩

private def p303 : Verified (S [3348481,1048573,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 3348482) :=
  ⟨c 22 0x972c254b14815841b2cb1036580d86596592cb0a9640658acb2cb2c241b2c02585c965964b2c⟩

private def p304 : Verified (S [4194271,1048573,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[4194271,1048573,253951,28031,13183,8191,127,43],0,0x28473db993f69c95227c200000000000000000000000000000,0x28473e04e9eb8521f6755bbcc793c3bc64bae86b1a240298f7⟩ 30 0x4b96381d802205964b0836590d964b2cb2cb0836580d865965900b14b14b2c0ac49102cb2592cb1906cb210a596032cb2cb2c962415841b2cb2596180836592c0e592cb2cb1496586c⟩

private def p305 : Verified (S [1048573,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[1048573,253951,131071,28031,13183,8191,127,43],0,0xa11d4774f394ec1f0000000000000000000000000000,0xa11d4b26c26e10c89a7cde9b81173d818ea26f3829e9⟩ 24 0x14ac4ac482b2cb2c414b2c0a58e59659620a592c70b92c814b1c2e580d92cb2c654b00b259659658a59658e072cb13962415965841b2c02c001b2cb2cb2c881b2c71226cb2cb1c36596392cb2cb2c⟩

private def p306 : Verified (S [524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[524287,253951,131071,28031,13183,8191,127,43],0,0xa11d5b989f08000000000000000000000000000,0xa11d695c462f5df17c1a25e06831510acdd475d⟩ 32 0xb42cb158dd8d3962480365965965963681b2cb1a8a246596196170996596396596596144cb2c9659659658e341d8a1b2cb2c41d960360865965841b24b2c101b0a92cb0d86cb2cb2cb2c⟩

private def p307 : Verified (S [524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 1048447) :=
  ⟨b 1048447 (j 3348481 (b 3348481 p299.result (j 4194271 (b 4194271 p300.result (j 4534951 (b 4534951 p301.result p302.result)))))) (j 1048573 (b 1048573 (j 3348481 (b 3348481 p303.result (j 4194271 (b 4194271 p304.result p305.result)))) p306.result))⟩

private def p308 : Verified (S [253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨c 30 0x2139658938903659620a4b2c0a20a5964b25882b2cb2cb25962414b2c40cb005624a596592cb2582cb2c014b2cb2cb2c⟩

private def p309 : Verified (S [262111,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 262112) :=
  ⟨cached ⟨[262111,131071,28031,13183,127,43,31],0,0x14c954fda57401000000000000000000000,0x14c959882d1ad80e7f61d5f59d4c3716d03⟩ 30 0x29589589589596396245d9617638a2b2cb2c96241cb2cb25965892b2c482965965882960b2cb12b124059659659100a58d4b2c96596296588852596596380096586c0259658a58a596596256322cb1585152cb258a596592c280b058c1b25965961b2c⟩

private def p310 : Verified (S [131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 262112) :=
  ⟨cached ⟨[131071,28031,13183,8191,127,43,31],0,0x5327ed35ff80000000000000000000,0x5328142b5ad10d76ac9a67d04da75d⟩ 26 0x14d272cb2cb1248392cb2cb1272cb11491b2cb2596248296596591402c965965850360b1402c0e4b2c9659658acb2cb2c⟩

private def p311 : Verified (S [28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨c 27 0x252b2c21d96076268240d96072c165964b2cb2cb13214b2cb2c0ac4458acb12b2152cb12b2cb2cb2cb2c⟩

private def p312 : Verified (S [31991,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 31992) :=
  ⟨c 24 0x21cb0a96049300d965965965914b2cb03b20b2c⟩

private def p313 : Verified (S [63487,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 63488) :=
  ⟨c 24 0x1201b2580d84ab2cb144ac06580581596596252c965885900b0d92cb2cb2c8a156012c301b2cb2c2a592cb2c⟩

private def p314 : Verified (S [74167,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 74168) :=
  ⟨c 14 0x21d90036452cb00b2596000596580a964b2c06cb2c⟩

private def p315 : Verified (S [149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 149504) :=
  ⟨cached ⟨[149503,131071,33023,13183,8191,127,31],0,0xdf7b4d811ea80000000000000000000000,0xdf7ba338cf5bcc35bc80e4dba2b1845623⟩ 43 0x42482b2cb2cb238c58e01658a59620a596584d9658e2b08b2cb2c0ac8e34ac4409659610e592c12cb19454b2c20592c02c8a3b2cb0289c52cb2cb148a596452cb2cb1cb2cb2cb1380cb2c12cb2cb1a404b2589972c804b2cb2cb2cb0280d86cb2cb01b2cb2c100961b2cb2c⟩

private def p316 : Verified (S [507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨cached ⟨[507901,262111,131071,33023,13183,127,73],0,0x2df68285d01407943398000000000000000000000000,0x2df68b04105d01e42526e07d0f8ff6b303886d8fb789⟩ 31 0x14a24959625620a59635140ac80d96596596596240cb2cb1c514b2c52cb2c96252c72072cb2c965963492b2c482b2cb2c96392cb2c⟩

private def p317 : Verified (S [1048573,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨c 17 0x5a162b142059658a580d80d964b2c205964b2c⟩

private def p318 : Verified (S [3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 3348482) :=
  ⟨cached ⟨[3348481,2113471,524287,524221,253951,131071,73],0,0x98abe04842410b9ec04d9635f45a0000000000000000000000000000000,0x98abe24ce9ba53c7dd24d8264c754aa24b19cff0b540fa4632b62374289⟩ 27 0x292204b2cb2cb2268226596496596591a26c265964b23802b2c365800b2c96032cb2cb1c92cb1926c96452cb0a364b2072c965864b2c00d80d962040b2cb2cb0072cb00165854b2cb2c80591006596206c365964b2cb2c26c02cb0836596446cb2cb2c⟩

private def p319 : Verified (S [13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 13393928) :=
  ⟨cached ⟨[13393927,8126431,4194271,2113471,524287,524221,73],0,0x49f30893ed47b75187055adf9138a1aa5345a0000000000000000000000000000000000,0x49f308e39853777bf96c65808f27ceba9a79fd6ac059cefd05e2caeafc77bb894e0b57f⟩ 37 0x2905259658e16c816596585d840b2cb00b00164b2c0ac3659658c302cb2cb0102cb2c700b0580d86cb2cb2c0a5815960361b2cb03814b2cb00b238a0361965965963902b25854b25961b2c214b2c96596589106c964b2c96585496072586596580cb000acb259658a446cb2c⟩

private def p320 : Verified (S [16252861,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 16252862) :=
  ⟨c 16 0x5a0a4b2cb0832cb0a86cb2cb0cb0426c80592c2a5841b2cb21b2cb2c⟩

private def p321 : Verified (S [8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 16252862) :=
  ⟨cached ⟨[8126431,4194271,2113471,524287,524221,13183,127,73],0,0x5ca0fca0d42c1446f5ae70aa7fb3f8b4000000000000000000000000000000000,0x5ca0fd78a5d68fac35daf85d68941fc712c467380fb16e75a554cd4c2605830c9⟩ 32 0x53b1a225965802b2c109b01b00b2cb029605658c4b0d96592c0a580d96036580d96596596252c40cb2c294480b2cb2c964b0cb2cb1872c41596596081580d9600ecb2c0e588096096596006cb0d96006cb0d96588d96580d80596052c06cb2c42586c365963504b2c361b2cb2c71420d964b2cb2c⟩

private def p322 : Verified (S [4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 8126432) :=
  ⟨c 14 0x16d3b2cb129624e596202596012c52cb2cb2c⟩

private def p323 : Verified (S [524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 2113471) :=
  ⟨b 2113471 (j 3348481 (b 3348481 p318.result (j 4194271 (b 4194271 (j 8126431 (b 8126431 (j 13393927 (b 13393927 p319.result (j 16252861 (b 16252861 p320.result p321.result)))) p322.result)) (c 5 0x29ab2c))))) (c 4 0xa72c)⟩

private def p324 : Verified (S [253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 262111) :=
  ⟨b 262111 (j 507901 (b 507901 p316.result (j 524221 (b 524221 (j 524287 (b 524287 (j 1048573 (b 1048573 p317.result (j 2097147 (j 2113471 p323.result)))) (c 1 0xa))) (c 8 0x208564b2c))))) (c 6 0x121cb2c)⟩

private def p325 : Verified (S [33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨c 32 0x2558dc0ac0a271280ab24b2c32cb2cb25965814494b2cb2c52cb2cb2c⟩

private def p326 : Verified (S [48767,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 48768) :=
  ⟨cached ⟨[48767,13183,8191,73,43,31],0,0x4855947a5e4000000000000000,0x485622716717d4cc3a72cc45a3⟩ 35 0x14ca4824e592cb2cb2cb2cb1b21596052c09a614b0896396596226132cb2cb2cb2cb2596041496592c215964b2cb2cb2c6a021cb25962b2cb03b2168d9625630a592c49d961364b2cb2c96202cb08b0ab1136592cb2c9659604a0565965901b2cb2c⟩

private def p327 : Verified (S [13183,8191,127,103,73,43,37,31,19,13,11,7,5] 48768) :=
  ⟨cached ⟨[13183,8191,127,73,43,31],1,0x6134845680000000000000,0x6135c5bfbb409693932edd⟩ 25 0x52b1d89596376589d80d96588bb2c6510ecb0296052cb2cb2cb2cb134cd960b1d96588396596248d960b029659658d9b1a42cb2c215965842b2cb2c36596072c2a58124a596596452cb2c0ac80d82cb2cb2c72c⟩

private def p328 : Verified (S [13183,8191,127,103,73,43,37,31,19,13,11,7,5] 33023) :=
  ⟨b 33023 (j 63487 (b 63487 p313.result (j 74167 (b 74167 p314.result (j 131071 (b 131071 (j 149503 (b 149503 p315.result (j 253951 (b 253951 (j 262111 p324.result) (c 15 0x90e58081600acb2cb2cb2c))))) p325.result)))))) (j 48767 (b 48767 p326.result p327.result))⟩

private def p329 : Verified (S [13183,8191,127,103,73,43,37,31,19,13,11,7,5] 28031) :=
  ⟨b 28031 (j 131071 (b 131071 (j 253951 (b 253951 (j 507901 (b 507901 p298.result (j 524287 (b 524287 (j 1048447 p307.result) p308.result)))) (j 262111 (b 262111 p309.result p310.result)))) p311.result)) (j 31991 (b 31991 p312.result (j 33023 p328.result)))⟩

private def p330 : Verified (S [566911,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 566912) :=
  ⟨cached ⟨[566911,524287,131071,18541,16381,31],1,0x1279c8c0486f7bb8e00000000000000000000000,0x1279c8c87759353bb66c42819c758ab8773a1cb5⟩ 30 0xa1624159658ec56582c4ec4ecb1c46c464b0c9658e460936596592c46c32cb2cb2c508164b180a592cb25965885854b0a06596596140d9659658e196002cb00b2c02cb2cb1a161161b2cb1c30d96586c365815802964b2c361b2c501b0cb2c965841b2cb2c4e10acb2cb2c⟩

private def p331 : Verified (S [2373247,786431,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2373248) :=
  ⟨c 23 0x14e58d020592cb2cb2c49592c491b10165964b228259659628e0364b2c965841b2c06286012cb2cb2cb2c⟩

private def p332 : Verified (S [2729983,786431,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2729984) :=
  ⟨cached ⟨[2729983,786431,524287,131071,18541,16381,103],0,0x42ba53ccd3e724be80000000000000000000000000000,0x42ba54778636aba0c136422240003031d9a43a6b6b2cb⟩ 28 0xa4ecb10565880454965964b2c01596471120d96596590406cb2c06c86c42c9659659658e236580d965882b2c02c20d96402c8a596596002cb1c362b2cb2c⟩

private def p333 : Verified (S [786431,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2729984) :=
  ⟨cached ⟨[786431,524287,131071,18541,16381,103,43,31],0,0x19a141070a242900000000000000000000000000,0x19a141e61cef4fde16bd69a5c57716acf4b11535⟩ 24 0x53b1585cb1d9624acb1c4ecb1226596596585588052c965800964b143029658ecb2cb2c0a4b2cb12b1106cb2cb1052cb01963902b2016596036432cb2cb2c48d9610acb25964b2c⟩

private def p334 : Verified (S [1226111,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 1226112) :=
  ⟨c 15 0x988876580580d96592cb1136588d8e102cb2596592c⟩

private def p335 : Verified (S [2729983,2373247,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2729984) :=
  ⟨cached ⟨[2729983,2373247,1048573,131071,16381,103],1,0xc95df0775218c598bc2fb3da00000000000000000000000000,0xc95df11cdd646d270b866a1fe9d5a3757bff07dee086d48e1f⟩ 22 0xa0a596246c36256102cb258059658a3965963489b2cb0cb2c2acb0d96584d864b1496072c70a96036592cb2580d86cb2c⟩

private def p336 : Verified (S [4194271,2373247,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨c 19 0xb760b158e0165961564b14b1052cb03965814b2cb1451c96016036592cb2c4a592c⟩

private def p337 : Verified (S [2373247,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4226298) :=
  ⟨cached ⟨[2373247,1048573,131071,16381,103,43,31],1,0x4d5820716e76fb6d8ec36400000000000000000000000,0x4d58228c56a22a159420f0f9a6d97dbf806cb2f3019e1⟩ 29 0xa3633622ac96596072cb092a592cb1c9658e2962b0d89cb1c0e4b0b964b2cb2052c52cb2c2ac895890b2c0a596072c36580d86c1659658acb107658da4a59659003658059659638c58e1b01b2cb1296316252cb1226cb2c965964b14b2cb2c412449b25965964b2c503b12165902965964b2cb2c⟩

private def p338 : Verified (S [2373247,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2452224) :=
  ⟨j 2729983 (b 2729983 p335.result (j 3047423 (b 3047423 (c 5 0x52964) (j 3401471 (b 3401471 (c 14 0x4ab11205815964b2cb2c) (j 4194271 (b 4194271 p336.result (j 4226297 (b 4226297 (c 8 0x856072c0acb2c) p337.result)))))))))⟩

private def p339 : Verified (S [2729983,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2729984) :=
  ⟨cached ⟨[2729983,1048573,131071,18541,16381,103],1,0x58f8649cb73cb85779e04000000000000000000000000,0x58f8675ad11d3f607152dbfc57220cda97360ec001861⟩ 32 0xa363b138e5963963888b2c4225620acb01b01b2cb2c20d964b259659610acb02b0a02c0a5964b2596592c36588836596000596580a52c96586cb004a592cb0596588d86c36596106596032c4d4451b2cb22564b2cb2c96589432cb2c52cb2c⟩

private def p340 : Verified (S [1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2729984) :=
  ⟨c 21 0xb162b1d8dd963b1d89582c62cb10b2c4ec2e596585d96272cb2c7126a596592cb1385592cb2c⟩

private def p341 : Verified (S [524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574) :=
  ⟨cached ⟨[524287,131071,18541,16381,103,43,31],1,0x222c56b40d858c000000000000000000000,0x222c5ab68378f57232c611183360cd2eacb⟩ 30 0xa160b1582c6ac562b1172cb2c56589048852cb2cb25962415962361b2cb0ab1126c02c06cb2c0158e1b2c96596584c28196588d960821b2c02c36586cb2cb2cb2cb2cb2c⟩

private def p342 : Verified (S [524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 1048573) :=
  ⟨b 1048573 (j 1226111 (b 1226111 p334.result (j 2373247 (b 2373247 (j 2452223 (b 2452223 (c 1 0x9) p338.result)) (j 2452223 (b 2452223 (c 15 0x170a065964b0836592c0a586cb2c) (j 2729983 (b 2729983 p339.result p340.result)))))))) p341.result⟩

private def p343 : Verified (S [131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 524288) :=
  ⟨c 20 0x2d58d900d96581c96436584d901b2cb2cb2c52c⟩

private def p344 : Verified (S [131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 408703) :=
  ⟨b 408703 (c 8 0x29b765964) (j 524287 (b 524287 (j 566911 (b 566911 p330.result (j 786431 (b 786431 (j 2373247 (b 2373247 p331.result (j 2729983 (b 2729983 p332.result p333.result)))) (j 1048573 p342.result))))) p343.result))⟩

private def p345 : Verified (S [210943,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 210944) :=
  ⟨cached ⟨[210943,18541,16381,43,31],1,0x6dfeb7138b85daa000000000000000,0x6dfee68e65afe3b3a5f09dbafc7d35⟩ 32 0x53563b2c05072cb259658058e581b900b25965963563b1872cb258a58d3b2c64a96596244cb2cb0996586cb2c4159625640e58e58a59620ac96296596152cb2c46cb09b259658e0b12b12853964b2596206592cb2c165962b2c⟩

private def p346 : Verified (S [18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 210944) :=
  ⟨cached ⟨[18541,16381,103,43,31],1,0x222c56b40d858c000000000000,0x222c701247619b0e0f38c0eacb⟩ 29 0x52b1d8d272cb1596216206596248589d81592c445960764b2cb2cb1036596584106c20d964b14b2cb2cb2cb1371036596596076390856052596592cb2cb2c⟩

private def p347 : Verified (S [19157,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 19158) :=
  ⟨c 25 0x83640ec70392cb2cb0272cb02b1370ab18b2cb2cb1c70180d965960b2cb10b0582c0a596596596006cb2c⟩

private def p348 : Verified (S [50221,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 50222) :=
  ⟨c 19 0x16d58ac5658858925659659602a5960b2c2e4b1cb2c22c96392c⟩

private def p349 : Verified (S [9642623,524287,131071,63487,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 9642624) :=
  ⟨c 23 0xa21596584196596012c161b2c02c44d96102c96592c32c361764b2c06c0ac204b2cb2006cb2cb01b2cb00b2c⟩

private def p350 : Verified (S [12189503,524287,131071,63487,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 12189504) :=
  ⟨c 15 0xa4acb1076588a964b2cb12b01965960164720160b2cb2c⟩

private def p351 : Verified (S [524287,131071,63487,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 12189504) :=
  ⟨cached ⟨[524287,131071,63487,25111,16381,127,103],1,0x2cd5e3a52cf4008000000000000000000000000,0x2cd5e415ec90348267d13389cfbb52b3729dcef⟩ 39 0xb160b0589582c5658ec2acb12b1d89216596242cb2cb158ac362b12165892b2cb02b2c42c4ac52cb12b15891205964b2cb2196596588b521b2cb2cb0296588036596596316216584586c1600acb0152c9658659659620a4b2c5659620acb01b2c0a58ec52cb2c502964b2c⟩

private def p352 : Verified (S [131071,63487,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨j 524287 (b 524287 (j 9642623 (b 9642623 p349.result (j 10046207 (b 10046207 (c 12 0x500a592cb1106cb20361b2cb2c) (j 10123457 (b 10123457 (c 8 0x141cb2c72c) (j 12189503 (b 12189503 p350.result p351.result)))))))) (c 6 0x10658ec))⟩

private def p353 : Verified (S [63487,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨c 19 0xa361b1c60d96396580d960b2c0ac96006cb2c⟩

private def p354 : Verified (S [25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 63488) :=
  ⟨cached ⟨[25111,16381,127,103,31],1,0x2e4824cb893df0000000000000,0x2e4871f3b9947c1a90fdb89b11⟩ 32 0x292165962b058d1b2c66c0ac485965843b2cb080659659659615610e585052cb10840965965965965965814b2cb11814b2cb2c703b23b2cb00564b2c⟩

private def p355 : Verified (S [4194271,131071,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[4194271,52321,16381,73,43,31],1,0x133f52bcbcec8c15132ec6000000000000000000,0x133f52ceb3edeaad68526123fcdebcb3091926e7⟩ 33 0x58b1588586cb1bb0582c62cb1c441b25964b2c52c05d92cb14b2c46c00d92cb14b01b2c36588591496582c62c42cb0582c0e4b01b2596072580592cb0a20596592cb2c50cb2c048364b2cb2c⟩

private def p356 : Verified (S [4226297,131071,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4226298) :=
  ⟨c 14 0x4b9604a1165964b2c409b2580592c06c02cb2cb2c⟩

private def p357 : Verified (S [131071,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4226298) :=
  ⟨cached ⟨[131071,52321,16381,73,43,31],1,0x4cfd7171ac6b0689d00000000000000000,0x4cfd72ed7efa202e99e18be83f9eb399f9⟩ 28 0xb361b1a56589588852cb2cb2cb1c6ec48d965963560b058a59658cd895961b1d8dc40592cb2c96206cb2c64d888364b2cb1c502965960162b2c41cb25965962561b2cb129620059659659634ecb1052cb2c02cb0b965888764b2cb01b2cb1a05cb2366cb2cb2cb1cb2c⟩

private def p358 : Verified (S [507901,253951,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 507902) :=
  ⟨cached ⟨[507901,52321,16381,73,43],1,0x4840c7118c95e920e9de9fa0000000000000000,0x4840d09e5d5b62463f784721a7fd0aa47479215⟩ 28 0x29296589d92c6ec48036036172cb2cb2cb2c9637626e4b2cb111658059628ac64580586cb2c0ec5259659658e2164b0832cb02b2c52cb141658858894ec9658a59658e056360d96596592c72596026592cb2c512b2c02c29cb2cb2cb2c⟩

private def p359 : Verified (S [528383,524287,253951,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 528384) :=
  ⟨cached ⟨[528383,524287,253951,52321,16381,73],0,0x25955878f5a2ded91641800000000000000000000000,0x259558ee1db49ec99326095ec3dab8f00699f2d129f9⟩ 26 0x2d2565963481b2cb2c68192cb2cb1200d92cb2c68836592cb039659659642ec0a5801b259658a032cb1156592cb14160b2c45cb2cb0a96581cb1596585cb1232c44d9602ac06cb00b2cb2cb2586cb1056016582cb2c503961b2cb2c⟩

private def p360 : Verified (S [524287,253951,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 528384) :=
  ⟨cached ⟨[524287,253951,52321,16381,73,43],1,0x4a9585e61f07ae5581800000000000000000000,0x4a95900ecfcb808b7f5ec51f22152bcb1c74607⟩ 28 0xa1631658c586c5637630e0b2cb2c72c72c2059659658e1764481b2cb00b0d801b2c32c265902961b2cb2c704b0d96588592cb00b0d965962642b2c02c60d9659659610ecb0396336588016592cb2cb21b2c⟩

private def p361 : Verified (S [52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 149504) :=
  ⟨j 253951 (b 253951 (j 393143 (b 393143 (c 1 0xb) (j 507901 (b 507901 p358.result (j 524287 (b 524287 (j 528383 (b 528383 p359.result p360.result)) (c 5 0x2958ac))))))) (c 11 0x291b0586cb02b2c))⟩

private def p362 : Verified (S [63487,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 63488) :=
  ⟨cached ⟨[63487,26161,16381,73,43],1,0x2eb5cf7f88666e6000000000000000,0x2eb5f20b39587a6a5814407ecbbc99⟩ 38 0x51b0d912065961b2c082164b2c165960b2c46c3634ac160b1ab12b2c362b2c9625630e59632ec4a09659659627638a1b2c46c2c2b2036596580590d96596596206cb0d86cb2cb1c72c365962b11205964b2cb2c040b2cb2c⟩

private def p363 : Verified (S [66047,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 66048) :=
  ⟨c 21 0x10ec30596052c8917259638d1b2c965963414b2cb1a72cb09965964160164b2cb2c⟩

private def p364 : Verified (S [26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 66048) :=
  ⟨cached ⟨[26161,16381,73,43,31],1,0x30378bde7c48b4000000000000,0x3037e14d86dce88b9d8c400b67⟩ 30 0x149d96270d962363495965842965961014b2cb2cb2cb1236584d86c09d962492b2c96270a962825965883965804b2cb2cb2cb0248d865965962b2c0d3441b2cb2cb22701b259638e4b2cb2cb0392cb2cb2cb1109cb1d910525963961b2cb2cb0cb2c⟩

private def p365 : Verified (S [26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 52321) :=
  ⟨b 52321 (j 131071 (b 131071 (j 4194271 (b 4194271 p355.result (j 4226297 (b 4226297 p356.result p357.result)))) (j 149503 (b 149503 (c 8 0xb162b18b15964) p361.result)))) (j 54311 (b 54311 (c 3 0x12ec) (j 63487 (b 63487 p362.result (j 66047 (b 66047 p363.result p364.result))))))⟩

private def p366 : Verified (S [26573,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 26574) :=
  ⟨c 17 0xa2e59610a596121d96580296592cb2c64392c565960564765960325814b25803b2cb2c⟩

private def p367 : Verified (S [16381,8191,127,103,73,43,37,31,19,13,11,7,5] 28032) :=
  ⟨cached ⟨[16381,127,103,73,43,31],1,0x78c8ac5c6a000000000000,0x78cab0f518f8cb1af46d17⟩ 27 0x29582c561b11b059627658c2b2c3623658e016596056152cb2cb0d89cb0ab090ac96596596272c454b2c20cb2cb2cb1c72c06cb0832cb019658412a5965965965893b2c4558429600ac814965965965965841b2c26c32c0e591cb2cb0c80592cb2cb02b0296592c⟩

private def p368 : Verified (S [16381,8191,127,103,73,43,37,31,19,13,11,7,5] 25111) :=
  ⟨b 25111 (j 39551 (b 39551 (c 6 0x142c164) (j 48767 (b 48767 (c 10 0x10ec0a5962b1032cb2c) (j 50221 (b 50221 p348.result (j 63487 (b 63487 (j 131071 (b 131071 p352.result p353.result)) p354.result)))))))) (j 26161 (b 26161 (j 52321 p365.result) (j 26573 (b 26573 p366.result (j 28031 (b 28031 (c 15 0x539642658d3b03b2cb2391406592cb2cb2c) p367.result))))))⟩

private def p369 : Verified (S [16381,8191,127,103,73,43,37,31,19,13,11,7,5] 18541) :=
  ⟨b 18541 (j 95231 (b 95231 (c 5 0x203b2c) (j 131071 (b 131071 (j 393143 (b 393143 (c 12 0x52b190acb2c0ac0ec965964) (j 408703 p344.result))) (j 210943 (b 210943 p345.result p346.result)))))) (j 19157 (b 19157 p347.result (j 25111 p368.result)))⟩

private def p370 : Verified (S [18541,8191,127,103,73,43,37,31,19,13,11,7,5] 18542) :=
  ⟨cached ⟨[18541,8191,103,43,31],1,0x88b5a07d3a000000000000,0x88b828eb088ad2ba1d9c67⟩ 32 0xa3625658ec2659632e592cb158c396580b965848250365964b2cb2c4912e596581580276596596580036592c52c2e5965963014b2c60d860165963501b2cb2596242cb21b2cb2c96596592c20d882b0261581596596596596592c⟩

private def p371 : Verified (S [19157,8191,127,103,73,43,37,31,19,13,11,7,5] 19158) :=
  ⟨c 19 0xa7095658a10a589c96596581296586cb2cb2c⟩

private def p372 : Verified (S [1048447,131071,52321,50221,26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 1674272) :=
  ⟨cached ⟨[1048447,131071,52321,50221,31],1,0x5a6def8f7101c35584472c440000000000000000000,0x5a6df36a6d472883056a5c3a2aed24dfe27f007eb11⟩ 36 0x53b1056596220d964b2c4859629658c580d92c06cb11b2236272c06c06cb2c20d9617259659622658c1b2cb1206cb2c8a0b2cb2cb12960560564b2c40d96102cb19b2cb02964b1b562964b0052c964b10b0586c66cb19b2c160b2cb0b965962714b2cb2c96006c82cb2cb2c⟩

private def p373 : Verified (S [52321,50221,26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[52321,50221,8191,31],1,0x2d38618ac4d70863053bc0000000000000,0x2d387ce82ddbe564660262d4c87ae8a291⟩ 29 0x14107659626e5894b1d80586c161b10161b0d96596581592cb2cb126dc365885894b0296590596596585cb03b123659610ac3658a596596588202cb2cb144ac82cb1056582580cb2cb0016592cb2c508560b2c52cb2cb0152cb2006c1658acb2c⟩

private def p374 : Verified (S [50221,26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 52322) :=
  ⟨c 25 0x1492565961b2c24856596596244296596586c452495964b2cb02962441b2c0259659659658085659658acb2c⟩

private def p375 : Verified (S [50221,26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 50222) :=
  ⟨j 52321 (b 52321 (j 131071 (b 131071 (j 786431 (b 786431 (c 8 0x10ac02cb0836592c) (j 1048447 (b 1048447 (j 1674271 (b 1674271 (c 16 0xb562b00764b05962961b012a5964b2c) p372.result)) (c 2 0x5c))))) p373.result)) p374.result)⟩

private def p376 : Verified (S [26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 50222) :=
  ⟨cached ⟨[26161,25111,8191,31],1,0x49e9724cb42390000000000000,0x49ea5c0fff1eb0e9a65f2cee95⟩ 30 0x2cab258924acb2c3658090acb2cb2c48852cb2cb0d89269216592cb2cb1a0a5962854b2c565965960402b2cb2c4d20e4b2cb25964b2c4a2b2c42c4ac5659119638acb00164b2cb2c49596406589420d965960560560165965890b2cb2cb2cb1206c96586cb2cb2c⟩

private def p377 : Verified (S [8191,127,103,73,43,37,31,19,13,11,7,5] 25112) :=
  ⟨cached ⟨[8191,127,103,73,43,31],1,0x1e331cb000000000000,0x1e3416ae566a3fc1ba3⟩ 42 0x162c562b0586c76216236252cb059630ac89b0905659658924ac894b0296032cb2c96596072596296596596592cb2c0ecb18364242b024a58e2965965965964b2cb2c⟩

private def p378 : Verified (S [8191,127,103,73,43,37,31,19,13,11,7,5] 16381) :=
  ⟨b 16381 (j 18541 p369.result) (j 18541 (b 18541 p370.result (j 19157 (b 19157 p371.result (j 25111 (b 25111 (j 26161 (b 26161 (j 50221 (b 50221 p375.result p376.result)) (c 12 0x14d1b2cb120ac96596220d92cb2c))) p377.result))))))⟩

private def p379 : Verified (S [8191,127,103,73,43,37,31,19,13,11,7,5] 10663) :=
  ⟨b 10663 (j 39551 (b 39551 (c 16 0x26020bb2596586cb01b2c) (j 48767 (b 48767 p276.result (j 63977 p288.result))))) (j 11903 (b 11903 p289.result (j 13183 (b 13183 (j 25111 (b 25111 (j 95231 p297.result) (j 28031 p329.result))) (j 13577 (b 13577 (c 18 0x24b802b15902960b2cb1c564b2cb2c) (j 16381 p378.result)))))))⟩

private def p380 : Verified (S [127,103,73,43,37,31,19,13,11,7,5] 8192) :=
  ⟨cached ⟨[127,103,73,43,31],1,0xf198e5800000000,0xf1a842b4c8f845d⟩ 27 0xa562b058ac162562b059600ecb058419658659658cab2c562562960362083965960481b2cb2cb2cb09962b2cb2cb18b12b25962160b058c2b2c36582c42c46cb0ab2c20d92cb0cb25841b229659610acb0996580d92c06c44286cb2cb2cb00b084e4b2cb2cb11b22412b2cb258e596596106c964b2c⟩

private def p381 : Verified (S [127,103,73,43,37,31,19,13,11,7,5] 7873) :=
  ⟨b 7873 (j 9343 (b 9343 (j 79103 (b 79103 (c 5 0x4ab00b2c) (j 131071 (b 131071 (j 210943 (b 210943 p154.result p155.result)) (c 8 0x29316592c))))) p156.result)) (j 8191 (b 8191 (j 9343 (b 9343 (j 53147 p269.result) (j 9887 (b 9887 (j 63487 p275.result) (j 10663 p379.result))))) p380.result))⟩

private def p382 : Verified (S [127,103,73,43,37,31,19,13,11,7,5] 5503) :=
  ⟨b 5503 (j 18541 p142.result) (j 6143 (b 6143 (j 13183 p151.result) (j 6277 (b 6277 (j 11903 (b 11903 (c 6 0x54814b2c) (j 12553 (b 12553 p152.result p153.result)))) (j 7873 p381.result)))))⟩

private def p383 : Verified (S [103,73,43,37,31,19,13,11,7,5] 128) :=
  ⟨c 21 0xa562b1264002cb2cb2c40832cb2cb2c96592c⟩

private def p384 : Verified (S [43,37,31,19,13,11,7,5] 62) :=
  ⟨j 73 (b 73 (j 103 (b 103 (j 127 (b 127 (j 4127 (b 4127 p135.result (j 4943 (b 4943 p136.result (j 5503 p382.result))))) p383.result)) (c 9 0x53160b14b2c))) (c 9 0x14ac4c582cb2c))⟩

private def p385 : Verified (S [751,487,73,61,47,37,31,19,13,11,7,5] 752) :=
  ⟨cached ⟨[751,487,73,13,11],0,0x6dfa6bf51800000000,0x6dfbbf780bc4ab5f65⟩ 31 0x1502b11491961b000acb2c96588a56102cb2586036580d82cb01b0d96596596596596589192cb258480a596592c06cb2c⟩

private def p386 : Verified (S [487,73,61,47,37,31,19,13,11,7,5] 752) :=
  ⟨cached ⟨[487,73,47,13,11],0,0x25707be680000000,0x257db2c7c54a32eb⟩ 45 0x14ac41d80580d965892b2c7122a596590a0ecb2cb2cb138158d269205286cb2cb2cb2cb2cb210acb1c52c01cb2cb2c0ac36152cb2cb2cb2cb259658c0b02065865965962448565960564495960563b2cb2cb2c2485659658487659600a596152c362965965802965882b2cb2cb2596592c⟩

private def p387 : Verified (S [73,61,47,37,31,19,13,11,7,5] 488) :=
  ⟨cached ⟨[73,61,47,13,11],0,0x13a3ed10000000,0x13b532593e2e5d⟩ 36 0x16dcb258e149406c965965801b2589244876596596592cb2c40d84a56592cb258985604824a5964b2cb2cb2596100d960b2c600b1d965965815815964b2c0ec0e5962065814b2cb01b2c1658ecb2cb2c⟩

private def p388 : Verified (S [13183,9343,8191,7933,6007,3967,751,127,103,73,47,37,31,19,13,11,7,5] 13184) :=
  ⟨cached ⟨[13183,9343,8191,7933,6007,127,11],0,0x7a3e1a098b2619ace80000000000000000000,0x7a3e3c8dfabff3a33dd1dca013be5b23db74d⟩ 31 0x14859614acb2c62c42c5629658c8b0d96251996596589c9658458059258cd963854b258a5885911b14b2592c0e5885805960160b0d96256036596156296596596596216296240d9658a588396072cb2cb00b0bb259658e052cb12164b2072c565960160764b2cb2cb0036320d92cb2cb2c02c32c46cb2c⟩

private def p389 : Verified (S [9343,8191,7933,6007,3967,751,127,103,73,47,37,31,19,13,11,7,5] 13184) :=
  ⟨cached ⟨[9343,8191,7933,6007,127,103,11],0,0x25fa707a4415c75b000000000000000000,0x25fb380075adc3e203b6165ee7aa830b33⟩ 26 0x5106c961495965903b2245cb2c52cb1136592cb2cb2c0ec84806cb2cb037259659658458ec46c0acb127658019659659646e580586302c064b2cb2c701b2cb2c4e592c42c62cb20160b01965962b1b82c645960b2c0a5964b1036582c72cb2cb2cb2c⟩

private def p390 : Verified (S [8191,7933,6007,3967,751,127,103,73,47,37,31,19,13,11,7,5] 9344) :=
  ⟨c 15 0x29d85cb14b1c80cb21965965894962360560365964b2c⟩

private def p391 : Verified (S [3967,751,127,103,73,47,37,31,19,13,11,7,5] 3968) :=
  ⟨j 6007 (b 6007 (j 7933 (b 7933 (j 8191 (b 8191 (j 9343 (b 9343 (j 13183 (b 13183 p388.result p389.result)) p390.result)) (c 6 0x14e0b2c))) (c 11 0xa0ac0acb1a165804b2cb2c))) (c 13 0xa495880b2c06cb2cb2c))⟩

private def p392 : Verified (S [823,127,103,73,47,37,31,19,13,11,7,5] 824) :=
  ⟨c 19 0xa564405960160b2206cb00b2c6c5962961b1386cb2cb2cb2c⟩

private def p393 : Verified (S [131071,13183,8191,1033,991,127,103,73,47,37,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[131071,13183,8191,1033,991,127,73],0,0xcf7675f21d700000000000000000000,0xcf769ba5d866fd0f87d39395badcd21⟩ 30 0x145d8c91658ecb2c21c965812b24b2cb2c48d96072cb13b22562414b2cb112e5965894065861b2cb2c64816592cb2cb2cb258d39658901659632a59628a58a076406cb2cb2cb1036581581592cb1cb2cb12240b25965960362963300965965962b2c70816590d96596248980580d964b2cb2cb23b2cb2c⟩

private def p394 : Verified (S [13183,8191,1033,991,127,103,73,47,37,31,19,13,11,7,5] 131072) :=
  ⟨c 19 0x4b29406cb2cb2cb125658a036584584d8a5965885894b02b2cb10564b130a5964b2cb2cb2c⟩

private def p395 : Verified (S [8191,1033,991,127,103,73,47,37,31,19,13,11,7,5] 13184) :=
  ⟨c 14 0x124bb25960564962443b2596581580b96592cb2c⟩

private def p396 : Verified (S [1033,991,127,103,73,47,37,31,19,13,11,7,5] 8192) :=
  ⟨cached ⟨[1033,991,127,103,73],0,0x101d15968880000000000,0x101df19d56aadf233af5f⟩ 27 0x21581cb0c96589c5029607644e1365964720b2cb2cb2cb122930a5882b2cb2cb2c965964b084e102cb2cb2c9624559622dcb258a596589252cb2c0a586c32cb10b1ab2102cb2596296296596592cb2c⟩

private def p397 : Verified (S [127,103,73,47,37,31,19,13,11,7,5] 991) :=
  ⟨b 991 (j 1033 (b 1033 (j 7927 (b 7927 (c 12 0x249564b2c72581d92c) (j 8191 (b 8191 (j 13183 (b 13183 (j 131071 (b 131071 p393.result p394.result)) p395.result)) p396.result)))) (c 1 0xa))) (c 3 0x10ec)⟩

private def p398 : Verified (S [73,47,37,31,19,13,11,7,5] 103) :=
  ⟨b 103 (j 127 (b 127 (j 751 (b 751 (j 2341 (j 3967 (b 3967 p391.result (c 2 0x5c)))) (j 823 (b 823 p392.result (j 991 p397.result))))) (c 1 0x9))) (c 3 0x106c)⟩

private def p399 : Verified (S [47,37,31,19,13,11,7,5] 48) :=
  ⟨j 61 (b 61 (j 73 (b 73 (j 487 (b 487 (j 751 (b 751 p385.result p386.result)) p387.result)) (c 6 0x852c72c))) (j 73 (b 73 (j 103 p398.result) (c 3 0x12ac))))⟩

private def p400 : Verified (S [67231,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 120158) :=
  ⟨cached ⟨[67231,1951,823,127,73],0,0x191c9606c00c160000000000000,0x191cacbf687581aaef53ccfb813⟩ 37 0x2e00807659659640d5960560164b2cb2c4924ec96585c96245cb2c4058acb2cb1c4858a2965962562b1c2a58a0360b2cb2cb14442b2c96592c710565815965882b2c0acb1012cb2cb01b1036592cb14b2cb2cb2596596441b02c02c52cb25964b2c493b2cb2072c8e390d96152cb2cb2cb2c⟩

private def p401 : Verified (S [74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 74168) :=
  ⟨cached ⟨[74167,1951,823,191,11],0,0x1bb3cac9f992448000000000000,0x1bb3e6613427fe9319696e3e84b⟩ 35 0x4872cb08564b2c21d8d8561b2cb0948906cb2cb0906cb2c46596596052c32cb2cb14b2cb2c0e106cb20760b22965965961764b2c0816a016022cb2cb2c45cb2c26cb18b2cb2cb2cb2c⟩

private def p402 : Verified (S [1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 74168) :=
  ⟨cached ⟨[1951,823,191,127,73,11],0,0x187a6b01d3f000000000000,0x187a9904452f6caa72c5e0d⟩ 37 0xb4e59638cab0152cb2cb2c2e584cb2c2190ac96596580296581cb259659658990acb0a21c4140a588d964b25964481b2c365840b2c365880b2c36596596596596596585cb0b960764b0a20596250596592cb03b2cb2c2ac86cb2c⟩

private def p403 : Verified (S [823,191,127,103,73,61,37,31,19,13,11,7,5] 1952) :=
  ⟨cached ⟨[823,191,127,73,61,11],0,0x335d3479580000000000,0x336452701995085a2ad3⟩ 32 0x1014b2c49032cb2c0a596032c503b010ac963494b2cb25965843b0396596592cb0856060d86cb2cb2c70852cb0396580032cb1402c40d965901b0d965965965965965962362563964b2c⟩

private def p404 : Verified (S [191,127,103,73,61,37,31,19,13,11,7,5] 823) :=
  ⟨b 823 (j 1951 (b 1951 (j 67231 (b 67231 (j 74167 (b 74167 (c 4 0xb82c) (j 120157 (b 120157 (c 13 0x20072c32cb2c82c) p400.result)))) (j 74167 (b 74167 p401.result p402.result)))) p403.result)) (c 2 0x5c)⟩

private def p405 : Verified (S [263,127,103,73,61,37,31,19,13,11,7,5] 264) :=
  ⟨cached ⟨[263,127,103,73,61],0,0x15f122d7e000000000,0x16030a40208852e1dd⟩ 40 0x51252b2c92cb2c202b05960362364b2c041964b2c2159600a5960b2c45cb2592cb2c4ac89cb120ac0a596596001d96590d965914b2c61d81cb1072c06c96582cb2c68872cb10b1cb2cb2c6dc56580d8e00e4b2cb2596580d961965894b1c96596585016582cb1016592cb12b1cb2cb2cb2c⟩

private def p406 : Verified (S [127,103,73,61,37,31,19,13,11,7,5] 264) :=
  ⟨cached ⟨[127,103,73,61,11],1,0x1546eb7c00000000,0x156d0ed8370720fb⟩ 40 0x290b2c70c293b1056596590ab12b24725961361b09b204a596589448b964b2c06592c605964b2cb2cb149658e0560162161b2cb10b2cb12b058ac6ec52c46c36236591120d965848165965964b01965962562b258c582c26c06c96402cb00b2596596588592cb2cb2cb2c⟩

private def p407 : Verified (S [61,37,31,19,13,11,7,5] 73) :=
  ⟨b 73 (j 103 (b 103 (j 127 (b 127 (j 191 (b 191 (j 823 p404.result) (j 263 (b 263 p405.result p406.result)))) (c 5 0x166c72c))) (c 9 0xb42c362b2c))) (c 7 0xa56266cb2c)⟩

private def p408 : Verified (S [37,31,19,13,11,7,5] 43) :=
  ⟨b 43 (j 47 (b 47 (j 103 p71.result) (j 61 (b 61 (j 73 p134.result) p384.result)))) (j 47 (b 47 p399.result (j 61 (b 61 (j 73 p407.result) (c 7 0x524ecb2c)))))⟩

private def p409 : Verified (S [5503,751,607,127,103,61,47,43,31,19,13,11,7,5] 5504) :=
  ⟨c 22 0x2d496326cb12b2072c96076226c0a59659640a5965964b080a59610e580396592cb2c960b2c⟩

private def p410 : Verified (S [131071,19423,6007,751,607,127,103,61,47,43,31,19,13,11,7,5] 131072) :=
  ⟨cached ⟨[131071,19423,6007,127,103,61,43],0,0x60efe2c77096d000000000000000000,0x60f00900116a15675fa61dd350fd815⟩ 41 0x122c68225206cb2cb2cb2cb2c52cb03b0581cb1466c4c296229102cb2cb25965965914500b03965801b2580d92cb259659659639622ec01cb2cb0a76585a32cb2102cb1c244b2cb2cb2cb1b26580d965960161b2cb143259659659658894e596589cb2596588592c⟩

private def p411 : Verified (S [19423,6007,751,607,127,103,61,47,43,31,19,13,11,7,5] 131072) :=
  ⟨c 20 0xb3610ecb0d9632ac1658c58e381cb2cb01b2cb2c0401659659603627645658ecb2c⟩

private def p412 : Verified (S [6007,751,607,127,103,61,47,43,31,19,13,11,7,5] 20984) :=
  ⟨cached ⟨[6007,607,127,103,61,43],0,0xa388080fecc000000000000,0xa38ac217f31241ff1dbe575⟩ 37 0xa26596056461590d9659605642ec0acb0052c0ac805961b2cb14b2c702b2c6e052cb2c96156436588306c26cb08164b0586cb2c96585276361d962965965962b2c46c60cb2c61596596152c0a58a596596581596072c2c902cb25965964b2cb09b22415965801b2c1600e5965962b2cb2c⟩

private def p413 : Verified (S [31231,13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 31232) :=
  ⟨c 16 0x2d1b14b14165880b2c56149596592cb2c0ec0ec85cb08564b11b2cb2cb2c⟩

private def p414 : Verified (S [262111,131071,52201,13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 262112) :=
  ⟨cached ⟨[262111,131071,52201,13183,751,127,61],0,0x11dce8a03e130fe8e40000000000000000000000,0x11dcec346e0f1b7833bac7d1315659dfeaf05d8b⟩ 35 0x4216216336582cb0016582c02c0ec72cb05965913962b158e032c8e59609658a1b12b1906cb2cb24b2c50d96152c5105612a596592c0258acb2cb00b2390a964b2cb1a9658a4b2c02596596342c42cb0596216016256582cb2c96292c⟩

private def p415 : Verified (S [131071,52201,13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 262112) :=
  ⟨c 38 0x42b024e26c39600e596041596580b964b01b04b0d8acb2cb2cb03964b2596049272cb2cb258e1b1cb2cb2cb2cb2c⟩

private def p416 : Verified (S [13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 52202) :=
  ⟨c 24 0x2997659632e5882b0a4429658acb2cb2cb2cb2c⟩

private def p417 : Verified (S [13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 31232) :=
  ⟨j 52201 (b 52201 (j 91621 (b 91621 (c 12 0x1014b2c0a5899b2596382cb2c) (j 131071 (b 131071 (j 190753 (b 190753 (c 16 0x250b10b0d964414b0d9621658acb2c) (j 262111 (b 262111 p414.result p415.result)))) (c 17 0x12e584d84042c92cb2c00d960b2cb2c))))) p416.result)⟩

private def p418 : Verified (S [499711,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 499712) :=
  ⟨cached ⟨[499711,131071,26161,16381,751,607,43],0,0x15351d165258fe15f00000000000000000000000,0x15351defe2f80f599b401064dbdbc4fce2603f09⟩ 35 0xa7120e596321051142c965965965965965883b2c80006cb2cb0205d92cb2c00036596596581032cb2c00056596596016470d965964b2c01cb2c0ec0a58e272c92cb2cb1202c52cb2c2e5965965961692414b2cb2cb1248cb2cb2c4ac064b2cb2c964b0196186cb25964⟩

private def p419 : Verified (S [4194271,3340927,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[4194271,3340927,524287,26161,16381,751,61],0,0x11b925f2662f6afd9d5376e4000000000000000000000000000,0x11b9262437a1d25a1b917482ce47e7a011b21e949dd640ea1a9⟩ 26 0x2c2b10365962b2c414b2c649960161b2c965962b14449b2cb2106cb01b2cb2c52584cb25841b2c965960725864b2c70d92c⟩

private def p420 : Verified (S [3340927,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 4194272) :=
  ⟨cached ⟨[3340927,524287,131071,26161,16381,751,61],0,0x46e4bb3bf65ba72448e00000000000000000000000000,0x46e4bd1ed00b2cae314fa3784969a45abf87451436f77⟩ 33 0x14d006cb2cb2c6c2b1a44812cb2cb2cb2c565960562203b2596585409402c86cb2cb2c9600a5964b2cb08025965802964b04b2cb1832c20d84cb0096596592cb000a596592cb2cb1076592c⟩

private def p421 : Verified (S [8999383,7995391,6152191,4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 8999384) :=
  ⟨cached ⟨[8999383,7995391,6152191,4194271,524287,16381,607],0,0x857ca28f0fe99720b9e1008b46350000000000000000000000000000000000,0x857ca327a203e8b98335ec35b5d315bb20dadf86e674b1221a6930feb2c491⟩ 35 0x59712b1136584cb2c500b2c4a1b2c3658e28ecb1580584d961965961b2c66cb2c965960491b1402cb1451d962b2c365964b2c494b09b02b0096596056032cb02b14564b2cb01b2296232cb2cb2c44d9610ec96592cb2c5258c936056032cb2cb02b259628ecb2c514b10b0d89cb1100d965964b2cb2c⟩

private def p422 : Verified (S [13363711,7995391,6152191,4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 13363712) :=
  ⟨c 19 0x140032cb2cb0012cb000a596592c01cb2c965814b14962965883964b2c⟩

private def p423 : Verified (S [7995391,6152191,4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 13363712) :=
  ⟨cached ⟨[7995391,6152191,4194271,524287,26161,16381,607,43],0,0xf8dac4e44da34e63497b49e000000000000000000000000000000000,0xf8dac7d0aa60b552129d28d4a6c58e50b125794361b7779f267a1fd7⟩ 31 0x2d072cb0800b414b25965964b2cb2cb1072cb08065965963892964b2c425960725965963200764b2cb2c0ec51446cb2cb2c00156592cb017658924ecb12962361804b2cb2cb2c2ec88096590d8a596596592c002965964b2c014b2c4a296592c0a592cb2c⟩

private def p424 : Verified (S [6152191,4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 7995392) :=
  ⟨cached ⟨[6152191,4194271,524287,26161,16381,607,61,43],0,0x20a2fc71e036fdb0b1817b00000000000000000000000000000,0x20a2fd18815653980fb76e66d5ba3a2fc7f8b7501f1ad0fe029⟩ 23 0x148d9625631620ecb2c41d96596589cb1976586c64072cb2cb080a59658009658a596584052cb2cb2cb2c6ec0ac4029659658ac0ec712881b2c964b2cb2c0e58e206cb2cb2cb2c⟩

private def p425 : Verified (S [4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 6152192) :=
  ⟨c 17 0x16d2765962763682b2cb2cb2c49c72cb2cb2c⟩

private def p426 : Verified (S [524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 4194271) :=
  ⟨b 4194271 (j 5863807 (b 5863807 (c 11 0x169076596589cb2c) (j 6152191 (b 6152191 (j 7995391 (b 7995391 (j 8999383 (b 8999383 p421.result (j 13363711 (b 13363711 p422.result p423.result)))) p424.result)) p425.result)))) (c 15 0x29369d9658e59658ac)⟩

private def p427 : Verified (S [26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 131071) :=
  ⟨b 131071 (j 499711 (b 499711 p418.result (j 524287 (b 524287 (j 2835749 (j 3340927 (b 3340927 (j 4194271 (b 4194271 p419.result p420.result)) (j 4194271 p426.result)))) (c 1 0x9))))) (c 10 0x2a101596592c)⟩

private def p428 : Verified (S [16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 26162) :=
  ⟨cached ⟨[16381,751,607,127,103,61,43],0,0x37bcd1eac106000000000000000,0x37bd82f599083e3cfafb9dad859⟩ 22 0x53b1396221d92cb2cb1296421592c36596336132cb1432c3059658d3b059614ecb2c8e24ac96272c96592c40cb02964b2c960362414b2c72cb2c043b2c96596592c⟩

private def p429 : Verified (S [20983,19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 20984) :=
  ⟨cached ⟨[20983,19423,8191,751,127,103],0,0x15291dc123ad5d00000000000000000,0x15292c22b768d563fc3a0c8f670ef95⟩ 28 0x282b0a0acb2cb2c0e590d96072c82c16580d8928d4b00b02964b2cb2cb0d96452cb039630ac4ac9658acb22564b2c70a965892565964b2c⟩

private def p430 : Verified (S [52321,26161,19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 52322) :=
  ⟨c 29 0x2c876581d800480364b2c96592cb2cb2c564712b01b0d96592c⟩

private def p431 : Verified (S [91621,26161,19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 91622) :=
  ⟨c 17 0x160b96588252c9659658c282cb2c56589296202cb2cb2c⟩

private def p432 : Verified (S [26161,19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 91622) :=
  ⟨cached ⟨[26161,19423,8191,751,61,43],0,0x1a61d73cda08eac0000000000000000,0x1a61f979ea2c0b5aca6268d1e06f163⟩ 40 0xa455842b2cb2cb12214b2cb1028296592cb2cb2c003b2cb095258a241cb2c4d3814b09564b25965964b2cb0296032c21d841b2c96596582049056596592cb2cb2cb2cb1c52cb1216072cb20962562b11b02b02b2cb02b125659658158ccb2cb2c9658c581cb2c86cb2cb2c⟩

private def p433 : Verified (S [19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 26162) :=
  ⟨cached ⟨[19423,8191,751,127,103,61,43],0,0x42166b912c60000000000000000,0x421766e4f1d23782ecbc7a567d3⟩ 40 0x14ec4ec9638dcb1921cb2cb2cb2c70b96585cb1852c0a4b2cb2cb1216591a72c1658c585588966cb2cb2c52cb2cb0272cb2036271c7200659628a386596282596596596592c514b2cb0c314b2cb2cb12243b2cb2cb205628a052cb1052c96016052cb25960814b14b2cb2cb0cb2c05cb2c71cb2596596592c⟩

private def p434 : Verified (S [8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 19424) :=
  ⟨cached ⟨[8191,751,607,127,103,61,43],0,0xdefa3f7d000000000000000,0xdf007fdc62759676f98228d⟩ 44 0x14ac2ec4c3b2cb2c51952c502483048165900961b2cb2cb25965965880b1c52cb2cb2cb2c96072c814b11b059659659624490a59659659024e5881b1c45592cb2cb0596596442cb2cb2c⟩

private def p435 : Verified (S [8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 16381) :=
  ⟨b 16381 (j 20983 (b 20983 (c 10 0x48415964b2c) (j 26161 (b 26161 (j 131071 p427.result) p428.result)))) (j 19423 (b 19423 (j 20983 (b 20983 p429.result (j 26161 (b 26161 (j 52321 (b 52321 p430.result (j 91621 (b 91621 p431.result p432.result)))) p433.result)))) p434.result))⟩

private def p436 : Verified (S [751,607,127,103,61,47,43,31,19,13,11,7,5] 6007) :=
  ⟨b 6007 (j 15493 (b 15493 (c 9 0xa5601658ac4ec160b2c) (j 19423 (b 19423 (j 131071 (b 131071 p410.result p411.result)) (j 20983 (b 20983 (c 17 0x5132cb1c0ac9614a5894b15965815965964) p412.result)))))) (j 8191 (b 8191 (j 13183 (b 13183 (j 31231 (b 31231 p413.result p417.result)) (j 15493 (b 15493 (c 9 0x168bb2c964) (j 16381 p435.result))))) (c 11 0xa0ac56586c49596152cb2c)))⟩

private def p437 : Verified (S [770047,524287,131071,31231,8191,5503,823,607,127,103,61,47,43,31,19,13,11,7,5] 770048) :=
  ⟨c 17 0x4b96072c414b2c52cb2c51442c563362b2c92cb2c4cc4ec564b2cb2c⟩

private def p438 : Verified (S [524287,131071,31231,8191,5503,823,607,127,103,61,47,43,31,19,13,11,7,5] 770048) :=
  ⟨cached ⟨[524287,131071,31231,8191,5503,823,607,127,47],0,0x9c764431bcd8000000000000000000000000000,0x9c765ece694739bb79bd78ef46555e92bafa7e5⟩ 33 0x148b9659605624a588d881b2c365965885842b2c9659658920a5964b2c4a052c0ec86cb2cb12841b2c36596202c4e4b2c96596052c00596152c51852cb124e5963964b1406cb2cb2c2e58a58058a1b2c36036596596596596285cb2c72cb2c⟩

private def p439 : Verified (S [31231,8191,5503,823,607,127,103,61,47,43,31,19,13,11,7,5] 131072) :=
  ⟨c 22 0xa0e585201cb2cb2cb2cb1172c40052cb2cb0000596596286cb2cb2c80d805964b2c⟩

private def p440 : Verified (S [8191,5503,823,607,127,103,61,47,43,31,19,13,11,7,5] 31231) :=
  ⟨b 31231 (j 131071 (b 131071 (j 262111 (b 262111 (c 4 0x5452c) (j 524223 (j 524287 (b 524287 (j 770047 (b 770047 p437.result p438.result)) (c 17 0x21cb12214b2c042b2cb03b04b2cb2cb2c)))))) p439.result)) (c 5 0x4bb24)⟩

private def p441 : Verified (S [607,127,103,61,47,43,31,19,13,11,7,5] 824) :=
  ⟨cached ⟨[607,127,103,61,47,43],0,0x25f420980000000000,0x2603517c71b8311dbd⟩ 37 0x8562095965912b005658159224859634e58e591596596172c04d963825965960b10b03b2cb2cb0bb2448d92c06c50836596596596366c26c26cb09b2cb1c3637610ecb2cb2cb25963802b2c01cb2cb01b2cb2cb2c⟩

private def p442 : Verified (S [607,127,103,61,47,43,31,19,13,11,7,5] 751) :=
  ⟨b 751 (j 5503 (b 5503 p409.result (j 6007 p436.result))) (j 823 (b 823 (j 5503 (b 5503 (j 8191 (b 8191 (j 31231 p440.result) (c 8 0x5052cb00564b2c))) (c 16 0x5249596588a965962489365964b2cb2c))) p441.result))⟩

private def p443 : Verified (S [127,103,61,47,43,31,19,13,11,7,5] 608) :=
  ⟨cached ⟨[127,103,61,47,43,19],0,0xffb004000000000,0x100825bd8d2aad63⟩ 46 0x872c713801b01b2cb2cb20014b2cb1c48d96586c48d96126cb2cb12b19b11b2cb11b19b0ab2cb2c25d96589589d888291280b01b2c964b2cb2592cb2cb2cb11b085658158110acb2cb2cb03b02965965965964b2cb2c⟩

private def p444 : Verified (S [103,61,47,43,31,19,13,11,7,5] 128) :=
  ⟨c 26 0x2900ac965814b1269200596596596596496592c⟩

private def p445 : Verified (S [47,43,31,19,13,11,7,5] 61) :=
  ⟨b 61 (j 103 (b 103 (j 127 (b 127 (j 487 (b 487 (c 2 0x5c) (j 607 (b 607 (j 751 p442.result) p443.result)))) p444.result)) (c 12 0xa492165964b2c))) (c 5 0x242b2c)⟩

private def p446 : Verified (S [19,13,11,7,5] 20) :=
  ⟨j 31 (b 31 (j 37 (b 37 (j 43 p408.result) (j 43 (b 43 (j 47 (b 47 (j 61 p445.result) (c 9 0x148d89d8acb2c))) (c 3 0x14ec))))) (c 13 0x292240b2cb2cb2c))⟩

theorem root : S [] 5 :=
  b 5 (j 7 (b 7 (j 11 (b 11 (j 13 (b 13 (j 19 (b 19 p446.result (c 5 0x25d8ac))) (c 9 0xa49ab2cb2c))) (c 9 0x24d89d843b2cb2c))) (c 3 0x122c))) (c 7 0x92ec2ecb2c)

end Search243.PricedProof

end

theorem OMA.solution
    :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H1 := by
  apply OMA.ShiftedCofactor.shifted_of_gap (H := 2^64) (by decide) SevenComponents.component_input
  intro R N allowed divides lower upper
  obtain ⟨ternary,ledger⟩ := OMA.ShiftedCofactor.residual_valuations
    (fun p hp => ⟨(allowed p hp).1,(allowed p hp).2.1⟩) divides
  have rules := Search243.residual_rules allowed ternary ledger (by exact_mod_cast lower) upper
  have ok : ∀ p ∈ R, CombinedPrimeScreen.reject p = false := by
    intro p hp
    obtain ⟨h23,h137,h547⟩ := rules.clean p hp
    exact CombinedPrimeScreen.reject_false (rules.prime p hp) h23 h137 h547
  apply Search243.PricedProof.root R rules ok _ rules.start
  intro tag xs n hn pref
  by_cases z : tag=0
  · rw [Search243.PricedProof.test,if_pos z,Search243.tightFlexHetero_eq,Search243.flexHetero_eq]
    exact Search243.heteroDeficit rules.prime ternary ledger (by exact_mod_cast lower) ok hn (by omega) pref
  · rw [Search243.PricedProof.test,if_neg z,Search243.OldPriced.fastCut_eq]
    exact Search243.OldPriced.cut_false _ rules.prime ternary ledger (by exact_mod_cast lower) ok
      (Search243.OldPriced.wheel_of_rules rules) hn pref
