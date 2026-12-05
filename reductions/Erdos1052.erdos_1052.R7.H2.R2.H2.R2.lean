import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R7.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R7.H2.R2.H2
-- Credit: @JacksonAHannan

/-!
Let a be the exponent of 2 in a unitary perfect n. An odd prime p is
counted when the binary block 2^a+1 supplies fewer than all its copies.
The first subgoal bounds the number of such primes, and the second bounds
the missing multiplicity at repeated odd primes. Both quantify only over
the specified branch divisible by 3. The parent provides the product
identity and finiteness for a fixed number of distinct primes.

Every prime y greater than 3 outside the counted set divides 2^a+1.
Its own block has an odd divisor. Summing those contributions gives
omega(n) at most two plus the number of counted primes plus their total
missing multiplicity. The valuation argument for the block product uses
the merged lemmas from Erdos1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R7_H2_R2 (prod_eq_two_mul finite_card_primeFactors)

/-- Number of odd primes needing a contribution from an odd block. -/
def H1 : Prop := ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    4 ≤ padicValNat 2 n → 3 ∣ n →
    ((n.primeFactors.erase 2).filter (fun p =>
      (2^(padicValNat 2 n)+1).factorization p < n.factorization p)).card ≤ k

/-- Residual multiplicity at each repeated odd prime. -/
def H2 : Prop := ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    4 ≤ padicValNat 2 n → 3 ∣ n →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n →
      n.factorization p ≤ (2^(padicValNat 2 n)+1).factorization p + E

theorem total {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime) (odd : c≠2) :
    ∑p∈n.primeFactors,(p^(n.factorization p)+1).factorization c=n.factorization c := by
  have h:=congrArg (fun z : ℕ => z.factorization c) (prod_eq_two_mul good)
  have hv : (2:ℕ).factorization c=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun dv => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp dv))
  simpa only [Nat.factorization_prod_apply (g:=fun p : ℕ => p^(n.factorization p)+1)
    (fun _ _ => by positivity),Nat.factorization_mul (by decide : (2:ℕ)≠0) good.2.ne',
    Finsupp.add_apply,hv,zero_add,Nat.add_comm 1] using h

theorem block_dvd {n q c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (mq : q∈n.primeFactors)
    (pc : c.Prime) (odd : c≠2) (dv : c∣q^(n.factorization q)+1) : c∣n := by
  have h := (dvd_trans (show c∣1+q^(n.factorization q) by rwa [Nat.add_comm])
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^(n.factorization p)) mq))
  rw [prod_eq_two_mul good] at h
  exact (pc.dvd_mul.mp h).resolve_left (fun h => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp h))

theorem binary_odd_recipient {y a : ℕ} (yp : y.Prime) (big : 3<y) (hit : y∣2^a+1) :
    ∃c,c.Prime ∧ c≠2 ∧ c∣y+1 := by
  have no (j : ℕ) : y+1≠2^j := by
    intro eq
    let _ : Fact y.Prime := ⟨yp⟩
    let _ : Fact (2<y) := ⟨by omega⟩
    have unit : (2:ZMod y)^j=1 := by
      have z:=congrArg (fun m : ℕ => (m:ZMod y)) eq
      push_cast at z
      simpa using z.symm
    have neg : (2:ZMod y)^a= -1 := by
      have z:=(ZMod.natCast_eq_zero_iff _ _).mpr hit
      push_cast at z
      exact eq_neg_of_add_eq_zero_left z
    have even : Even j := by
      by_contra bad
      have z : ((2:ZMod y)^a)^j=((2:ZMod y)^j)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      rw [unit,one_pow,neg,(Nat.not_even_iff_odd.mp bad).neg_one_pow] at z
      exact ZMod.neg_one_ne_one z
    obtain ⟨v,rfl⟩:=even
    let z:=2^v
    have form : y+1=z*z := by rw [eq,pow_add]
    have zl : 2<z := by by_contra! le; nlinarith [Nat.mul_le_mul le le]
    have sub:=Nat.sub_add_cancel (show 1≤z by omega)
    have prod : y=(z-1)*(z+1) := by nlinarith only [form,congrArg (fun n => n*z) sub,sub]
    have d:=yp.dvd_mul.mp (show y∣(z-1)*(z+1) from prod ▸ dvd_refl _)
    rcases d with l|r
    · have :=Nat.le_of_dvd (by omega : 0<z-1) l; nlinarith
    · have :=Nat.le_of_dvd (Nat.succ_pos z) r; nlinarith
  let t:=ordCompl[2] (y+1)
  have nt : t≠1 := by
    intro one
    have eq : 2^((y+1).factorization 2)*t=y+1 := Nat.ordProj_mul_ordCompl_eq_self ..
    rw [one,mul_one] at eq
    exact no _ eq.symm
  have dv:=Nat.minFac_dvd t
  exact ⟨_,Nat.minFac_prime nt,fun e => Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y) (show 2∣t from e ▸ dv),
    dv.trans (Nat.ordCompl_dvd ..)⟩

theorem even_block_recipient {p e : ℕ} (pp : p.Prime) (pn : p ≠ 2)
    (exp : 0 < e) (even : Even e) : ∃ c, c.Prime ∧ c ≠ 2 ∧ c ∣ p^e+1 := by
  obtain ⟨v,rfl⟩ := even
  let z := p^v
  have vp : 0 < v := by omega
  have big : 1 < z := Nat.one_lt_pow (by omega) pp.one_lt
  have zo : Odd z := (pp.odd_of_ne_two pn).pow
  obtain ⟨t,ht⟩ := zo
  let u := 2*t*(t+1)+1
  have up : 1 < u := by
    have tp : 0 < t := by omega
    dsimp [u]; nlinarith
  have factor : p^(v+v)+1=2*u := by
    rw [pow_add]; change z*z+1=2*u; rw [ht]; dsimp [u]; ring
  have ou : Odd u := ⟨t*(t+1),by dsimp [u]; ring⟩
  have d := Nat.minFac_dvd u
  exact ⟨_,Nat.minFac_prime (by omega : u≠1),fun eq => (Nat.not_even_iff_odd.mpr ou) (even_iff_two_dvd.mpr (eq ▸ d)),
    factor ▸ d.trans (dvd_mul_left ..)⟩

theorem binary_block_recipient {p a e : ℕ} (pp : p.Prime) (large : 3 < p)
    (hit : p ∣ 2^a + 1) (exp : 0 < e) : ∃ c, c.Prime ∧ c ≠ 2 ∧ c ∣ p^e+1 := by
  rcases Nat.even_or_odd e with even | odd
  · exact even_block_recipient pp (by omega) exp even
  · obtain ⟨c,cp,cn,cd⟩ := binary_odd_recipient pp large hit
    exact ⟨c,cp,cn,cd.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow p 1)⟩

theorem residual_order_eq {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (cp : c.Prime) (cn : c≠2) :
    n.factorization c - (2^padicValNat 2 n+1).factorization c = ∑ p ∈ n.primeFactors.erase 2,(p ^ n.factorization p+1).factorization c := by
  classical
  let f (p : ℕ) := (p ^ n.factorization p + 1).factorization c
  have all : (∑ p∈n.primeFactors,f p)=n.factorization c := total good cp cn
  change n.factorization c - (2^padicValNat 2 n+1).factorization c = ∑p∈n.primeFactors.erase 2,f p
  by_cases mem : 2 ∈ n.primeFactors
  · have split := Finset.sum_erase_add n.primeFactors f mem
    have eq : f 2 = (2^padicValNat 2 n+1).factorization c := by simp only [f,Nat.factorization_def n Nat.prime_two]
    omega
  · have z : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp mem
    rw [Nat.factorization_def n Nat.prime_two] at z
    rw [z,pow_zero,show (1+1:ℕ)=2 by rfl,Nat.prime_two.factorization,
      Finsupp.single_eq_of_ne cn,Nat.sub_zero,Finset.erase_eq_of_notMem mem]
    exact all.symm

theorem count_debit {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (R : Finset ℕ)
    (spec : ∀ c, c∈R ↔ c∈n.primeFactors ∧ c≠2 ∧
      (2^(padicValNat 2 n)+1).factorization c < n.factorization c) :
    n.primeFactors.card ≤ 2 + R.card +
      ∑ c ∈ R, ∑ p ∈ n.primeFactors.erase 2,(p^n.factorization p+1).factorization c := by
  classical
  let T := n.primeFactors.filter (fun p => 3 < p ∧ p ∉ R)
  let f (p c : ℕ) := (p ^ n.factorization p + 1).factorization c
  have charge (p : ℕ) (mp : p ∈ T) : ∃ c ∈ R, 1 ≤ f p c := by
    obtain ⟨pm,big,out⟩ := Finset.mem_filter.mp mp
    have pn : p ≠ 2 := by omega
    have pp := Nat.prime_of_mem_primeFactors pm
    have ep := pp.factorization_pos_of_dvd good.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have bin : p ∣ 2^(padicValNat 2 n)+1 := by
      by_contra no
      have hv := Nat.factorization_eq_zero_of_not_dvd no
      exact out ((spec p).mpr ⟨pm,pn,by omega⟩)
    obtain ⟨c,cp,cn,d⟩ := binary_block_recipient pp big bin ep
    have cm := cp.mem_primeFactors (block_dvd good pm cp cn d) good.2.ne'
    have one : 1 ≤ f p c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
    have pay : 1 ≤ ∑s∈n.primeFactors.erase 2,f s c :=
      one.trans (Finset.single_le_sum (f:=fun s => f s c) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨pn,pm⟩))
    rw [←residual_order_eq good cp cn] at pay
    exact ⟨c,(spec c).mpr ⟨cm,cn,Nat.sub_pos_iff_lt.mp pay⟩,one⟩
  let O := n.primeFactors.erase 2
  have sto : T ⊆ O := by
    intro p pm
    obtain ⟨m,h,_⟩ := Finset.mem_filter.mp pm
    exact Finset.mem_erase.mpr ⟨by omega,m⟩
  have col (c : ℕ) : (∑p∈T,f p c) ≤ ∑p∈O,f p c :=
    Finset.sum_le_sum_of_subset_of_nonneg sto (fun _ _ _ => Nat.zero_le _)
  have mass : T.card ≤ ∑c∈R,∑p∈O,f p c := calc
    T.card = ∑_p∈T,1 := by simp
    _ ≤ ∑p∈T,∑c∈R,f p c := Finset.sum_le_sum (fun p pm => by
      obtain ⟨c,mc,h⟩ := charge p pm
      exact h.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) mc))
    _ = ∑c∈R,∑p∈T,f p c := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun c _ => col c)
  have sub : n.primeFactors ⊆ ({2,3} : Finset ℕ) ∪ R ∪ T := by
    intro p pm
    by_cases big : 3<p
    · by_cases hit : p∈R
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hit)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,big,hit⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by have := (Nat.prime_of_mem_primeFactors pm).two_le; simp only [Finset.mem_insert,Finset.mem_singleton]; omega))
  have first := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have second := Finset.card_union_le ({2,3} : Finset ℕ) R
  have pair : ({2,3} : Finset ℕ).card=2 := by decide
  rw [pair] at second
  change n.primeFactors.card ≤ 2+R.card+∑c∈R,∑p∈O,f p c
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R2.H2 := by
  classical
  rintro ⟨k,size⟩ ⟨E,multiplicity⟩
  let K := 2 + k + k*(E+1)
  have fin := (Set.finite_le_nat K).biUnion (fun j _ => finite_card_primeFactors j)
  refine ⟨fin.toFinset.sup (padicValNat 2),?_⟩
  intro n good count phase three _ _ _
  let R := (n.primeFactors.erase 2).filter (fun c => (2^padicValNat 2 n+1).factorization c<n.factorization c)
  have spec (c : ℕ) : c∈R ↔ c∈n.primeFactors ∧ c≠2 ∧
      (2^padicValNat 2 n+1).factorization c<n.factorization c := by
    simp only [R,Finset.mem_filter,Finset.mem_erase]; tauto
  have debit := count_debit good R spec
  have cap := size n good count phase three
  change R.card ≤ k at cap
  have col (c : ℕ) (mc : c∈R) : (∑p∈n.primeFactors.erase 2,(p^n.factorization p+1).factorization c) ≤ E+1 := by
    obtain ⟨cm,cn,_⟩ := (spec c).mp mc
    have cp := Nat.prime_of_mem_primeFactors cm
    rw [←residual_order_eq good cp cn]
    by_cases sq : c^2∣n
    · have h := multiplicity n good count phase three c cp cn sq; omega
    · have h := (cp.pow_dvd_iff_le_factorization good.2.ne').not.mp sq; omega
  have mass := Finset.sum_le_sum col
  simp only [Finset.sum_const,smul_eq_mul] at mass
  have mul := Nat.mul_le_mul_right (E+1) cap
  have lim : n.primeFactors.card ≤ K := by dsimp [K]; omega
  apply Finset.le_sup (f:=padicValNat 2) (fin.mem_toFinset.mpr ?_)
  exact Set.mem_iUnion_of_mem n.primeFactors.card
    (Set.mem_iUnion_of_mem lim ⟨good,rfl⟩)

end OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R2
