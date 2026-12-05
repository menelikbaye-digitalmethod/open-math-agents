import OMAStatements.S_oeis_a323653

namespace OMA.MultiChain
open Nat ArithmeticFunction Finset OMA.S_oeis_a323653

private lemma sig_gt {n : ℕ} (hn : 1<n) : n<sig n := by
  have h := Finset.single_le_sum (f:=id) (fun (d : ℕ) _ => Nat.zero_le d) (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sig,sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change 1 ≤ ∑ d ∈ n.properDivisors, d at h
  omega

private theorem geom_div {p a b : ℕ} (hp : p.Prime) :
    sig (p^a) ∣ sig (p^b) ↔ a+1 ∣ b+1 := by
  have form (i : ℕ) : sig (p^i)*(p-1)=p^(i+1)-1 := by
    rw [sig,sigma_one_apply_prime_pow hp,Nat.geomSum_eq hp.two_le]
    exact Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one _ _)
  have c : 0<p-1 := by have := hp.two_le; omega
  rw [←Nat.mul_dvd_mul_iff_right c, form,form]
  constructor
  · intro d
    have e := Nat.gcd_eq_left d
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at e
    have l := pow_pos hp.pos ((a+1).gcd (b+1))
    have r := pow_pos hp.pos (a+1)
    have ep : p^((a+1).gcd (b+1))=p^(a+1) := by omega
    exact Nat.gcd_eq_left_iff_dvd.mp (Nat.pow_right_injective hp.two_le ep)
  · exact Nat.pow_sub_one_dvd_pow_sub_one p

/-- Remove the same coprime cofactor from the divisor sums before testing
    for a second multiperfect number. -/
theorem cancel_cofactor {m d b u : ℕ} (hm : Multiperfect m) (mul : sig m=d*m)
    (f : m=b*u) (bu : b.Coprime u) (du : d.Coprime u) :
    IsTerm m ↔ sig b ∣ sig (d*b) := by
  have up : u ≠ 0 := by intro hu; rw [f,hu,mul_zero] at hm; exact (Nat.lt_irrefl 0 hm.1)
  have pos : 0<sig u := sigma_pos 1 u up
  have same : sig m = sig b*sig u := by rw [f]; exact isMultiplicative_sigma.map_mul_of_coprime bu
  have large : sig (sig m)=sig (d*b)*sig u := by
    rw [mul,f,←mul_assoc]; exact isMultiplicative_sigma.map_mul_of_coprime (du.mul_left bu)
  have dsp : 0<sig m := sigma_pos 1 m hm.1.ne'
  change (Multiperfect m ∧ 0<sig m ∧ sig m ∣ sig (sig m)) ↔ _
  rw [and_iff_right hm,and_iff_right dsp,large,same,Nat.mul_dvd_mul_iff_right pos]

/-- Exact test for every prime-power abundancy, including repeated primes
    dividing the original input. -/
theorem prime_power_test {m p j : ℕ} (hm : Multiperfect m) (hp : p.Prime)
    (eq : sig m=p^j*m) : IsTerm m ↔ m.factorization p+1 ∣ j := by
  let a := m.factorization p
  let u := m / p^a
  have de : m=p^a*u := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have cop : p.Coprime u := Nat.coprime_ordCompl hp hm.1.ne'
  rw [cancel_cofactor hm eq de (cop.pow_left a) (cop.pow_left j),←pow_add,geom_div hp]
  change a+1∣j+a+1 ↔ a+1∣j
  rw [show j+a+1=j+(a+1) by omega]
  exact (Nat.dvd_add_iff_left (dvd_refl _)).symm

theorem prime_test {m p : ℕ} (hm : Multiperfect m) (hp : p.Prime)
    (eq : sig m=p*m) : IsTerm m ↔ ¬p∣m := by
  rw [prime_power_test (j:=1) hm hp (by simpa using eq), hp.dvd_iff_one_le_factorization hm.1.ne']
  simp

end OMA.MultiChain

namespace OMA.MultiChain
open Nat ArithmeticFunction Finset OMA.S_oeis_a323653

theorem split_support (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ b u : ℕ, m=b*u ∧ b.Coprime u ∧ d.Coprime u ∧
      ∀ p : ℕ, p.Prime → p∣b → p∣d := by
  let S := m.primeFactors
  let f := fun q => q^(m.factorization q)
  let b := ∏ q ∈ S.filter (fun q => q∣d), f q
  let u := ∏ q ∈ S.filter (fun q => ¬q∣d), f q
  have eq : b*u=m := (Finset.prod_filter_mul_prod_filter_not S (fun q => q∣d) f).trans (Nat.prod_factorization_pow_eq_self hm.ne')
  refine ⟨b,u,eq.symm,?_,?_,?_⟩
  · refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨pm,pd⟩ := Finset.mem_filter.mp hp
    obtain ⟨qm,qd⟩ := Finset.mem_filter.mp hq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm) (by rintro rfl; exact qd pd)
  · refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨qm,qd⟩ := Finset.mem_filter.mp hq
    exact ((Nat.prime_of_mem_primeFactors qm).coprime_iff_not_dvd.mpr qd).symm.pow_right _
  · intro p pp pd
    obtain ⟨q,hq,dvd⟩ := (pp.prime.dvd_finsetProd_iff f).mp pd
    obtain ⟨qm,qd⟩ := Finset.mem_filter.mp hq
    exact (pp.dvd_of_dvd_pow dvd).trans qd

private theorem quotient_gt {m : ℕ} (hm : Multiperfect m) (gt : 1 < m) : 1<sig m /m := by
  have eq := Nat.div_mul_cancel hm.2
  have large := sig_gt gt
  by_contra! small
  have h := Nat.mul_le_mul_right m small
  omega

end OMA.MultiChain

namespace OMA.R_oeis_a323653_R1
open Nat ArithmeticFunction Finset OMA.S_oeis_a323653 OMA.MultiChain

/-- For a composite prime-power abundancy it suffices to bound its exponent
    by the exponent of the same prime in m. -/
def H1 : Prop := ∀ m p j : ℕ, 1 < m → p.Prime → 2≤j → sig m=p^j*m → j ≤ m.factorization p

/-- Mixed composite abundancy. Only primes shared with the multiplier occur
    in b; the cofactor u cancels out of the second divisibility test. -/
def H2 : Prop := ∀ b u d : ℕ, 1<b*u → 1<d → ¬d.Prime →
  (¬∃ p j : ℕ, p.Prime ∧ d=p^j) → b.Coprime u → d.Coprime u →
  (∀ p : ℕ, p.Prime → p∣b → p∣d) → sig b * sig u = d*(b*u) →
  d∣b ∧ ¬sig b∣sig (d*b)

/-- For a missing prime multiplier, establish that smaller primes occur. -/
def H3 : Prop := ∀ m p : ℕ, 1 < m → p.Prime → ¬p∣m → sig m=p*m →
  ∀ q : ℕ, q.Prime → q<p → q∣m

/-- Finiteness for the remaining explicitly described prime-multiplier inputs. -/
def H4 : Prop := Set.Finite {m : ℕ | 1 < m ∧ ∃ p : ℕ, p.Prime ∧ ¬p∣m ∧ sig m=p*m}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a323653.main := by
  intro powers mixed missing finite
  have classification {m : ℕ} (gt : 1 < m) (hm : Multiperfect m) :
      let d := sig m/m
      (d.Prime ∧ (IsTerm m ↔ ¬d∣m)) ∨ (¬d.Prime ∧ d∣m ∧ ¬IsTerm m) := by
    let d := sig m/m
    have exactMul : sig m=d*m := (Nat.div_mul_cancel hm.2).symm
    have dg : 1<d := quotient_gt hm gt
    by_cases pr : d.Prime
    · exact Or.inl ⟨pr,prime_test hm pr exactMul⟩
    right
    refine ⟨pr,?_⟩
    by_cases pure : ∃ p j : ℕ, p.Prime ∧ d=p^j
    · obtain ⟨p,j,pp,pow⟩ := pure
      have jl : 2≤j := by
        by_contra! small
        interval_cases j <;> simp_all
      have eq := exactMul.trans (congrArg (fun x => x*m) pow)
      have bound := powers m p j gt pp jl eq
      have md : d∣m := by rw [pow]; exact (pp.pow_dvd_iff_le_factorization hm.1.ne').mpr bound
      refine ⟨md,?_⟩
      intro term
      have div := (prime_power_test hm pp eq).mp term
      have := Nat.le_of_dvd (by omega : 0<j) div
      omega
    · obtain ⟨b,u,eq,bu,du,support⟩ := split_support d hm.1
      have eq' : sig b * sig u=d*(b*u) := by
        have v := isMultiplicative_sigma (k:=1) |>.map_mul_of_coprime bu
        change sig (b*u)=sig b*sig u at v
        rwa [←v,←eq]
      obtain ⟨bd,no⟩ := mixed b u d (eq ▸ gt) dg pr pure bu du support eq'
      have md : d∣m := (dvd_mul_of_dvd_left bd u : d∣b*u).trans (dvd_of_eq eq.symm)
      exact ⟨md, fun h => no ((cancel_cofactor hm exactMul eq bu du).mp h)⟩
  have term1 : IsTerm 1 := by simp [IsTerm,Multiperfect,sig]
  have oddIndex {m : ℕ} (gt : 1 < m) (term : IsTerm m) :
      (sig m / m).Prime ∧ ¬(sig m/m)∣m := by
    rcases classification gt term.1 with ⟨p,test⟩|⟨_,_,no⟩
    · exact ⟨p,test.mp term⟩
    · exact (no term).elim
  refine ⟨?_,?_,?_,?_⟩
  · intro m
    constructor
    · intro term
      refine ⟨term.1,?_⟩
      by_cases one : m=1
      · simp [one]
      have gt : 1 < m := by have := term.1.1; omega
      obtain ⟨pr,nd⟩ := oddIndex gt term
      exact pr.coprime_iff_not_dvd.mpr nd
    · rintro ⟨hm,c⟩
      by_cases one : m=1
      · simpa [one] using term1
      have gt : 1 < m := by have := hm.1; omega
      rcases classification gt hm with ⟨pr,test⟩|⟨_,div,_⟩
      · exact test.mpr (pr.coprime_iff_not_dvd.mp c)
      · have h := Nat.gcd_eq_left div
        have eq : (sig m/m).gcd m=1 := c
        have := quotient_gt hm gt
        omega
  · intro m
    constructor
    · intro term
      by_cases one : m=1
      · exact Or.inl one
      have gt : 1 < m := by have := term.1.1; omega
      exact Or.inr ⟨gt,term.1,(oddIndex gt term).2⟩
    · rintro (rfl|⟨gt,hm,nd⟩)
      · exact term1
      rcases classification gt hm with ⟨_,test⟩|⟨_,div,_⟩
      · exact test.mpr nd
      · exact (nd div).elim
  · intro m gt term
    obtain ⟨pr,nd⟩ := oddIndex gt term
    let d := sig m/m
    have dmem : d∈{p : ℕ | p.Prime ∧ ¬p∣m} := ⟨pr,nd⟩
    have low : leastNonDivPrime m≤d := Nat.sInf_le dmem
    have mem : leastNonDivPrime m∈{p : ℕ | p.Prime ∧ ¬p∣m} := Nat.sInf_mem ⟨d,dmem⟩
    apply le_antisymm _ low
    by_contra! lt
    exact mem.2 (missing m d gt pr nd (Nat.div_mul_cancel term.1.2).symm _ mem.1 lt)
  · apply (finite.insert 1).subset
    intro m hm
    by_cases one : m=1
    · exact Set.mem_insert_iff.mpr (Or.inl one)
    have gt : 1 < m := by have := hm.1.1; omega
    obtain ⟨pr,nd⟩ := oddIndex gt hm
    exact Set.mem_insert_iff.mpr (Or.inr ⟨gt,sig m/m,pr,nd,(Nat.div_mul_cancel hm.1.2).symm⟩)

end OMA.R_oeis_a323653_R1
