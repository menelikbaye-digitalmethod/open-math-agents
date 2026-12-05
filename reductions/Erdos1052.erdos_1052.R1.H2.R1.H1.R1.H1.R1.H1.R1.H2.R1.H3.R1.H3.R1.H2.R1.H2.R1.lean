import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Bound the multiplicity of the level via the distinct prime divisors of its Mersenne number. Credit: @ryansolves. -/

/- Roughness passes from the level to its Mersenne number and then to large seed divisors. -/
namespace SevenRoughOrders

theorem below_order {n d B : ℕ} (pos : 0<n) (div : d∣n) (non : d≠1)
    (rough : ∀p : ℕ, p.Prime → p∣n → B≤p) : B≤d := by
  obtain ⟨p,pr,dv⟩:=Nat.exists_prime_and_dvd non
  exact (rough p pr (dv.trans div)).trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos div pos) dv)

theorem mersenne {t q B : ℕ} (rough : ∀p : ℕ,p.Prime → p∣t → B≤p)
    (tp : 0<t) (qp : q.Prime) (qd : q∣2^t-1) : B<q := by
  letI : Fact q.Prime := ⟨qp⟩
  have powpos : 0<2^t := by positivity
  have add : 2^t-1+1=2^t := by omega
  have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr qd
  have eq : (2:ZMod q)^t=1 := by
    have h:=congrArg (fun x : ℕ => (x:ZMod q)) add
    push_cast only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at h
    simpa [zero] using h.symm
  have non : (2:ZMod q)≠0 := by intro h; simpa [h,zero_pow tp.ne'] using eq
  have ne : orderOf (2:ZMod q)≠1 := by
    intro h
    have hh:=orderOf_eq_one_iff.mp h
    have bad : (1:ZMod q)=0 := by linear_combination hh
    exact one_ne_zero bad
  have high:=below_order tp (orderOf_dvd_of_pow_eq_one eq) ne rough
  have low:=Nat.le_of_dvd (Nat.sub_pos_of_lt qp.one_lt) (ZMod.orderOf_dvd_card_sub_one non)
  exact lt_of_le_of_lt (high.trans low) (Nat.sub_lt qp.pos (by decide))

end SevenRoughOrders

/- A Mersenne number has at least as many distinct prime divisors as its exponent has prime factors counted with multiplicity. -/
namespace SevenMersenneMultiplicity
open Finset

theorem grows {n p : ℕ} (np : 0<n) (pp : p.Prime)
    (rough : ∀q : ℕ,q.Prime → q∣n → p≤q) :
    (2^n-1).primeFactors.card < (2^(n*p)-1).primeFactors.card := by
  let A : ℕ := 2^n
  let G : ℕ := ∑i∈Finset.range p,A^i
  have pos : 1≤A := Nat.one_le_two_pow
  have factor : G*(A-1)=2^(n*p)-1 := by
    rw [pow_mul]; exact geom_sum_mul_of_one_le pos p
  have big : 1<G := calc
    1 < p := pp.one_lt
    _ = ∑_i∈Finset.range p, (1:ℕ) := by simp
    _ ≤ G := Finset.sum_le_sum (fun i _ => Nat.one_le_pow _ _ (by omega))
  obtain ⟨q,qp,qd⟩:=Nat.exists_prime_and_dvd (by omega : G≠1)
  have positive : 1<2^(n*p) := Nat.one_lt_two_pow (Nat.mul_ne_zero np.ne' pp.ne_zero)
  have total : q∈(2^(n*p)-1).primeFactors := Nat.mem_primeFactors.mpr
    ⟨qp, factor ▸ dvd_mul_of_dvd_left qd _,by omega⟩
  have absent : q∉(2^n-1).primeFactors := by
    intro mem
    have old:=Nat.dvd_of_mem_primeFactors mem
    have gt:=SevenRoughOrders.mersenne rough np qp old
    have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr old
    have add : 2^n-1+1=2^n := by change A-1+1=A; omega
    have e:=congrArg (fun x : ℕ => (x:ZMod q)) add
    push_cast only [Nat.cast_add,Nat.cast_one] at e
    have base : (A:ZMod q)=1 := by simpa [A,zero] using e.symm
    have sumzero : (G:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr qd
    dsimp [G] at sumzero
    push_cast only [Nat.cast_sum,Nat.cast_pow] at sumzero
    simp [base] at sumzero
    have d:=(ZMod.natCast_eq_zero_iff p q).mp sumzero
    exact (Nat.not_dvd_of_pos_of_lt pp.pos gt) d
  have sub : (2^n-1).primeFactors⊆(2^(n*p)-1).primeFactors :=
    Nat.primeFactors_mono (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right n p)) (by omega)
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr ⟨q,total,absent⟩)

theorem count (t : ℕ) (tp : 0<t) :
    t.primeFactorsList.length≤(2^t-1).primeFactors.card := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases one : t=1
    · simp [one]
    let p:=t.minFac
    have pp : p.Prime := Nat.minFac_prime one
    let n:=t/p
    have td : p∣t := Nat.minFac_dvd t
    have fac : n*p=t := Nat.div_mul_cancel td
    have np : 0<n := Nat.div_pos (Nat.le_of_dvd tp td) pp.pos
    have nt : n<t := Nat.div_lt_self tp pp.one_lt
    have rough (q : ℕ) (pr : q.Prime) (dv : q∣n) : p≤q :=
      Nat.minFac_le_of_dvd pr.two_le (dv.trans (fac ▸ dvd_mul_right n p))
    have step:=grows np pp rough
    rw [fac] at step
    have prev:=ih n nt np
    have perm:=Nat.perm_primeFactorsList_mul np.ne' pp.ne_zero
    have len:=perm.length_eq
    rw [fac, List.length_append, Nat.primeFactorsList_prime pp] at len
    simp at len
    omega
end SevenMersenneMultiplicity

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
open Finset

/-- A general bound for all odd exponents in this balance, independent of their representation. -/
def H1 : Prop :=
  ∀M : ℕ, ∀P : Finset ℕ, Odd M →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) →
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → M.primeFactors.card≤4

/-- Bound levels supported on at most four prime factors, counted with multiplicity,
whose Mersenne number also has at most four distinct prime divisors. -/
def H2 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀P : Finset ℕ, 512≤t →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) → 23∉P → 137∉P → 547∉P →
    (2^(2^t)+1).Prime → 2^(2^t)+1∉P →
    ¬((4∣t ∧ 13∈P) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ 5∣t ∨ (58∣t ∧ 13∈P) ∨ 69∣t) →
    let M:=2^t-1
    t.primeFactorsList.length≤M.primeFactors.card → M.primeFactors.card≤4 →
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → t≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro bound ⟨B,hB⟩
  refine ⟨B,?_⟩
  intro t P ht qp a b c fp absent classes M D
  have even : 2∣2^t := dvd_pow_self 2 (by omega)
  have pos : 0<2^t := by positivity
  have odd : Odd (2^t-1) := Nat.odd_iff.mpr (by omega)
  exact hB t P ht qp a b c fp absent classes (SevenMersenneMultiplicity.count t (by omega))
    (bound _ P odd qp D) D
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
